/-
Full twists of two components of a closed intertwiner.
-/
import Canon.Bridge.Proofs.HenningsSmall.State
import Canon.Lemmas.HenningsSmall.TwistPolynomial

/-!
# Twists of closed intertwiners

Two strands of different components that are adjacent at the top are crossed `2 ℓ s` times. This
adds `ℓ s` to the linking number of the components and puts the legs of `(R₂₁ R) ^ (ℓ s)` on the
two strands, so the values are polynomials in `s` when `v ^ ℓ - 1` and `v ^ (-ℓ) - 1` square to
zero.

## Main results

* `HenningsSmall.Closed.exists_twist`: the twists.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Canon.BraidBeads Polynomial

namespace HenningsSmall

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]
  {r : CrossingReduction D H ℓ} {R : H ⊗[k] H} {v : H} {hv : Canon.IsRibbonElement R v}

omit [NeZero ℓ] in
/-- A linear form at the powers of the monodromy in multiples of `ℓ` is a polynomial in the
multiple, if `v ^ ℓ - 1` and `v ^ (-ℓ) - 1` square to zero. -/
theorem exists_polynomial_monodromy_pow (hp : (frameBead hv (ℓ : ℤ) - 1) ^ 2 = 0)
    (hm : (frameBead hv (-(ℓ : ℤ)) - 1) ^ 2 = 0) (φ : H ⊗[k] H →ₗ[k] k) :
    ∃ Q : k[X], ∀ s : ℕ, φ (Canon.monodromy R ^ (ℓ * s)) = Q.eval (s : k) := by
  set u := hv.isUnit.unit
  have hu : (u : H) = v := hv.isUnit.unit_spec
  have hc : ∀ x, Commute (u : H) x := fun x => hu ▸ hv.mem_center x
  have hmon : Canon.monodromy R =
      Coalgebra.comul (R := k) ((u⁻¹ : Hˣ) : H) * ((u : H) ⊗ₜ[k] (u : H)) := by
    have hz : ∀ z : H ⊗[k] H, Commute ((u : H) ⊗ₜ[k] (u : H)) z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact Commute.zero_right _
      | tmul a b => simp [Commute, SemiconjBy, (hc a).eq, (hc b).eq]
      | add x y hx hy => exact hx.add_right hy
    rw [← (hz _).eq, hu, ← hv.monodromy_mul_comul, mul_assoc, ← Bialgebra.comul_mul,
      hv.isUnit.mul_val_inv, Bialgebra.comul_one, mul_one]
  have hneg : frameBead hv (-(ℓ : ℤ)) = (u : H) ^ ℓ := by simp [frameBead, u]
  have hpos : frameBead hv (ℓ : ℤ) = ((u⁻¹ : Hˣ) : H) ^ ℓ := by
    rw [frameBead, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hneg, sq] at hm
  rw [hpos, sq] at hp
  rw [hmon]
  exact exists_polynomial_comul_mul_pow (fun x => (hc x).eq) hm hp φ

namespace Closed

variable {n m : ℕ} (S : Closed D n m)

/-- Full twists of two components: the linking number grows by `ℓ s` and the values are
polynomials in `s`. -/
theorem exists_twist (hr : IsBraidReduction r hv) {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x)) (hp : (frameBead hv (ℓ : ℤ) - 1) ^ 2 = 0)
    (hm : (frameBead hv (-(ℓ : ℤ)) - 1) ^ 2 = 0) {i j : Fin n} (hij : i ≠ j) :
    ∃ Ss : ℕ → Closed D n m,
      (∀ s : ℕ, (Ss s).B = S.B + ((ℓ : ℤ) * s) • (Matrix.single i j 1 + Matrix.single j i 1)) ∧
      ∀ g, (Ss 0).value r hv μ g = S.value r hv μ g ∧
        ∃ P : k[X], ∀ s : ℕ, (Ss s).value r hv μ g = P.eval (s : k) := by
  obtain ⟨p, rfl⟩ := S.surjective i
  obtain ⟨t, rfl⟩ := S.surjective j
  have hpt : p ≠ t := fun e => hij (e ▸ rfl)
  set rest := (S.top.erase p).erase t
  have hperm : S.top.Perm (p :: t :: rest) :=
    (List.perm_cons_erase (S.mem_top p)).trans <| (List.perm_cons_erase
      ((List.mem_erase_of_ne hpt.symm).2 (S.mem_top t))).cons p
  obtain ⟨S', htop, hB, -, hcmp, hval⟩ := S.exists_top_perm hr hperm
  have hnd : (p :: t :: rest).Nodup := htop ▸ S'.nodup_top
  have hnd' : (t :: p :: rest).Nodup := (List.Perm.swap p t rest).nodup_iff.2 hnd
  let E : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.single (S.cmp p) (S.cmp t) 1 + Matrix.single (S.cmp t) (S.cmp p) 1
  let T : Intertwiner D S'.top S'.top :=
    (r.letterIn true (u := []) (w := rest) (p := t) (t := p) rfl htop hnd').comp
      (r.letterIn true (u := []) (w := rest) (p := p) (t := t) htop rfl S'.nodup_top)
  have hTX : ∀ c d, fibreInd S'.cmp c ⬝ᵥ T.X *ᵥ fibreInd S'.cmp d = 2 * E c d := fun c d => by
    simp only [T, E, Intertwiner.comp_X, add_mulVec, dotProduct_add, CrossingReduction.letterIn,
      fibreInd_crossMatrix, hcmp, Matrix.add_apply, Matrix.single_apply, fibreInd, sgn, if_true]
    split_ifs <;> grind
  have hsw : ∀ z : H ⊗[k] H, legs k t p z = legs k p t (Canon.tensorFlip k z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      show _ = legs k p t (b ⊗ₜ[k] a)
      rw [legs_tmul, legs_tmul]
      exact (commute_single hpt.symm a b).eq
    | add x y hx hy => simp only [map_add, hx, hy]
  have hTev : T.ev r.toCartanReduction = legs k p t (Canon.monodromy R) := by
    simp only [T, Intertwiner.ev_comp, r.ev_letterIn, hr.crossing_eq true hpt,
      hr.crossing_eq true hpt.symm, letterBeads, if_true, Canon.BeadCalculus.crossingElement,
      Canon.monodromy, legs_mul hpt, hsw]
  have hpow : ∀ N : ℕ, ∃ f : Intertwiner D S'.top S'.top,
      f.ev r.toCartanReduction = legs k p t (Canon.monodromy R ^ N) ∧
      ∀ c d, fibreInd S'.cmp c ⬝ᵥ f.X *ᵥ fibreInd S'.cmp d = 2 * ((N : ℤ) • E) c d := by
    intro N
    induction N with
    | zero => exact ⟨Intertwiner.id D _, by simp [Intertwiner.ev_id],
        fun c d => by simp [Intertwiner.id]⟩
    | succ N ih =>
      obtain ⟨f, hf, hX⟩ := ih
      refine ⟨f.comp T, by rw [Intertwiner.ev_comp, hf, hTev, pow_succ, legs_mul hpt],
        fun c d => ?_⟩
      rw [Intertwiner.comp_X, add_mulVec, dotProduct_add, hX, hTX]
      simp only [Matrix.smul_apply, Nat.cast_add, Nat.cast_one, smul_eq_mul]
      ring
  choose f hfev hfX using fun s : ℕ => hpow (ℓ * s)
  refine ⟨fun s => { S' with
    W := S'.W.comp (f s)
    B := S'.B + ((ℓ : ℤ) * s) • E
    isSymm := S'.isSymm.add (Matrix.IsSymm.smul (by simp [Matrix.IsSymm, E, add_comm]) _)
    two_mul_B := fun c d => by
      simp only [Intertwiner.comp_X, add_mulVec, dotProduct_add, S'.two_mul_B, hfX, mul_add,
        Matrix.add_apply, Nat.cast_mul] },
    fun s => by rw [← hB], fun g => ⟨?_, ?_⟩⟩
  · show cycleTrace μ S'.perm (closingBeads hv _ * frameBeads hv (S'.weights g) *
      (S'.W.comp (f 0)).ev r.toCartanReduction) = _
    rw [Intertwiner.ev_comp, hfev, mul_zero, pow_zero, legs_one, mul_one]
    show S'.valueAt r hv μ (S'.weights g) = _
    rw [hval μ hμ, S.valueAt_eq_value]
    congr 1
    exact funext fun c => hcmp ▸ S'.fibreInd_weights g c
  · obtain ⟨Q, hQ⟩ := exists_polynomial_monodromy_pow hp hm
      (cycleTrace μ S'.perm ∘ₗ LinearMap.mulLeft k (closingBeads hv _ *
        frameBeads hv (S'.weights g) * S'.W.ev r.toCartanReduction) ∘ₗ legs k p t)
    refine ⟨Q, fun s => ?_⟩
    show cycleTrace μ S'.perm (closingBeads hv _ * frameBeads hv (S'.weights g) *
      (S'.W.comp (f s)).ev r.toCartanReduction) = _
    rw [← hQ s, Intertwiner.ev_comp, hfev, ← mul_assoc]
    rfl

end Closed

end HenningsSmall

end
