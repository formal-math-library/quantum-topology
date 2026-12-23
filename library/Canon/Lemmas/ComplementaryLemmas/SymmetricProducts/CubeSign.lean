import Canon.Lemmas.FurtherNotions.GradedCommutativity

/-!
# Permuting the coordinates of a loop

A permutation of the coordinates of the cube multiplies the class of a loop of dimension at least
two by its sign. The exchange of two coordinates is joined to the reversal of one of them by a path
of reflections.

## Main results

* `ComplementaryLemmas.SymmetricProducts.mk_comp_perm`: `[p ∘ s] = sgn(s) [p]` in `π_d(Z)` for `2 ≤ d`.
-/

universe u

open OnePoint SymmetricSpectrum FurtherTheory.StableConjugation FurtherNotions.StableSign
open scoped unitInterval Matrix

noncomputable section

namespace ComplementaryLemmas.SymmetricProducts

/-- The path of reflections from the exchange of two coordinates to the reflection of the second. -/
theorem exists_path_swap {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ∃ γ : C(I, Matrix.orthogonalGroup (Fin m) ℝ),
      (γ 0).1 = (Equiv.swap i j).permMatrix ℝ ∧
      (γ 1).1 = Matrix.diagonal (Function.update 1 j (-1)) := by
  let θ : ℝ → ℝ := fun r => Real.pi / 4 * (1 + r)
  let v : ℝ → Fin m → ℝ := fun r =>
    (√2 * Real.cos (θ r)) • Pi.single i 1 - (√2 * Real.sin (θ r)) • Pi.single j 1
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hv : ∀ r, v r ⬝ᵥ v r = 2 := by
    intro r
    simp only [v, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
      single_dotProduct, Pi.single_eq_same, smul_eq_mul, Pi.single_eq_of_ne hij,
      Pi.single_eq_of_ne hij.symm]
    have h := Real.sin_sq_add_cos_sq (θ r)
    linear_combination 2 * h + (Real.sin (θ r) ^ 2 + Real.cos (θ r) ^ 2) * h2
  have hD : ∀ r, (1 - Matrix.vecMulVec (v r) (v r) : Matrix (Fin m) (Fin m) ℝ) ∈
      Matrix.orthogonalGroup (Fin m) ℝ := by
    intro r
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_vecMulVec, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      Matrix.vecMulVec_mul_vecMulVec, hv]
    rw [Matrix.vecMulVec_smul, two_smul]
    abel
  refine ⟨⟨fun r => ⟨1 - Matrix.vecMulVec (v r) (v r), hD r⟩, ?_⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun r : I => v r := by
      fun_prop
    exact continuous_const.sub (hc.matrix_vecMulVec hc)
  · have hθ : θ 0 = Real.pi / 4 := by simp only [θ, add_zero, mul_one]
    have hc : √2 * Real.cos (θ 0) = 1 := by
      rw [hθ, Real.cos_pi_div_four]
      linear_combination h2 / 2
    have hs : √2 * Real.sin (θ 0) = 1 := by
      rw [hθ, Real.sin_pi_div_four]
      linear_combination h2 / 2
    ext a b
    have hs' : (Equiv.swap i j).permMatrix ℝ a b = if Equiv.swap i j a = b then 1 else 0 := by
      simp [PEquiv.toMatrix_apply, Equiv.Perm.permMatrix]
    simp only [v, hs', ContinuousMap.coe_mk, Set.Icc.coe_zero, hc, hs, one_smul, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, Matrix.one_apply,
      Equiv.swap_apply_def]
    clear hv hD hs hs' hc hθ v θ
    grind
  · have hθ : θ 1 = Real.pi / 2 := by simp only [θ]; ring
    ext a b
    simp only [v, ContinuousMap.coe_mk, Set.Icc.coe_one, hθ, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_zero, mul_one, zero_smul, zero_sub, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Function.update_apply, Pi.one_apply]
    clear hv hD hθ v θ
    grind

/-- The reversal of one coordinate of the cube is a reflection of the sphere. -/
theorem cubeToSphere_symm {d : ℕ} (j : Fin (d + 1)) (D : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (hD : D.1 = Matrix.diagonal (Function.update 1 j (-1))) (t : Fin (d + 1) → I) :
    cubeToSphere d (fun i => if i = j then σ (t j) else t i) =
      OnePoint.map (D.1 *ᵥ ·) (cubeToSphere d t) := by
  generalize hx : cubeToSphere d t = x
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨i, hi⟩ := (cubeToSphere_eq_infty_iff d t).1 hx
    refine (cubeToSphere_eq_infty_iff d _).2 ⟨i, ?_⟩
    by_cases h : i = j
    · subst h
      simpa [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm] using hi
    · simpa [h] using hi
  | coe a =>
    refine (cubeToSphere_eq_coe_iff d _ _).2 fun i => ?_
    have ha := (cubeToSphere_eq_coe_iff d _ _).1 hx i
    simp only [hD, Matrix.mulVec_diagonal, Function.update_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, circleCoord_symm, ha, neg_one_mul]
      rfl
    · rw [if_neg h, if_neg h, Pi.one_apply, one_mul, ha]

variable {Z : Type u} [TopologicalSpace Z] {z : Z}

/-- The class of a loop in the homotopy group. -/
def loopClass {d : ℕ} (p : GenLoop (Fin d) Z z) : HomotopyGroup (Fin d) Z z := ⟦p⟧

/-- The exchange of two coordinates of a loop is homotopic to the reversal of the second. -/
theorem mk_comp_swap {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) (p q : GenLoop (Fin (d + 1)) Z z)
    (h : ∀ t, q t = p (t ∘ Equiv.swap i j)) :
    loopClass q = loopClass (GenLoop.symmAt j p) := by
  obtain ⟨f, hf, hp⟩ := exists_eq_comp p
  obtain ⟨γ, h₀, h₁⟩ := exists_path_swap hij
  refine Quotient.sound ⟨{
    toFun := fun r => f (OnePoint.map ((γ r.1).1 *ᵥ ·) (cubeToSphere d r.2))
    continuous_toFun := f.continuous.comp ((continuous_map_mulVec (d + 1)).comp
      ((γ.continuous.comp continuous_fst).prodMk ((cubeToSphere d).continuous.comp continuous_snd)))
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun r t ht => ?_ }⟩
  · have e : OnePoint.map ((γ 0).1 *ᵥ ·) (cubeToSphere d t) =
        cubeToSphere d (t ∘ Equiv.swap i j) := by
      rw [cubeToSphere_comp_perm, h₀]
      congr 1
      funext a
      exact Matrix.permMatrix_mulVec _
    change f (OnePoint.map ((γ 0).1 *ᵥ ·) (cubeToSphere d t)) = q t
    rw [e, ← hp, h]
  · change f (OnePoint.map ((γ 1).1 *ᵥ ·) (cubeToSphere d t)) = _
    rw [← cubeToSphere_symm j (γ 1) h₁, ← hp]
    rfl
  · change f (OnePoint.map ((γ r).1 *ᵥ ·) (cubeToSphere d t)) = _
    rw [(cubeToSphere_eq_infty_iff d t).2 ht]
    exact hf.trans (q.2 t ht).symm

/-- Permuting the coordinates of a loop of dimension at least two multiplies its class by the sign
of the permutation. -/
theorem mk_comp_perm {d : ℕ} (s : Equiv.Perm (Fin (d + 2))) (p q : GenLoop (Fin (d + 2)) Z z)
    (h : ∀ t, q t = p (t ∘ s)) :
    loopClass q = loopClass p ^ ((Equiv.Perm.sign s : ℤˣ) : ℤ) := by
  induction s using Equiv.Perm.swap_induction_on generalizing q with
  | one => rw [show q = p from GenLoop.ext _ _ h, Equiv.Perm.sign_one, Units.val_one, zpow_one]
  | swap_mul s i j hij ih =>
    let r : GenLoop (Fin (d + 2)) Z z :=
      ⟨⟨fun t => p (t ∘ s), p.1.continuous.comp (continuous_pi fun k => continuous_apply (s k))⟩,
        fun t ⟨k, hk⟩ => p.2 _ ⟨s.symm k, by simpa using hk⟩⟩
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, neg_one_mul, Units.val_neg, zpow_neg,
      ← ih r fun _ => rfl, mk_comp_swap hij r q h]
    exact (HomotopyGroup.inv_spec (i := j) (p := r)).symm

end ComplementaryLemmas.SymmetricProducts
