/-
The symplectic orientation for the surface with the opposite orientation.
-/
import Canon.Lemmas.Casson.Sign.SurfaceOrientation
import Canon.Lemmas.SU2Rep.FoxSumInvariance

/-!
# The surface with the opposite orientation

Standard generators of a surface group of genus `g`, listed in the reverse order with the two
members of each pair exchanged, are standard generators for the surface with the opposite
orientation.  They change the sign of the Goldman pairing, so they multiply the symplectic
orientation of the irreducible locus by `(-1) ^ (g + 1)`.

## Main results

* `SU2Rep.IsStandardGenerators.rev`
* `SU2Rep.goldmanForm_rev`
* `Casson.HeegaardSign.isSymplecticOrientation_rev`
-/

open Matrix
open scoped Manifold

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- The pairs in the reverse order, each pair exchanged, have the inverse product of commutators. -/
theorem commutatorProd_rev (a b : Fin g → Γ) :
    commutatorProd (b ∘ Fin.rev) (a ∘ Fin.rev) g = (commutatorProd a b g)⁻¹ := by
  rw [commutatorProd, commutatorProd, prod_take_ofFn_self, prod_take_ofFn_self,
    List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro n hn _
  simp only [List.length_ofFn] at hn
  have e : Fin.rev (⟨n, hn⟩ : Fin g) = ⟨g - 1 - n, by omega⟩ := Fin.ext (by simp; omega)
  simp [e, mul_assoc]

/-- Standard generators in the reverse order, each pair exchanged, are standard generators. -/
theorem IsStandardGenerators.rev {a b : Fin g → Γ} (h : IsStandardGenerators a b) :
    IsStandardGenerators (b ∘ Fin.rev) (a ∘ Fin.rev) := by
  set e : Fin g ⊕ Fin g ≃ Fin g ⊕ Fin g :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)
  set φ := FreeGroup.freeGroupCongr e
  have hφ : FreeGroup.lift (Sum.elim (b ∘ Fin.rev) (a ∘ Fin.rev)) =
      (FreeGroup.lift (Sum.elim a b)).comp φ.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun x => by rcases x with i | i <;> simp [φ, e]
  set R : FreeGroup (Fin g ⊕ Fin g) := commutatorProd (fun j => FreeGroup.of (Sum.inl j))
    (fun j => FreeGroup.of (Sum.inr j)) g
  have hR : φ.toMonoidHom R = R⁻¹ := by
    rw [← commutatorProd_rev, map_commutatorProd]
    simp [φ, e, Function.comp_def]
  have hN : (Subgroup.normalClosure {R}).map φ.toMonoidHom = Subgroup.normalClosure {R} := by
    rw [Subgroup.map_normalClosure _ φ.toMonoidHom φ.surjective, Set.image_singleton, hR]
    exact le_antisymm
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
        (inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton R)))))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
        (inv_mem_iff.1 (Subgroup.subset_normalClosure (Set.mem_singleton R⁻¹)))))
  refine ⟨?_, ?_⟩
  · rw [hφ]
    exact h.1.comp φ.surjective
  · rw [hφ, ← MonoidHom.comap_ker, h.2]
    exact (congrArg (Subgroup.comap φ.toMonoidHom) hN).symm.trans
      (Subgroup.comap_map_eq_self_of_injective (f := φ.toMonoidHom) φ.injective _)

/-- Standard generators in the reverse order, each pair exchanged, change the sign of the Goldman
pairing. -/
theorem goldmanForm_rev {a b : Fin g → Γ} (hR : commutatorProd a b g = 1)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ) :
    goldmanForm (b ∘ Fin.rev) (a ∘ Fin.rev) ρ u v = -goldmanForm a b ρ u v := by
  set f := TwoCocycle.ofCupForm ρ hu.2 hv.2
  have h := commutatorProd_rev (fun i => (⟨0, a i⟩ : f.Ext)) fun i => ⟨0, b i⟩
  have h' := congrArg TwoCocycle.Ext.val
    ((f.commutatorProd_lift_self (b ∘ Fin.rev) (a ∘ Fin.rev)).symm.trans h)
  rw [f.commutatorProd_lift_self, TwoCocycle.Ext.inv_val, hR, inv_one] at h'
  change foxSum (b ∘ Fin.rev) (a ∘ Fin.rev) f.toFun = -foxSum a b f.toFun
  linarith

end SU2Rep

namespace Casson.HeegaardSign

open SU2Rep IsCassonOrientation

variable {Γ : Type*} [Group Γ] {g n : ℕ} {a b a' b' : Fin g → Γ}

/-- When the pairing changes its sign, positively oriented trace functions stay so after a
permutation of sign `(-1) ^ (g + 1)`. -/
theorem isPositiveSymplecticFrame_of_neg (hn : n + 6 = 6 * g)
    {hab : IsStandardGenerators a b} (hab' : IsStandardGenerators a' b')
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hneg : ∀ u v, goldmanPairing hab' ρ u v = -goldmanPairing hab ρ u v)
    {π : Equiv.Perm (Fin n)} (hπ : Equiv.Perm.sign π = (-1) ^ (g + 1)) {γ : Fin n → Γ}
    (hγ : IsPositiveSymplecticFrame hab ρ γ) : IsPositiveSymplecticFrame hab' ρ (γ ∘ π) := by
  obtain ⟨f, hω, hdet⟩ := hγ
  refine ⟨fun j => (-1 : ℝ) ^ (j : ℕ) • f j, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun hω i) j
    have hsmul : ∀ (c d : ℝ) (u v : cocycles ρ),
        goldmanPairing hab ρ (c • u) (d • v) = c * d * goldmanPairing hab ρ u v := fun c d u v => by
      simp only [goldmanPairing, Submodule.coe_smul, ← goldmanFormBilin_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [of_apply] at hij ⊢
    rw [hneg, hsmul, hij]
    simp only [symplecticMatrix, of_apply]
    split_ifs with h₁ h₂
    · rw [h₁.2, pow_succ, Even.neg_one_pow (Nat.even_iff.2 h₁.1)]
      ring
    · rw [h₂.2, pow_succ, Even.neg_one_pow (Nat.even_iff.2 h₂.1)]
      ring
    · ring
  · have hsmul : ∀ (c : ℝ) (u : cocycles ρ) (x : Γ),
        traceDeriv ρ x (c • u).1 = c * traceDeriv ρ x u := fun c u x => by
      simp [traceDeriv, trace_smul]
    have e : (Matrix.of fun i j : Fin n =>
          traceDeriv ρ ((γ ∘ π) i) ((-1 : ℝ) ^ (j : ℕ) • f j).1) =
        (Matrix.of fun i j : Fin n => (-1 : ℝ) ^ (j : ℕ) *
          (Matrix.of fun i j => traceDeriv ρ (γ i) (f j)) i j).submatrix π id :=
      Matrix.ext fun i j => hsmul _ _ _
    rw [e, det_permute, det_mul_row, prod_neg_one_pow hn, hπ, ← mul_assoc]
    refine mul_pos ?_ hdet
    rcases neg_one_pow_eq_or ℝ (g + 1) with h | h <;> simp [h]

/-- The symplectic orientation for the surface with the opposite orientation is the same in odd
genus and the reverse in even genus. -/
theorem isSymplecticOrientation_rev (hn : n + 6 = 6 * g) [HasTraceCharts Γ n]
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)} (h : IsSymplecticOrientation a b o) :
    (Odd g → IsSymplecticOrientation (b ∘ Fin.rev) (a ∘ Fin.rev) o) ∧
      (Even g → IsSymplecticOrientation (b ∘ Fin.rev) (a ∘ Fin.rev) (-o)) := by
  obtain ⟨hab, h⟩ := h
  have hneg : ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ),
      goldmanPairing hab.rev ρ u v = -goldmanPairing hab ρ u v := fun ρ u v =>
    goldmanForm_rev hab.commutatorProd_eq_one u.2 v.2
  have hneg' : ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ),
      goldmanPairing hab ρ u v = -goldmanPairing hab.rev ρ u v := fun ρ u v => by
    rw [hneg, neg_neg]
  refine ⟨fun hg => ⟨hab.rev, fun ρ hρ => ?_⟩, fun hg => ⟨hab.rev, fun ρ hρ => ?_⟩⟩
  · have hπ : Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) = (-1) ^ (g + 1) := by
      simp [hg.add_one.neg_one_pow]
    obtain ⟨⟨γ, hγ⟩, hall⟩ := h ρ hρ
    exact ⟨⟨_, isPositiveSymplecticFrame_of_neg hn hab.rev (hneg ρ) hπ hγ⟩,
      fun γ hγ => hall γ (isPositiveSymplecticFrame_of_neg hn hab (hneg' ρ) hπ hγ)⟩
  · have hne : (⟨0, by grind⟩ : Fin n) ≠ ⟨1, by grind⟩ := by simp
    have hπ := (Equiv.Perm.sign_swap hne).trans hg.add_one.neg_one_pow.symm
    obtain ⟨⟨γ, hγ⟩, hall⟩ := h ρ hρ
    refine ⟨⟨_, isPositiveSymplecticFrame_of_neg hn hab.rev (hneg ρ) hπ hγ⟩, fun γ hγ => ?_⟩
    simpa [Function.comp_def] using preservesAt_traceCoord_comp_swap hne
      (hall _ (isPositiveSymplecticFrame_of_neg hn hab (hneg' ρ) hπ hγ))

end Casson.HeegaardSign
