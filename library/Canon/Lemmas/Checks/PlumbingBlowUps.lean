import Canon.Lemmas.Checks.Plumbing.SurgeryMoves
import Canon.Lemmas.Lescop.BlowDownInertia
import Canon.Lemmas.Plumbing.SurgerySumVertex

/-!
# Blow-ups keep the quantum invariant and the first homology of a plumbed manifold

A blow-up multiplies the sum over the colourings by the sum of the vertex `-1` alone, and it adds
one negative eigenvalue to the linking matrix.

## Main results

* `Checks.PlumbingBlowUps.surgerySum_of_isBlowUp`: the sum of a blow-up.
* `Checks.PlumbingBlowUps.wrtValue_of_blowUpEquivalent`: the quotient of the surgery formula is an
  invariant of the moves.
* `Checks.PlumbingBlowUps.nonempty_firstHomology_equiv_of_blowUpEquivalent`: so is the cokernel of
  the linking matrix.
-/

open Plumbing

namespace Checks.PlumbingBlowUps

variable {s k : ℕ} {Γ : Graph s} {Γ' : Graph (s + 1)}

/-- A blow-up multiplies the sum by that of the vertex `-1`. -/
theorem surgerySum_of_isBlowUp (hk : 2 ≤ k) (h : Γ.IsBlowUp Γ') :
    Γ'.surgerySum k = (singleVertex (-1)).surgerySum k * Γ.surgerySum k := by
  rcases h with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact NeumannMoves.surgerySum_addLeaf hk (.inr rfl) Γ v
  · exact NeumannMoves.surgerySum_subdivide hk (.inr rfl) Γ huv

/-- The quotient of the surgery formula does not change under a blow-up. -/
theorem wrtValue_of_isBlowUp (hk : 2 ≤ k) (h : Γ.IsBlowUp Γ') : Γ'.wrtValue k = Γ.wrtValue k := by
  obtain ⟨χ, hold, hcol, hrow, hnew, -⟩ := h.exists_indicator
  obtain ⟨hpos, hneg⟩ := Lescop.posInertia_negInertia_of_blowDown (ε := -1) (f := Fin.castSuccEmb)
    Γ'.linkingMatrix_isSymm Γ.linkingMatrix_isSymm (k := Fin.last s)
    (by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.castSucc_ne_last])
    (Or.inr rfl) hnew fun a b => by
      simp only [Fin.coe_castSuccEmb, hold, hcol, hrow]
      ring
  rw [Graph.wrtValue, Graph.wrtValue, hpos, hneg, surgerySum_of_isBlowUp hk h,
    if_neg (by norm_num), if_pos rfl, add_zero, pow_succ, ← mul_assoc,
    mul_comm (Graph.surgerySum _ _),
    mul_div_mul_right _ _ (surgerySum_singleVertex_neg_one_ne_zero hk)]

/-- Renumbering the vertices does not change the quotient of the surgery formula. -/
theorem wrtValue_relabel {t : ℕ} (Γ : Graph s) (σ : Fin s ≃ Fin t) (k : ℕ) :
    ({ graph := Γ.graph.map σ.toEmbedding, weight := Γ.weight ∘ σ.symm } : Graph t).wrtValue k =
      Γ.wrtValue k := by
  have h : ∀ a b, (Γ.linkingMatrix.submatrix σ.symm σ.symm) a b =
      Γ.linkingMatrix (σ.symm a) (σ.symm b) := fun _ _ => rfl
  rw [Graph.wrtValue, Graph.wrtValue, NeumannMoves.surgerySum_renumber, Graph.linkingMatrix_relabel,
    Matrix.posInertia_map_intCast_eq_of_equiv σ.symm _ _ h,
    Matrix.negInertia_map_intCast_eq_of_equiv σ.symm _ _ h]

/-- **The value of a plumbed manifold at `k ≥ 2` is the same at both ends of a chain of blow-ups
and blow-downs.** -/
theorem wrtValue_of_blowUpEquivalent (hk : 2 ≤ k) {t : ℕ} {Γ : Graph s} {b : Fin s → ℤ}
    {Γ' : Graph t} {b' : Fin t → ℤ} (h : BlowUpEquivalent Γ b Γ' b') :
    Γ.wrtValue k = Γ'.wrtValue k := by
  induction h with
  | relabel Γ b σ => exact (wrtValue_relabel Γ σ k).symm
  | sameLabel => rfl
  | blowUp Γ Γ' b b' _ _ _ _ h => exact (wrtValue_of_isBlowUp hk h.1).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

open Matrix in
/-- The first homology `ℤˢ / M ℤˢ` of a plumbed manifold does not change under a blow-up. -/
theorem nonempty_firstHomology_equiv_of_isBlowUp (h : Γ.IsBlowUp Γ') :
    Nonempty (((Fin (s + 1) → ℤ) ⧸ LinearMap.range Γ'.linkingMatrix.mulVecLin) ≃ₗ[ℤ]
      (Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) := by
  obtain ⟨χ, hold, hcol, hrow, hnew, -⟩ := h.exists_indicator
  let r : (Fin (s + 1) → ℤ) →ₗ[ℤ] Fin s → ℤ :=
    { toFun := fun x => Fin.init x + x (Fin.last s) • χ
      map_add' := fun x y => by
        ext i
        simp [Fin.init]
        ring
      map_smul' := fun c x => by
        ext i
        simp [Fin.init]
        ring }
  have hr : ∀ x, r x = Fin.init x + x (Fin.last s) • χ := fun _ => rfl
  have hsurj : Function.Surjective ((LinearMap.range Γ.linkingMatrix.mulVecLin).mkQ ∘ₗ r) := by
    refine (Submodule.mkQ_surjective _).comp fun y => ⟨Fin.snoc y 0, ?_⟩
    simp [hr]
  have hker : LinearMap.ker ((LinearMap.range Γ.linkingMatrix.mulVecLin).mkQ ∘ₗ r) =
      LinearMap.range Γ'.linkingMatrix.mulVecLin := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    ext x
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨Fin.snoc n (χ ⬝ᵥ n - x (Fin.last s)), ?_⟩
      rw [mulVecLin_apply] at hn ⊢
      rw [Graph.mulVec_snoc_int hold hcol hrow hnew, hn, hr, sub_sub_cancel, sub_sub_cancel_left,
        neg_smul, add_neg_cancel_right, Fin.snoc_init_self]
    · rintro ⟨z, rfl⟩
      refine ⟨Fin.init z, funext fun w => ?_⟩
      have := Graph.restrict_mulVec hold hcol hrow hnew z w
      simp only [mulVecLin_apply, hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.init] at this ⊢
      linear_combination -this
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective _ hsurj)⟩

open Matrix in
/-- **The first homology `ℤˢ / M ℤˢ` is the same at both ends of a chain of blow-ups and
blow-downs.** -/
theorem nonempty_firstHomology_equiv_of_blowUpEquivalent {t : ℕ} {Γ : Graph s} {b : Fin s → ℤ}
    {Γ' : Graph t} {b' : Fin t → ℤ} (h : BlowUpEquivalent Γ b Γ' b') :
    Nonempty (((Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) ≃ₗ[ℤ]
      (Fin t → ℤ) ⧸ LinearMap.range Γ'.linkingMatrix.mulVecLin) := by
  induction h with
  | relabel Γ b σ =>
    refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft ℤ ℤ σ.symm) ?_⟩
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, Graph.linkingMatrix_relabel]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n ∘ σ.symm, ?_⟩
      rw [submatrix_mulVec_equiv, Function.comp_assoc]
      simp
      rfl
    · rintro ⟨n, rfl⟩
      refine ⟨_, ⟨n ∘ σ, rfl⟩, ?_⟩
      rw [submatrix_mulVec_equiv]
      rfl
  | sameLabel => exact ⟨LinearEquiv.refl _ _⟩
  | blowUp Γ Γ' b b' _ _ _ _ h => exact (nonempty_firstHomology_equiv_of_isBlowUp h.1).map (·.symm)
  | symm _ ih => exact ih.map (·.symm)
  | trans _ _ ih ih' => exact ih.elim fun e => ih'.map e.trans

end Checks.PlumbingBlowUps
