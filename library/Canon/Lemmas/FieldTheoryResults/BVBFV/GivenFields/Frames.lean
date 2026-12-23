/-
Frames for the residual fields of one piece in those of both.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# Frames with spectators

A space of residual fields that splits into a part and spectators is reduced by reducing the part.
An embedding of smaller coordinates into those of the part, with the identity on the spectators, is
a symplectic embedding, and a frame for a Lagrangian subspace is extended by zero.

## Main definitions

* `FieldTheoryResults.BVBFV.extendVector`, `FieldTheoryResults.BVBFV.extendMatrix`

## Main results

* `FieldTheoryResults.BVBFV.isSymplecticEmbedding_extendMatrix`
* `FieldTheoryResults.BVBFV.isLagrangianFrame_extendMatrix`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι ρ ρ' ρ₀ ρ₀' τ : Type} (κ : ρ₀ ⊕ τ ≃ ρ) (κ' : ρ₀' ⊕ τ ≃ ρ')

/-- The coordinates of all components, those of the part first. -/
def splitCoordinates (ι : Type) : (Bool × ι × ρ₀) ⊕ (Bool × ι × τ) ≃ Bool × ι × ρ :=
  (Equiv.prodSumDistrib _ _ _).symm.trans ((Equiv.refl Bool).prodCongr
    ((Equiv.prodSumDistrib _ _ _).symm.trans ((Equiv.refl ι).prodCongr κ)))

/-- A vector of the part, extended by zero. -/
def extendVector : (Bool × ι × ρ₀ → ℝ) →ₗ[ℝ] (Bool × ι × ρ → ℝ) where
  toFun v y := Sum.elim v 0 ((splitCoordinates κ ι).symm y)
  map_add' v w := funext fun y => by
    simp only [Pi.add_apply]
    rcases (splitCoordinates κ ι).symm y with y | y <;> simp
  map_smul' c v := funext fun y => by
    simp only [Pi.smul_apply]
    rcases (splitCoordinates κ ι).symm y with y | y <;> simp

/-- An embedding into the part with the identity on the spectators. -/
def extendMatrix (A : Bool × ι × ρ₀' → Bool × ι × ρ₀ → ℝ) : Bool × ι × ρ' → Bool × ι × ρ → ℝ :=
  fun x => Sum.elim (fun x => extendVector κ (A x))
    (fun t => Pi.single (splitCoordinates κ ι (Sum.inr t)) 1) ((splitCoordinates κ' ι).symm x)

variable {κ κ'} {A : Bool × ι × ρ₀' → Bool × ι × ρ₀ → ℝ}

@[simp]
theorem extendVector_inl (v : Bool × ι × ρ₀ → ℝ) (y : Bool × ι × ρ₀) :
    extendVector κ v (splitCoordinates κ ι (Sum.inl y)) = v y := by
  simp [extendVector]

@[simp]
theorem extendVector_inr (v : Bool × ι × ρ₀ → ℝ) (t : Bool × ι × τ) :
    extendVector κ v (splitCoordinates κ ι (Sum.inr t)) = 0 := by
  simp [extendVector]

@[simp]
theorem extendMatrix_inl (x : Bool × ι × ρ₀') :
    extendMatrix κ κ' A (splitCoordinates κ' ι (Sum.inl x)) = extendVector κ (A x) := by
  simp [extendMatrix]

@[simp]
theorem extendMatrix_inr (t : Bool × ι × τ) :
    extendMatrix κ κ' A (splitCoordinates κ' ι (Sum.inr t)) =
      Pi.single (splitCoordinates κ ι (Sum.inr t)) 1 := by
  simp [extendMatrix]

variable [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ₀] [Fintype ρ₀'] [Fintype τ]
  {deg : ρ → ℕ} {deg' : ρ' → ℕ}

/-- The pairing is that of the parts plus that of the spectators. -/
theorem coordinatePairing_split (v w : Bool × ι × ρ → ℝ) :
    coordinatePairing n deg v w =
      coordinatePairing n (fun r => deg (κ (Sum.inl r)))
          (fun y => v (splitCoordinates κ ι (Sum.inl y)))
          (fun y => w (splitCoordinates κ ι (Sum.inl y))) +
        coordinatePairing n (fun t => deg (κ (Sum.inr t)))
          (fun y => v (splitCoordinates κ ι (Sum.inr y)))
          (fun y => w (splitCoordinates κ ι (Sum.inr y))) := by
  simp only [coordinatePairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← κ.sum_comp, Fintype.sum_sum_type]
  rfl

/-- The pairing of extended vectors. -/
theorem coordinatePairing_extendVector (v w : Bool × ι × ρ₀ → ℝ) :
    coordinatePairing n deg (extendVector κ v) (extendVector κ w) =
      coordinatePairing n (fun r => deg (κ (Sum.inl r))) v w := by
  rw [coordinatePairing_split (κ := κ)]
  simp only [extendVector_inl, extendVector_inr]
  simp [coordinatePairing]

omit [Fintype ρ] [Fintype ρ₀] in
/-- The image of a vector is that of its part next to its spectators. -/
theorem sum_smul_extendMatrix (v : Bool × ι × ρ' → ℝ) :
    (∀ y, (∑ x, v x • extendMatrix κ κ' A x) (splitCoordinates κ ι (Sum.inl y)) =
        (∑ x, v (splitCoordinates κ' ι (Sum.inl x)) • A x) y) ∧
      ∀ t, (∑ x, v x • extendMatrix κ κ' A x) (splitCoordinates κ ι (Sum.inr t)) =
        v (splitCoordinates κ' ι (Sum.inr t)) := by
  have h : ∑ x, v x • extendMatrix κ κ' A x =
      (∑ x, v (splitCoordinates κ' ι (Sum.inl x)) • extendVector κ (A x)) +
        ∑ t, v (splitCoordinates κ' ι (Sum.inr t)) •
          Pi.single (splitCoordinates κ ι (Sum.inr t)) 1 := by
    rw [← (splitCoordinates κ' ι).sum_comp, Fintype.sum_sum_type]
    simp
  rw [h]
  refine ⟨fun y => ?_, fun t => ?_⟩
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply, Pi.single_apply]

/-- **An embedding next to spectators is symplectic.** -/
theorem isSymplecticEmbedding_extendMatrix
    (hτ : ∀ t, deg (κ (Sum.inr t)) = deg' (κ' (Sum.inr t)))
    (hA : IsSymplecticEmbedding n (fun r => deg (κ (Sum.inl r))) (fun r => deg' (κ' (Sum.inl r))) A) :
    IsSymplecticEmbedding n deg deg' (extendMatrix κ κ' A) := by
  refine ⟨fun x y h => ?_, fun v w => ?_⟩
  · obtain ⟨x, rfl⟩ := (splitCoordinates κ' ι).surjective x
    obtain ⟨y, rfl⟩ := (splitCoordinates κ ι).surjective y
    rcases x with x | t <;> rcases y with y | t'
    · rw [extendMatrix_inl, extendVector_inl]
      exact hA.1 x y h
    · rw [extendMatrix_inl, extendVector_inr]
    · simp
    · rw [extendMatrix_inr]
      refine Pi.single_eq_of_ne (fun e => h ?_) _
      obtain rfl := Sum.inr_injective ((splitCoordinates κ ι).injective e)
      obtain ⟨b, i, t⟩ := t'
      exact congrArg (fun q : ℕ => if b then 1 - (q : ℤ) else (q : ℤ) - 2) (hτ t)
  · rw [coordinatePairing_split (κ := κ), coordinatePairing_split (κ := κ') (deg := deg')]
    simp only [(sum_smul_extendMatrix _).1, (sum_smul_extendMatrix _).2, hτ]
    exact congrArg (· + _) (hA.2 _ _)

variable {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ₀ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ₀ → ℝ)}

omit [Fintype ρ'] [Fintype ρ₀'] in
/-- **A frame is extended by zero.** -/
theorem isLagrangianFrame_extendMatrix
    (h : IsLagrangianFrame n (fun r => deg (κ (Sum.inl r))) A L de e f) :
    IsLagrangianFrame n deg (extendMatrix κ κ' A) (L.map (extendVector κ)) de
      (fun r => extendVector κ (e r)) fun r => extendVector κ (f r) := by
  obtain ⟨rfl, hdeg, horth, hdual, hspan⟩ := h
  have hzero : ∀ v : Bool × ι × ρ₀ → ℝ, ∀ t, coordinatePairing n deg (extendVector κ v)
      (Pi.single (splitCoordinates κ ι (Sum.inr t)) 1) = 0 := fun v t => by
    rw [coordinatePairing_split (κ := κ)]
    simp only [extendVector_inr]
    simp [coordinatePairing, Pi.single_apply]
  refine ⟨?_, fun r y => ?_, fun r x => ?_, fun r s => ?_, ?_⟩
  · rw [Submodule.map_span, ← Set.range_comp]
    rfl
  · obtain ⟨y, rfl⟩ := (splitCoordinates κ ι).surjective y
    rcases y with y | t
    · exact ⟨fun h => (extendVector_inl _ y).trans ((hdeg r y).1 h),
        fun h => (extendVector_inl _ y).trans ((hdeg r y).2 h)⟩
    · exact ⟨fun _ => extendVector_inr _ t, fun _ => extendVector_inr _ t⟩
  · obtain ⟨x, rfl⟩ := (splitCoordinates κ' ι).surjective x
    rcases x with x | t
    · rw [extendMatrix_inl, coordinatePairing_extendVector, coordinatePairing_extendVector]
      exact horth r x
    · rw [extendMatrix_inr]
      exact ⟨hzero _ t, hzero _ t⟩
  · rw [coordinatePairing_extendVector, coordinatePairing_extendVector]
    exact hdual r s
  · refine eq_top_iff.2 fun v _ => ?_
    set S := Submodule.span ℝ (Set.range (extendMatrix κ κ' A) ∪
      Set.range (fun r => extendVector κ (e r)) ∪ Set.range fun r => extendVector κ (f r))
    have h₀ : ∀ u : Bool × ι × ρ₀ → ℝ, extendVector κ u ∈ S := by
      have hle : Submodule.span ℝ (Set.range A ∪ Set.range e ∪ Set.range f) ≤
          S.comap (extendVector κ) := by
        refine Submodule.span_le.2 ?_
        rintro _ ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
        · exact Submodule.subset_span (Or.inl (Or.inl
            ⟨splitCoordinates κ' ι (Sum.inl x), extendMatrix_inl x⟩))
        · exact Submodule.subset_span (Or.inl (Or.inr ⟨r, rfl⟩))
        · exact Submodule.subset_span (Or.inr ⟨r, rfl⟩)
      exact fun u => hle (hspan ▸ Submodule.mem_top)
    have hv : v = extendVector κ (fun y => v (splitCoordinates κ ι (Sum.inl y))) +
        ∑ t, v (splitCoordinates κ ι (Sum.inr t)) •
          extendMatrix κ κ' A (splitCoordinates κ' ι (Sum.inr t)) := by
      funext y
      obtain ⟨y, rfl⟩ := (splitCoordinates κ ι).surjective y
      rcases y with y | t <;> simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact S.add_mem (h₀ _) (S.sum_mem fun t _ => S.smul_mem _
      (Submodule.subset_span (Or.inl (Or.inl ⟨_, rfl⟩))))

end FieldTheoryResults.BVBFV
