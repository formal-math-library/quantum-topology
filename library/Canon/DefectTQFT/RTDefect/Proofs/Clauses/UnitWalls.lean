/-
The walls of the unit in the theory on the allowed labels.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Theory
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.UndrawnLaws

/-!
# The walls of the unit

In the extension of the theory on the allowed labels the wall `𝟙 ⊠ 𝟙` of a category is invisible,
and two unit walls between regions with equivalent categories fuse to it with factor one.

## Main results

* `FieldTheoryResults.RTDefect.isInvisibleWall_allowedTheory`,
  `FieldTheoryResults.RTDefect.isWallFusion_allowedTheory`.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

attribute [local instance] FrobeniusObj.instTensorUnit

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))
  {D : ι → k} (hD : ∀ i, D i ^ 2 = premodularDim k (θ i)) {Z : ∀ r, RTTheory k (θ r) (D r)}
  {val : ∀ r, WallValues (Z r)} (hne : ∀ r, HasStates (θ r))
  (hv : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0) (hw : IsWeightFactor val hne κ)

/-- The label of the wall of the unit of a category. -/
abbrev unitSideLabel (i : ι) : SurfaceLabel (P i i) :=
  sideLabel P i (hθ i).1.2.1 (𝟙_ (C i)) (isDeltaSeparableSymmetric_tensorUnit (hθ i).1.2.1)

/-- **The wall of the unit is invisible.** -/
theorem isInvisibleWall_allowedTheory (i : ι) :
    IsInvisibleWall (allowedTheory hθ P E hD hne hv hκ hw).extend (bulkLabel P E i)
      ⟨i, i, unitSideLabel hθ P i⟩ :=
  TheoryOn.isInvisibleWall_extend _ (by rfl) (Or.inl ⟨i, _, _, _, _, rfl⟩) trivial
    fun hS hT _ _ hM hM' hd hwt => mixedMap_eq_of_isWallDeletion hθ hv κ (emptyUnits hv hne)
      hS hT hM hM' hwt (not_isEssentialWall_sideLabel_unit hθ i) hd

/-- **Unit walls between equivalent regions fuse to the wall of the unit.** -/
theorem isWallFusion_allowedTheory {i j : ι} (hij : IsRibbonEquivalent k (θ i) (θ j)) :
    IsWallFusion (allowedTheory hθ P E hD hne hv hκ hw).extend (bulkLabel P E i)
      ⟨i, j, unitWall P i j⟩ ⟨j, i, unitWall P j i⟩ ⟨i, i, unitSideLabel hθ P i⟩
      (bulkLabel P E j) (1 : k) :=
  TheoryOn.isWallFusion_extend _ ⟨rfl, rfl, rfl⟩ (Or.inr ⟨i, j, hij, rfl⟩)
    (Or.inr ⟨j, i, hij.symm, rfl⟩) (Or.inl ⟨i, _, _, _, _, rfl⟩) trivial trivial
    fun hS hT _ _ _ hM hM' hd hwt => mixedMap_eq_of_isSlabReplacement hθ hv κ (emptyUnits hv hne)
      hS hT hM hM' hwt hij (not_isEssentialWall_unitWall hθ i j)
      (not_isEssentialWall_unitWall hθ j i) (not_isEssentialWall_sideLabel_unit hθ i) hd

end FieldTheoryResults.RTDefect

end
