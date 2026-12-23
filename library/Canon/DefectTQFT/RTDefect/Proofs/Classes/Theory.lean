/-
The theory on the allowed labels.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Extend
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Finite
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Gluing
import Canon.DefectTQFT.RTDefect.Proofs.Classes.UnionLaws

/-!
# The theory on the allowed labels

Values of walls in every category, with one anomaly, give a theory on the surfaces and cobordisms
with allowed labels: an allowed surface gets the space of its mixed surface and an allowed
cobordism the map of its mixed bordism.

## Main definitions

* `FieldTheoryResults.RTDefect.allowedTheory`: the theory.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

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

/-- **The theory on the allowed labels.** -/
def allowedTheory : TheoryOn k (rtDefectData P E) (allowedLabels P E) where
  obj _ hS := mixedSpace val hne (defectMixedSurface hθ hS)
  map hS hT M hM := mixedMap κ (emptyUnits hv hne) (defectMixedBordism hθ hS hT M hM)
  μ h hS hT hU := defectSumIso hθ h hS hT hU hv hκ hw (emptyUnits hv hne)
  ε hE qE := defectEmptyIso hθ val hne hE qE
  map_comp hS hT hU _ _ _ hM hM' hX hg :=
    mixedMap_isGluing hθ hv hκ hw (emptyUnits hv hne) hS hT hU hM hM' hX hg
  map_congr hS hT _ _ hM hM' he :=
    mixedMap_eq_of_isEquivalent hθ hv κ (emptyUnits hv hne) hS hT hM hM' he
  map_id _ hS _ hI hr := mixedMap_renaming_id hθ hS hv κ (emptyUnits hv hne) hI hr
  μ_natural hU hU' qS qS' qT qT' qU qU' M M' X hM hM' hX h :=
    defectSumIso_natural hθ hU qS qT qU hv hκ hw (emptyUnits hv hne)
      (isMultiplicative_emptyUnits hv) hU' qS' qT' qU' M M' X hM hM' hX h
  associativity hRS hL hST hL' qR qS qT qRS qST qL qL' A hA hr :=
    defectSumIso_associativity hθ hv hκ hw _ (isMultiplicative_emptyUnits hv)
      hRS hL hST hL' qR qS qT qRS qST qL qL' A hA hr
  left_unitality hE hU qE qS qU A hA hr :=
    defectSumIso_leftUnitality hθ hv hκ hE qE hw hU qS qU A hA hr
  right_unitality hE hU qE qS qU A hA hr :=
    defectSumIso_rightUnitality hθ hv hκ hE qE hw hU qS qU A hA hr
  braided hU hU' qS qT qU qU' B hB hr :=
    defectSumIso_braided hθ hv hκ hw _ (isMultiplicative_emptyUnits hv)
      hU hU' qS qT qU qU' B hB hr
  finite _ hS := finite_mixedSpace hθ hD val hne (defectMixedSurface hθ hS)

end FieldTheoryResults.RTDefect

end
