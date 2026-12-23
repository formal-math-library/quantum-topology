/-
The defect theory of a family of Reshetikhin–Turaev theories from the values of walls.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.Evaluation
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.ExtendLaws
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.GraphsPictures
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.ThickWalls
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.UnitWalls
import Canon.DefectTQFT.RTDefect.Proofs.Value.Exists
import Canon.DefectTQFT.RTDefect.Proofs.Value.PicturesDetermine

/-!
# The defect theory from the values of walls

When pictures of walls compose along gluings, the theory on the
allowed labels, extended by zero, agrees with each theory on regions without walls, has the
invisible walls of the units, evaluates the walls of algebras by graphs and fuses unit walls
between equivalent categories with factor one.

## Main results

* `FieldTheoryResults.RTDefect.exists_defectTheory_of_values`: the theory.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

attribute [local instance] FrobeniusObj.instTensorUnit

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type (v + 1)}
  {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))
  {D : ι → k} (hD : ∀ i, D i ^ 2 = premodularDim k (θ i))
  (hC : ∀ i j, gaussSum k (θ i) 1 / D i = gaussSum k (θ j) 1 / D j)
  (Z : ∀ i, RTTheory k (θ i) (D i))

include hθ hD hC in
/-- **The defect theory from the values of walls**, with the clauses of theories with surface
defects. -/
theorem exists_defectTheory_of_values (hg : ∀ i, GlueModels (Z i)) :
    ∃ (Zdef : DefectTheory k (rtDefectData P E))
      (η : ∀ i, BulkIdentification Zdef (Z i) (bulkLabel P E i))
      (T : ∀ i, SurfaceLabel (P i i)),
      (∀ i, IsInvisibleWall Zdef (bulkLabel P E i) ⟨i, i, T i⟩) ∧
      (∀ i, letI : PivotalCategoryB (C i) := twistPivotal (θ i) (hθ i).1.2.1
        ∃ AC : ∀ (A : C i) (_ : FrobeniusObj A), IsDeltaSeparableSymmetric A →
            SurfaceLabel (P i i),
          (∃ (hI : FrobeniusObj (𝟙_ (C i))) (h : IsDeltaSeparableSymmetric (𝟙_ (C i))),
            hI.mul = (λ_ (𝟙_ (C i))).hom ∧ hI.comul = (λ_ (𝟙_ (C i))).inv ∧
              AC (𝟙_ (C i)) hI h = T i) ∧
          ∀ (A : C i) (hA : FrobeniusObj A) (h : IsDeltaSeparableSymmetric A),
            ∃ hx, IsEvaluatedByGraphs (η i) A ⟨⟨i, i, AC A hA h⟩, hx⟩) ∧
      ∀ i j, IsRibbonEquivalent k (θ i) (θ j) →
        ∃ (B : SurfaceLabel (P i j)) (B' : SurfaceLabel (P j i)) (c : k), c ≠ 0 ∧
          IsWallFusion Zdef (bulkLabel P E i) ⟨i, j, B⟩ ⟨j, i, B'⟩ ⟨i, i, T i⟩
            (bulkLabel P E j) c ∧
          IsWallFusion Zdef (bulkLabel P E j) ⟨j, i, B'⟩ ⟨i, j, B⟩ ⟨j, j, T j⟩
            (bulkLabel P E i) c := by
  obtain ⟨κ, hκ, hanom⟩ := exists_anomaly hθ hD hC
  have hp := fun r => picturesDetermine (hθ r) (hD r) (Z r)
  have hv := fun r => isWallValue_wallValue (hθ r) (hD r) (hp r) (hg r)
  let hne := fun r => hasStates (θ r)
  have hw := isWeightFactor_of_anomaly hv hne hanom
  let A₀ := allowedTheory hθ P E hD hne hv hκ hw
  refine ⟨A₀.extend, fun i => ⟨A₀.extendApp (allowedLabels_bulkLabel i)
      (bulkApp hθ hD hC Z i hv (emptyUnits hv hne)),
    A₀.isBulkComparison_extend _ _ (mixedMap_bulkApp hθ hD hC Z hv _ hw)
      (defectSumIso_bulkApp hθ hD hC Z hv _ hκ hw (isMultiplicative_emptyUnits hv))
      (defectEmptyIso_bulkApp hθ hD hC Z hv)⟩, unitSideLabel hθ P,
    isInvisibleWall_allowedTheory hθ P E hD hne hv hκ hw, fun i => ?_,
    fun i j hij => ⟨unitWall P i j, unitWall P j i, 1, one_ne_zero,
      isWallFusion_allowedTheory hθ P E hD hne hv hκ hw hij,
      isWallFusion_allowedTheory hθ P E hD hne hv hκ hw hij.symm⟩⟩
  exact ⟨fun A _ h => sideLabel P i (hθ i).1.2.1 A h,
    ⟨FrobeniusObj.instTensorUnit, isDeltaSeparableSymmetric_tensorUnit (hθ i).1.2.1, rfl, rfl,
      rfl⟩, fun A hA h => ⟨rfl, ⟨_, h⟩, A₀.evaluatesWallsByGraphs_extend (allowedLabels_bulkLabel i) _
      (Or.inl ⟨i, _, A, hA, h, rfl⟩) fun hS hT M hM F Φ hΦ τ hτ =>
        ⟨exists_isWallGraph_parametrisation hΦ hτ A, fun G hG =>
          mixedMap_evaluation hθ hD hC Z hv _ hw
            (fun r => evaluatesThickWalls_wallValue (hp r)
              (graphsHavePictures (Z r) (hθ r) (hD r))) A h hS hT M _ hM hΦ hτ G hG⟩⟩⟩

end FieldTheoryResults.RTDefect

end
