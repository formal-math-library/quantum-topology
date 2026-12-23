/-
Reshetikhin–Turaev theories with surface defects: the proof.
-/
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.DefectTQFT.Proofs.RTDefect.Products
import Canon.DefectTQFT.RTDefect.Proofs.Assembly
import Canon.DefectTQFT.RTDefect.Proofs.CentralCharge
import Canon.DefectTQFT.RTDefect.Proofs.Value.ModelsGlue
import Canon.DefectTQFT.RTDefect.Statements

/-!
# Reshetikhin–Turaev theories with surface defects: the proof

The square roots get one central charge by Witt equivalence, the products of categories are
constructed, and the values of walls give a theory on the allowed labels, extended by zero.

## Main results

* `DefectTQFT.RTDefect.exists_rtDefectTheory_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory TensorCat FieldTheoryResults.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect

/-- **Reshetikhin–Turaev theories with surface defects exist.**

Route: the page announces the result. The published proof, by Carqueville, Runkel and Schaumann and
for one category, draws on each surface a graph dual to a triangulation, coloured by the algebra,
and evaluates the Reshetikhin–Turaev theory. That theory is `RT.exists_rtTheory`, its spaces are
finite by `RT.finite_obj`, and the triangulation does not matter by
`FieldTheoryResults.RTDefect.IsPicture.map_eq`. For several categories Witt equivalence gives one central
charge (`FurtherNotions.CentralCharge.exists_signs`), and the Deligne products are those of
`nonempty_foldedProduct_of_isModular` and `nonempty_regionProduct_of_isModular`. Departures: the
graphs follow the prescription of Fuchs, Runkel and Schweigert
(`FieldTheoryResults.RTDefect.isWallValue_wallValue`); only the walls `A ⊠ 1` inside one category and the unit
walls between equivalent categories are evaluated, each class of equivalent categories in one of
them; where other walls, lines or points are marked, the theory is zero
(`FieldTheoryResults.RTDefect.exists_defectTheory_of_values`). -/
theorem exists_rtDefectTheory_proved {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {ι : Type (v + 1)} {C : ι → Type (v + 1)} [∀ i, Category.{v} (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
    [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
    [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
    (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) (hθ : ∀ i, IsModular k (θ i))
    (hWitt : ∀ i j, i ≠ j → ∃ (S : Type (v + 1)) (_ : Category.{v} S) (_ : Preadditive S)
      (_ : Linear k S) (_ : MonoidalCategory S) (_ : RigidCategory S) (_ : PivotalCategoryB S),
      IsRibbonWittTrivialisation k (θ i) (θ j) S) :
    (∀ D₀ : ι → k, (∀ i, D₀ i ^ 2 = premodularDim k (θ i)) → ∃ s : ι → ℤˣ, ∀ i j,
      gaussSum k (θ i) 1 / (((s i : ℤ) : k) * D₀ i) =
        gaussSum k (θ j) 1 / (((s j : ℤ) : k) * D₀ j)) ∧
    (∀ i j, Nonempty (FoldedProduct k (θ i) (θ j))) ∧
    (∀ (n : ℕ) (f : Fin n → ι), Nonempty (RegionProduct k fun a => θ (f a))) ∧
    ∀ (P : ∀ i j, FoldedProduct k (θ i) (θ j))
      (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))
      (D : ι → k), (∀ i, D i ^ 2 = premodularDim k (θ i)) →
      (∀ i j, gaussSum k (θ i) 1 / D i = gaussSum k (θ j) 1 / D j) →
      (∀ i, Nonempty (RTTheory k (θ i) (D i))) ∧
      (∀ i (Zi : RTTheory k (θ i) (D i)) (S : DGGPR.DecoratedSurface (C i)),
        Module.Finite k (Zi.obj S)) ∧
      ∀ Z : ∀ i, RTTheory k (θ i) (D i),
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
  refine ⟨fun D₀ hD₀ => FurtherNotions.CentralCharge.exists_signs θ hθ hWitt D₀ hD₀,
    fun i j => nonempty_foldedProduct_of_isModular hθ i j,
    fun n f => nonempty_regionProduct_of_isModular hθ f, fun P E D hD hC =>
      ⟨fun i => ⟨(RT.exists_rtTheory (hθ i) (hD i)).choose⟩,
        fun i Zi S => RT.finite_obj (hθ i) (hD i) Zi S, fun Z => ?_⟩⟩
  exact exists_defectTheory_of_values hθ P E hD hC Z fun i => glueModels (hθ i) (hD i) (Z i)

end DefectTQFT.RTDefect
