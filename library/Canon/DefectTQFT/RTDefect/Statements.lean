/-
Reshetikhin–Turaev theories with surface defects.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.TensorCat.GaussSum
import Canon.TensorCat.RibbonEquivalence

/-!
# Reshetikhin–Turaev theories with surface defects

For a family of modular fusion categories that are pairwise Witt equivalent, with square roots
of their dimensions of one central charge, there is a defect theory that restricts to each of
their Reshetikhin–Turaev theories and in which surface defects are evaluated by ribbon graphs.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

/-- **Reshetikhin–Turaev theories with surface defects.**  The signs of square roots of the
dimensions can be chosen with one value of `τ⁺/D`; for such roots the theories of the categories
exist, with finite-dimensional spaces, and some defect theory on the labels of this family agrees
with each of them on regions without strata, is invariant under deleting a transparent surface,
evaluates a surface labelled by `A_C` by the graph of `A` dual to a triangulation, and replaces two
parallel walls by a transparent one up to a power of a scalar.

Lines carry cyclic multimodules and points maps between the objects of their lines. The last clause,
on parallel walls, is false for categories that are only Witt equivalent: for the vector spaces and
the centre of the `ℤ/2`-graded ones, rank 4 on the torus would factor through rank 1.

Catalogue: qt-thm-w-reshetikhinturaev-theories-with-surface-defects
Convention: nothing is said of lines, points, or walls between categories that are not ribbon equivalent: a theory that is zero on them satisfies the text. Witt equivalence is of ribbon categories, else the signs fail; in (iv) the wall is smooth and alone; (v) needs ribbon equivalent `C`, `D`.
First proved or stated (we believe): Carqueville, Runkel, Schaumann (2019), Line and surface defects in Reshetikhin-Turaev TQFT; Koppen, Mulevicius, Runkel, Schweigert (2021), Domain walls between 3d phases of Reshetikhin-Turaev TQFTs. -/
theorem exists_rtDefectTheory {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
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
                (bulkLabel P E i) c := sorry

end DefectTQFT.RTDefect

end
