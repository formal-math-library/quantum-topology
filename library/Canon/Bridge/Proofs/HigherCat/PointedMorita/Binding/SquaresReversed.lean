import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Squares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SquaresReversal

/-!
# Reversed binding squares

The lower sets of a reversed pair of simplices give, through reversed folded sections, the points
of the higher Morita category in which the corner comes last: two edges out of the empty set, two
binding squares and their pasting, with all faces equalities.

## Main definitions and results

* `Canon.FoldGrid.reversedPoint` and `Canon.FoldGrid.restrict_reversedPoint`
* `Canon.FoldGrid.bindingRev`, `Canon.FoldGrid.bindingRev'`,
  `Canon.FoldGrid.pastingSndRev`, with their faces
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

/-- The first two indices of `([a], [b], [0])`, reversed. -/
abbrev bindingPairRev (a b : ℕ) : MultiSimplex 2 := (revAll 2).obj (bindingPair a b)

namespace FoldGrid

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  (A : NerveSection (nerveMap count) S.diagram)
  (hA : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (A.app (m := op ⦋1⦌) e)))

theorem isCompositeAlgebra_reversedSection {k : MultiSimplex 2}
    {U : LowerSet (∀ i, Fin (((revAll 2).obj k i).len + 1))}
    (hU : IsCompositeAlgebra (foldedSection U A)) :
    IsCompositeAlgebra (reversedSection A U) := by
  rw [reversedSection_eq_revSection]
  exact S.isCompositeAlgebra_revSection _ hU

/-- The point of a lower set of the reversed indices at which the folded section is composite. -/
noncomputable def reversedPoint (v : MultiSimplex 3)
    (U : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v) i).len + 1)))
    (hU : IsCompositeAlgebra (foldedSection U A)) :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)) _⦋0⦌ :=
  S.sectionVertex one_le_two hgood v (reversedSection A U)
    (preservesCocartesian_reversedSection A U hA) (isCompositeAlgebra_reversedSection A hU)

/-- Restricting the point of a reversed set gives the point of the pulled back set. -/
theorem restrict_reversedPoint {v v' : MultiSimplex 3}
    (U : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v) i).len + 1)))
    (hU : IsCompositeAlgebra (foldedSection U A)) (g : v' ⟶ v)
    (U' : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v') i).len + 1)))
    (hU' : IsCompositeAlgebra (foldedSection U' A))
    (e : pullLower U ((revAll 2).map ((firstIndices 2).map g)) = U') :
    S.restrictPoint g (reversedPoint hgood A hA v U hU) =
      reversedPoint hgood A hA v' U' hU' := by
  subst e
  refine S.map_sectionVertex _ _ _ _ _ _ g _ _ _ ?_
  rw [CategoryTheory.Functor.map_id]
  exact pullback_reversedSection A U ((firstIndices 2).map g)

/-- Two reversed sets with one restriction give one point. -/
theorem restrict_reversedPoint_eq {v w v' : MultiSimplex 3}
    (U : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj v) i).len + 1)))
    (hU : IsCompositeAlgebra (foldedSection U A))
    (W : LowerSet (∀ i, Fin (((revAll 2).obj ((firstIndices 2).obj w) i).len + 1)))
    (hW : IsCompositeAlgebra (foldedSection W A)) (g : v' ⟶ v) (h : v' ⟶ w)
    (e : pullLower U ((revAll 2).map ((firstIndices 2).map g)) =
      pullLower W ((revAll 2).map ((firstIndices 2).map h))) :
    S.restrictPoint g (reversedPoint hgood A hA v U hU) =
      S.restrictPoint h (reversedPoint hgood A hA w W hW) := by
  have hg : IsCompositeAlgebra
      (foldedSection (pullLower U ((revAll 2).map ((firstIndices 2).map g))) A) := by
    rw [← pullback_foldedSection]
    exact S.isCompositeAlgebra_pullback_of_good one_le_two hgood
      (preservesCocartesian_foldedSection U A hA) hU _
  exact (restrict_reversedPoint hgood A hA U hU g _ hg rfl).trans
    (restrict_reversedPoint hgood A hA W hW h _ hg e.symm).symm

theorem bindingPairRev_len_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (i : Fin 2) :
    (bindingPairRev a b i).len ≤ 1 :=
  match i with
  | 0 => ha
  | 1 => hb

/-- The point of a lower set of short reversed indices. -/
noncomputable def shortPointRev (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (U : LowerSet (∀ i, Fin ((bindingPairRev a b i).len + 1))) :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape a b))) _⦋0⦌ :=
  reversedPoint hgood A hA (bindingShape a b) U
    (isCompositeAlgebra_foldedSection_of_le_one A (bindingPairRev_len_le_one ha hb) U)

/-- The reversed corner. -/
noncomputable def cornerRev :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌ :=
  shortPointRev hgood A hA 0 0 zero_le_one zero_le_one (upTo _ 0)

/-- The point of the empty set, read in the reversed order. -/
noncomputable def emptyPointRev :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌ :=
  shortPointRev hgood A hA 0 0 zero_le_one zero_le_one ⊥

/-- The edge in the first index from the empty set to the corner. -/
noncomputable def edgeFstRev :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))) _⦋0⦌ :=
  shortPointRev hgood A hA 1 0 le_rfl zero_le_one (upTo _ 0)

/-- The edge in the second index from the empty set to the corner. -/
noncomputable def edgeSndRev :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))) _⦋0⦌ :=
  shortPointRev hgood A hA 0 1 zero_le_one le_rfl (upTo _ 0)

/-- The reversed binding square with one vertex in the set, the last. -/
noncomputable def bindingRev :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 1))) _⦋0⦌ :=
  shortPointRev hgood A hA 1 1 le_rfl le_rfl (upTo _ 0)

/-- The reversed binding square with three vertices in the set, all but the first. -/
noncomputable def bindingRev' :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 1))) _⦋0⦌ :=
  shortPointRev hgood A hA 1 1 le_rfl le_rfl (upTo _ 1)

/-- The two reversed squares pasted along the second index. -/
noncomputable def pastingSndRev :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 2))) _⦋0⦌ :=
  reversedPoint hgood A hA (bindingShape 1 2) (upTo _ 1)
    (isCompositeAlgebra_foldedSection_pasting A 1 0 (by decide) rfl rfl)

/-- The end of the reversed edge in the first index is the corner. -/
theorem edgeFstRev_end :
    S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋0⦌)) (edgeFstRev hgood A hA) =
      cornerRev hgood A hA := by
  simp only [edgeFstRev, cornerRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The start of the reversed edge in the first index is empty. -/
theorem edgeFstRev_start :
    S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋0⦌)) (edgeFstRev hgood A hA) =
      emptyPointRev hgood A hA := by
  simp only [edgeFstRev, emptyPointRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _ (pullLower_upTo_eq_bot _ (by decide))

/-- The end of the reversed edge in the second index is the corner. -/
theorem edgeSndRev_end :
    S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) (edgeSndRev hgood A hA) =
      cornerRev hgood A hA := by
  simp only [edgeSndRev, cornerRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The start of the reversed edge in the second index is empty. -/
theorem edgeSndRev_start :
    S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) (edgeSndRev hgood A hA) =
      emptyPointRev hgood A hA := by
  simp only [edgeSndRev, emptyPointRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _ (pullLower_upTo_eq_bot _ (by decide))

/-- The last face of `bindingRev` in the first index is the edge in the second. -/
theorem bindingRev_end_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋1⦌)) (bindingRev hgood A hA) =
      edgeSndRev hgood A hA := by
  simp only [edgeSndRev, bindingRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The first face of `bindingRev` in the first index is empty. -/
theorem bindingRev_start_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋1⦌)) (bindingRev hgood A hA) =
      S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
        (emptyPointRev hgood A hA) := by
  simp only [bindingRev, emptyPointRev, shortPointRev]
  exact restrict_reversedPoint_eq hgood A hA _ _ _ _ _ _
    ((pullLower_upTo_eq_bot _ (by decide)).trans (pullLower_bot _).symm)

/-- The last face of `bindingRev` in the second index is the edge in the first. -/
theorem bindingRev_end_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) (bindingRev hgood A hA) =
      edgeFstRev hgood A hA := by
  simp only [edgeFstRev, bindingRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The first face of `bindingRev` in the second index is empty. -/
theorem bindingRev_start_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) (bindingRev hgood A hA) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))
        (emptyPointRev hgood A hA) := by
  simp only [bindingRev, emptyPointRev, shortPointRev]
  exact restrict_reversedPoint_eq hgood A hA _ _ _ _ _ _
    ((pullLower_upTo_eq_bot _ (by decide)).trans (pullLower_bot _).symm)

/-- The last face of `bindingRev'` in the first index is the degenerate edge of the corner. -/
theorem bindingRev'_end_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋1⦌)) (bindingRev' hgood A hA) =
      S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
        (cornerRev hgood A hA) := by
  simp only [bindingRev', cornerRev, shortPointRev]
  exact restrict_reversedPoint_eq hgood A hA _ _ _ _ _ _
    ((pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)).trans
      ((upTo_eq_top (by decide)).trans
        ((congrArg (pullLower · _) (upTo_eq_top (by decide))).trans (pullLower_top _)).symm))

/-- The first face of `bindingRev'` in the first index is the edge in the second. -/
theorem bindingRev'_start_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋1⦌)) (bindingRev' hgood A hA) =
      edgeSndRev hgood A hA := by
  simp only [edgeSndRev, bindingRev', shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![1, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The last face of `bindingRev'` in the second index is the degenerate edge of the corner. -/
theorem bindingRev'_end_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) (bindingRev' hgood A hA) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))
        (cornerRev hgood A hA) := by
  simp only [bindingRev', cornerRev, shortPointRev]
  exact restrict_reversedPoint_eq hgood A hA _ _ _ _ _ _
    ((pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)).trans
      ((upTo_eq_top (by decide)).trans
        ((congrArg (pullLower · _) (upTo_eq_top (by decide))).trans (pullLower_top _)).symm))

/-- The first face of `bindingRev'` in the second index is the edge in the first. -/
theorem bindingRev'_start_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) (bindingRev' hgood A hA) =
      edgeFstRev hgood A hA := by
  simp only [edgeFstRev, bindingRev', shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 1]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The second square of a reversed pasting in the second index is `bindingRev'`. -/
theorem pastingSndRev_second :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) (pastingSndRev hgood A hA) =
      bindingRev' hgood A hA := by
  simp only [bindingRev', pastingSndRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 0]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The first square of a reversed pasting in the second index is `bindingRev`. -/
theorem pastingSndRev_first :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 2)) (pastingSndRev hgood A hA) =
      bindingRev hgood A hA := by
  simp only [bindingRev, pastingSndRev, shortPointRev]
  exact restrict_reversedPoint hgood A hA _ _ _ _ _
    (pullLower_upTo_of_interval _ ![0, 1]
      (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The outer square of a reversed pasting in the second index is the degenerate square of the
edge in the second index. -/
theorem pastingSndRev_outer :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) (pastingSndRev hgood A hA) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))
        (edgeSndRev hgood A hA) := by
  simp only [edgeSndRev, pastingSndRev, shortPointRev]
  exact restrict_reversedPoint_eq hgood A hA _ _ _ _ _ _
    (pullLower_upTo_one_skip _ _ 1 0 (by decide) (by decide) (by decide) le_rfl (by decide) rfl)

end FoldGrid

end Canon
