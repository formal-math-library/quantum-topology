import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SquaresComposite

/-!
# Binding squares

An algebra over folded grids gives points of the higher Morita category at pairs of short
simplices: the corner, two edges, the two binding squares and their pasting. Their faces are
equal to one another, to degenerate ones or to the points of the empty set, exactly.

In the names, `fst` and `snd` refer to the first and the second index: `edgeFst` lies at
`([1], [0])`. The squares are `binding`, with one corner in the
set of vertices, and `binding'`, with three.

## Main definitions and results

* `Canon.FoldGrid.foldPoint` and `Canon.FoldGrid.restrict_foldPoint`
* `Canon.FoldGrid.binding`, `Canon.FoldGrid.binding'`,
  `Canon.FoldGrid.pastingSnd`, with their faces
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

/-- The index `([a], [b], [0])`. -/
def bindingShape (a b : ℕ) : MultiSimplex 3 := fun i ↦
  match i with
  | 0 => ⦋a⦌
  | 1 => ⦋b⦌
  | 2 => ⦋0⦌

/-- A map of indices from maps of the first two. -/
def bindingMap {a b a' b' : ℕ} (f : ⦋a'⦌ ⟶ ⦋a⦌) (g : ⦋b'⦌ ⟶ ⦋b⦌) :
    bindingShape a' b' ⟶ bindingShape a b := fun i ↦
  match i with
  | 0 => f
  | 1 => g
  | 2 => 𝟙 _

/-- The first two indices of `([a], [b], [0])`. -/
abbrev bindingPair (a b : ℕ) : MultiSimplex 2 := (firstIndices 2).obj (bindingShape a b)

namespace SymmetricMonoidalQuasicategory

/-- A point at `⟨p⟩` restricted along a map of the indices. -/
noncomputable abbrev restrictPoint (S : SymmetricMonoidalQuasicategory.{u}) {n : ℕ}
    {p : SegalGamma} {v v' : MultiSimplex (n + 1)} (g : v' ⟶ v)
    (x : ((S.moritaGamma n).obj (p, op v)) _⦋0⦌) : ((S.moritaGamma n).obj (p, op v')) _⦋0⦌ :=
  ((S.moritaGamma n).map (Prod.mkHom (𝟙 p) g.op : (p, op v) ⟶ (p, op v'))).app _ x

end SymmetricMonoidalQuasicategory

namespace FoldGrid

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  (A : NerveSection (nerveMap count) S.diagram)
  (hA : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (A.app (m := op ⦋1⦌) e)))

/-- The point of a lower set at which the folded section is composite. -/
noncomputable def foldPoint (v : MultiSimplex 3)
    (U : LowerSet (∀ i, Fin (((firstIndices 2).obj v i).len + 1)))
    (hU : IsCompositeAlgebra (foldedSection U A)) :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)) _⦋0⦌ :=
  S.sectionVertex one_le_two hgood v (foldedSection U A)
    (preservesCocartesian_foldedSection U A hA) hU

/-- Restricting a point of a lower set gives the point of the pulled back set. -/
theorem restrict_foldPoint {v v' : MultiSimplex 3}
    (U : LowerSet (∀ i, Fin (((firstIndices 2).obj v i).len + 1)))
    (hU : IsCompositeAlgebra (foldedSection U A)) (g : v' ⟶ v)
    (U' : LowerSet (∀ i, Fin (((firstIndices 2).obj v' i).len + 1)))
    (hU' : IsCompositeAlgebra (foldedSection U' A))
    (e : pullLower U ((firstIndices 2).map g) = U') :
    S.restrictPoint g (foldPoint hgood A hA v U hU) = foldPoint hgood A hA v' U' hU' := by
  subst e
  refine S.map_sectionVertex _ _ _ _ _ _ g _ _ _ ?_
  rw [CategoryTheory.Functor.map_id]
  exact pullback_foldedSection U A ((firstIndices 2).map g)

/-- Two lower sets with one restriction give one point. -/
theorem restrict_foldPoint_eq {v w v' : MultiSimplex 3}
    (U : LowerSet (∀ i, Fin (((firstIndices 2).obj v i).len + 1)))
    (hU : IsCompositeAlgebra (foldedSection U A))
    (W : LowerSet (∀ i, Fin (((firstIndices 2).obj w i).len + 1)))
    (hW : IsCompositeAlgebra (foldedSection W A)) (g : v' ⟶ v) (h : v' ⟶ w)
    (e : pullLower U ((firstIndices 2).map g) = pullLower W ((firstIndices 2).map h)) :
    S.restrictPoint g (foldPoint hgood A hA v U hU) =
      S.restrictPoint h (foldPoint hgood A hA w W hW) := by
  have hg : IsCompositeAlgebra (foldedSection (pullLower U ((firstIndices 2).map g)) A) := by
    rw [← pullback_foldedSection]
    exact S.isCompositeAlgebra_pullback_of_good one_le_two hgood
      (preservesCocartesian_foldedSection U A hA) hU _
  exact (restrict_foldPoint hgood A hA U hU g _ hg rfl).trans
    (restrict_foldPoint hgood A hA W hW h _ hg e.symm).symm

theorem bindingPair_len_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (i : Fin 2) :
    (bindingPair a b i).len ≤ 1 :=
  match i with
  | 0 => ha
  | 1 => hb

/-- The point of a lower set at short indices. -/
noncomputable def shortPoint (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (U : LowerSet (∀ i, Fin ((bindingPair a b i).len + 1))) :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape a b))) _⦋0⦌ :=
  foldPoint hgood A hA (bindingShape a b) U
    (isCompositeAlgebra_foldedSection_of_le_one A (bindingPair_len_le_one ha hb) U)

/-- The corner: the folded algebra. -/
noncomputable def corner :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌ :=
  shortPoint hgood A hA 0 0 zero_le_one zero_le_one (upTo _ 0)

/-- The point of the empty set. -/
noncomputable def emptyPoint :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌ :=
  shortPoint hgood A hA 0 0 zero_le_one zero_le_one ⊥

/-- The edge in the first index from the corner to the empty set. -/
noncomputable def edgeFst :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))) _⦋0⦌ :=
  shortPoint hgood A hA 1 0 le_rfl zero_le_one (upTo _ 0)

/-- The edge in the second index from the corner to the empty set. -/
noncomputable def edgeSnd :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))) _⦋0⦌ :=
  shortPoint hgood A hA 0 1 zero_le_one le_rfl (upTo _ 0)

/-- The binding square with one vertex in the set. -/
noncomputable def binding :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 1))) _⦋0⦌ :=
  shortPoint hgood A hA 1 1 le_rfl le_rfl (upTo _ 0)

/-- The binding square with three vertices in the set. -/
noncomputable def binding' :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 1))) _⦋0⦌ :=
  shortPoint hgood A hA 1 1 le_rfl le_rfl (upTo _ 1)

/-- The start of the edge in the first index is the corner. -/
theorem edgeFst_start :
    S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋0⦌)) (edgeFst hgood A hA) =
      corner hgood A hA := by
  simp only [edgeFst, corner, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The end of the edge in the first index is empty. -/
theorem edgeFst_end :
    S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋0⦌)) (edgeFst hgood A hA) =
      emptyPoint hgood A hA := by
  simp only [edgeFst, emptyPoint, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _ (pullLower_upTo_eq_bot _ (by decide))

/-- The start of the edge in the second index is the corner. -/
theorem edgeSnd_start :
    S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) (edgeSnd hgood A hA) =
      corner hgood A hA := by
  simp only [edgeSnd, corner, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The end of the edge in the second index is empty. -/
theorem edgeSnd_end :
    S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) (edgeSnd hgood A hA) =
      emptyPoint hgood A hA := by
  simp only [edgeSnd, emptyPoint, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _ (pullLower_upTo_eq_bot _ (by decide))

/-- The first face of `binding` in the first index is the edge in the second. -/
theorem binding_start_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋1⦌)) (binding hgood A hA) =
      edgeSnd hgood A hA := by
  simp only [edgeSnd, binding, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The last face of `binding` in the first index is empty. -/
theorem binding_end_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋1⦌)) (binding hgood A hA) =
      S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
        (emptyPoint hgood A hA) := by
  simp only [binding, emptyPoint, shortPoint]
  exact restrict_foldPoint_eq hgood A hA _ _ _ _ _ _
      ((pullLower_upTo_eq_bot _ (by decide)).trans (pullLower_bot _).symm)

/-- The first face of `binding` in the second index is the edge in the first. -/
theorem binding_start_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) (binding hgood A hA) =
      edgeFst hgood A hA := by
  simp only [edgeFst, binding, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The last face of `binding` in the second index is empty. -/
theorem binding_end_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) (binding hgood A hA) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))
        (emptyPoint hgood A hA) := by
  simp only [binding, emptyPoint, shortPoint]
  exact restrict_foldPoint_eq hgood A hA _ _ _ _ _ _
      ((pullLower_upTo_eq_bot _ (by decide)).trans (pullLower_bot _).symm)

/-- The first face of `binding'` in the first index is the degenerate edge of the corner. -/
theorem binding'_start_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋1⦌)) (binding' hgood A hA) =
      S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
        (corner hgood A hA) := by
  simp only [binding', corner, shortPoint]
  exact restrict_foldPoint_eq hgood A hA _ _ _ _ _ _
      ((pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)).trans
        ((upTo_eq_top (by decide)).trans
          ((congrArg (pullLower · _) (upTo_eq_top (by decide))).trans (pullLower_top _)).symm))

/-- The last face of `binding'` in the first index is the edge in the second. -/
theorem binding'_end_fst :
    S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋1⦌)) (binding' hgood A hA) =
      edgeSnd hgood A hA := by
  simp only [edgeSnd, binding', shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![1, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The first face of `binding'` in the second index is the degenerate edge of the corner. -/
theorem binding'_start_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) (binding' hgood A hA) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))
        (corner hgood A hA) := by
  simp only [binding', corner, shortPoint]
  exact restrict_foldPoint_eq hgood A hA _ _ _ _ _ _
      ((pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)).trans
        ((upTo_eq_top (by decide)).trans
          ((congrArg (pullLower · _) (upTo_eq_top (by decide))).trans (pullLower_top _)).symm))

/-- The last face of `binding'` in the second index is the edge in the first. -/
theorem binding'_end_snd :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) (binding' hgood A hA) =
      edgeFst hgood A hA := by
  simp only [edgeFst, binding', shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 1]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The two squares pasted along the second index. -/
noncomputable def pastingSnd :
    ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 2))) _⦋0⦌ :=
  foldPoint hgood A hA (bindingShape 1 2) (upTo _ 1)
    (isCompositeAlgebra_foldedSection_pasting A 1 0 (by decide) rfl rfl)

/-- The first square of a pasting in the second index is `binding'`. -/
theorem pastingSnd_first :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 2)) (pastingSnd hgood A hA) =
      binding' hgood A hA := by
  simp only [binding', pastingSnd, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The second square of a pasting in the second index is `binding`. -/
theorem pastingSnd_second :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) (pastingSnd hgood A hA) =
      binding hgood A hA := by
  simp only [binding, pastingSnd, shortPoint]
  exact restrict_foldPoint hgood A hA _ _ _ _ _
      (pullLower_upTo_of_interval _ ![0, 1]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide))

/-- The outer square of a pasting in the second index is the degenerate square of the edge in the
second index. -/
theorem pastingSnd_outer :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) (pastingSnd hgood A hA) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))
        (edgeSnd hgood A hA) := by
  simp only [edgeSnd, pastingSnd, shortPoint]
  exact restrict_foldPoint_eq hgood A hA _ _ _ _ _ _
      (pullLower_upTo_one_skip _ _ 1 0 (by decide) (by decide) (by decide) le_rfl (by decide) rfl)

end FoldGrid

end Canon
