import Canon.CategoryTheory.SmallObject.AlgebraicCellComplex
import Canon.CategoryTheory.SmallObject.AlgebraicCellComplex.Sanity

universe u

open CategoryTheory Limits TopCat TopCat.AlgebraicCellComplex.Sanity

namespace HT.Witnesses.CategoryTheory.SmallObject.AlgebraicCellComplex

/-- The `0`-sphere `∂𝔻 1 = {±1} ⊆ ℝ` is nonempty. -/
theorem nonempty_diskBoundary_one : Nonempty (∂𝔻 1 : TopCat.{u}) :=
  ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩

/-- The stratum on a pointed space `X` with a single `1`-cell attached at the base point. -/
noncomputable def oneCellStratum (X : TopCat.{u}) (x : X) : Stratum.{u} where
  boundary := X
  cells n := match n with
    | 1 => PUnit
    | _ => PEmpty
  attach n := match n with
    | 1 => fun _ => ofHom (ContinuousMap.const _ x)
    | 0 => fun c => c.elim
    | _ + 2 => fun c => c.elim

/-- The circle stratum `(pt, {e¹})`: a `1`-cell attached to a point along `S⁰ ⟶ pt`; its body is
the circle `S¹`. -/
noncomputable def circleStratum : Stratum.{u} :=
  oneCellStratum (TopCat.of PUnit) PUnit.unit

/-- The inclusion `(pt, ∅) ⟶ (pt, {e¹})` of the base point into the circle stratum. -/
def pointToCircleStratum : Stratum.Hom.{u} (emptyStratum (TopCat.of PUnit)) circleStratum where
  f := 𝟙 _
  g _ c := c.elim
  w _ c := c.elim

/-- The stratum on a pointed space `X` with a set `ι` of `1`-cells, each attached at the base
point; on a point its body is the wedge `⋁_ι S¹`. -/
noncomputable def wedgeStratum (X : TopCat.{u}) (x : X) (ι : Type u) : Stratum.{u} where
  boundary := X
  cells n := match n with
    | 1 => ι
    | _ => PEmpty
  attach n := match n with
    | 1 => fun _ => ofHom (ContinuousMap.const _ x)
    | 0 => fun c => c.elim
    | _ + 2 => fun c => c.elim

/-- The figure-eight stratum `(pt, {a, b})`: two `1`-cells attached to a point along `S⁰ ⟶ pt`;
its body is the wedge `S¹ ∨ S¹`. -/
noncomputable def figureEightStratum : Stratum.{u} :=
  wedgeStratum (TopCat.of PUnit) PUnit.unit (ULift Bool)

/-- The inclusion `(pt, {e¹}) ⟶ (pt, {a, b})` of the circle as the first loop of the figure
eight: the identity on the point, the `1`-cell `e¹` sent to `a`. -/
noncomputable def circleToFigureEightStratum :
    Stratum.Hom.{u} circleStratum figureEightStratum where
  f := 𝟙 _
  g n := match n with
    | 1 => fun _ => ULift.up false
    | 0 => fun c => c.elim
    | _ + 2 => fun c => c.elim
  w n c := match n, c with
    | 1, _ => rfl
    | 0, c => c.elim
    | _ + 2, c => c.elim

/-- The point of the body of `(∅, {e⁰})`: the image of the `0`-cell. -/
noncomputable def basePoint : (pointStratum.{u}).body :=
  pointStratum.characteristicMap 0 PUnit.unit ⟨⟨0, by simp⟩⟩

/-- The second stratum `(pt, {e¹})` of the circle, with `pt` the body of `(∅, {e⁰})`. -/
noncomputable def circleStratumOne : Stratum.{u} :=
  oneCellStratum pointStratum.body basePoint

/-- The strata of the circle: `(∅, {e⁰})`, `(pt, {e¹})`, then `(S¹, ∅)` forever. -/
noncomputable def circleStrata : ℕ → Stratum.{u}
  | 0 => pointStratum
  | 1 => circleStratumOne
  | _ + 2 => emptyStratum circleStratumOne.body

instance (k : ℕ) : ∀ n, IsEmpty ((circleStrata.{u} (k + 2)).cells n) :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- The standard CW structure on the circle as an algebraic cell complex. -/
noncomputable def circleCellComplex : TopCat.AlgebraicCellComplex.{u} where
  stratum := circleStrata
  connect k := match k with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
    | k + 2 =>
      haveI := isIso_toBody_of_isEmpty (circleStrata (k + 2))
      (asIso (circleStrata (k + 2)).toBody).symm
  proper := by
    rintro (_ | _ | k) n c j hj b
    · exact absurd hj (Nat.not_lt_zero _)
    · obtain rfl : j = 0 := by omega
      rcases n with _ | _ | n
      · exact c.elim
      · exact fun _ => (b nonempty_diskBoundary_one.some : PEmpty).elim
      · exact c.elim
    · exact c.elim

/-- The connected sequence of strata underlying the CW structure on the circle. -/
noncomputable def circleStratumSequence : TopCat.StratumSequence.{u} :=
  circleCellComplex.toStratumSequence

/-- The point complex `(∅, {e⁰}), (pt, ∅), …`: the `0`-skeleton of the circle. -/
noncomputable def pointCellComplex : TopCat.AlgebraicCellComplex.{u} :=
  single pointStratum

/-- The components of the inclusion of the `0`-skeleton into the circle. -/
noncomputable def skeletonInclusionStratum :
    ∀ k, pointCellComplex.{u}.stratum k ⟶ circleCellComplex.{u}.stratum k
  | 0 => 𝟙 pointStratum
  | k + 1 =>
    (⟨(pointCellComplex.connect k).inv ≫ Stratum.Hom.bodyMap (skeletonInclusionStratum k) ≫
      (circleCellComplex.connect k).hom, fun _ c => PEmpty.elim c,
      fun _ c => PEmpty.elim c⟩ : Stratum.Hom _ _)

/-- The cellular inclusion of the `0`-skeleton (a point) into the circle. -/
noncomputable def skeletonInclusion :
    TopCat.AlgebraicCellComplex.Hom.{u} pointCellComplex circleCellComplex where
  stratum := skeletonInclusionStratum
  comm _ := rfl

end HT.Witnesses.CategoryTheory.SmallObject.AlgebraicCellComplex

