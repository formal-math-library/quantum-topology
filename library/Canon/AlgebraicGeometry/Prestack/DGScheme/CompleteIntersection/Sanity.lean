import Canon.AlgebraicGeometry.Prestack.DGScheme.CompleteIntersection
import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.PointCopies
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.SelfIntersection
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.StackInvariance
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LaftInvariance

/-!
# Tests for global complete intersections

* A global complete intersection is a derived stack almost of finite type.
* The derived zero locus of a map of smooth affine schemes at a point is one.  So is the
  self-intersection of a point of the affine line, which is not classical.
* The point is not presented as that self-intersection, although it is its classical part.
* The self-intersection is not presented by no equations in itself, nor anything by equations over
  it, as it is not smooth; infinitely many points are not, as they are not quasi-compact.
* The map of the line to a point of it is no section of the identity.
-/

namespace ComplementaryLemmas.DerivedScheme.CompleteIntersectionTests

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

section Properties

variable {k : Type u} [CommRing k] {X U V Z : Prestack k} {π : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {t : Z ⟶ fibreProduct s g}

/-- Property: a global complete intersection is a derived stack. -/
theorem isDerivedStack_of_isCompleteIntersection (h : IsCompleteIntersection π s g t) :
    IsDerivedStack Z.obj :=
  isDerivedStack_of_isEquivalence t h.isEquivalence (isDerivedStack_fibreProduct s g
    (h.isArtinStack X (.inl rfl)).1.1 (h.isArtinStack U (.inr (.inl rfl))).1.1
    (h.isArtinStack V (.inr (.inr rfl))).1.1)

/-- Property: it is almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_of_isCompleteIntersection
    (h : IsCompleteIntersection π s g t) : IsLocallyAlmostOfFiniteType Z :=
  FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence t h.isEquivalence
    (isLocallyAlmostOfFiniteType_fibreProduct s g (h.isArtinStack X (.inl rfl)).2.1
      (h.isArtinStack U (.inr (.inl rfl))).2.1 (h.isArtinStack V (.inr (.inr rfl))).2.1)

/-- Example: the derived zero locus of a map `g` of smooth affine schemes `U ⟶ V` at a point
of `V`. -/
theorem isCompleteIntersection_of_point [Algebra ℚ k] {s : point k ⟶ V} {t : Z ⟶ fibreProduct s g}
    {u : U.points _⦋0⦌} {v : V.points _⦋0⦌} (hu : IsStronglyInitial u) (hv : IsStronglyInitial v)
    (su : animatedAlgebras.IsSmoothOverBase (U.proj.app _ u))
    (sv : animatedAlgebras.IsSmoothOverBase (V.proj.app _ v)) (lu : IsLocallyAlmostOfFiniteType U)
    (lv : IsLocallyAlmostOfFiniteType V) (ht : InfinityCat.IsEquivalence (Hom.points t)) :
    IsCompleteIntersection (toPoint V) s g t where
  isArtinStack := by
    rintro Y (rfl | rfl | rfl)
    · exact isArtinStack_and_exists_atlas isStronglyInitial_point
        Prestack.isLocallyAlmostOfFiniteType_point
    · exact isArtinStack_and_exists_atlas hu lu
    · exact isArtinStack_and_exists_atlas hv lv
  isSmoothStack_base :=
    isSmoothStack_of_isStronglyInitial isStronglyInitial_point isSmoothOverBase_ground
  isSmoothStack_ambient := isSmoothStack_of_isStronglyInitial hu su
  isSmoothSchematic := isSmoothSchematic_toPoint hv sv
  isSection := isSection_toPoint s
  isEquivalence := ht

end Properties

/-! ### The self-intersection of a point of the affine line -/

section Line

variable {k : Type} [Field k] [CharZero k] (o : point k ⟶ line k)

/-- Example: the derived self-intersection of a point of the affine line. -/
theorem isCompleteIntersection_selfIntersection :
    IsCompleteIntersection (toPoint (line k)) o o (𝟙 _) :=
  isCompleteIntersection_of_point isStronglyInitial_point (isStronglyInitial_line k)
    isSmoothOverBase_ground (isSmoothOverBase_line k) Prestack.isLocallyAlmostOfFiniteType_point
    (FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_polynomial k)
    (isEquivalence_id_points _)

/-- It is not classical. -/
theorem not_isClassical_selfIntersection : ¬ IsClassical (fibreProduct o o) := fun h => by
  obtain ⟨z, hz, hzt⟩ := exists_isStronglyInitial_selfIntersection k o
  exact hzt (h.isTruncated z (AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hz))

/-- Non-example: the point is the self-intersection of `o` among ordinary schemes, but it is not
presented so, as the intersection is a derived one. -/
theorem not_isCompleteIntersection_point (t : point k ⟶ fibreProduct o o) :
    ¬ IsCompleteIntersection (toPoint (line k)) o o t := fun h => by
  obtain ⟨z, hz, hzt⟩ := exists_isStronglyInitial_selfIntersection k o
  exact hzt (isTruncated_of_isEquivalence h.isEquivalence isStronglyInitial_point hz
    (isTruncated_discreteVertex (CommAlgCat.of k k)))

/-- Non-example: a point over the self-intersection, as the latter is not smooth. -/
theorem not_isCompleteIntersection_of_base {U Z : Prestack k}
    (s : fibreProduct o o ⟶ fibreProduct o o) (g : U ⟶ fibreProduct o o)
    (t : Z ⟶ fibreProduct s g) : ¬ IsCompleteIntersection (𝟙 (fibreProduct o o)) s g t := fun h => by
  obtain ⟨z, hz, hzt⟩ := exists_isStronglyInitial_selfIntersection k o
  exact hzt (isTruncated_of_isSmoothStack hz h.isSmoothStack_base)

/-- Non-example: the self-intersection, cut out by no equations in itself, as it is not smooth. -/
theorem not_isCompleteIntersection_of_not_smooth {Z : Prestack k} (s : point k ⟶ point k)
    (g : fibreProduct o o ⟶ point k) (t : Z ⟶ fibreProduct s g) :
    ¬ IsCompleteIntersection (toPoint (point k)) s g t := fun h => by
  obtain ⟨z, hz, hzt⟩ := exists_isStronglyInitial_selfIntersection k o
  exact hzt (isTruncated_of_isSmoothStack hz h.isSmoothStack_ambient)

omit [CharZero k] in
/-- Non-example: the map of the line to a point of it is no section of the identity. -/
theorem not_isCompleteIntersection_of_not_section {U Z : Prestack k} (g : U ⟶ line k)
    (t : Z ⟶ fibreProduct (toPoint (line k) ≫ o) g) :
    ¬ IsCompleteIntersection (𝟙 (line k)) (toPoint (line k) ≫ o) g t := fun h =>
  not_areNaturallyEquivalentOver_line k o (Category.comp_id _) h.isSection

omit [CharZero k] in
/-- Non-example: infinitely many points, cut out by no equations in themselves: they form a smooth
stack, but it is not quasi-compact. -/
theorem not_isCompleteIntersection_pointCopies {Z : Prestack k} (s : point k ⟶ point k)
    (g : pointCopies k (ULift ℕ) ⟶ point k) (t : Z ⟶ fibreProduct s g) :
    ¬ IsCompleteIntersection (toPoint (point k)) s g t := fun h =>
  let ⟨u, hu⟩ := (h.isArtinStack _ (.inr (.inl rfl))).2.2
  not_isSmoothAtlas_pointCopies k _ u hu

end Line

end ComplementaryLemmas.DerivedScheme.CompleteIntersectionTests
