import Canon.DerivedGeometry.ArtinStack.Levels.Sanity
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Composites
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Connected
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DisjointUnion
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DoubledPlane
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Examples
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Representable

/-!
# Tests for `m`-Artin stacks and `m`-representable maps

`m`-Artin stacks:
* `isArtin_spec`: affine schemes, such as the affine line, are `m`-Artin for every `m`.
* `exists_isUniversalMapTo`: `0`-Artin stacks are disjoint unions of affine schemes.
* `isArtin_zero_copies`: infinitely many copies of the point are `0`-Artin and not affine.
* `not_isArtin_zero_puncturedPlane`: the plane without its origin is not `0`-Artin.
* `isArtin_one_finiteGroupTorsors`: the torsors under a finite group are `1`-Artin, not `0`-Artin.
* `isArtin_one_of_isScheme`: schemes are `1`-Artin.
* `isArtin_two_doubledPlane`: the plane with doubled origin is `2`-Artin, not `1`-Artin.
* `exists_isArtin_iff`, `isArtin_mono`: all levels together give the Artin stacks.
* `isArtin_fibreProduct`: fibre products of `m`-Artin stacks are `m`-Artin.
* `not_isArtin_formalCompletion`, `not_isArtin_twoPoints`, `not_isArtin_of_isEmpty`: a formal
  completion, two points over every algebra and a prestack without points are not `m`-Artin.

`m`-representable maps:
* `isRepresentable_id`, `isRepresentable_of_isAffineMorphism`: identities and affine maps.
* `isRepresentable_diagonal`: the diagonal of an `(m + 1)`-Artin stack.
* `isRepresentable_comp`, `isRepresentable_fibreProduct_fst`: composites and base changes.
* `isRepresentable_iff`: over an `m`-Artin stack they are the maps from `m`-Artin stacks.
* `isRepresentable_toPoint_iff`: so a map to the point is `m`-representable exactly when its source
  is `m`-Artin; `not_isRepresentable_toPoint`: a completion.
* `isSmoothOver_iff`: a map from an affine scheme to an Artin stack is smooth exactly when it is
  smooth as an `m`-representable map.
* `isRepresentableWith_isSmooth_iff`: affine maps are smooth when their base changes are.
-/

namespace ComplementaryLemmas.DerivedArtinSanity

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme ComplementaryLemmas.DerivedArtin
open scoped nonZeroDivisors

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : Prestack k}

/-! ### `m`-Artin stacks -/

/-- Example: affine schemes, for instance the affine line, are `m`-Artin for every `m`. -/
theorem isArtin_spec (m : ℕ) (A : (animatedAlgebras k) _⦋0⦌) : IsArtin m (Spec A) :=
  isArtin_of_isStronglyInitial m (HomInitial.isStronglyInitial_identity A)

/-- **A `0`-Artin stack is the disjoint union of affine schemes**, formed in derived stacks: maps
out of it into a derived stack are families of maps out of these affine schemes. -/
theorem exists_isUniversalMapTo (h : IsArtin 0 Y) : ∃ (ι : Type u) (y : ι → AffineOver Y.obj),
    IsUniversalMapTo IsDerivedStack (Over.homMk (Sigma.desc fun i => (y i).toStack) :
      Over.mk ((Sigma.desc fun i => (y i).toStack) ≫ Y.proj) ⟶ Y.obj) :=
  have ⟨hY, ι, y, hy⟩ := h
  ⟨ι, y, hy.isUniversalMapTo hY⟩

omit [Algebra ℚ k] in
/-- Example: infinitely many copies of the point are `0`-Artin and not affine. -/
theorem isArtin_zero_copies [Nontrivial k] (I : Type u) [Infinite I] :
    IsArtin 0 (pointCopies k (ULift.{u + 1} I)) ∧
      ∀ x : (pointCopies k (ULift.{u + 1} I)).points _⦋0⦌, ¬ IsStronglyInitial x :=
  ⟨isArtin_zero_pointCopies k I, not_isStronglyInitial_pointCopies⟩

/-- Non-example: the plane without its origin is a scheme and no disjoint union of affine ones. -/
theorem not_isArtin_zero_puncturedPlane (K : Type u) [CommRing K] [IsDomain K] :
    ¬ IsArtin 0 (FurtherNotions.puncturedPlane K) :=
  DerivedArtin.not_isArtin_zero_puncturedPlane K

/-- Example: the torsors under a finite group are a `1`-Artin stack. It is not `0`-Artin, as the
elements of the group are automorphisms of the trivial torsor. -/
theorem isArtin_one_finiteGroupTorsors (K : Type u) [Field K] [Algebra ℚ K] (Γ : Type) [Fintype Γ]
    [DecidableEq Γ] [Group Γ] [Nontrivial Γ] :
    IsArtin 1 (finiteGroupTorsors K Γ) ∧ ¬ IsArtin 0 (finiteGroupTorsors K Γ) :=
  ⟨isArtin_one_of_isArtinStack (isArtinStack_finiteGroupTorsors K Γ), fun h =>
    have ⟨_, hg⟩ := AlgebraicGeometry.GroupScheme.FiniteGroupFunctions.exists_point_ne_one K Γ
    not_hasAffineOpenCover_torsorPrestack K _ hg h.hasAffineOpenCover⟩

/-- **Schemes are `1`-Artin.** -/
theorem isArtin_one_of_isScheme (h : IsScheme Y) : IsArtin 1 Y :=
  DerivedArtin.isArtin_one_of_isScheme h

/-- Example: the plane with doubled origin is `2`-Artin.  It is not `1`-Artin: its two copies of the
plane meet in the plane without its origin, which is no disjoint union of affine schemes. -/
theorem isArtin_two_doubledPlane :
    IsArtin 2 (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) ∧
      ¬ IsArtin 1 (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) :=
  ⟨isArtin_two_doubledPrestack _, not_isArtin_one_doubledPlane⟩

/-- **The levels are cumulative.** -/
theorem isArtin_mono {m n : ℕ} (h : IsArtin m Y) (hmn : m ≤ n) : IsArtin n Y :=
  h.mono hmn

/-- **The stacks of all levels** are the Artin stacks. -/
theorem exists_isArtin_iff : (∃ m, IsArtin m Y) ↔ IsHigherArtinStack Y :=
  DerivedArtin.exists_isArtin_iff

/-- Non-example: the formal completion along a non-zero-divisor `c`, whose points are the algebras
in which `c` is nilpotent, is a derived stack that is not `m`-Artin for any `m`. -/
theorem not_isArtin_formalCompletion {c : k} (hc : c ∈ k⁰) (hu : ¬ IsUnit c) (m : ℕ) :
    ¬ IsArtin m (FurtherTheory.nilpotentLocus c) := fun h =>
  (ArtinLevelsSanity.not_isHigherArtinStack_formalCompletion hc hu).2.2
    (DerivedArtin.exists_isArtin_iff.1 ⟨m, h⟩)

omit [Algebra ℚ k] in
/-- Non-example: the prestack with two points over every algebra is no derived stack. -/
theorem not_isArtin_twoPoints (m : ℕ) : ¬ IsArtin m (twoPoints k) := fun h =>
  ArtinLevelsSanity.not_isDerivedStack_twoPoints h.isDerivedStack

/-- Non-example: a prestack without points. The disjoint union of no affine schemes has a point over
the zero ring. -/
theorem not_isArtin_of_isEmpty (hY : IsEmpty (Y.points _⦋0⦌)) (m : ℕ) : ¬ IsArtin m Y := fun h =>
  ArtinLevelsSanity.not_isHigherArtinStack_of_isEmpty Y hY
    (DerivedArtin.exists_isArtin_iff.1 ⟨m, h⟩)

/-- **Fibre products of `m`-Artin stacks** are `m`-Artin. -/
theorem isArtin_fibreProduct {m : ℕ} {U : Prestack k} (hY : IsArtin m Y) (hU : IsArtin m U)
    (hZ : IsArtin m Z) (f : Y ⟶ Z) (g : U ⟶ Z) : IsArtin m (Prestack.fibreProduct f g) :=
  hY.fibreProduct hU hZ f g

/-! ### `m`-representable maps -/

/-- Example: the identity of any prestack is `m`-representable for every `m`. -/
theorem isRepresentable_id (m : ℕ) (Y : Prestack k) : IsRepresentable m (𝟙 Y) :=
  DerivedArtin.isRepresentable_id m Y

/-- **Affine maps are `m`-representable** for every `m`. -/
theorem isRepresentable_of_isAffineMorphism (m : ℕ) {f : Y ⟶ Z}
    (hf : IsAffineMorphism (Hom.points f)) : IsRepresentable m f :=
  DerivedArtin.isRepresentable_of_isAffineMorphism m hf

omit [Algebra ℚ k] in
/-- **The diagonal of an `(m + 1)`-Artin stack** is `m`-representable. -/
theorem isRepresentable_diagonal {m : ℕ} (h : IsArtin (m + 1) Y) :
    IsRepresentable m (prod.lift (𝟙 Y) (𝟙 Y)) :=
  h.2.1

/-- **Composites** of `m`-representable maps are `m`-representable. -/
theorem isRepresentable_comp {m : ℕ} {U : Prestack k} {f : U ⟶ Y} {g : Y ⟶ Z}
    (hf : IsRepresentable m f) (hg : IsRepresentable m g) : IsRepresentable m (f ≫ g) :=
  hf.comp hg

/-- **Base changes** of `m`-representable maps are `m`-representable. -/
theorem isRepresentable_fibreProduct_fst {m : ℕ} {U : Prestack k} {g : U ⟶ Z}
    (hg : IsRepresentable m g) (f : Y ⟶ Z) : IsRepresentable m (fibreProduct.fst f g) :=
  hg.fibreProduct_fst f

/-- **The `m`-representable maps to an `m`-Artin stack** are the maps from `m`-Artin stacks. -/
theorem isRepresentable_iff {m : ℕ} (hZ : IsArtin m Z) (f : Y ⟶ Z) :
    IsRepresentable m f ↔ IsArtin m Y :=
  ⟨fun h => hZ.of_isRepresentable m h, fun h => h.isRepresentable hZ f⟩

/-- **A prestack is an `m`-Artin stack** exactly when its map to the point is `m`-representable. -/
theorem isRepresentable_toPoint_iff (m : ℕ) (Y : Prestack k) :
    IsRepresentable m (toPoint Y) ↔ IsArtin m Y :=
  isRepresentable_iff
    (isArtin_of_isStronglyInitial m animatedAlgebras.isStronglyInitial_ofAlgebra) _

/-- Non-example: the map from a formal completion to the point is not `m`-representable. -/
theorem not_isRepresentable_toPoint {c : k} (hc : c ∈ k⁰) (hu : ¬ IsUnit c) (m : ℕ) :
    ¬ IsRepresentable m (toPoint (FurtherTheory.nilpotentLocus c)) := fun h =>
  not_isArtin_formalCompletion hc hu m ((isRepresentable_toPoint_iff m _).1 h)

/-- **The smooth maps of the atlas**: an affine scheme is smooth over an Artin stack exactly when
its map to the stack is `m`-representable for some `m` and smooth. -/
theorem isSmoothOver_iff (hY : IsHigherArtinStack Y) (y : AffineOver Y.obj) : IsSmoothOver Y y ↔
    ∃ m, IsRepresentableWith m {e | animatedAlgebras.IsSmooth e} (affineMap y) := by
  rw [ArtinLevelsSanity.isSmoothOver_iff_exists_atlas Y hY]
  refine ⟨fun ⟨n, h⟩ => ⟨n, fun z => isArtin_of_isArtinOfLevel n (h z).1.1 (h z).1.2, fun z => ?_⟩,
    fun ⟨m, h, h'⟩ => ⟨m + 2, fun z => ⟨⟨(h z).isDerivedStack, (h z).isArtinOfLevel⟩, ?_⟩⟩⟩
  · obtain ⟨hz, ι, hι, w, hw, hs, hS⟩ := h z
    exact ⟨ι, hι, w, ⟨fun i => (Prestack.isSmoothOver_iff hz.1 hz.2).2 (hw i), hs⟩, hS⟩
  · obtain ⟨ι, hι, w, ⟨hw, hs⟩, hS⟩ := h' z
    exact ⟨ι, hι, w, fun i => (Prestack.isSmoothOver_iff (h z).isDerivedStack
      (h z).isArtinOfLevel).1 (hw i), hs, hS⟩

/-- **An affine map is smooth** as an `m`-representable map exactly when its base changes to affine
schemes are the spectra of smooth algebras. -/
theorem isRepresentableWith_isSmooth_iff (m : ℕ) {f : Y ⟶ Z}
    (hf : IsAffineMorphism (Hom.points f)) :
    IsRepresentableWith m {e | animatedAlgebras.IsSmooth e} f ↔
      IsAffineMorphismWith Z.proj {e | animatedAlgebras.IsSmooth e} (Hom.points f) :=
  DerivedArtin.isRepresentableWith_isSmooth_iff m hf

end ComplementaryLemmas.DerivedArtinSanity
