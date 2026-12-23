/-
Tests for label sets: the three labels of the cyclic group of order three, maps that are no
duality, and the consequences of the two laws (duality is a bijection, the trivial label is the
only label dual to the trivial one, the labels that are not self-dual come in pairs).

Tests for the extended disk and the extended annulus: Walker's standard disk and annulus are
a disk and an annulus, a disk has one boundary circle and an annulus two, the boundary circles
are the unit circle of the closed disc and the two ends of the cylinder, reversing the
orientation keeps both notions, and neither the empty surface nor the other standard surface
is a disk or an annulus.

Tests for the reflection of the standard circle, on the coordinate space and on the circle:
the marked vertex is fixed and the other two are exchanged, it is an involution with the mirror
`x₁ = x₂` as fixed points, it has determinant `-1`, keeps the circle, and reverses its direction.

Tests for gluings and their labelings: capping the last hole of the sphere with `n + 2` holes by a
disc is a gluing onto the sphere with `n + 1` holes, with the seam in the interior and the circles
that are not glued as boundary; its labelings over a labeling `l` are the `(l, x, x̂)`, one for
each label `x`; gluing nothing gives the surface back, with its labeling as the only labeling; a
gluing has at most as many boundary circles as are not glued, so neither the annulus from the
disc nor the sphere with `n + 2` holes from its own capping is a gluing; the homeomorphism of
glued spaces of a reversed surface is the one that commutes with the gluing maps.

Tests for disjoint unions: the sphere with `n + 2` holes and the disc form one, a union has
the circles of both summands and no others, carries their labels, exists with any labels on the
summands, has a unit, may be reversed and has its summands interchanged, and one disc is not the
union of two.

Tests for the reversed surface: its boundary circles run backwards, its orientation and its
intersection form change sign, its Lagrangian subspace and the marked points of its circles stay,
reversing twice gives all of this back, and a positive chart of the standard disc is not positive
for the reversed disc.

Tests for pre-modular functors: there are constant ones of every dimension, the gauge theory of
`ℤ/n` gives a line and zero to two labelled discs, morphisms that agree with the identity act by
the identity, the spaces are finite dimensional, and a factor that is not additive in the framing
is no pre-modular functor; the map of a composite does not depend on the homeomorphisms chosen in
the two classes, on the torus Wall's index enters the weight of a composite, and a morphism in the
class of the identity acts otherwise than the identity when its weight is not zero.

Tests with a whole theory: the gauge theory of `ℤ/n` satisfies the axioms of a modular functor
over these notions, its spaces multiply on disjoint unions and are perfectly paired with those of
the reversed surfaces; the zero functor is excluded by the empty surface axiom alone.  The image
of a complex under a linear automorphism has the image as its polyhedron.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Reversal
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction
import Canon.Lemmas.ModularFunctor.DisjointUnion
import Canon.Lemmas.ModularFunctor.EmptySurface
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Models.LagrangianTorus
import Canon.Topology.ThreeManifold.Lagrangian.Surface.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Determinant

namespace LabelSetSanity

open ModularFunctor

/-! ### The source's kind of example -/

/-- The three labels `ℤ/3`, with the dual of a label its negative and `0` the trivial label:
the simple modules of the group algebra of the cyclic group of order three. -/
@[reducible] def zmodThree : LabelSet (ZMod 3) where
  dual a := -a
  dual_dual := neg_neg
  one := 0
  dual_one := neg_zero

theorem zmodThree_one : zmodThree.one = 0 := rfl

theorem zmodThree_dual_one : zmodThree.dual 1 = 2 := by decide

theorem zmodThree_dual_two : zmodThree.dual 2 = 1 := by decide

/-- The duality of `ℤ/3` is not the identity: the labels `1` and `2` are exchanged. -/
theorem zmodThree_dual_ne_id : zmodThree.dual ≠ id := fun h => by
  have h1 : zmodThree.dual 1 = 1 := by rw [h]; rfl
  revert h1
  decide

/-- A single label, dual to itself, is a label set. -/
@[reducible] def unitLabel : LabelSet Unit where
  dual _ := ()
  dual_dual _ := rfl
  one := ()
  dual_one := rfl

/-! ### Consequences of the laws -/

/-- Duality is an involution, so it is a bijection of the labels. -/
theorem dual_bijective (L : Type) [LabelSet L] : Function.Bijective (LabelSet.dual : L → L) :=
  (show Function.Involutive (LabelSet.dual : L → L) from LabelSet.dual_dual).bijective

/-- The trivial label is the only label whose dual is trivial. -/
theorem dual_eq_one_iff (L : Type) [LabelSet L] (a : L) :
    LabelSet.dual a = LabelSet.one ↔ a = LabelSet.one := by
  constructor
  · intro h
    rw [← LabelSet.dual_dual a, h, LabelSet.dual_one]
  · rintro rfl
    exact LabelSet.dual_one

/-- Duality as a permutation of the labels. -/
def dualPerm (L : Type) [LabelSet L] : Equiv.Perm L :=
  Function.Involutive.toPerm LabelSet.dual LabelSet.dual_dual

/-- In a finite label set the labels that are not self-dual come in pairs `{a, â}`: their number
is even. -/
theorem even_card_ne_dual (L : Type) [Fintype L] [DecidableEq L] [LabelSet L] :
    Even (Finset.univ.filter fun a : L => LabelSet.dual a ≠ a).card := by
  have h2 : (dualPerm L) ^ 2 = 1 := by
    ext a
    rw [pow_two]
    exact LabelSet.dual_dual a
  have h := Equiv.Perm.two_dvd_card_support h2
  have hs : (dualPerm L).support = Finset.univ.filter fun a : L => LabelSet.dual a ≠ a := by
    ext a
    rw [Equiv.Perm.mem_support, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ a, h⟩, fun h => h.2⟩
  rw [hs] at h
  exact even_iff_two_dvd.2 h

/-! ### What is not a label set -/

/-- A label set has a trivial label, so the empty set is none. -/
theorem isEmpty_labelSet_empty : IsEmpty (LabelSet Empty) :=
  ⟨fun S => S.one.elim⟩

/-- Adding one on `ℤ/3` is no involution, so it is the duality of no label set. -/
theorem not_exists_dual_eq_add_one : ¬ ∃ S : LabelSet (ZMod 3), S.dual = fun a => a + 1 := by
  rintro ⟨S, hS⟩
  have h := S.dual_dual 0
  rw [hS] at h
  revert h
  decide

/-- The exchange of two labels fixes neither, so it is the duality of no label set: one of the
two would have to be the trivial label. -/
theorem not_exists_dual_eq_not : ¬ ∃ S : LabelSet Bool, S.dual = not := by
  rintro ⟨S, hS⟩
  have h := S.dual_one
  rw [hS] at h
  cases h1 : S.one <;> rw [h1] at h <;> cases h

/-- With two labels the duality is the identity: the trivial label is fixed, hence so is the
other one. -/
theorem dual_eq_id_of_bool (S : LabelSet Bool) : S.dual = id := by
  funext a
  have h1 := S.dual_one
  have h2 := S.dual_dual
  have h3 := (dual_eq_one_iff (L := Bool) (a := a))
  by_cases ha : a = S.one
  · rw [ha, h1]; rfl
  · have h4 : S.dual a ≠ S.one := fun h => ha (h3.1 h)
    revert ha h4
    cases a <;> cases S.one <;> cases S.dual _ <;> simp

/-- The label sets on `ℤ/3` with trivial label `0` are the trivial duality and the negative. -/
theorem dual_eq_id_or_neg_of_zmodThree (S : LabelSet (ZMod 3)) (h0 : S.one = 0) :
    S.dual = id ∨ S.dual = fun a => -a := by
  have h1 := S.dual_one
  rw [h0] at h1
  have key : ∀ f : ZMod 3 → ZMod 3, f 0 = 0 → (∀ a, f (f a) = a) →
      (f = id ∨ f = fun a => -a) := by
    decide
  exact key S.dual h1 S.dual_dual

end LabelSetSanity

namespace ExtendedSurfaceSanity

open ExtendedSurface StandardSurfaceConstruction Set

/-! ### The extended disk -/

/-- Walker's standard disk `Q₁ = D` is a disk in the sense of `ExtendedSurface.IsDisk`. -/
theorem isDisk_standardDisk : (Q 0).toExtendedSurface.IsDisk :=
  D_isDisk

/-- A disk has exactly one boundary circle. -/
theorem IsDisk.card_boundaryIndex {Y : ExtendedSurface} (h : Y.IsDisk) :
    Nat.card Y.boundaryIndex = 1 := by
  obtain ⟨-, i, hi, -⟩ := h
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun j k => (hi j).trans (hi k).symm⟩, ⟨i⟩⟩

/-- A disk exists, and it has one boundary circle: Walker's standard disk. -/
theorem exists_isDisk_card_boundaryIndex_eq_one :
    ∃ Y : ExtendedSurface, Y.IsDisk ∧ Nat.card Y.boundaryIndex = 1 :=
  ⟨_, D_isDisk, IsDisk.card_boundaryIndex D_isDisk⟩

/-- The carrier of a disk is homeomorphic to the closed unit disc of the plane in such a way
that the points of the boundary circle are exactly the points sent to the unit circle. -/
theorem IsDisk.exists_homeomorph_norm_eq_one_iff {Y : ExtendedSurface} (h : Y.IsDisk) :
    ∃ e : Y.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ x, ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ ∃ i t, Y.param i t = x := by
  obtain ⟨e, i, hi, hr⟩ := h
  refine ⟨e, fun x => ?_⟩
  rw [← mem_sphere_zero_iff_norm, ← hr]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨i, t, e.injective (Subtype.ext ht)⟩
  · rintro ⟨j, t, rfl⟩
    exact ⟨t, by rw [hi j]⟩

/-- The carrier of a disk is contractible; in particular it is connected and simply
connected. -/
theorem IsDisk.contractibleSpace {Y : ExtendedSurface} (h : Y.IsDisk) :
    ContractibleSpace Y.carrier := by
  obtain ⟨e, -⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact e.contractibleSpace

/-- The carrier of a disk is compact. -/
theorem IsDisk.compactSpace {Y : ExtendedSurface} (h : Y.IsDisk) : CompactSpace Y.carrier := by
  obtain ⟨e, -⟩ := h
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact e.symm.compactSpace

/-- The disk with the opposite orientation is a disk. -/
theorem IsDisk.reverse {Y : ExtendedSurface} (h : Y.IsDisk) : Y.reverse.IsDisk := by
  obtain ⟨e, i, hi, hr⟩ := h
  refine ⟨e, i, hi, ?_⟩
  rw [← hr]
  exact stdPLCircle.reflect_surjective.range_comp
    (fun t => (e (Y.param i t) : EuclideanSpace ℝ (Fin 2)))

/-- An extended surface with empty carrier is not a disk. -/
theorem not_isDisk_of_isEmpty (Y : ExtendedSurface) [IsEmpty Y.carrier] : ¬ Y.IsDisk := by
  rintro ⟨e, -⟩
  exact IsEmpty.false (e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

/-- Walker's standard annulus has two boundary circles. -/
theorem card_boundaryIndex_standardAnnulus :
    Nat.card (Q 1).toExtendedSurface.boundaryIndex = 2 := by
  rw [← Nat.card_congr (Q 1).numbering, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Walker's standard annulus is not a disk: it has two boundary circles. -/
theorem not_isDisk_standardAnnulus : ¬ (Q 1).toExtendedSurface.IsDisk := fun h => by
  have h1 := IsDisk.card_boundaryIndex h
  rw [card_boundaryIndex_standardAnnulus] at h1
  exact absurd h1 (by decide)

/-! ### The extended annulus -/

/-- Walker's standard annulus `Q₂ = A` is an annulus in the sense of
`ExtendedSurface.IsAnnulus`. -/
theorem isAnnulus_standardAnnulus : (Q 1).toExtendedSurface.IsAnnulus :=
  A_isAnnulus

/-- An annulus has exactly two boundary circles. -/
theorem IsAnnulus.card_boundaryIndex {Y : ExtendedSurface} (h : Y.IsAnnulus) :
    Nat.card Y.boundaryIndex = 2 := by
  obtain ⟨-, i₀, i₁, hne, hall, -⟩ := h
  refine Nat.card_eq_two_iff.2 ⟨i₀, i₁, hne, ?_⟩
  ext j
  simpa using hall j

/-- An annulus exists, and it has two boundary circles: Walker's standard annulus. -/
theorem exists_isAnnulus_card_boundaryIndex_eq_two :
    ∃ Y : ExtendedSurface, Y.IsAnnulus ∧ Nat.card Y.boundaryIndex = 2 :=
  ⟨_, A_isAnnulus, IsAnnulus.card_boundaryIndex A_isAnnulus⟩

/-- The carrier of an annulus is homeomorphic to the product of the circle with the unit
interval in such a way that the points of the two boundary circles are exactly the points
sent to the two ends of the cylinder. -/
theorem IsAnnulus.exists_homeomorph_snd_eq_zero_or_one_iff {Y : ExtendedSurface}
    (h : Y.IsAnnulus) :
    ∃ e : Y.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval,
      ∀ x, ((e x).2 = 0 ∨ (e x).2 = 1) ↔ ∃ i t, Y.param i t = x := by
  obtain ⟨e, i₀, i₁, -, hall, h0, h1, -⟩ := h
  refine ⟨e, fun x => ⟨?_, ?_⟩⟩
  · rintro (hx | hx)
    · have hmem : e x ∈ range (e ∘ Y.param i₀) := by
        rw [h0]
        exact ⟨mem_univ _, hx⟩
      obtain ⟨t, ht⟩ := hmem
      exact ⟨i₀, t, e.injective ht⟩
    · have hmem : e x ∈ range (e ∘ Y.param i₁) := by
        rw [h1]
        exact ⟨mem_univ _, hx⟩
      obtain ⟨t, ht⟩ := hmem
      exact ⟨i₁, t, e.injective ht⟩
  · rintro ⟨j, t, rfl⟩
    rcases hall j with rfl | rfl
    · have hmem : e (Y.param j t) ∈ (univ : Set _) ×ˢ ({0} : Set unitInterval) := by
        rw [← h0]
        exact ⟨t, rfl⟩
      exact Or.inl hmem.2
    · have hmem : e (Y.param j t) ∈ (univ : Set _) ×ˢ ({1} : Set unitInterval) := by
        rw [← h1]
        exact ⟨t, rfl⟩
      exact Or.inr hmem.2

/-- The carrier of an annulus is compact. -/
theorem IsAnnulus.compactSpace {Y : ExtendedSurface} (h : Y.IsAnnulus) :
    CompactSpace Y.carrier := by
  obtain ⟨e, -⟩ := h
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact e.symm.compactSpace

/-- The annulus with the opposite orientation is an annulus. -/
theorem IsAnnulus.reverse {Y : ExtendedSurface} (h : Y.IsAnnulus) : Y.reverse.IsAnnulus := by
  obtain ⟨e, i₀, i₁, hne, hall, h0, h1, hc⟩ := h
  refine ⟨e, i₀, i₁, hne, hall, ?_, ?_, fun s t hst => ?_⟩
  · rw [← h0]
    exact stdPLCircle.reflect_surjective.range_comp (e ∘ Y.param i₀)
  · rw [← h1]
    exact stdPLCircle.reflect_surjective.range_comp (e ∘ Y.param i₁)
  · refine hc (stdPLCircle.reflect s) (stdPLCircle.reflect t) ?_
    exact congrArg stdPLCircle.reflectLinear hst

/-- No extended surface is both a disk and an annulus. -/
theorem IsAnnulus.not_isDisk {Y : ExtendedSurface} (h : Y.IsAnnulus) : ¬ Y.IsDisk := fun hd => by
  have h1 := IsDisk.card_boundaryIndex hd
  rw [IsAnnulus.card_boundaryIndex h] at h1
  exact absurd h1 (by decide)

/-- An extended surface with empty carrier is not an annulus. -/
theorem not_isAnnulus_of_isEmpty (Y : ExtendedSurface) [IsEmpty Y.carrier] : ¬ Y.IsAnnulus := by
  rintro ⟨e, -⟩
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := 1)).2 zero_le_one
  exact IsEmpty.false (e.symm (⟨p, hp⟩, 0))

/-- Walker's standard disk is not an annulus: it has one boundary circle. -/
theorem not_isAnnulus_standardDisk : ¬ (Q 0).toExtendedSurface.IsAnnulus := fun h =>
  IsAnnulus.not_isDisk h D_isDisk

end ExtendedSurfaceSanity

namespace StdPLCircleReflectSanity

open Geometry Geometry.SimplicialComplex StdPLCircleSanity

/-! ### The reflection of the coordinate space -/

/-- The reflection in coordinates: `(x₀, x₁, x₂) ↦ (x₀, x₂, x₁)`. -/
theorem reflectLinear_apply_apply (x : Fin (2 + 1) →₀ ℝ) (j : Fin (2 + 1)) :
    stdPLCircle.reflectLinear x j = x (Equiv.swap 1 2 j) := by
  refine (DFunLike.congr_fun (stdPLCircle.reflectLinear_apply x) j).trans ?_
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

/-- The first vertex of the triangle, the marked point of the circle, is fixed. -/
theorem reflectLinear_single_zero :
    stdPLCircle.reflectLinear (Finsupp.single 0 1) = Finsupp.single 0 1 :=
  stdPLCircle.reflectLinear_single 0

/-- The second vertex goes to the third. -/
theorem reflectLinear_single_one :
    stdPLCircle.reflectLinear (Finsupp.single 1 1) = Finsupp.single 2 1 :=
  stdPLCircle.reflectLinear_single 1

/-- The third vertex goes to the second. -/
theorem reflectLinear_single_two :
    stdPLCircle.reflectLinear (Finsupp.single 2 1) = Finsupp.single 1 1 :=
  stdPLCircle.reflectLinear_single 2

/-- The reflection is an involution. -/
theorem reflectLinear_involutive : Function.Involutive stdPLCircle.reflectLinear :=
  stdPLCircle.reflectLinear_reflectLinear

/-- The points fixed by the reflection are those of the plane `x₁ = x₂`, the mirror. -/
theorem reflectLinear_eq_self_iff (x : Fin (2 + 1) →₀ ℝ) :
    stdPLCircle.reflectLinear x = x ↔ x 1 = x 2 := by
  constructor
  · intro h
    have h1 := reflectLinear_apply_apply x 2
    rw [h] at h1
    simpa using h1.symm
  · intro h
    ext j
    rw [reflectLinear_apply_apply]
    fin_cases j
    · exact congrArg x (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    · simpa using h.symm
    · simpa using h

/-- The reflection is not the identity. -/
theorem reflectLinear_ne_refl : stdPLCircle.reflectLinear ≠ LinearEquiv.refl ℝ _ := by
  intro h
  have h1 := (reflectLinear_eq_self_iff (Finsupp.single 1 1)).1 (by rw [h]; rfl)
  simp at h1

/-- The reflection keeps the sum of the coordinates: it maps the plane of the triangle to
itself. -/
theorem sum_reflectLinear (x : Fin (2 + 1) →₀ ℝ) :
    ∑ j, stdPLCircle.reflectLinear x j = ∑ j, x j := by
  simp only [reflectLinear_apply_apply]
  exact Equiv.sum_comp (Equiv.swap 1 2) fun j => x j

/-- The reflection has determinant `-1`: it reverses the orientation of the coordinate space,
and with it the direction of the circle. -/
theorem det_reflectLinear :
    LinearMap.det (stdPLCircle.reflectLinear : (Fin (2 + 1) →₀ ℝ) →ₗ[ℝ] Fin (2 + 1) →₀ ℝ) =
      -1 := by
  rw [← LinearMap.det_toMatrix (Finsupp.basisSingleOne (R := ℝ) (ι := Fin (2 + 1))),
    Matrix.det_fin_three]
  have h0 : Equiv.swap (1 : Fin (2 + 1)) 2 0 = 0 := by decide
  simp [LinearMap.toMatrix_apply, reflectLinear_apply_apply, h0]

/-- A point lies on the standard circle exactly when its mirror image does. -/
theorem reflectLinear_mem_space_iff (x : Fin (2 + 1) →₀ ℝ) :
    stdPLCircle.reflectLinear x ∈ (stdSimplexBoundary 2).space ↔
      x ∈ (stdSimplexBoundary 2).space :=
  ⟨fun h => by
    simpa only [stdPLCircle.reflectLinear_reflectLinear] using
      stdPLCircle.reflectLinear_mem_space h,
    stdPLCircle.reflectLinear_mem_space⟩

/-! ### The reflection of the circle -/

/-- The reflection of the circle in coordinates: `(x₀, x₁, x₂) ↦ (x₀, x₂, x₁)`. -/
theorem coe_reflect_apply (x : stdPLCircle) (j : Fin (2 + 1)) :
    (stdPLCircle.reflect x : Fin (2 + 1) →₀ ℝ) j = (x : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 j) := by
  show stdPLCircle.reflectLinear x j = _
  exact reflectLinear_apply_apply x j

/-- The reflection fixes the first vertex, the marked point of the circle. -/
theorem reflect_vertex_zero : stdPLCircle.reflect (vertex 0) = vertex 0 :=
  Subtype.ext (stdPLCircle.reflectLinear_single 0)

/-- The reflection sends the second vertex to the third. -/
theorem reflect_vertex_one : stdPLCircle.reflect (vertex 1) = vertex 2 :=
  Subtype.ext (stdPLCircle.reflectLinear_single 1)

/-- The reflection sends the third vertex to the second. -/
theorem reflect_vertex_two : stdPLCircle.reflect (vertex 2) = vertex 1 :=
  Subtype.ext (stdPLCircle.reflectLinear_single 2)

/-- The reflection of the circle is an involution. -/
theorem reflect_involutive : Function.Involutive stdPLCircle.reflect :=
  stdPLCircle.reflect_reflect

/-- The reflection of the circle is not the identity. -/
theorem reflect_ne_id : stdPLCircle.reflect ≠ id := fun h => by
  have h1 : vertex 2 = vertex 1 := by rw [← reflect_vertex_one, h]; rfl
  exact absurd (vertex_injective h1) (by decide)

/-- The fixed points of the reflection are the points of the circle on the mirror `x₁ = x₂`. -/
theorem reflect_eq_self_iff (x : stdPLCircle) :
    stdPLCircle.reflect x = x ↔ (x : Fin (2 + 1) →₀ ℝ) 1 = (x : Fin (2 + 1) →₀ ℝ) 2 := by
  constructor
  · intro h
    have h1 := coe_reflect_apply x 2
    rw [h] at h1
    simpa using h1.symm
  · intro h
    refine Subtype.ext (Finsupp.ext fun j => ?_)
    rw [coe_reflect_apply]
    fin_cases j
    · exact congrArg (x : Fin (2 + 1) →₀ ℝ) (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    · simpa using h.symm
    · simpa using h

/-- The reflection has exactly two fixed points: the first vertex and the midpoint of the
opposite edge. -/
theorem reflect_eq_self_iff_eq (x : stdPLCircle) :
    stdPLCircle.reflect x = x ↔ x = vertex 0 ∨
      (x : Fin (2 + 1) →₀ ℝ) = midpoint ℝ (Finsupp.single 1 (1 : ℝ)) (Finsupp.single 2 1) := by
  rw [reflect_eq_self_iff]
  obtain ⟨h0, h1, hk⟩ := (exists_coe_eq_iff x).1 ⟨x, rfl⟩
  constructor
  · intro h
    rcases hk with hk | hk | hk
    · right
      ext j
      fin_cases j <;> simp [midpoint_eq_smul_add] at hk h h1 ⊢ <;> linarith
    · left
      refine Subtype.ext (Finsupp.ext fun j => ?_)
      fin_cases j <;> simp at hk h h1 ⊢ <;> linarith
    · left
      refine Subtype.ext (Finsupp.ext fun j => ?_)
      fin_cases j <;> simp at hk h h1 ⊢ <;> linarith
  · rintro (rfl | h)
    · simp
    · rw [h]
      simp [midpoint_eq_smul_add]

/-- The reflection reverses the direction of the circle. -/
theorem isForward_reflect_iff (x y : stdPLCircle) :
    (stdPLCircle.reflect y).IsForward (stdPLCircle.reflect x) ↔ x.IsForward y :=
  ⟨fun h => by simpa only [stdPLCircle.reflect_reflect] using h.reflect,
    stdPLCircle.IsForward.reflect⟩

/-- On the edge from the first vertex to the second, the images under the reflection of two
points in forward position are not in forward position: the reflection does not keep the
direction. -/
theorem not_isForward_reflect_vertex :
    (vertex 0).IsForward (vertex 1) ∧
      ¬ (stdPLCircle.reflect (vertex 0)).IsForward (stdPLCircle.reflect (vertex 1)) := by
  refine ⟨isForward_vertex 0, ?_⟩
  rw [reflect_vertex_zero, reflect_vertex_one]
  rintro ⟨j, a, b, ha, hab, hb, hxa, hyb⟩
  have e0 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 0) hxa
  have e1 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 1) hxa
  have e2 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 2) hxa
  have e3 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 0) hyb
  have e4 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 1) hyb
  have e5 := congrArg (fun f : Fin (2 + 1) →₀ ℝ => f 2) hyb
  fin_cases j
  · simp [AffineMap.lineMap_apply_module] at e0 e1 e2 e3 e4 e5
  · simp [AffineMap.lineMap_apply_module] at e0 e1 e2 e3 e4 e5
  · simp [AffineMap.lineMap_apply_module] at e0 e1 e2 e3 e4 e5
    linarith

/-- The reflection is the exchange of the last two coordinates by which boundary circles are
glued: `ExtendedSurface.GluingRel` identifies `param i s` with `param (τ i) (reflect s)`. -/
theorem gluingRel_param_reflect (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (i : Y.boundaryIndex) (hi : τ i ≠ i) (hτ : τ (τ i) = i) (s : stdPLCircle) :
    Y.GluingRel τ (Y.param i s) (Y.param (τ i) (stdPLCircle.reflect s)) :=
  ⟨i, ⟨hi, hτ⟩, s, stdPLCircle.reflect s, stdPLCircle.reflectLinear_apply _, rfl, rfl⟩

end StdPLCircleReflectSanity

namespace SurfaceGluingSanity

open ExtendedSurface StandardSurfaceConstruction ModularFunctor ModularFunctor.LabelSet Set

/-! ### Boundary circles and the gluing map -/

/-- Two boundary circles of an extended surface with a common point are the same circle. -/
theorem eq_of_param_eq (Y : ExtendedSurface) {i j : Y.boundaryIndex} {s t : stdPLCircle}
    (h : Y.param i s = Y.param j t) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨s, rfl⟩ ⟨t, h.symm⟩

/-- The gluing map identifies a point off the glued circles with no other point. -/
theorem eq_of_gluingMap_eq (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    {x y : Y.carrier} (hx : ∀ i s, τ i ≠ i → x ≠ Y.param i s)
    (h : Y.gluingMap τ x = Y.gluingMap τ y) : x = y := by
  have key : ∀ a b, Relation.EqvGen (Y.GluingRel τ) a b →
      ((∃ i s, τ i ≠ i ∧ a = Y.param i s) ↔ (∃ i s, τ i ≠ i ∧ b = Y.param i s)) ∧
        ((¬ ∃ i s, τ i ≠ i ∧ a = Y.param i s) → a = b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨i, hi, s, t, -, rfl, rfl⟩ := hab
      have h1 : ∃ i' s', τ i' ≠ i' ∧ Y.param i s = Y.param i' s' := ⟨i, s, hi.1, rfl⟩
      have h2 : ∃ i' s', τ i' ≠ i' ∧ Y.param (τ i) t = Y.param i' s' :=
        ⟨τ i, t, fun h => hi.1 (τ.injective h), rfl⟩
      exact ⟨⟨fun _ => h2, fun _ => h1⟩, fun h => absurd h1 h⟩
    | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun h => (ih.2 fun h' => h (ih.1.1 h')).symm⟩
    | trans a b c _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun h => (ih1.2 h).trans (ih2.2 fun h' => h (ih1.1.2 h'))⟩
  exact (key x y (Quot.eqvGen_exact h)).2 fun ⟨i, s, hi, hxs⟩ => hx i s hi hxs

/-- The gluing map identifies each point of a glued circle with its mirror image on the
partner circle. -/
theorem gluingMap_param_reflect (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (i : Y.boundaryIndex) (hi : τ i ≠ i) (hτ : τ (τ i) = i) (s : stdPLCircle) :
    Y.gluingMap τ (Y.param i s) = Y.gluingMap τ (Y.param (τ i) (stdPLCircle.reflect s)) :=
  Quot.sound ⟨i, ⟨hi, hτ⟩, s, stdPLCircle.reflect s, stdPLCircle.reflectLinear_apply _, rfl, rfl⟩

/-! ### General properties of a gluing -/

/-- `IsGluingVia` is `ExtendedSurface.IsGluing` with the identification of the glued surface
made explicit. -/
theorem isGluing_iff_exists_isGluingVia (Y Z : ExtendedSurface)
    (τ : Equiv.Perm Y.boundaryIndex) : Y.IsGluing τ Z ↔ ∃ e, Y.IsGluingVia τ Z e :=
  ⟨fun ⟨h, e, he⟩ => ⟨e, h, he⟩, fun ⟨e, h, he⟩ => ⟨h, e, he⟩⟩

/-- Only an involution of the boundary circles glues. -/
theorem not_isGluingVia_of_not_involutive {Y Z : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} (hτ : ¬ Function.Involutive τ)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) : ¬ Y.IsGluingVia τ Z e :=
  fun h => hτ h.1

/-- The boundary circles of the glued surface are circles of `Y` that are not glued, different
circles coming from different ones: the glued surface has at most as many boundary circles as
`Y` has circles fixed by `τ`. -/
theorem card_boundaryIndex_le_of_isGluingVia {Y Z : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {e : Z.carrier ≃ₜ Y.GluedSpace τ}
    (h : Y.IsGluingVia τ Z e) [Finite Y.boundaryIndex] :
    Nat.card Z.boundaryIndex ≤ Nat.card {i : Y.boundaryIndex // τ i = i} := by
  obtain ⟨-, -, -, -, hb⟩ := h
  choose f hf using hb
  refine Nat.card_le_card_of_injective (fun j => (⟨f j, (hf j).1⟩ : {i // τ i = i})) ?_
  intro j j' hjj
  have h1 : f j = f j' := congrArg Subtype.val hjj
  have h2 : e (Z.param j (StdPLCircleSanity.vertex 0)) =
      e (Z.param j' (StdPLCircleSanity.vertex 0)) := by
    rw [(hf j).2, (hf j').2, h1]
  exact eq_of_param_eq Z (e.injective h2)

/-- Exchanging two of finitely many things fixes all but two of them. -/
theorem card_fixed_swap {α : Type} [Finite α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Nat.card {i : α // Equiv.swap a b i = i} + 2 = Nat.card α := by
  have := Fintype.ofFinite α
  have hs : (Finset.univ.filter fun i => Equiv.swap a b i = i) = (Equiv.swap a b).supportᶜ := by
    ext i
    simp [Equiv.Perm.mem_support]
  have h2 := (Equiv.swap a b).support.card_le_univ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, hs,
    Finset.card_compl, Equiv.Perm.card_support_swap hab] at *
  omega

/-- Gluing one pair of circles removes at least these two from the boundary. -/
theorem card_boundaryIndex_add_two_le_of_isGluingVia_swap {Y Z : ExtendedSurface}
    [Finite Y.boundaryIndex] [DecidableEq Y.boundaryIndex] {a b : Y.boundaryIndex} (hab : a ≠ b)
    {e : Z.carrier ≃ₜ Y.GluedSpace (Equiv.swap a b)} (h : Y.IsGluingVia (Equiv.swap a b) Z e) :
    Nat.card Z.boundaryIndex + 2 ≤ Nat.card Y.boundaryIndex := by
  rw [← card_fixed_swap hab]
  exact Nat.add_le_add_right (card_boundaryIndex_le_of_isGluingVia h) 2

/-- Gluing nothing gives the surface back: every extended surface is the gluing of itself along
the identity, via the gluing map. -/
theorem exists_isGluingVia_one (Y : ExtendedSurface) :
    ∃ e : Y.carrier ≃ₜ Y.GluedSpace 1, Y.IsGluingVia 1 Y e ∧ ∀ x, e x = Y.gluingMap 1 x := by
  have hrel : ∀ x y, ¬ Y.GluingRel 1 x y := fun x y ⟨i, hi, _⟩ => hi.1 rfl
  let e : Y.carrier ≃ₜ Y.GluedSpace 1 :=
    { toFun := Quot.mk _
      invFun := Quot.lift id fun x y h => absurd h (hrel x y)
      left_inv := fun x => rfl
      right_inv := fun q => by induction q using Quot.ind; rfl
      continuous_toFun := continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_id }
  have hcomp : ((⟨e.symm, e.symm.continuous⟩ : C(Y.GluedSpace 1, Y.carrier)).comp
      (Y.gluingMap 1)) = ContinuousMap.id _ := rfl
  have hH : ∀ x, realH1MapHomeomorph e.symm (realH1Map (Y.gluingMap 1) x) = x := fun x => by
    have h1 := congrArg (fun f => f x) (realH1Map_comp
      (⟨e.symm, e.symm.continuous⟩ : C(Y.GluedSpace 1, Y.carrier)) (Y.gluingMap 1))
    rw [hcomp, realH1Map_id] at h1
    exact h1.symm
  refine ⟨e, ⟨fun i => rfl, rfl, fun x y => by rw [hH, hH], fun c hc _ => ?_,
    fun j => ⟨j, rfl, fun t => rfl⟩⟩, fun x => rfl⟩
  obtain ⟨c₀, hc₀, hiso⟩ := (Shrink_h Y).2.2 c hc
  exact ⟨c₀, hc₀, hiso⟩

/-- Gluing nothing: over a labeling `l` of the surface the only labeling is `l` itself, so the
direct sum of the gluing axiom has a single summand. -/
theorem gluingLabelings_one_iff {L : Type} [LabelSet L] (Y : ExtendedSurface)
    (l : Y.boundaryIndex → L) (e : Y.carrier ≃ₜ Y.GluedSpace 1)
    (he : ∀ x, e x = Y.gluingMap 1 x) (m : Y.boundaryIndex → L) :
    (∃ m' : Y.GluingLabelings 1 ⟨Y, l⟩ e, m'.1 = m) ↔ m = l := by
  constructor
  · rintro ⟨m', rfl⟩
    exact funext fun i => m'.2.2 i i rfl fun t => he _
  · rintro rfl
    refine ⟨⟨m, fun i hi => absurd rfl hi, fun j i _ hj => ?_⟩, rfl⟩
    have h1 := (he _).symm.trans (hj (StdPLCircleSanity.vertex 0))
    have h2 := eq_of_gluingMap_eq Y 1 (fun i s hi => absurd rfl hi) h1
    exact congrArg m (eq_of_param_eq Y h2).symm

/-! ### The example: capping a hole of a sphere with holes

`capData L n` glues the disc `Q 0` into the last hole of the sphere with `n + 2` holes `Q (n + 1)`:
the surface `Y` is their disjoint union, the last circle of `Q (n + 1)` is glued to the circle of
the disc, and the result is the sphere with `n + 1` holes `Q n`. -/

open scoped Classical in
/-- The circles of the disjoint union `Q (n + 1) ⊔ Q 0`: the last circle of `Q (n + 1)`, the
circle of the disc, and the first `n + 1` circles of `Q (n + 1)`, which are all different and
become, in this order, the circles of `Q n`. -/
theorem capData_circles (L : Type) [LabelSet L] (n : ℕ) :
    ∃ ι : Fin (n + 1) → (capData L n).surface.boundaryIndex, Function.Injective ι ∧
      (∀ k, ι k ≠ (capData L n).last ∧ ι k ≠ (capData L n).cap) ∧
      (∀ i, i = (capData L n).last ∨ i = (capData L n).cap ∨ ∃ k, i = ι k) ∧
      ∀ k t, (capData L n).gluing ((Q n).param ((Q n).numbering k) t) =
        ExtendedSurface.gluingMap (capData L n).surface
          (Equiv.swap (capData L n).last (capData L n).cap)
          ((capData L n).surface.param (ι k) t) := by
  have t₀ : stdPLCircle := StdPLCircleSanity.vertex 0
  obtain ⟨hgeom, -, -⟩ := (capData L n).isDisjointUnionVia
  obtain ⟨-, -, -, -, -, -, hcirc, -, -⟩ := hgeom
  have hW : ∀ {i j : (capData L n).surface.boundaryIndex}
      {x : stdPLCircle → (Q (n + 1)).carrier ⊕ (Q 0).carrier},
      (∀ t, (capData L n).disjointUnion ((capData L n).surface.param i t) = x t) →
        (∀ t, (capData L n).disjointUnion ((capData L n).surface.param j t) = x t) → i = j :=
    fun hi hj => eq_of_param_eq _
      ((capData L n).disjointUnion.injective ((hi t₀).trans (hj t₀).symm))
  choose ι hι₁ hι₂ using (capData L n).gluing_param
  have hnum : ∀ {a b : Fin (n + 1 + 1)},
      (Q (n + 1)).param ((Q (n + 1)).numbering a) t₀ =
        (Q (n + 1)).param ((Q (n + 1)).numbering b) t₀ → a = b := fun h =>
    (Q (n + 1)).numbering.injective (eq_of_param_eq _ h)
  refine ⟨ι, fun k k' h => ?_, fun k => ⟨fun h => ?_, fun h => ?_⟩, fun i => ?_, hι₁⟩
  · have h1 := (hι₂ k t₀).symm.trans (h ▸ hι₂ k' t₀)
    exact Fin.castSucc_injective _ (hnum (Sum.inl_injective h1))
  · have h1 := (hι₂ k t₀).symm.trans (h ▸ (capData L n).disjointUnion_last t₀)
    exact (Fin.castSucc_lt_last k).ne (hnum (Sum.inl_injective h1))
  · have h1 := (hι₂ k t₀).symm.trans (h ▸ (capData L n).disjointUnion_cap t₀)
    exact Sum.inl_ne_inr h1
  · rcases hcirc i with ⟨i', hi'⟩ | ⟨i', hi'⟩
    · obtain ⟨k', rfl⟩ := (Q (n + 1)).numbering.surjective i'
      rcases k'.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
      · exact Or.inr (Or.inr ⟨k, hW hi' (hι₂ k)⟩)
      · exact Or.inl (hW hi' (capData L n).disjointUnion_last)
    · obtain ⟨k', rfl⟩ := (Q 0).numbering.surjective i'
      obtain rfl : k' = 0 := Fin.eq_zero k'
      exact Or.inr (Or.inl (hW hi' (capData L n).disjointUnion_cap))

open scoped Classical in
/-- The capping is a gluing: `Q n` is `Q (n + 1) ⊔ Q 0` glued along the exchange of the last
circle and the circle of the disc. -/
theorem isGluingVia_capData (L : Type) [LabelSet L] (n : ℕ) :
    (capData L n).surface.IsGluingVia (Equiv.swap (capData L n).last (capData L n).cap)
      (Q n).toExtendedSurface (capData L n).gluing :=
  (capData L n).isGluingVia

open scoped Classical in
/-- The labelings of the capping that restrict to a labeling `l` of `Q n`: the first `n + 1`
circles of `Q (n + 1)` carry `l`, the last circle carries any label `x`, and the circle of the
disc carries the dual label `x̂`. These are the labelings `(l, x, x̂)` of the gluing axiom. -/
theorem capData_gluingLabelings (L : Type) [LabelSet L] (n : ℕ) (l : Fin (n + 1) → L) :
    ∃ ι : Fin (n + 1) → (capData L n).surface.boundaryIndex, Function.Injective ι ∧
      (∀ k, ι k ≠ (capData L n).last ∧ ι k ≠ (capData L n).cap) ∧
      (∀ i, i = (capData L n).last ∨ i = (capData L n).cap ∨ ∃ k, i = ι k) ∧
      (∀ k t, (capData L n).gluing ((Q n).param ((Q n).numbering k) t) =
        ExtendedSurface.gluingMap (capData L n).surface
          (Equiv.swap (capData L n).last (capData L n).cap)
          ((capData L n).surface.param (ι k) t)) ∧
      ∀ m : (capData L n).surface.boundaryIndex → L,
        (∃ m' : (capData L n).surface.GluingLabelings
            (Equiv.swap (capData L n).last (capData L n).cap) ((Q n).labeled l)
            (capData L n).gluing, m'.1 = m) ↔
          m (capData L n).cap = dual (m (capData L n).last) ∧ ∀ k, m (ι k) = l k := by
  obtain ⟨ι, hinj, hne, hall, hι⟩ := capData_circles L n
  have hab : (capData L n).last ≠ (capData L n).cap := (capping_sep L n).1
  have hfix : ∀ k, Equiv.swap (capData L n).last (capData L n).cap (ι k) = ι k := fun k =>
    Equiv.swap_apply_of_ne_of_ne (hne k).1 (hne k).2
  have hlab : ∀ k, ((Q n).labeled l).label ((Q n).numbering k) = l k := fun k => by
    simp only [StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply]
  refine ⟨ι, hinj, hne, hall, hι, fun m => ⟨?_, fun ⟨hm1, hm2⟩ => ⟨⟨m, fun i hi => ?_,
    fun j i hi hj => ?_⟩, rfl⟩⟩⟩
  · rintro ⟨m', rfl⟩
    refine ⟨?_, fun k => ?_⟩
    · have h1 := m'.2.1 (capData L n).last (by rw [Equiv.swap_apply_left]; exact hab.symm)
      rwa [Equiv.swap_apply_left] at h1
    · rw [m'.2.2 ((Q n).numbering k) (ι k) (hfix k) (hι k), hlab]
  · rcases hall i with rfl | rfl | ⟨k, rfl⟩
    · rw [Equiv.swap_apply_left, hm1]
    · rw [Equiv.swap_apply_right, hm1, dual_dual]
    · exact absurd (hfix k) hi
  · rcases hall i with rfl | rfl | ⟨k, rfl⟩
    · rw [Equiv.swap_apply_left] at hi
      exact absurd hi.symm hab
    · rw [Equiv.swap_apply_right] at hi
      exact absurd hi hab
    · have h1 : (Q n).param j (StdPLCircleSanity.vertex 0) =
          (Q n).param ((Q n).numbering k) (StdPLCircleSanity.vertex 0) :=
        (capData L n).gluing.injective ((hj _).trans (hι k _).symm)
      obtain rfl : j = (Q n).numbering k := eq_of_param_eq _ h1
      rw [hm2 k, hlab]

open scoped Classical in
/-- A labeling of the capping over a labeling `l` of `Q n` is given by its label on the last
circle, and every label occurs: the labelings over `l` are in bijection with the labels. -/
theorem capData_gluingLabelings_bijective (L : Type) [LabelSet L] (n : ℕ) (l : Fin (n + 1) → L) :
    Function.Bijective fun m : (capData L n).surface.GluingLabelings
      (Equiv.swap (capData L n).last (capData L n).cap) ((Q n).labeled l)
      (capData L n).gluing => m.1 (capData L n).last := by
  obtain ⟨ι, hinj, hne, hall, -, hm⟩ := capData_gluingLabelings L n l
  have hab : (capData L n).last ≠ (capData L n).cap := (capping_sep L n).1
  refine ⟨fun m₁ m₂ h => ?_, fun x => ?_⟩
  · obtain ⟨h1, h1'⟩ := (hm m₁.1).1 ⟨m₁, rfl⟩
    obtain ⟨h2, h2'⟩ := (hm m₂.1).1 ⟨m₂, rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    rcases hall i with rfl | rfl | ⟨k, rfl⟩
    · exact h
    · rw [h1, h2]
      exact congrArg dual h
    · rw [h1', h2']
  · have hx : ∃ m' : (capData L n).surface.GluingLabelings
        (Equiv.swap (capData L n).last (capData L n).cap) ((Q n).labeled l)
        (capData L n).gluing, m'.1 = fun i => if i = (capData L n).last then x else
          if i = (capData L n).cap then dual x else
            if h : ∃ k, i = ι k then l h.choose else one := by
      refine (hm _).2 ⟨?_, fun k => ?_⟩
      · rw [if_neg hab.symm, if_pos rfl, if_pos rfl]
      · have hex : ∃ k', ι k = ι k' := ⟨k, rfl⟩
        rw [if_neg (hne k).1, if_neg (hne k).2, dif_pos hex]
        exact congrArg l (hinj hex.choose_spec).symm
    obtain ⟨m', hm'⟩ := hx
    exact ⟨m', (congrFun hm' _).trans (if_pos rfl)⟩

/-! ### The example, stated without the construction -/

/-- A gluing exists that glues two circles and keeps the others: the capping of the last hole of
the sphere with `n + 2` holes by a disc. `Y` has `n + 3` boundary circles, of which `a` and `b`
are glued, mirror image to mirror image; the glued surface `Z` has `n + 1` boundary circles,
which are the circles of `Y` that are not glued, and none of them meets the seam. -/
theorem exists_isGluingVia_capping (n : ℕ) :
    ∃ (Y Z : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (e : Z.carrier ≃ₜ Y.GluedSpace τ)
      (a b : Y.boundaryIndex), Y.IsGluingVia τ Z e ∧ a ≠ b ∧ τ a = b ∧
      (∀ i, i ≠ a → i ≠ b → τ i = i) ∧
      Nat.card Y.boundaryIndex = n + 3 ∧ Nat.card Z.boundaryIndex = n + 1 ∧
      (∀ t, Y.gluingMap τ (Y.param a t) = Y.gluingMap τ (Y.param b (stdPLCircle.reflect t))) ∧
      (∀ j t s, e (Z.param j t) ≠ Y.gluingMap τ (Y.param a s)) ∧
      ∀ i, τ i = i → ∃ j, ∀ t, e (Z.param j t) = Y.gluingMap τ (Y.param i t) := by
  classical
  let := LabelSetSanity.unitLabel
  obtain ⟨ι, -, hne, hall, hι⟩ := capData_circles Unit n
  obtain ⟨hab, hZ, -, hY, hseam, hoff⟩ := capping_sep Unit n
  refine ⟨(capData Unit n).surface, (Q n).toExtendedSurface,
    Equiv.swap (capData Unit n).last (capData Unit n).cap, (capData Unit n).gluing,
    (capData Unit n).last, (capData Unit n).cap, (capData Unit n).isGluingVia, hab,
    Equiv.swap_apply_left _ _, fun i h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2, hY, hZ,
    fun t => (hseam t).2, hoff, fun i hi => ?_⟩
  rcases hall i with rfl | rfl | ⟨k, rfl⟩
  · rw [Equiv.swap_apply_left] at hi
    exact absurd hi.symm hab
  · rw [Equiv.swap_apply_right] at hi
    exact absurd hi hab
  · exact ⟨(Q n).numbering k, hι k⟩

/-- The labelings of a gluing, in the example of the capping: for a labeling `l` of the `n + 1`
circles of the glued surface `Z`, the labelings of `Y` over it are the functions that carry `l`
on the circles `ι k` that are not glued and dual labels on the two glued circles `a` and `b`. -/
theorem exists_gluingLabelings_capping (L : Type) [LabelSet L] (n : ℕ) (l : Fin (n + 1) → L) :
    ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : LabeledExtendedSurface L)
      (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ) (a b : Y.boundaryIndex)
      (ι : Fin (n + 1) → Y.boundaryIndex),
      Y.IsGluingVia τ Z.toExtendedSurface e ∧ a ≠ b ∧ τ a = b ∧
      (∀ k, ι k ≠ a ∧ ι k ≠ b ∧ τ (ι k) = ι k) ∧
      (∀ k, ∃ j, Z.label j = l k ∧
        ∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param (ι k) t)) ∧
      ∀ m : Y.boundaryIndex → L, (∃ m' : Y.GluingLabelings τ Z e, m'.1 = m) ↔
        m b = dual (m a) ∧ ∀ k, m (ι k) = l k := by
  classical
  obtain ⟨ι, -, hne, -, hι, hm⟩ := capData_gluingLabelings L n l
  refine ⟨(capData L n).surface, Equiv.swap (capData L n).last (capData L n).cap,
    (Q n).labeled l, (capData L n).gluing, (capData L n).last, (capData L n).cap, ι,
    (capData L n).isGluingVia, (capping_sep L n).1, Equiv.swap_apply_left _ _,
    fun k => ⟨(hne k).1, (hne k).2, Equiv.swap_apply_of_ne_of_ne (hne k).1 (hne k).2⟩,
    fun k => ⟨(Q n).numbering k, ?_, hι k⟩, hm⟩
  simp only [StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply]

/-- The labelings of a gluing of one pair of circles over a fixed labeling of the glued surface
are given by the label of one of the two circles: they are in bijection with the labels, the
index set `L(C)` of the gluing axiom for a single circle `C`. -/
theorem exists_gluingLabelings_capping_bijective (L : Type) [LabelSet L] (n : ℕ)
    (l : Fin (n + 1) → L) :
    ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : LabeledExtendedSurface L)
      (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ) (a : Y.boundaryIndex),
      Y.IsGluingVia τ Z.toExtendedSurface e ∧ τ a ≠ a ∧ (∀ i, τ i ≠ i → i = a ∨ i = τ a) ∧
      (∀ k, ∃ j, Z.label j = l k) ∧
      Function.Bijective fun m : Y.GluingLabelings τ Z e => m.1 a := by
  classical
  obtain ⟨ι, -, hne, hall, -, -⟩ := capData_gluingLabelings L n l
  have hab : (capData L n).last ≠ (capData L n).cap := (capping_sep L n).1
  refine ⟨(capData L n).surface, Equiv.swap (capData L n).last (capData L n).cap,
    (Q n).labeled l, (capData L n).gluing, (capData L n).last, (capData L n).isGluingVia,
    ?_, fun i hi => ?_, fun k => ⟨(Q n).numbering k, ?_⟩,
    capData_gluingLabelings_bijective L n l⟩
  · rw [Equiv.swap_apply_left]
    exact hab.symm
  · rw [Equiv.swap_apply_left]
    rcases hall i with rfl | rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Equiv.swap_apply_of_ne_of_ne (hne k).1 (hne k).2) hi
  · simp only [StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply]

/-- The number of labelings of a gluing, in the example of the capping: over a labeling `l` of
the glued surface there are as many labelings as labels, one for each label of the glued
circle `a`. So the direct sum of the gluing axiom has one summand for each label. -/
theorem exists_card_gluingLabelings_capping (L : Type) [LabelSet L] (n : ℕ)
    (l : Fin (n + 1) → L) :
    ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : LabeledExtendedSurface L)
      (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ) (a b : Y.boundaryIndex)
      (ι : Fin (n + 1) → Y.boundaryIndex),
      Y.IsGluingVia τ Z.toExtendedSurface e ∧ a ≠ b ∧ τ a = b ∧ τ b = a ∧
      (∀ i, i = a ∨ i = b ∨ ∃ k, i = ι k) ∧ (∀ k, τ (ι k) = ι k) ∧
      (∀ k, ∃ j, Z.label j = l k ∧
        ∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param (ι k) t)) ∧
      Nat.card (Y.GluingLabelings τ Z e) = Nat.card L := by
  classical
  obtain ⟨ι, -, hne, hall, hι, -⟩ := capData_gluingLabelings L n l
  refine ⟨(capData L n).surface, Equiv.swap (capData L n).last (capData L n).cap,
    (Q n).labeled l, (capData L n).gluing, (capData L n).last, (capData L n).cap, ι,
    (capData L n).isGluingVia, (capping_sep L n).1, Equiv.swap_apply_left _ _,
    Equiv.swap_apply_right _ _, hall,
    fun k => Equiv.swap_apply_of_ne_of_ne (hne k).1 (hne k).2,
    fun k => ⟨(Q n).numbering k, ?_, hι k⟩,
    Nat.card_congr (Equiv.ofBijective _ (capData_gluingLabelings_bijective L n l))⟩
  simp only [StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply]

/-! ### What is not a gluing -/

/-- The annulus is not the disc with nothing glued: it has two boundary circles and the disc
has one. -/
theorem not_isGluingVia_one_disk_annulus
    (e : (Q 1).carrier ≃ₜ (Q 0).toExtendedSurface.GluedSpace 1) :
    ¬ (Q 0).toExtendedSurface.IsGluingVia 1 (Q 1).toExtendedSurface e := by
  intro h
  have := Finite.of_equiv _ (Q 0).numbering
  have h1 := card_boundaryIndex_le_of_isGluingVia h
  have h2 : Nat.card {i : (Q 0).boundaryIndex // (1 : Equiv.Perm (Q 0).boundaryIndex) i = i} ≤
      Nat.card (Q 0).boundaryIndex := Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [← Nat.card_congr (Q 1).numbering, Nat.card_fin] at h1
  rw [← Nat.card_congr (Q 0).numbering, Nat.card_fin] at h2
  omega

open scoped Classical in
/-- Capping a hole does not give back the sphere with `n + 2` holes: two of the `n + 3` circles
are used up, and `n + 1` are left. -/
theorem not_isGluingVia_capData_succ (L : Type) [LabelSet L] (n : ℕ)
    (e : (Q (n + 1)).carrier ≃ₜ
      (capData L n).surface.GluedSpace (Equiv.swap (capData L n).last (capData L n).cap)) :
    ¬ (capData L n).surface.IsGluingVia (Equiv.swap (capData L n).last (capData L n).cap)
      (Q (n + 1)).toExtendedSurface e := by
  intro h
  obtain ⟨hab, -, hQ, hY, -, -⟩ := capping_sep L n
  have : Finite (capData L n).surface.boundaryIndex :=
    Nat.finite_of_card_ne_zero (by rw [hY]; exact Nat.succ_ne_zero _)
  have h1 := card_boundaryIndex_add_two_le_of_isGluingVia_swap hab h
  rw [hQ, hY] at h1
  omega

end SurfaceGluingSanity

namespace DisjointUnionSanity

open ExtendedSurface StandardSurfaceConstruction ModularFunctor ModularFunctor.LabelSet
open SurfaceGluingSanity

variable {L : Type} [LabelSet L] {Y₁ Y₂ Z : LabeledExtendedSurface L}
  {e : Z.toExtendedSurface.carrier ≃ₜ
    Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}

/-- The sphere with `n + 2` holes and the disc, every circle labelled trivially, have a disjoint
union. -/
theorem exists_isDisjointUnionVia_sphere_disk (L : Type) [LabelSet L] (n : ℕ) :
    ∃ (Z : LabeledExtendedSurface L) (e : Z.toExtendedSurface.carrier ≃ₜ
      (Q (n + 1)).carrier ⊕ (Q 0).carrier),
      LabeledExtendedSurface.IsDisjointUnionVia
        ((Q (n + 1)).labeled fun _ => (one : L)) ((Q 0).labeled fun _ => one) Z e :=
  ⟨⟨(capData L n).surface, fun _ => one⟩, (capData L n).disjointUnion,
    (capData L n).isDisjointUnionVia⟩

/-- The circles of a disjoint union are, one for one, those of the first summand and those of
the second, each with its label. -/
theorem exists_circlesEquiv (h : Y₁.IsDisjointUnionVia Y₂ Z e) :
    ∃ c : Z.toExtendedSurface.boundaryIndex ≃
        Y₁.toExtendedSurface.boundaryIndex ⊕ Y₂.toExtendedSurface.boundaryIndex,
      (∀ j t, e (Z.toExtendedSurface.param j t) =
        Sum.map (Y₁.toExtendedSurface.param · t) (Y₂.toExtendedSurface.param · t) (c j)) ∧
      ∀ j, Sum.elim Y₁.label Y₂.label (c j) = Z.label j := by
  obtain ⟨⟨-, -, -, -, -, -, hb, hb₁, hb₂⟩, hl₁, hl₂⟩ := h
  have hc : ∀ j, ∃ a, ∀ t, e (Z.toExtendedSurface.param j t) =
      Sum.map (Y₁.toExtendedSurface.param · t) (Y₂.toExtendedSurface.param · t) a := fun j =>
    (hb j).elim (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) fun ⟨i, hi⟩ => ⟨.inr i, hi⟩
  choose c hc using hc
  let t₀ := StdPLCircleSanity.vertex 0
  have huniq : ∀ {a b : Y₁.toExtendedSurface.boundaryIndex ⊕ Y₂.toExtendedSurface.boundaryIndex},
      Sum.map (Y₁.toExtendedSurface.param · t₀) (Y₂.toExtendedSurface.param · t₀) a =
        Sum.map (Y₁.toExtendedSurface.param · t₀) (Y₂.toExtendedSurface.param · t₀) b → a = b := by
    rintro (a | a) (b | b) hab
    · exact congrArg _ (eq_of_param_eq _ (Sum.inl_injective hab))
    · exact absurd hab Sum.inl_ne_inr
    · exact absurd hab Sum.inr_ne_inl
    · exact congrArg _ (eq_of_param_eq _ (Sum.inr_injective hab))
  have hbij : Function.Bijective c := by
    refine ⟨fun j k hjk => eq_of_param_eq _ (e.injective
      ((hc j t₀).trans (hjk ▸ (hc k t₀).symm))), ?_⟩
    rintro (i | i)
    · obtain ⟨j, hj⟩ := hb₁ i
      exact ⟨j, huniq ((hc j t₀).symm.trans (hj t₀))⟩
    · obtain ⟨j, hj⟩ := hb₂ i
      exact ⟨j, huniq ((hc j t₀).symm.trans (hj t₀))⟩
  refine ⟨Equiv.ofBijective c hbij, hc, fun j => ?_⟩
  show Sum.elim Y₁.label Y₂.label (c j) = Z.label j
  rcases hj : c j with i | i
  · exact (hl₁ j i fun t => (hc j t).trans (by rw [hj]; rfl)).symm
  · exact (hl₂ j i fun t => (hc j t).trans (by rw [hj]; rfl)).symm

/-- The numbers of boundary circles add. -/
theorem card_boundaryIndex_eq_add (h : Y₁.IsDisjointUnionVia Y₂ Z e)
    [Finite Y₁.toExtendedSurface.boundaryIndex] [Finite Y₂.toExtendedSurface.boundaryIndex] :
    Nat.card Z.toExtendedSurface.boundaryIndex =
      Nat.card Y₁.toExtendedSurface.boundaryIndex + Nat.card Y₂.toExtendedSurface.boundaryIndex := by
  obtain ⟨c, -, -⟩ := exists_circlesEquiv h
  rw [Nat.card_congr c, Nat.card_sum]

/-- One disc is not the disjoint union of two discs, however its circle is labelled. -/
theorem not_isDisjointUnionVia_disk_disk (l₁ l₂ l : Fin 1 → L)
    (e : (Q 0).carrier ≃ₜ (Q 0).carrier ⊕ (Q 0).carrier) :
    ¬ LabeledExtendedSurface.IsDisjointUnionVia
      ((Q 0).labeled l₁) ((Q 0).labeled l₂) ((Q 0).labeled l) e := by
  intro h
  have : Finite (Q 0).boundaryIndex := Finite.of_equiv _ (Q 0).numbering
  have hc := @card_boundaryIndex_eq_add _ _ _ _ _ _ h this this
  have h1 : Nat.card (Q 0).boundaryIndex = 1 := by
    rw [← Nat.card_congr (Q 0).numbering, Nat.card_fin]
  exact absurd (hc.symm.trans h1) (by
    show Nat.card (Q 0).boundaryIndex + Nat.card (Q 0).boundaryIndex ≠ 1
    rw [h1]; decide)

/-- A circle that comes from the first summand has the label it had there. -/
theorem label_of_left (h : Y₁.IsDisjointUnionVia Y₂ Z e) (i : Y₁.toExtendedSurface.boundaryIndex) :
    ∃ j, (∀ t, e (Z.toExtendedSurface.param j t) = .inl (Y₁.toExtendedSurface.param i t)) ∧
      Z.label j = Y₁.label i := by
  obtain ⟨j, hj⟩ := h.1.2.2.2.2.2.2.2.1 i
  exact ⟨j, hj, h.2.1 j i hj⟩

/-- A circle that comes from the second summand has the label it had there. -/
theorem label_of_right (h : Y₁.IsDisjointUnionVia Y₂ Z e) (i : Y₂.toExtendedSurface.boundaryIndex) :
    ∃ j, (∀ t, e (Z.toExtendedSurface.param j t) = .inr (Y₂.toExtendedSurface.param i t)) ∧
      Z.label j = Y₂.label i := by
  obtain ⟨j, hj⟩ := h.1.2.2.2.2.2.2.2.2 i
  exact ⟨j, hj, h.2.2 j i hj⟩

/-- The labels of the summands are free: any labels on them make, with the same surfaces and
the same homeomorphism, exactly one labelling of the union. -/
theorem existsUnique_label (h : Y₁.IsDisjointUnionVia Y₂ Z e)
    (m₁ : Y₁.toExtendedSurface.boundaryIndex → L) (m₂ : Y₂.toExtendedSurface.boundaryIndex → L) :
    ∃! m : Z.toExtendedSurface.boundaryIndex → L,
      LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁.toExtendedSurface, m₁⟩
        ⟨Y₂.toExtendedSurface, m₂⟩ ⟨Z.toExtendedSurface, m⟩ e := by
  obtain ⟨c, hc, -⟩ := exists_circlesEquiv h
  let t₀ := StdPLCircleSanity.vertex 0
  refine ⟨fun j => Sum.elim m₁ m₂ (c j), ⟨h.1, fun j i hi => ?_, fun j i hi => ?_⟩, fun m hm => ?_⟩
  · have := (hc j t₀).symm.trans (hi t₀)
    show Sum.elim m₁ m₂ (c j) = m₁ i
    rcases hj : c j with k | k <;> rw [hj] at this
    · exact congrArg m₁ (eq_of_param_eq _ (Sum.inl_injective this))
    · exact absurd this Sum.inr_ne_inl
  · have := (hc j t₀).symm.trans (hi t₀)
    show Sum.elim m₁ m₂ (c j) = m₂ i
    rcases hj : c j with k | k <;> rw [hj] at this
    · exact absurd this Sum.inl_ne_inr
    · exact congrArg m₂ (eq_of_param_eq _ (Sum.inr_injective this))
  · funext j
    rcases hj : c j with k | k
    · exact (hm.2.1 j k fun t => (hc j t).trans (by rw [hj]; rfl)).trans
        rfl
    · exact (hm.2.2 j k fun t => (hc j t).trans (by rw [hj]; rfl)).trans
        rfl

/-- The summands can be interchanged, and a union can be reversed. -/
theorem isDisjointUnionVia_comm_and_reverse (h : Y₁.IsDisjointUnionVia Y₂ Z e) :
    Y₂.IsDisjointUnionVia Y₁ Z (e.trans (Homeomorph.sumComm _ _)) ∧
      Y₁.reverse.IsDisjointUnionVia Y₂.reverse Z.reverse e :=
  ⟨DijkgraafWitten.Symmetry.isDisjointUnionVia_symm L Y₁ Y₂ Z e h,
    DijkgraafWitten.Reversal.isDisjointUnionVia_reverse L Y₁ Y₂ Z e h⟩

/-- For any two labels there is a union of two nonempty surfaces, one labelled `a` and the other
`b`; a circle from the first then carries `a`, and in every labelling of the union a circle from
the second carries `b`. -/
theorem exists_isDisjointUnionVia_two_labels (L : Type) [LabelSet L] (a b : L) :
    ∃ (Y₁ Y₂ Z : LabeledExtendedSurface L) (e : Z.toExtendedSurface.carrier ≃ₜ
        Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
      (i₁ : Y₁.toExtendedSurface.boundaryIndex) (i₂ : Y₂.toExtendedSurface.boundaryIndex)
      (j₁ j₂ : Z.toExtendedSurface.boundaryIndex),
      Y₁.IsDisjointUnionVia Y₂ Z e ∧ (∀ i, Y₁.label i = a) ∧ (∀ i, Y₂.label i = b) ∧
        (∀ t, e (Z.toExtendedSurface.param j₁ t) = .inl (Y₁.toExtendedSurface.param i₁ t)) ∧
        (∀ t, e (Z.toExtendedSurface.param j₂ t) = .inr (Y₂.toExtendedSurface.param i₂ t)) ∧
        Z.label j₁ = a ∧
        ∀ m, Y₁.IsDisjointUnionVia Y₂ ⟨Z.toExtendedSurface, m⟩ e → m j₂ = b := by
  obtain ⟨m, hm, -⟩ := existsUnique_label (capData L 0).isDisjointUnionVia
    (fun _ => a) (fun _ => b)
  obtain ⟨j₁, h₁, hl₁⟩ := label_of_left hm ((Q 1).numbering 0)
  obtain ⟨j₂, h₂, -⟩ := label_of_right hm ((Q 0).numbering 0)
  exact ⟨_, _, _, _, _, _, j₁, j₂, hm, fun _ => rfl, fun _ => rfl, h₁, h₂, hl₁,
    fun m' hm' => hm'.2.2 _ _ h₂⟩

/-- The Lagrangian subspace of an annulus is not zero: its first homology is a line, and a
subspace that is maximal among the isotropic ones is then not zero. -/
theorem IsAnnulus.lagrangian_ne_bot {Y : ExtendedSurface} (h : Y.IsAnnulus) :
    Y.lagrangian ≠ ⊥ := by
  obtain ⟨c, -⟩ := h
  let i : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Y.carrier) :=
    ⟨fun x => c.symm (x, 0), c.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let p : C(Y.carrier, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun y => (c y).1, continuous_fst.comp c.continuous⟩
  have hpi : p.comp i = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => congrArg Prod.fst (c.apply_symm_apply (x, 0))
  obtain ⟨φ⟩ : Nonempty (realH1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₗ[ℝ] ℝ) :=
    AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℝ ℝ) (d := 1)
      one_ne_zero
  let x := realH1Map i (φ.symm 1)
  have hx : x ≠ 0 := fun hx0 => by
    have h1 : φ.symm (1 : ℝ) = 0 := by
      have h2 : realH1Map p (realH1Map i (φ.symm 1)) = φ.symm 1 := by
        rw [← LinearMap.comp_apply, ← realH1Map_comp, hpi, realH1Map_id, LinearMap.id_apply]
      rw [← h2]
      exact (congrArg (realH1Map p) hx0).trans (map_zero _)
    exact one_ne_zero ((φ.symm.map_eq_zero_iff).1 h1)
  intro hbot
  have hle : Submodule.span ℝ {x} ≤ Y.lagrangian := by
    refine Y.maximal_isotropic.2 (fun a ha b hb => ?_) (hbot ▸ bot_le)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp [Y.form_isAlt x]
  have hmem := hle (Submodule.mem_span_singleton_self x)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hx hmem

/-- Value: the annulus next to the empty surface is the annulus, and its Lagrangian subspace
enters the union: it is not zero. -/
theorem exists_isDisjointUnionVia_empty_lagrangian_ne_bot (L : Type) [LabelSet L] [Finite L] :
    ∃ (Y E : LabeledExtendedSurface L) (_ : IsEmpty E.toExtendedSurface.carrier)
      (e : Y.toExtendedSurface.carrier ≃ₜ
        Y.toExtendedSurface.carrier ⊕ E.toExtendedSurface.carrier),
      Y.IsDisjointUnionVia E Y e ∧ Y.toExtendedSurface.lagrangian ≠ ⊥ := by
  obtain ⟨E₀, hE, -⟩ := PreModularFunctor.exists_extendedSurface_isEmpty_carrier
  exact ⟨(Q 1).labeled fun _ => one, ⟨E₀, fun _ => one⟩, hE, (Homeomorph.sumEmpty _ _).symm,
    PreModularFunctor.isDisjointUnionVia_of_isEmpty_right _ ⟨E₀, fun _ => one⟩ _ (fun _ => rfl),
    IsAnnulus.lagrangian_ne_bot A_isAnnulus⟩

end DisjointUnionSanity

namespace GluedSpaceReverseSanity

open ExtendedSurface

/-- The homeomorphism between the glued spaces of `Y` and of `-Y` commutes with the gluing
maps: it is the identity of the surface, passed to the quotients. -/
theorem gluedSpaceReverse_gluingMap (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (x : Y.carrier) : Y.gluedSpaceReverse τ (Y.gluingMap τ x) = Y.reverse.gluingMap τ x :=
  rfl

/-- Its inverse commutes with the gluing maps as well. -/
theorem gluedSpaceReverse_symm_gluingMap (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (x : Y.carrier) :
    (Y.gluedSpaceReverse τ).symm (Y.reverse.gluingMap τ x) = Y.gluingMap τ x :=
  rfl

/-- It is the only map of the glued spaces that commutes with the gluing maps. -/
theorem eq_gluedSpaceReverse_of_gluingMap (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (f : Y.GluedSpace τ → Y.reverse.GluedSpace τ)
    (hf : ∀ x, f (Y.gluingMap τ x) = Y.reverse.gluingMap τ x) : f = Y.gluedSpaceReverse τ :=
  funext fun q => by
    induction q using Quot.ind
    exact hf _

/-- Reversing the surface does not change which points are glued together. -/
theorem reverse_gluingMap_eq_iff (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (x y : Y.carrier) :
    Y.reverse.gluingMap τ x = Y.reverse.gluingMap τ y ↔ Y.gluingMap τ x = Y.gluingMap τ y :=
  ⟨fun h => (Y.gluedSpaceReverse τ).injective h,
    fun h => congrArg (Y.gluedSpaceReverse τ) h⟩

end GluedSpaceReverseSanity

namespace ExtendedSurfaceReverseSanity

open ExtendedSurface StandardSurfaceConstruction Set

/-! ### The values of the reversed surface -/

/-- The boundary circles of the reversed surface are those of the surface, run backwards. -/
theorem reverse_param (Y : ExtendedSurface) (i : Y.boundaryIndex) (t : stdPLCircle) :
    Y.reverse.param i t = Y.param i (stdPLCircle.reflect t) :=
  rfl

/-- The orientation of the reversed surface is the opposite one. -/
theorem reverse_orientation_toFun (Y : ExtendedSurface)
    (v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)) :
    Y.reverse.orientation.toFun v = -Y.orientation.toFun v :=
  rfl

/-- The intersection form of the reversed surface is the negative of the form. -/
theorem reverse_form (Y : ExtendedSurface) (x y : realH1 Y.carrier) :
    Y.reverse.form x y = -Y.form x y :=
  rfl

/-- The reversed surface keeps the Lagrangian subspace. -/
theorem reverse_lagrangian (Y : ExtendedSurface) : Y.reverse.lagrangian = Y.lagrangian :=
  rfl

/-- Reversing twice gives back the boundary circles with their direction. -/
theorem reverse_reverse_param (Y : ExtendedSurface) (i : Y.boundaryIndex) (t : stdPLCircle) :
    Y.reverse.reverse.param i t = Y.param i t :=
  congrArg (Y.param i) (stdPLCircle.reflect_reflect t)

/-- Reversing twice gives back the orientation. -/
theorem reverse_reverse_orientation_toFun (Y : ExtendedSurface)
    (v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)) :
    Y.reverse.reverse.orientation.toFun v = Y.orientation.toFun v :=
  neg_neg _

/-- Reversing twice gives back the intersection form. -/
theorem reverse_reverse_form (Y : ExtendedSurface) : Y.reverse.reverse.form = Y.form :=
  neg_neg Y.form

/-- A chart that is positive for a surface is not positive for the reversed surface. -/
theorem not_isPositiveChart_reverse {Y : ExtendedSurface} {c : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c) : ¬ Y.reverse.IsPositiveChart c := by
  rintro ⟨v', hv', hc'⟩
  obtain ⟨v, hv, hc⟩ := h
  have hvv : v' = v := by
    funext k
    have h1 := (hc' ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩).symm.trans
      (hc ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩)
    simpa [Pi.single_apply, ite_smul] using h1
  rw [hvv, reverse_orientation_toFun, hv] at hv'
  norm_num at hv'

/-! ### Examples -/

/-- A surface with a positive chart exists, and that chart is not positive for the reversed
surface: the standard disc. -/
theorem exists_isPositiveChart_not_reverse :
    ∃ (Y : ExtendedSurface) (c : C(stdPLTriangle, Y.carrier)),
      Y.IsPositiveChart c ∧ ¬ Y.reverse.IsPositiveChart c := by
  have hG := (KnGood_h (0 + 1) (Nat.succ_pos 0)).1
  obtain ⟨c, hc, -⟩ := (TameEx_h _ _ (Kn (0 + 1)) _ (family 0).real hG).2 univ isOpen_univ
    ⟨(Q 0).param ((Q 0).numbering 0) (StdPLCircleSanity.vertex 0), mem_univ _⟩
  obtain ⟨c₀, hc₀, -⟩ := (Shrink_h (Q 0).toExtendedSurface).2.2 c hc
  exact ⟨(Q 0).toExtendedSurface, c₀, hc₀, not_isPositiveChart_reverse hc₀⟩

/-- A boundary circle exists on which the reversed parametrisation differs from the
parametrisation: the circle of the standard disc, at the second vertex. -/
theorem exists_reverse_param_ne :
    ∃ (Y : ExtendedSurface) (i : Y.boundaryIndex) (t : stdPLCircle),
      Y.reverse.param i t ≠ Y.param i t := by
  refine ⟨(Q 0).toExtendedSurface, (Q 0).numbering 0, StdPLCircleSanity.vertex 1, fun h => ?_⟩
  have h1 := (Q 0).param_injective _ h
  rw [StdPLCircleReflectSanity.reflect_vertex_one] at h1
  exact absurd (StdPLCircleSanity.vertex_injective h1) (by decide)

/-- The marked points of the boundary circles, the images of the first vertex, stay where they
are. -/
theorem reverse_param_of_apply_zero_eq_one (Y : ExtendedSurface) (i : Y.boundaryIndex)
    {t : stdPLCircle} (ht : (t : Fin (2 + 1) →₀ ℝ) 0 = 1) :
    Y.reverse.param i t = Y.param i t := by
  obtain ⟨h0, h1, -⟩ := (StdPLCircleSanity.exists_coe_eq_iff t).1 ⟨t, rfl⟩
  refine congrArg (Y.param i) ((StdPLCircleReflectSanity.reflect_eq_self_iff t).2 ?_)
  have := h0 1
  have := h0 2
  linarith

/-- There is a disc whose marked point stays where it is when the disc is reversed. -/
theorem exists_isDisk_reverse_param_eq :
    ∃ Y : ExtendedSurface, Y.IsDisk ∧ ∀ (i : Y.boundaryIndex) (t : stdPLCircle),
      (t : Fin (2 + 1) →₀ ℝ) 0 = 1 → Y.reverse.param i t = Y.param i t :=
  ⟨(Q 0).toExtendedSurface, D_isDisk, fun i _ => reverse_param_of_apply_zero_eq_one _ i⟩

end ExtendedSurfaceReverseSanity

namespace LabeledExtendedSurfaceHomSanity

open ExtendedSurface StandardSurfaceConstruction

/-- Labels obstruct morphisms: on the standard disk two different labels of the single circle
give labelled surfaces with no morphism between them, although the extended surfaces are equal. -/
theorem exists_isDisk_isEmpty_hom (L : Type) [ModularFunctor.LabelSet L] (a b : L) (h : a ≠ b) :
    ∃ Y : ExtendedSurface, Y.IsDisk ∧
      IsEmpty (LabeledExtendedSurface.Hom (⟨Y, fun _ => a⟩ : LabeledExtendedSurface L)
        ⟨Y, fun _ => b⟩) :=
  ⟨_, D_isDisk, ⟨fun f => by
    obtain ⟨g, -, hg⟩ := f.exists_preservesLabels
    obtain ⟨j, -, hj⟩ := hg ((Q 0).numbering 0)
    exact h hj.symm⟩⟩

/-- A morphism of labelled surfaces carries each label of the source to some circle of the
target, so every label occurring on the source occurs on the target. -/
theorem exists_label_eq_of_hom (L : Type) [ModularFunctor.LabelSet L]
    (Y₁ Y₂ : LabeledExtendedSurface L) (f : Y₁.Hom Y₂) (i : Y₁.toExtendedSurface.boundaryIndex) :
    ∃ j, Y₂.label j = Y₁.label i :=
  let ⟨_, _, hg⟩ := f.exists_preservesLabels
  let ⟨j, _, hj⟩ := hg i
  ⟨j, hj⟩

end LabeledExtendedSurfaceHomSanity

namespace LabeledExtendedSurfaceHomSanity

open ExtendedSurface

/-- The identity is a morphism of every labelled extended surface to itself, so labels are the
only obstruction on equal surfaces. -/
theorem exists_hom_self {L : Type} [ModularFunctor.LabelSet L] (Y : LabeledExtendedSurface L) :
    ∃ g : Y.Hom Y, g.toExtendedMorphism = ExtendedMorphism.id Y.toExtendedSurface :=
  ⟨⟨ExtendedMorphism.id _, Homeo.refl _, rfl, fun i => ⟨i, fun _ => rfl, rfl⟩⟩, rfl⟩

end LabeledExtendedSurfaceHomSanity

namespace MapLinearEquivSanity

open Geometry

/-- The transported complex has exactly the images of the faces as its faces, and transporting
along the identity changes nothing. -/
theorem mapLinearEquiv_faces {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : SimplicialComplex ℝ E) (L : E ≃ₗ[ℝ] E) (s : Finset E) :
    (s.map L.toEquiv.toEmbedding ∈ (T.mapLinearEquiv L).faces ↔ s ∈ T.faces) ∧
      (s ∈ (T.mapLinearEquiv (LinearEquiv.refl ℝ E)).faces ↔ s ∈ T.faces) := by
  refine ⟨⟨?_, fun h => ⟨s, h, rfl⟩⟩, ⟨?_, fun h => ⟨s, h, Finset.map_refl.symm⟩⟩⟩
  · rintro ⟨t, ht, hts⟩
    rwa [Finset.map_injective _ hts]
  · rintro ⟨t, ht, rfl⟩
    have h : t.map (LinearEquiv.refl ℝ E).toEquiv.toEmbedding = t := Finset.map_refl
    rwa [h]

end MapLinearEquivSanity

namespace PreModularFunctorSanity

open ExtendedSurface ModularFunctor ModularFunctor.LabelSet
open StandardSurfaceConstruction (Q D_isDisk)

/-- Example: for every `d` a pre-modular functor gives `d` dimensions to every labelled
surface. -/
theorem exists_preModularFunctor_finrank (L : Type) [LabelSet L] [Finite L] (d : ℕ) :
    ∃ V : PreModularFunctor L, ∀ Y, Module.finrank ℂ (V.space Y) = d :=
  ⟨PreModularFunctor.const L (ModuleCat.of ℂ (Fin d → ℂ)), fun _ => Module.finrank_fin_fun ℂ⟩

/-- Example: the gauge theory of `ℤ/n`, `n > 1`, is a pre-modular functor with a line for one
labelled disc and zero for another. -/
theorem exists_preModularFunctor_disc_values (n : ℕ) [NeZero n] (hn : 1 < n) :
    ∃ (V : PreModularFunctor (DijkgraafWitten.Lab n))
      (Y Y' : LabeledExtendedSurface (DijkgraafWitten.Lab n)),
      Module.finrank ℂ (V.space Y) = 1 ∧ Module.finrank ℂ (V.space Y') = 0 := by
  have : Fact (1 < n) := ⟨hn⟩
  obtain ⟨a, ha⟩ := exists_ne (one : DijkgraafWitten.Lab n)
  exact ⟨DijkgraafWitten.dwPre n, (Q 0).labeled fun _ => one, (Q 0).labeled fun _ => a,
    (DijkgraafWitten.dwDisk n _ D_isDisk ((Q 0).numbering 0)).1 rfl,
    (DijkgraafWitten.dwDisk n _ D_isDisk ((Q 0).numbering 0)).2 ha⟩

/-- A morphism equal to the identity as an extended morphism fixes every vector, and so a
morphism whose square is the identity acts by an involution. -/
theorem preModularFunctor_map_map {L : Type} [LabelSet L] [Finite L] (V : PreModularFunctor L)
    {Y : LabeledExtendedSurface L} (f h : Y.Hom Y)
    (hf : h.toExtendedMorphism = f.toExtendedMorphism.comp f.toExtendedMorphism)
    (hh : h.toExtendedMorphism = ExtendedMorphism.id _) (x : V.space Y) :
    V.map f (V.map f x) = x :=
  ((DFunLike.congr_fun (V.map_comp f f h hf) x).symm).trans (DFunLike.congr_fun (V.map_id h hh) x)

/-- Non-example: no pre-modular functor has only infinite-dimensional spaces. -/
theorem not_exists_preModularFunctor_infinite (L : Type) [LabelSet L] [Finite L] :
    ¬ ∃ V : PreModularFunctor L, ∀ Y, ¬ FiniteDimensional ℂ (V.space Y) :=
  fun ⟨V, h⟩ => h _ (V.finiteDimensional ((Q 0).labeled fun _ => one))

/-- Non-example: no pre-modular functor of lines acts on the endomorphisms by `2 ^ |w|`, for `w`
the framing: the factor of a composite has to be the product of the factors. -/
theorem not_exists_preModularFunctor_abs_framing (L : Type) [LabelSet L] [Finite L] :
    ¬ ∃ V : PreModularFunctor L, (∀ Y, Module.finrank ℂ (V.space Y) = 1) ∧
      ∀ Y (f : Y.Hom Y) (x : V.space Y),
        V.map f x = (2 : ℂ) ^ f.toExtendedMorphism.framing.natAbs • x := by
  rintro ⟨V, h1, hV⟩
  obtain ⟨E, hE, hb⟩ := PreModularFunctor.exists_labeledExtendedSurface_isEmpty_carrier L
  have := PreModularFunctor.subsingleton_realH1_of_isEmpty E.toExtendedSurface.carrier
  let f := PreModularFunctor.shift E 1
  let g := PreModularFunctor.shift E (-1)
  let h : E.Hom E := ⟨g.toExtendedMorphism.comp f.toExtendedMorphism,
    ⟨Quot.out _, Quot.out_eq _, fun i => (hb.false i).elim⟩⟩
  have : Nontrivial (V.space E) := Module.nontrivial_of_finrank_eq_succ (h1 E)
  obtain ⟨x, hx⟩ := exists_ne (0 : V.space E)
  have hc := DFunLike.congr_fun (V.map_comp f g h rfl) x
  rw [LinearEquiv.trans_apply, hV, hV, hV, smul_smul] at hc
  have h0 : h.toExtendedMorphism.framing = 0 := by
    simp [h, f, g, ExtendedMorphism.comp, PreModularFunctor.wallIndex_eq_zero_of_subsingleton,
      PreModularFunctor.shift_framing]
  rw [h0] at hc
  have hc2 := smul_left_injective ℂ hx hc
  norm_num [f, g, PreModularFunctor.shift_framing] at hc2

/-- The class of a composite is the composite of any two homeomorphisms in the classes: the
representatives that `MappingClass.trans` picks do not matter. -/
theorem mappingClass_trans_mk {Y₁ Y₂ Y₃ : ExtendedSurface} (f : Homeo Y₁ Y₂) (g : Homeo Y₂ Y₃) :
    MappingClass.trans (Quot.mk _ f) (Quot.mk _ g) = Quot.mk _ (f.trans g) :=
  StandardSurfaceConstruction.isotopyLaws.2.2.2 _ _ _ f g

/-- The law of composition for any homeomorphisms `φ` and `ψ` in the classes of two morphisms:
the map of the composite is that of `ψ ∘ φ` with the sum of the weights and Wall's index of the
three Lagrangian subspaces, carried into the last surface. -/
theorem preModularFunctor_map_trans {L : Type} [LabelSet L] [Finite L] (V : PreModularFunctor L)
    {Y₁ Y₂ Y₃ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) (g : Y₂.Hom Y₃) (h : Y₁.Hom Y₃)
    (φ : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface)
    (ψ : Homeo Y₂.toExtendedSurface Y₃.toExtendedSurface)
    (hφ : f.toExtendedMorphism.mappingClass = Quot.mk _ φ)
    (hψ : g.toExtendedMorphism.mappingClass = Quot.mk _ ψ)
    (hh : h.toExtendedMorphism.mappingClass = Quot.mk _ (φ.trans ψ))
    (hw : h.toExtendedMorphism.framing =
      g.toExtendedMorphism.framing + f.toExtendedMorphism.framing +
        Y₃.toExtendedSurface.form.wallIndex
          (Y₁.toExtendedSurface.lagrangian.map (realH1MapHomeomorph (φ.trans ψ).toHomeomorph))
          (Y₂.toExtendedSurface.lagrangian.map (realH1MapHomeomorph ψ.toHomeomorph))
          Y₃.toExtendedSurface.lagrangian) :
    V.map h = (V.map f).trans (V.map g) := by
  refine V.map_comp f g h ?_
  have e : f.toExtendedMorphism.mappingClass.trans g.toExtendedMorphism.mappingClass =
      Quot.mk _ (φ.trans ψ) := by
    rw [hφ, hψ, mappingClass_trans_mk]
  have key : ∀ k : ExtendedMorphism Y₁.toExtendedSurface Y₃.toExtendedSurface,
      k = ⟨k.mappingClass, k.framing⟩ := fun _ => rfl
  rw [key h.toExtendedMorphism, hh, hw, ExtendedMorphism.comp, e, hψ]
  rfl

open LagrangianTorusModel

/-- The line of `a μ + b λ` on the torus is a Lagrangian subspace. -/
private theorem maximal_torusLine {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    Maximal (fun V : Submodule ℝ (realH1 torus2) => ∀ x ∈ V, ∀ y ∈ V, torusH1Form x y = 0)
      (torusLine a b) := by
  refine ⟨fun x hx y hy => ?_, fun V hV hle v hv => ?_⟩
  · rw [← orthogonal_torusLine h] at hy
    exact LinearMap.BilinForm.mem_orthogonal_iff.1 hy x hx
  · rw [← orthogonal_torusLine h]
    exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => hV n (hle hn) v hv

open scoped Classical in
/-- The torus with the line of `a μ + b λ`. -/
@[reducible] noncomputable def torusWith (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : ExtendedSurface :=
  { IntersectionPairingSanity.torusExtended with
    lagrangian := torusLine a b
    maximal_isotropic := maximal_torusLine h }

/-- The identity of the torus, for two lines. -/
noncomputable def torusId {a b c d : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h' : c ≠ 0 ∨ d ≠ 0) :
    Homeo (torusWith a b h) (torusWith c d h') where
  toHomeomorph := Homeomorph.refl torus2
  map_param i := i.elim
  isOrientationPreserving := (Homeo.refl (torusWith a b h)).isOrientationPreserving
  map_form := (Homeo.refl (torusWith a b h)).map_form

/-- The weights of a composite on the torus: from the line of `μ` to that of `λ` and on to that of
`μ + λ`, two identities of weight `0` compose to the identity of weight `1`. -/
theorem exists_preModularFunctor_map_torus (L : Type) [LabelSet L] [Finite L] :
    ∃ (Y₁ Y₂ Y₃ : LabeledExtendedSurface L) (f : Y₁.Hom Y₂) (g : Y₂.Hom Y₃) (h : Y₁.Hom Y₃),
      f.toExtendedMorphism.framing = 0 ∧ g.toExtendedMorphism.framing = 0 ∧
      h.toExtendedMorphism.framing = 1 ∧
      ∀ V : PreModularFunctor L, V.map h = (V.map f).trans (V.map g) := by
  have h₁ : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := Or.inl one_ne_zero
  have h₂ : (0 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 := Or.inr one_ne_zero
  have h₃ : (1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 := Or.inl one_ne_zero
  refine ⟨⟨torusWith 1 0 h₁, Empty.elim⟩, ⟨torusWith 0 1 h₂, Empty.elim⟩,
    ⟨torusWith 1 1 h₃, Empty.elim⟩, ⟨⟨Quot.mk _ (torusId h₁ h₂), 0⟩, torusId h₁ h₂, rfl, Empty.rec⟩,
    ⟨⟨Quot.mk _ (torusId h₂ h₃), 0⟩, torusId h₂ h₃, rfl, Empty.rec⟩,
    ⟨⟨Quot.mk _ ((torusId h₁ h₂).trans (torusId h₂ h₃)), 1⟩, (torusId h₁ h₂).trans (torusId h₂ h₃),
      rfl, Empty.rec⟩, rfl, rfl, rfl, fun V => ?_⟩
  refine preModularFunctor_map_trans V _ _ _ (torusId h₁ h₂) (torusId h₂ h₃) rfl rfl rfl ?_
  show (1 : ℤ) = 0 + 0 + torusH1Form.wallIndex
    ((torusLine 1 0).map (realH1MapHomeomorph (Homeomorph.refl torus2)))
    ((torusLine 0 1).map (realH1MapHomeomorph (Homeomorph.refl torus2))) (torusLine 1 1)
  rw [realH1MapHomeomorph_refl, Submodule.map_id, Submodule.map_id,
    wallIndex_torusLine]
  norm_num

/-- The weight matters: a morphism with the class of the identity and weight `1` need not act by
the identity.  The functor that twists by the weight has one that doubles every vector. -/
theorem exists_preModularFunctor_map_ne_refl (L : Type) [LabelSet L] [Finite L] :
    ∃ (V : PreModularFunctor L) (Y : LabeledExtendedSurface L) (f : Y.Hom Y),
      f.toExtendedMorphism.mappingClass = Quot.mk _ (Homeo.refl _) ∧
      f.toExtendedMorphism.framing = 1 ∧ V.map f ≠ LinearEquiv.refl ℂ _ := by
  obtain ⟨E, hE, -⟩ := PreModularFunctor.exists_labeledExtendedSurface_isEmpty_carrier L
  refine ⟨PreModularFunctor.framingTwist L (Units.mk0 2 two_ne_zero), E,
    PreModularFunctor.shift E 1, rfl, rfl, fun h => ?_⟩
  rw [PreModularFunctor.framingTwist_map_of_isEmpty] at h
  have h1 : ((Units.mk0 (2 : ℂ) two_ne_zero ^ (1 : ℤ) : ℂˣ) : ℂ) * 1 = 1 :=
    DFunLike.congr_fun h (1 : ℂ)
  norm_num at h1

end PreModularFunctorSanity

namespace LabeledExtendedSurfaceSanity

open ExtendedSurface StandardSurfaceConstruction ModularFunctor ModularFunctor.LabelSet

/-- The extended disc takes every label. -/
theorem exists_isDisk_label (L : Type) [LabelSet L] (a : L) :
    ∃ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsDisk ∧ ∀ i, Y.label i = a :=
  ⟨⟨_, fun _ => a⟩, D_isDisk, fun _ => rfl⟩

/-- A closed labelled surface is the same as its extended surface: only one labelling is empty. -/
theorem eq_of_isEmpty_boundaryIndex {L : Type} [LabelSet L] (A B : LabeledExtendedSurface L)
    (h : A.toExtendedSurface = B.toExtendedSurface) [IsEmpty A.toExtendedSurface.boundaryIndex] :
    A = B := by
  obtain ⟨Y, l⟩ := A
  obtain ⟨Z, l'⟩ := B
  subst h
  exact congrArg _ (funext fun i => isEmptyElim i)

/-- Reversing a disc with a label that is not its own dual changes the label to the dual one. -/
theorem exists_isDisk_reverse_label (L : Type) [LabelSet L] (a : L) (h : dual a ≠ a) :
    ∃ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsDisk ∧ (∀ i, Y.label i = a) ∧
      ∀ i, Y.reverse.label i ≠ a :=
  ⟨⟨_, fun _ => a⟩, D_isDisk, fun _ => rfl, fun _ => h⟩

/-- Reversing twice gives every label back. -/
theorem reverse_reverse_label {L : Type} [LabelSet L] (Y : LabeledExtendedSurface L)
    (i : Y.toExtendedSurface.boundaryIndex) : Y.reverse.reverse.label i = Y.label i :=
  dual_dual _

end LabeledExtendedSurfaceSanity

namespace MapLinearEquivSanity

open Geometry

/-- The polyhedron of the transported complex is the image of the polyhedron. -/
theorem mapLinearEquiv_space {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : SimplicialComplex ℝ E) (L : E ≃ₗ[ℝ] E) :
    (T.mapLinearEquiv L).space = L '' T.space := by
  ext x
  rw [SimplicialComplex.mem_space_mapLinearEquiv]
  exact ⟨fun h => ⟨_, h, L.apply_symm_apply x⟩,
    fun ⟨y, hy, hxy⟩ => by rwa [← hxy, L.symm_apply_apply]⟩

/-- The complex with the one vertex `1` of the line, doubled, has the vertex `2`. -/
theorem mapLinearEquiv_two_mem_faces (T : SimplicialComplex ℝ ℝ) (h : {1} ∈ T.faces) :
    ({2} : Finset ℝ) ∈ (T.mapLinearEquiv
      (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) two_ne_zero))).faces :=
  ⟨{1}, h, by simp [LinearEquiv.smulOfUnit]⟩

end MapLinearEquivSanity

namespace GluedSpaceReverseSanity

open ExtendedSurface

/-- The homeomorphism takes the image of each boundary circle of `Y` to the image of the same
circle of `-Y`, run backwards. -/
theorem gluedSpaceReverse_param (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (i : Y.boundaryIndex) (t : stdPLCircle) :
    Y.gluedSpaceReverse τ (Y.gluingMap τ (Y.param i t)) =
      Y.reverse.gluingMap τ (Y.reverse.param i (stdPLCircle.reflect t)) := by
  show Y.reverse.gluingMap τ (Y.param i t) = _
  rw [ExtendedSurfaceReverseSanity.reverse_param, stdPLCircle.reflect_reflect]

end GluedSpaceReverseSanity

namespace ModularFunctorExampleSanity

open ExtendedSurface ModularFunctor ModularFunctor.LabelSet
open StandardSurfaceConstruction (Q D_isDisk)

/-- The underlying functor of a real modular functor: the gauge theory of `ℤ/n`, with `n * n`
labels, is a pre-modular functor that satisfies the disjoint union axiom, the gluing axiom and
the axioms for the empty surface, the disk and the annulus. -/
theorem exists_preModularFunctor_axioms (n : ℕ) [NeZero n] :
    ∃ V : PreModularFunctor (DijkgraafWitten.Lab n), Nonempty V.DisjointUnionAxiom ∧
      Nonempty V.GluingAxiom ∧ V.EmptySurfaceAxiom ∧ V.DiskAxiom ∧ V.AnnulusAxiom :=
  ⟨DijkgraafWitten.dwPre n,
    ⟨⟨fun e he => DijkgraafWitten.dwDuIso n e he, DijkgraafWitten.dwDuIso_naturality n,
      DijkgraafWitten.dwDuIso_assoc n⟩⟩,
    ⟨⟨fun e he => DijkgraafWitten.dwGlIso n e he, DijkgraafWitten.dwGlIso_naturality n,
      DijkgraafWitten.dwGlIso_assoc n⟩⟩,
    DijkgraafWitten.dwEmptySurface n, DijkgraafWitten.dwDisk n, DijkgraafWitten.dwAnnulus n⟩

/-- The functor alone asks no normalisation: the zero functor is one, and it is the empty surface
axiom that rejects it. -/
theorem exists_preModularFunctor_not_emptySurfaceAxiom (L : Type) [LabelSet L] [Finite L] :
    ∃ V : PreModularFunctor L, (∀ Y, Subsingleton (V.space Y)) ∧ ¬ V.EmptySurfaceAxiom := by
  refine ⟨PreModularFunctor.const L (ModuleCat.of ℂ (Fin 0 → ℂ)),
    fun _ => inferInstanceAs (Subsingleton (Fin 0 → ℂ)), fun h => ?_⟩
  obtain ⟨E, hE, -⟩ := PreModularFunctor.exists_labeledExtendedSurface_isEmpty_carrier L
  exact zero_ne_one ((Module.finrank_fin_fun ℂ (n := 0)).symm.trans (h E hE))

/-- On a disjoint union the spaces multiply: in the gauge theory of `ℤ/n` every surface that is
the disjoint union of `Y₁` and `Y₂` has the space `V(Y₁) ⊗ V(Y₂)`, of the product dimension. -/
theorem dwPre_finrank_of_isDisjointUnionVia (n : ℕ) [NeZero n]
    {Y₁ Y₂ Z : LabeledExtendedSurface (DijkgraafWitten.Lab n)}
    {e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}
    (h : Y₁.IsDisjointUnionVia Y₂ Z e) :
    Module.finrank ℂ ((DijkgraafWitten.dwPre n).space Z) =
      Module.finrank ℂ ((DijkgraafWitten.dwPre n).space Y₁) *
        Module.finrank ℂ ((DijkgraafWitten.dwPre n).space Y₂) := by
  rw [(DijkgraafWitten.dwDuIso n e h).finrank_eq, Module.finrank_tensorProduct]

/-- The trivially labelled standard disc carries a line in the gauge theory. -/
theorem dwPre_finrank_standardDisk (n : ℕ) [NeZero n] :
    Module.finrank ℂ ((DijkgraafWitten.dwPre n).space
      ((Q 0).labeled fun _ => one)) = 1 :=
  (DijkgraafWitten.dwDisk n ((Q 0).labeled fun _ => (one : DijkgraafWitten.Lab n)) D_isDisk
    ((Q 0).numbering 0)).1 rfl

/-- The trivially labelled standard annulus carries a line in the gauge theory. -/
theorem dwPre_finrank_standardAnnulus (n : ℕ) [NeZero n] :
    Module.finrank ℂ ((DijkgraafWitten.dwPre n).space
      ((Q (0 + 1)).labeled fun _ => (one : DijkgraafWitten.Lab n))) = 1 := by
  refine (DijkgraafWitten.dwAnnulus n ((Q (0 + 1)).labeled fun _ => (one : DijkgraafWitten.Lab n))
    StandardSurfaceConstruction.A_isAnnulus ((Q (0 + 1)).numbering 0) ((Q (0 + 1)).numbering 1)
    ?_).1 ?_
  · exact (Q (0 + 1)).numbering.injective.ne (by decide)
  · exact dual_one.symm

/-- The sphere with two holes next to the disc, all labels trivial, in the gauge theory: the
union exists and carries a line. -/
theorem exists_isDisjointUnionVia_dwPre_line (n : ℕ) [NeZero n] :
    ∃ (Y₁ Y₂ Z : LabeledExtendedSurface (DijkgraafWitten.Lab n))
      (e : Z.toExtendedSurface.carrier ≃ₜ
        Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier),
      Y₁.IsDisjointUnionVia Y₂ Z e ∧ Y₁.toExtendedSurface.IsAnnulus ∧
      Y₂.toExtendedSurface.IsDisk ∧
      Module.finrank ℂ ((DijkgraafWitten.dwPre n).space Z) = 1 :=
  let ⟨Z, e, h⟩ := DisjointUnionSanity.exists_isDisjointUnionVia_sphere_disk
    (DijkgraafWitten.Lab n) 0
  ⟨(Q (0 + 1)).labeled fun _ => (one : DijkgraafWitten.Lab n),
    (Q 0).labeled fun _ => (one : DijkgraafWitten.Lab n), Z, e, h,
    StandardSurfaceConstruction.A_isAnnulus, D_isDisk, by
      rw [dwPre_finrank_of_isDisjointUnionVia n h]
      exact (congrArg₂ (· * ·) (dwPre_finrank_standardAnnulus n)
        (dwPre_finrank_standardDisk n)).trans (one_mul 1)⟩

/-- The pairing `V(Y, l) ⊗ V(−Y, l̂) → ℂ` of a modular functor with at least two labels: in the
gauge theory of `ℤ/2`, with four labels, every surface is perfectly paired with its reversal. -/
theorem exists_pairing_reverse_of_two_labels :
    ∃ (V : PreModularFunctor (DijkgraafWitten.Lab 2))
      (P : ∀ Y, V.space Y →ₗ[ℂ] V.space Y.reverse →ₗ[ℂ] ℂ),
      2 ≤ Nat.card (DijkgraafWitten.Lab 2) ∧ (∀ Y, Function.Bijective (P Y)) ∧
      (∀ Y : LabeledExtendedSurface (DijkgraafWitten.Lab 2),
        Module.finrank ℂ (V.space Y.reverse) = Module.finrank ℂ (V.space Y)) ∧
      ∃ Y, Module.finrank ℂ (V.space Y) = 1 := by
  refine ⟨DijkgraafWitten.dwPre 2, DijkgraafWitten.dwPairing 2, ?_,
    DijkgraafWitten.dwPairing_bijective 2, fun Y => ?_,
    ⟨_, (DijkgraafWitten.dwDisk 2 ((Q 0).labeled fun _ => one) D_isDisk
      ((Q 0).numbering 0)).1 rfl⟩⟩
  · show 2 ≤ Nat.card (ZMod 2 × ZMod 2)
    simp
  · rw [(LinearEquiv.ofBijective _ (DijkgraafWitten.dwPairing_bijective 2 Y)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm

/-- The scalars and the pairings of the gauge theory are a duality in the sense of the axiom,
for its isomorphisms of disjoint unions and of gluings. -/
theorem exists_dualityAxiom_of_two_labels :
    ∃ (V : PreModularFunctor (DijkgraafWitten.Lab 2)) (du : V.DisjointUnionAxiom)
      (gl : V.GluingAxiom), Nonempty (V.DualityAxiom du gl) :=
  ⟨DijkgraafWitten.dwPre 2,
    ⟨fun e he => DijkgraafWitten.dwDuIso 2 e he, DijkgraafWitten.dwDuIso_naturality 2,
      DijkgraafWitten.dwDuIso_assoc 2⟩,
    ⟨fun e he => DijkgraafWitten.dwGlIso 2 e he, DijkgraafWitten.dwGlIso_naturality 2,
      DijkgraafWitten.dwGlIso_assoc 2⟩,
    ⟨⟨DijkgraafWitten.dwS 2, DijkgraafWitten.dwPairing 2,
      DijkgraafWitten.dwPairing_bijective 2, DijkgraafWitten.dwPairing_reverse 2,
      DijkgraafWitten.dwPairing_map 2, DijkgraafWitten.dwPairing_disjointUnion 2,
      DijkgraafWitten.dwPairing_gluing 2⟩⟩⟩

end ModularFunctorExampleSanity

namespace GluedSpaceReverseSanity

open ExtendedSurface
open StandardSurfaceConstruction (Q D_isDisk)

/-- Where nothing is glued, the gluing map of a surface is a bijection. -/
theorem gluingMap_one_bijective (Y : ExtendedSurface) :
    Function.Bijective (Y.gluingMap 1) := by
  refine ⟨fun x y h => ?_, Quot.mk_surjective⟩
  have h' := (Quot.eqvGen_exact h)
  clear h
  induction h' with
  | rel _ _ hr => obtain ⟨i, hi, -⟩ := hr; exact absurd rfl hi.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On the disc with nothing glued the homeomorphism is the identity of the points, although the
glued space has other homeomorphisms to itself. -/
theorem exists_gluedSpaceReverse_gluingMap :
    ∃ (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex),
      (∃ f : Y.GluedSpace τ ≃ₜ Y.GluedSpace τ, f ≠ Homeomorph.refl _) ∧
        ∀ x, Y.gluedSpaceReverse τ (Y.gluingMap τ x) = Y.reverse.gluingMap τ x := by
  obtain ⟨e, i, -, hr⟩ := (D_isDisk : (Q 0).toExtendedSurface.IsDisk)
  let Y := (Q 0).toExtendedSurface
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let n : B ≃ₜ B :=
    { toFun := fun x => ⟨-x.1, mem_closedBall_zero_iff.2
        ((norm_neg _).le.trans (mem_closedBall_zero_iff.1 x.2))⟩
      invFun := fun x => ⟨-x.1, mem_closedBall_zero_iff.2
        ((norm_neg _).le.trans (mem_closedBall_zero_iff.1 x.2))⟩
      left_inv := fun x => Subtype.ext (neg_neg _)
      right_inv := fun x => Subtype.ext (neg_neg _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g : Y.GluedSpace 1 ≃ₜ Y.carrier :=
    { (Equiv.ofBijective _ (gluingMap_one_bijective Y)).symm with
      continuous_toFun := by
        refine (isQuotientMap_quot_mk.continuous_iff).2 ?_
        convert continuous_id
        funext x
        exact (Equiv.ofBijective _ (gluingMap_one_bijective Y)).symm_apply_apply x
      continuous_invFun := (Y.gluingMap 1).continuous }
  refine ⟨Y, 1, ⟨(g.trans ((e.trans n).trans e.symm)).trans g.symm, fun h => ?_⟩, fun x => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : B, (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 1)).2 zero_le_one
    exact ⟨⟨w, Metric.sphere_subset_closedBall hw⟩, ne_zero_of_mem_unit_sphere ⟨w, hw⟩⟩
  have h1 := DFunLike.congr_fun h (g.symm (e.symm v))
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, Homeomorph.refl_apply,
    id_eq] at h1
  have h2 : n v = v := e.symm.injective (g.symm.injective h1)
  have h3 : -(v : EuclideanSpace ℝ (Fin 2)) = v := congrArg Subtype.val h2
  have h4 : (2 : ℝ) • (v : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h3]; exact neg_add_cancel _
  exact hv ((smul_eq_zero.1 h4).resolve_left two_ne_zero)

end GluedSpaceReverseSanity
