/-
Tests for the double of a knot complement: examples, non-examples, values and properties.
-/
import Canon.Knot.ExteriorDouble
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Models.SphereROrientation

/-!
# Tests for `Knot.Tube.IsExteriorDouble`

Throughout `T` is a tubular neighbourhood of a link `L` in a 3-manifold `M` with an
`R`-orientation `o`, and `j₁ j₂ : T.exterior → N` are maps into a space `N` with an
`R`-orientation `ν`.

## The gluing

* `isExteriorDouble_isGluedDouble`, `isExteriorDouble_eq_iff`, `isExteriorDouble_eq_iff_knot`,
  `isExteriorDouble_range_inter_range`: the space is two copies of the exterior glued along the
  boundary tori; for a knot there is one torus.
* `isExteriorDouble_isClosedManifold`: the double of the complement of a link in a closed
  3-manifold is a closed 3-manifold.
* `isExteriorDouble_exists_homeomorph`, `isExteriorDouble_nonempty_homeomorph_of_tube`: the
  double is unique, and it does not depend on the tubular neighbourhood.
* `isExteriorDouble_greatCircle_nonempty_homeomorph`,
  `isExteriorDouble_greatCircle_isEmpty_homeomorph_sphere`: the double of the complement of the
  unknot of the 3-sphere is `S² × S¹`, and not the 3-sphere.

## The orientation

* `isExteriorDouble_map_eq`: on the first copy the orientation of the double is that of the
  ambient manifold, on the second copy it is the opposite one.
* `isExteriorDouble_orientation_unique`: the orientation of the double is determined.
* `isExteriorDouble_swap`, `isExteriorDouble_neg`: exchanging the copies, or reversing the
  ambient orientation, reverses the orientation of the double.
* `not_isExteriorDouble_swap`, `not_isExteriorDouble_neg_double`,
  `not_isExteriorDouble_neg_ambient`: over a ring with `-1 ≠ 1` the signs matter.

## Examples and non-examples

* `isExteriorDouble_sum_iff_of_fin_zero`, `exists_isExteriorDouble_sum_of_fin_zero`: for the link
  with no components the double is `M ⊔ (−M)`, over every ring.
* `isExteriorDouble_iff_isGluedDouble_of_subsingleton_units`,
  `exists_isExteriorDouble_of_subsingleton_units`, `exists_isExteriorDouble_figureEight`: over a
  ring whose only unit is `1`, such as `ℤ/2`, every link complement has a double; the example is
  the figure-eight knot.
* `exists_isExteriorDouble`: over the integers, as over every ring, every link complement in an
  oriented 3-manifold has a double.
* `exists_isExteriorDouble_figureEight_int`: the source's example with integral orientations, the
  double of the figure-eight knot complement in the 3-sphere; it is a closed 3-manifold and its
  orientation tells the two copies apart.
* `exists_isExteriorDouble_greatCircle_int`: with integral orientations, the double of the
  complement of the unknot is `S² × S¹`.
* `not_isExteriorDouble_self`: one copy taken twice is not the double.
-/

namespace Knot

namespace Tube

open AlgebraicTopology Set Topology
open scoped Manifold

universe u v

section Gluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {R : Type v} [CommRing R]
  {o : TopManifold.ROrientation R 3 M} {N : Type u} [TopologicalSpace N]
  {ν : TopManifold.ROrientation R 3 N} {j₁ j₂ : T.exterior → N}

/-- **Link** with the double of a manifold with boundary.  The double of a link complement is
two copies of the exterior glued along its boundary as a manifold, in the sense of
`TopManifold.IsGluedDouble`: the two maps are closed embeddings, their images cover the space,
and they identify exactly the two copies of each boundary point. -/
theorem isExteriorDouble_isGluedDouble (h : T.IsExteriorDouble o ν j₁ j₂) :
    TopManifold.IsGluedDouble 3 j₁ j₂ := by
  obtain ⟨μ, -, hd⟩ := h
  exact hd.isGluedDouble

/-- **Value** (the source's gluing).  A point of the first copy is a point of the second copy
exactly when the two are the same point of a boundary torus of the tube. -/
theorem isExteriorDouble_eq_iff [T2Space M] (h : T.IsExteriorDouble o ν j₁ j₂)
    (x y : T.exterior) : j₁ x = j₂ y ↔ x = y ∧ ∃ i, (x : M) ∈ T.boundaryTorus i := by
  rw [(isExteriorDouble_isGluedDouble h).2.2.2 x y, T.boundary_exterior]
  simp

/-- **Value** (the source's case).  For a knot the exterior has one boundary torus `T`, and the
double is `E ∪_T (−E)`: a point of the first copy is a point of the second copy exactly when the
two are the same point of the boundary torus. -/
theorem isExteriorDouble_eq_iff_knot [T2Space M] {K : Link (𝓡 3) M 1} {T : Tube K}
    {j₁ j₂ : T.exterior → N} (h : T.IsExteriorDouble o ν j₁ j₂) (x y : T.exterior) :
    j₁ x = j₂ y ↔ x = y ∧ (x : M) ∈ T.boundaryTorus 0 := by
  rw [(isExteriorDouble_isGluedDouble h).2.2.2 x y, T.boundary_exterior_knot]
  rfl

/-- **Property.**  Inside the double the two copies of the exterior meet exactly in the boundary
tori. -/
theorem isExteriorDouble_range_inter_range [T2Space M] (h : T.IsExteriorDouble o ν j₁ j₂) :
    range j₁ ∩ range j₂ = j₁ '' {x : T.exterior | ∃ i, (x : M) ∈ T.boundaryTorus i} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    exact ⟨x, ((isExteriorDouble_eq_iff h x y).1 hy.symm).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, x, ((isExteriorDouble_eq_iff h x x).2 ⟨rfl, hx⟩).symm⟩

/-- **Property** (the source's statement).  The double of the complement of a link in a closed
3-manifold is a closed 3-manifold: it is compact, Hausdorff and second countable, and each of
its points, those of the boundary tori included, has a neighbourhood homeomorphic to an open
subset of `ℝ³`. -/
theorem isExteriorDouble_isClosedManifold [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] (h : T.IsExteriorDouble o ν j₁ j₂) : TopManifold.IsClosedManifold 3 N := by
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  obtain ⟨h₁, h₂, hc, hj⟩ := isExteriorDouble_isGluedDouble h
  exact TopManifold.isClosedManifold_of_glued T.isTopologicalManifold_exterior h₁ h₂ hc hj

/-- **Property** (the choice of the model is harmless).  Two doubles of the complement of a link
are homeomorphic, by a homeomorphism that matches the inclusions of the two copies. -/
theorem isExteriorDouble_exists_homeomorph (h : T.IsExteriorDouble o ν j₁ j₂) {N' : Type u}
    [TopologicalSpace N'] {ν' : TopManifold.ROrientation R 3 N'} {k₁ k₂ : T.exterior → N'}
    (h' : T.IsExteriorDouble o ν' k₁ k₂) : ∃ e : N ≃ₜ N', e ∘ j₁ = k₁ ∧ e ∘ j₂ = k₂ := by
  obtain ⟨h₁, h₂, hc, hj⟩ := isExteriorDouble_isGluedDouble h
  obtain ⟨k₁', k₂', kc, kj⟩ := isExteriorDouble_isGluedDouble h'
  exact GluedCopies.exists_homeomorph h₁ h₂ hc hj k₁' k₂' kc kj

/-- **Property** (the choice of the tubular neighbourhood is harmless).  The doubles of the
complement of a link in a Hausdorff 3-manifold formed with two tubular neighbourhoods are
homeomorphic. -/
theorem isExteriorDouble_nonempty_homeomorph_of_tube [T2Space M]
    (h : T.IsExteriorDouble o ν j₁ j₂) {T' : Tube L} {N' : Type u} [TopologicalSpace N']
    {ν' : TopManifold.ROrientation R 3 N'} {k₁ k₂ : T'.exterior → N'}
    (h' : T'.IsExteriorDouble o ν' k₁ k₂) : Nonempty (N ≃ₜ N') := by
  obtain ⟨-, e, -⟩ := exists_homeomorph_of_isGluedDouble T T' (isExteriorDouble_isGluedDouble h)
    (isExteriorDouble_isGluedDouble h')
  exact ⟨e⟩

/-- **Non-example.**  One copy of the exterior taken twice is not the double: the interior points
of the two copies are not identified. -/
theorem not_isExteriorDouble_self [T2Space M] [Nonempty M] (j : T.exterior → N) :
    ¬ T.IsExteriorDouble o ν j j := by
  intro h
  obtain ⟨x⟩ := T.nonempty_interior_exterior
  exact x.2 (((isExteriorDouble_isGluedDouble h).2.2.2 x.1 x.1).1 rfl).2

end Gluing

section GreatCircle

variable {R : Type v} [CommRing R]
  {o : TopManifold.ROrientation R 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : Tube SphereTube.greatCircle} {N : Type} [TopologicalSpace N]
  {ν : TopManifold.ROrientation R 3 N} {j₁ j₂ : T.exterior → N}

/-- **Value** (the unknot).  The double of the complement of the unknot of the 3-sphere is
`S² × S¹`, whichever tubular neighbourhood is used: the exterior is a solid torus `D² × S¹`, and
the two copies of the disc `D²` are the two hemispheres of the sphere `S²`. -/
theorem isExteriorDouble_greatCircle_nonempty_homeomorph (h : T.IsExteriorDouble o ν j₁ j₂) :
    Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  nonempty_homeomorph_sphere_prod_circle T (isExteriorDouble_isGluedDouble h)

/-- **Non-example.**  The double of the complement of the unknot of the 3-sphere is not the
3-sphere: it is not simply connected. -/
theorem isExteriorDouble_greatCircle_isEmpty_homeomorph_sphere
    (h : T.IsExteriorDouble o ν j₁ j₂) :
    IsEmpty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isEmpty_homeomorph_sphere_of_isGluedDouble T (isExteriorDouble_isGluedDouble h)

end GreatCircle

section Orientation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {R : Type v} [CommRing R]
  {o o' : TopManifold.ROrientation R 3 M} {N : Type u} [TopologicalSpace N]
  {ν ν' : TopManifold.ROrientation R 3 N} {j₁ j₂ : T.exterior → N}

/-- **Value** (the orientation of the double).  Let `α` be the class of the local homology of
the interior of the exterior, at a point `x`, which is the orientation of the ambient manifold:
the inclusion into `M` sends `α` to `o_x`.  The inclusion of the first copy sends `α` to the
orientation of the double, and the inclusion of the second copy sends `α` to its negative: the
double is `E ∪ (−E)`. -/
theorem isExteriorDouble_map_eq [T2Space M] (h : T.IsExteriorDouble o ν j₁ j₂)
    (hc₁ : Continuous
      (j₁ ∘ (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior)))
    (hi₁ : Function.Injective
      (j₁ ∘ (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior)))
    (hc₂ : Continuous
      (j₂ ∘ (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior)))
    (hi₂ : Function.Injective
      (j₂ ∘ (Subtype.val : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ → ↥T.exterior)))
    (x : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ)
    (α : homologyAlong R ({x} : Set ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ) 3)
    (hα : (homologyAlong.map R
        (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : M))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) x 3).hom α =
          (o.toFun ((x : ↥T.exterior) : M)).val) :
    (homologyAlong.map R _ hc₁ hi₁ x 3).hom α = (ν.toFun (j₁ x)).val ∧
      (homologyAlong.map R _ hc₂ hi₂ x 3).hom α = -(ν.toFun (j₂ x)).val := by
  obtain ⟨μ, hμ, hd⟩ := h
  obtain rfl : α = (μ.toFun x).val := T.rOrientation_interior_unique x (hα.trans (hμ x).symm)
  exact ⟨hd.map_left x, hd.map_right x⟩

/-- **Property.**  Exchanging the two copies reverses the orientation of the double. -/
theorem isExteriorDouble_swap (h : T.IsExteriorDouble o ν j₁ j₂)
    (hν : ∀ p, (ν'.toFun p).val = -(ν.toFun p).val) : T.IsExteriorDouble o ν' j₂ j₁ := by
  obtain ⟨μ, hμ, hd⟩ := h
  obtain ⟨h₁, h₂, hc, hj⟩ := hd.isGluedDouble
  have hg : TopManifold.IsGluedDouble 3 j₂ j₁ := by
    refine ⟨h₂, h₁, by rw [union_comm]; exact hc, fun x y => ?_⟩
    rw [eq_comm, hj y x]
    constructor
    · rintro ⟨rfl, hy⟩
      exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨rfl, hx⟩
  refine ⟨μ, hμ, hg, fun x => ?_, fun x => ?_⟩
  · rw [hν, ← hd.map_right x]
  · rw [hν, neg_neg, ← hd.map_left x]

/-- **Property.**  Reversing the orientation of the ambient manifold reverses the orientation of
the double. -/
theorem isExteriorDouble_neg (h : T.IsExteriorDouble o ν j₁ j₂)
    (ho : ∀ x, (o'.toFun x).val = -(o.toFun x).val)
    (hν : ∀ p, (ν'.toFun p).val = -(ν.toFun p).val) : T.IsExteriorDouble o' ν' j₁ j₂ := by
  obtain ⟨μ, hμ, hd⟩ := h
  obtain ⟨μ', hμ'⟩ := μ.exists_neg
  refine ⟨μ', fun x => ?_, hd.isGluedDouble, fun x => ?_, fun x => ?_⟩
  · rw [hμ', map_neg, hμ, ho]
  · rw [hμ', map_neg, hd.map_left, hν]
  · rw [hμ', map_neg, hd.map_right, hν]

end Orientation

section Signs

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {R : Type} [CommRing R]
  {o o' : TopManifold.ROrientation R 3 M} {N : Type} [TopologicalSpace N]
  {ν ν' : TopManifold.ROrientation R 3 N} {j₁ j₂ : T.exterior → N}

/-- **Property** (uniqueness).  The orientation of the double of a link complement is determined
by the orientation of the ambient manifold and the inclusions of the two copies, at the points
of the boundary tori as well. -/
theorem isExteriorDouble_orientation_unique [T2Space M] [SecondCountableTopology M]
    (h : T.IsExteriorDouble o ν j₁ j₂) (h' : T.IsExteriorDouble o ν' j₁ j₂) (p : N) :
    (ν.toFun p).val = (ν'.toFun p).val := by
  obtain ⟨h₁, h₂, hc, hj⟩ := isExteriorDouble_isGluedDouble h
  obtain ⟨μ, hμ, hd⟩ := h
  refine TopManifold.ROrientation.val_eq_of_glued
    T.isTopologicalManifold_exterior.exists_halfSpace_chart h₁ h₂ hc hj ν ν'
    (fun x hx => ?_) (fun x hx => ?_) p
  · exact (hd.map_left ⟨x, hx⟩).symm.trans
      (isExteriorDouble_map_eq h' _ _ (h₂.continuous.comp continuous_subtype_val)
        (h₂.injective.comp Subtype.val_injective) ⟨x, hx⟩ _ (hμ ⟨x, hx⟩)).1
  · exact neg_injective ((hd.map_right ⟨x, hx⟩).symm.trans
      (isExteriorDouble_map_eq h' (h₁.continuous.comp continuous_subtype_val)
        (h₁.injective.comp Subtype.val_injective) _ _ ⟨x, hx⟩ _ (hμ ⟨x, hx⟩)).2)

/-- **Non-example** (the order of the copies).  Over a ring with `-1 ≠ 1`, for instance over the
integers, the two copies cannot be exchanged: the copy with the opposite orientation is the
second one. -/
theorem not_isExteriorDouble_swap [T2Space M] [Nonempty M] (h2 : (-1 : R) ≠ 1)
    (h : T.IsExteriorDouble o ν j₁ j₂) : ¬ T.IsExteriorDouble o ν j₂ j₁ := by
  intro h'
  obtain ⟨h₁, h₂, hc, hj⟩ := isExteriorDouble_isGluedDouble h
  obtain ⟨x⟩ := T.nonempty_interior_exterior
  obtain ⟨μ, hμ⟩ := T.exists_rOrientation_interior o
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have e₁ := (isExteriorDouble_map_eq h (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) x _ (hμ x)).1
  have e₂ := (isExteriorDouble_map_eq h' (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) x _ (hμ x)).2
  refine T.ne_neg_of_map_eq_val h2 o x (hμ x) ?_
  refine TopManifold.homologyAlong.map_injective _
    (GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj) x 3 ?_
  rw [map_neg]
  exact e₂.trans (congrArg Neg.neg e₁.symm)

/-- **Non-example** (the orientation of the double).  Over a ring with `-1 ≠ 1` the reversed
orientation `-ν` is not the orientation of the double. -/
theorem not_isExteriorDouble_neg_double [T2Space M] [Nonempty M] (h2 : (-1 : R) ≠ 1)
    (h : T.IsExteriorDouble o ν j₁ j₂) (hν : ∀ p, (ν'.toFun p).val = -(ν.toFun p).val) :
    ¬ T.IsExteriorDouble o ν' j₁ j₂ := by
  intro h'
  obtain ⟨h₁, h₂, hc, hj⟩ := isExteriorDouble_isGluedDouble h
  obtain ⟨x⟩ := T.nonempty_interior_exterior
  obtain ⟨μ, hμ⟩ := T.exists_rOrientation_interior o
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have e₁ := (isExteriorDouble_map_eq h (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) x _ (hμ x)).1
  have e₂ := (isExteriorDouble_map_eq h' (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) x _ (hμ x)).1
  refine T.ne_neg_of_map_eq_val h2 o x (hμ x) ?_
  refine TopManifold.homologyAlong.map_injective _
    (GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj) x 3 ?_
  rw [map_neg]
  exact (e₂.trans (hν _)).trans (congrArg Neg.neg e₁.symm)

/-- **Non-example** (the orientation of the ambient manifold).  Over a ring with `-1 ≠ 1` the
double of the complement in `M` with the orientation `o` is not, with the same orientation, the
double of the complement in `M` with the reversed orientation `-o`: the orientation of the
exterior is that of the ambient manifold. -/
theorem not_isExteriorDouble_neg_ambient [T2Space M] [Nonempty M] (h2 : (-1 : R) ≠ 1)
    (h : T.IsExteriorDouble o ν j₁ j₂) (ho : ∀ x, (o'.toFun x).val = -(o.toFun x).val) :
    ¬ T.IsExteriorDouble o' ν j₁ j₂ := by
  intro h'
  obtain ⟨h₁, h₂, hc, hj⟩ := isExteriorDouble_isGluedDouble h
  obtain ⟨x⟩ := T.nonempty_interior_exterior
  obtain ⟨μ, hμ⟩ := T.exists_rOrientation_interior o
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have e₁ := (isExteriorDouble_map_eq h (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) x _ (hμ x)).1
  have e₂ := (isExteriorDouble_map_eq h' (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) x (-(μ.toFun x).val)
    (by rw [map_neg, hμ, ho])).1
  refine T.ne_neg_of_map_eq_val h2 o x (hμ x) ?_
  exact TopManifold.homologyAlong.map_injective _
    (GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj) x 3 (e₁.trans e₂.symm)

end Signs

section Empty

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {L : Link (𝓡 3) M 0} (T : Tube L) {R : Type} [CommRing R]
  (o : TopManifold.ROrientation R 3 M)

/-- **Value** (no components).  For the link with no components the exterior is the whole
manifold `M` and nothing is glued: the disjoint union `M ⊔ M` with an orientation `ν` is the
double exactly when `ν` is the orientation `o` of `M` on the first copy and its negative on the
second copy. -/
theorem isExteriorDouble_sum_iff_of_fin_zero (ν : TopManifold.ROrientation R 3 (M ⊕ M)) :
    T.IsExteriorDouble o ν (fun x : ↥T.exterior => (Sum.inl (x : M) : M ⊕ M))
        (fun x : ↥T.exterior => (Sum.inr (x : M) : M ⊕ M)) ↔
      (∀ x : M, (homologyAlong.map R Sum.inl continuous_inl Sum.inl_injective x 3).hom
        (o.toFun x).val = (ν.toFun (Sum.inl x)).val) ∧
      ∀ x : M, (homologyAlong.map R Sum.inr continuous_inr Sum.inr_injective x 3).hom
        (o.toFun x).val = -(ν.toFun (Sum.inr x)).val := by
  constructor
  · rintro ⟨μ, hμ, hd⟩
    exact (T.isDouble_sum_iff_of_fin_zero o μ hμ ν).1 hd
  · intro h
    obtain ⟨μ, hμ⟩ := T.exists_rOrientation_interior o
    exact ⟨μ, hμ, (T.isDouble_sum_iff_of_fin_zero o μ hμ ν).2 h⟩

/-- **Example** (no components, every ring of coefficients).  The complement of the link with no
components in a Hausdorff 3-manifold `M` with an orientation has a double, over the integers as
over every ring: the disjoint union `M ⊔ M` with the given orientation on the first copy and its
negative on the second copy. -/
theorem exists_isExteriorDouble_sum_of_fin_zero :
    ∃ ν : TopManifold.ROrientation R 3 (M ⊕ M),
      T.IsExteriorDouble o ν (fun x : ↥T.exterior => (Sum.inl (x : M) : M ⊕ M))
        (fun x : ↥T.exterior => (Sum.inr (x : M) : M ⊕ M)) := by
  obtain ⟨ν, hν⟩ := o.exists_sum_neg
  exact ⟨ν, (isExteriorDouble_sum_iff_of_fin_zero T o ν).2 hν⟩

end Empty

section UniqueUnit

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [SecondCountableTopology M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) {R : Type}
  [CommRing R] [Subsingleton Rˣ] (o : TopManifold.ROrientation R 3 M) {N : Type}
  [TopologicalSpace N]

/-- **Property.**  Over a ring whose only unit is `1`, for instance over `ℤ/2`, a manifold has
only one orientation and the orientations impose nothing: a space `N` with any orientation is
the double of a link complement as soon as it is two copies of the exterior glued along the
boundary. -/
theorem isExteriorDouble_iff_isGluedDouble_of_subsingleton_units
    (ν : TopManifold.ROrientation R 3 N) (j₁ j₂ : T.exterior → N) :
    T.IsExteriorDouble o ν j₁ j₂ ↔ TopManifold.IsGluedDouble 3 j₁ j₂ := by
  refine ⟨isExteriorDouble_isGluedDouble, fun h => ?_⟩
  obtain ⟨μ, hμ⟩ := T.exists_rOrientation_interior o
  have hμν := TopManifold.ROrientation.map_eq_of_glued
    T.isTopologicalManifold_exterior.exists_halfSpace_chart h.1 h.2.1 h.2.2.1 h.2.2.2
    (h.1.continuous.comp continuous_subtype_val) (h.1.injective.comp Subtype.val_injective)
    (h.2.1.continuous.comp continuous_subtype_val) (h.2.1.injective.comp Subtype.val_injective)
    μ ν
  exact ⟨μ, hμ, h, hμν.1, hμν.2⟩

/-- **Example** (existence over `ℤ/2` and the like).  Over a ring whose only unit is `1`, the
complement of every link in a second countable Hausdorff 3-manifold has a double: the quotient
of two copies of the exterior by the identification of the boundary points, with its
orientation. -/
theorem exists_isExteriorDouble_of_subsingleton_units :
    ∃ (N : Type) (_ : TopologicalSpace N) (ν : TopManifold.ROrientation R 3 N)
      (j₁ j₂ : T.exterior → N), T.IsExteriorDouble o ν j₁ j₂ := by
  have hg := T.isGluedDouble_quotient
  obtain ⟨-, ⟨ν⟩⟩ := TopManifold.nonempty_rOrientation_of_glued (R := R)
    T.isTopologicalManifold_exterior.exists_halfSpace_chart hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  exact ⟨_, _, ν, _, _,
    (isExteriorDouble_iff_isGluedDouble_of_subsingleton_units T o ν _ _).2 hg⟩

end UniqueUnit

section Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [SecondCountableTopology M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) {R : Type}
  [CommRing R] (o : TopManifold.ROrientation R 3 M)

/-- **Example** (existence, over the integers as over every ring).  The complement of every link
in a second countable Hausdorff 3-manifold with an `R`-orientation has a double: the quotient of
two copies of the exterior by the identification of the boundary points carries an orientation
which is that of the manifold on the first copy and the opposite one on the second copy. -/
theorem exists_isExteriorDouble :
    ∃ (N : Type) (_ : TopologicalSpace N) (ν : TopManifold.ROrientation R 3 N)
      (j₁ j₂ : T.exterior → N), T.IsExteriorDouble o ν j₁ j₂ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hg := T.isGluedDouble_quotient
  obtain ⟨μ, hμ⟩ := T.exists_rOrientation_interior o
  obtain ⟨ν, hν₁, hν₂⟩ := TopManifold.ROrientation.exists_of_glued
    T.isTopologicalManifold_exterior.exists_halfSpace_chart hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    (hg.1.continuous.comp continuous_subtype_val) (hg.1.injective.comp Subtype.val_injective)
    (hg.2.1.continuous.comp continuous_subtype_val) (hg.2.1.injective.comp Subtype.val_injective)
    μ
  exact ⟨_, _, ν, _, _, μ, hμ, hg, hν₁, hν₂⟩

end Existence

/-- **Example** (the source's example, with integral orientations): the double of the
figure-eight knot complement.  The 3-sphere has an orientation over the integers.  For the
figure-eight knot in the 3-sphere, with a tubular neighbourhood, the double of the complement
exists and is a closed 3-manifold, and its orientation tells the two copies apart: with the
copies exchanged it is not the double. -/
theorem exists_isExteriorDouble_figureEight_int :
    ∃ (T : Tube figureEight.toSphere)
      (o : TopManifold.ROrientation ℤ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (N : Type) (_ : TopologicalSpace N) (ν : TopManifold.ROrientation ℤ 3 N)
      (j₁ j₂ : T.exterior → N),
      T.IsExteriorDouble o ν j₁ j₂ ∧ TopManifold.IsClosedManifold 3 N ∧
        ¬ T.IsExteriorDouble o ν j₂ j₁ := by
  obtain ⟨T⟩ := Tube.nonempty figureEight
  obtain ⟨o⟩ := TopManifold.ROrientation.nonempty_sphere ℤ 3
  obtain ⟨N, _, ν, j₁, j₂, h⟩ := exists_isExteriorDouble T.toSphere o
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact ⟨T.toSphere, o, N, _, ν, j₁, j₂, h, isExteriorDouble_isClosedManifold h,
    not_isExteriorDouble_swap (by decide) h⟩

/-- **Value** (the unknot, with integral orientations).  The complement of the unknot of the
3-sphere, oriented over the integers, has a double, and the double is `S² × S¹`. -/
theorem exists_isExteriorDouble_greatCircle_int :
    ∃ (T : Tube SphereTube.greatCircle)
      (o : TopManifold.ROrientation ℤ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (N : Type) (_ : TopologicalSpace N) (ν : TopManifold.ROrientation ℤ 3 N)
      (j₁ j₂ : T.exterior → N),
      T.IsExteriorDouble o ν j₁ j₂ ∧
        Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨T⟩ := Tube.nonempty_sphere SphereTube.greatCircle
  obtain ⟨o⟩ := TopManifold.ROrientation.nonempty_sphere ℤ 3
  obtain ⟨N, _, ν, j₁, j₂, h⟩ := exists_isExteriorDouble T o
  exact ⟨T, o, N, _, ν, j₁, j₂, h, isExteriorDouble_greatCircle_nonempty_homeomorph h⟩

/-- **Example** (the source's example, with `ℤ/2`-orientations): the double of the figure-eight
knot complement.  The figure-eight knot, placed in the 3-sphere, has a tubular neighbourhood,
and the double of its complement exists and is a closed 3-manifold. -/
theorem exists_isExteriorDouble_figureEight :
    ∃ (T : Tube figureEight.toSphere)
      (o : TopManifold.ROrientation (ZMod 2) 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (N : Type) (_ : TopologicalSpace N) (ν : TopManifold.ROrientation (ZMod 2) 3 N)
      (j₁ j₂ : T.exterior → N),
      T.IsExteriorDouble o ν j₁ j₂ ∧ TopManifold.IsClosedManifold 3 N := by
  have : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  obtain ⟨T⟩ := Tube.nonempty figureEight
  obtain ⟨o⟩ := TopManifold.ROrientation.nonempty_of_subsingleton_units (R := ZMod 2) (n := 3)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩
  obtain ⟨N, _, ν, j₁, j₂, h⟩ := exists_isExteriorDouble_of_subsingleton_units T.toSphere o
  exact ⟨T.toSphere, o, N, _, ν, j₁, j₂, h, isExteriorDouble_isClosedManifold h⟩

end Tube

end Knot
