/-
Tests for the Turaev–Viro invariants of a link.
-/
import Canon.Knot.LinkTuraevViro
import Canon.TuraevViro.PseudoManifold.Sanity
import Canon.Knot.Complement
import Canon.Knot.Basic.Sanity
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.CrushedSphere
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for `Knot.Link.IsTuraevViroInvariant`

The tests are in two groups.

The first is about the space that stands for the complement, the sphere with each component of
the link crushed to a point: which points of the sphere are identified (`mk_eq_mk_iff`), that
there is one point for each component (`mk_apply_eq_mk_apply_iff`), so that the link gives as
many points as it has components (`ncard_image_mk_carrier`), that the complement of the link is
an open subspace whose complement consists of these points (`isOpenEmbedding_mk_compl`), that
the space is compact, that it is the sphere itself for the link without components, and that a
homeomorphism of the sphere carrying a link to another induces a homeomorphism of these spaces.

The second is about the invariant: it has at most one value; it is the state sum of every
triangulation of the crushed sphere; there is none below the level `3` or at `q = 1`, and at
`exp(2πi/r)` only for odd `r`; for the link without components it is the invariant of the
3-sphere, which at the level `3` can only be `1/2`; and it depends only on the link up to
homeomorphisms of the sphere, so neither on the numbering of the components nor on the link
within its isotopy class.

A third group is about an actual knot, the unknot in the form of the great circle
`t ↦ (cos t, sin t, 0, 0)`: the point to which it is crushed has a neighbourhood that is a cone
over the torus and is the one singular point of the crushed sphere, which is a pseudo
3-manifold, so that the relation is about the state sums of its triangulations alone; in each of
them the crushed circle is a vertex, the only one that the state sum does not count.  The points
off any link are manifold points of its crushed sphere.

That every link has an invariant at every level `r ≥ 3` needs a triangulation of the crushed
sphere and the invariance theorem of Turaev and Viro for its triangulations; neither is proved
here.
-/

namespace Knot

namespace Link

namespace TuraevViroSanity

open scoped Manifold
open Metric Set Topology
open IsTuraevViroInvariant TuraevViro TuraevViro.PseudoManifoldSanity
open Knot.SphereTube (greatCircle)

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### The crushed sphere -/

/-- Two points of the sphere give the same point of the crushed sphere exactly when they are
equal or lie on one component of the link: each component is crushed to a point and nothing else
is identified. -/
theorem mk_eq_mk_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    CrushedSphere.mk L x = CrushedSphere.mk L y ↔
      x = y ∨ ∃ i, x ∈ range (L i) ∧ y ∈ range (L i) :=
  CrushedSphere.mk_eq_mk_iff L x y

/-- The points of one component of the link give one point of the crushed sphere, and different
components give different points: the crushed sphere has one point for each component. -/
theorem mk_apply_eq_mk_apply_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i j : Fin n) (s t : ℝ) :
    CrushedSphere.mk L (L i s) = CrushedSphere.mk L (L j t) ↔ i = j := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro (h | ⟨k, ⟨a, ha⟩, ⟨b, hb⟩⟩)
    · exact (L.injective h).1
    · exact (L.injective ha).1.symm.trans (L.injective hb).1
  · rintro rfl
    exact Or.inr ⟨i, mem_range_self s, mem_range_self t⟩

/-- **One point for each component.**  The image of the link in the crushed sphere has exactly as
many points as the link has components: these are the singular points of the crushed sphere, one
cone point for each boundary torus of the compact complement. -/
theorem ncard_image_mk_carrier (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (CrushedSphere.mk L '' L.carrier).ncard = n := by
  have h : CrushedSphere.mk L '' L.carrier =
      (fun i : Fin n => CrushedSphere.mk L (L i 0)) '' univ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨i, mem_univ i, (mk_apply_eq_mk_apply_iff L i i 0 t).2 rfl⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨L i 0, mem_iUnion.2 ⟨i, mem_range_self 0⟩, rfl⟩
  rw [h, ncard_image_of_injective _ fun i j hij => (mk_apply_eq_mk_apply_iff L i j 0 0).1 hij,
    ncard_univ, Nat.card_fin]

/-- A point off the link is identified with no other point of the sphere. -/
theorem mk_eq_mk_iff_of_notMem_carrier {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ L.carrier) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    CrushedSphere.mk L x = CrushedSphere.mk L y ↔ x = y :=
  CrushedSphere.mk_eq_mk_iff_of_notMem_carrier hx y

/-- The crushed sphere is a quotient space of the sphere. -/
theorem isQuotientMap_mk (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsQuotientMap (CrushedSphere.mk L) :=
  isQuotientMap_quot_mk

/-- The crushed sphere is compact. -/
theorem compactSpace_crushedSphere (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    CompactSpace (CrushedSphere L) :=
  Quot.compactSpace

/-- **The complement of the link in the crushed sphere.**  The complement `S³ ∖ L` of the link is
embedded in the crushed sphere as an open subset, and what it misses are the points to which the
components are crushed. -/
theorem isOpenEmbedding_mk_compl (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsOpenEmbedding (fun x : ↥L.complement => CrushedSphere.mk L x.1) ∧
      range (fun x : ↥L.complement => CrushedSphere.mk L x.1) =
        {p | ∀ i t, p ≠ CrushedSphere.mk L (L i t)} :=
  CrushedSphere.isOpenEmbedding_mk_compl L

/-- **The points off the link are manifold points.**  A point of the sphere off the link has, in
the crushed sphere, a neighbourhood that is a cone over the 2-sphere. -/
theorem exists_isConeNeighborhood_mk_of_notMem_carrier
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ L.carrier) :
    ∃ U : Set (CrushedSphere L),
      IsConeNeighborhood (CrushedSphere.mk L x) U (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  CrushedSphere.exists_isConeNeighborhood_sphere hx

/-- The singular points of the crushed sphere are among the points to which the components are
crushed: a point off the link is not singular. -/
theorem not_isConeSingularPoint_mk_of_notMem_carrier
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ L.carrier) :
    ¬ IsConeSingularPoint (CrushedSphere.mk L x) := fun h =>
  h (exists_isConeNeighborhood_mk_of_notMem_carrier hx)

/-- For a link without components nothing is crushed: the crushed sphere is the sphere. -/
theorem isHomeomorph_mk_of_eq_zero (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsHomeomorph (CrushedSphere.mk L) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_mk L, fun x y h => ?_⟩
  rcases (mk_eq_mk_iff L x y).1 h with h' | ⟨i, -⟩
  · exact h'
  · exact i.elim0

/-- A homeomorphism of the sphere that carries the components of a link onto the components of
another link, in any order, induces a homeomorphism of the crushed spheres. -/
theorem nonempty_homeomorph_crushedSphere {m : ℕ}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ x y, (∃ i, x ∈ range (L i) ∧ y ∈ range (L i)) ↔
      ∃ j, φ x ∈ range (L' j) ∧ φ y ∈ range (L' j)) :
    Nonempty (CrushedSphere L ≃ₜ CrushedSphere L') := by
  have h' : ∀ x y, (∃ j, x ∈ range (L' j) ∧ y ∈ range (L' j)) →
      ∃ i, φ.symm x ∈ range (L i) ∧ φ.symm y ∈ range (L i) := fun x y hxy => by
    rw [h]
    simpa using hxy
  refine ⟨{
    toFun := Quot.map φ fun x y hxy => (h x y).1 hxy
    invFun := Quot.map φ.symm h'
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := continuous_quot_lift _ ((isQuotientMap_mk L').continuous.comp φ.continuous)
    continuous_invFun :=
      continuous_quot_lift _ ((isQuotientMap_mk L).continuous.comp φ.symm.continuous) }⟩
  · rintro ⟨x⟩
    exact congrArg (CrushedSphere.mk L) (φ.symm_apply_apply x)
  · rintro ⟨x⟩
    exact congrArg (CrushedSphere.mk L') (φ.apply_symm_apply x)

/-! ### The unknot -/

/-- **The unknot: the crushed circle is a cone point over the torus.**  For the great circle
`t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, the point to which the circle is crushed has a
neighbourhood in the crushed sphere that is a cone over the torus: the crushed sphere is the
compact complement, a solid torus, with a cone attached to its boundary torus. -/
theorem exists_isConeNeighborhood_torus_greatCircle (t : ℝ) :
    ∃ U : Set (CrushedSphere greatCircle),
      IsConeNeighborhood (CrushedSphere.mk greatCircle (greatCircle 0 t)) U (Circle × Circle) := by
  rw [(mk_apply_eq_mk_apply_iff greatCircle 0 0 t 0).2 rfl]
  exact CrushedSphere.exists_isConeNeighborhood_torus

/-- **The unknot: the crushed circle is the one singular point.**  A point of the sphere gives a
singular point of the crushed sphere of the great circle, one without a neighbourhood that is a
cone over the 2-sphere, exactly when it lies on the circle. -/
theorem isConeSingularPoint_mk_greatCircle_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsConeSingularPoint (CrushedSphere.mk greatCircle y) ↔ y ∈ greatCircle.carrier :=
  CrushedSphere.isConeSingularPoint_mk_greatCircle_iff y

/-- The crushed sphere of the great circle has exactly one singular point. -/
theorem setOf_isConeSingularPoint_greatCircle :
    {p : CrushedSphere greatCircle | IsConeSingularPoint p} =
      {CrushedSphere.mk greatCircle (greatCircle 0 0)} := by
  ext p
  obtain ⟨y, rfl⟩ := (isQuotientMap_mk greatCircle).surjective p
  rw [Set.mem_ofPred_eq, isConeSingularPoint_mk_greatCircle_iff, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact Or.inr ⟨i, hi, by rw [Subsingleton.elim i 0]; exact mem_range_self 0⟩
  · rintro (rfl | ⟨i, hy, -⟩)
    · exact mem_iUnion.2 ⟨0, mem_range_self 0⟩
    · exact mem_iUnion.2 ⟨i, hy⟩

/-- **The unknot: the crushed sphere is a pseudo 3-manifold**, as the relation
`Knot.Link.IsTuraevViroInvariant` asks: every point has a neighbourhood that is a cone over a
closed connected surface, the torus for the crushed circle and the 2-sphere for the others. -/
theorem isPseudoThreeManifold_crushedSphere_greatCircle :
    IsPseudoThreeManifold (CrushedSphere greatCircle) :=
  CrushedSphere.isPseudoThreeManifold_greatCircle

/-! ### The invariant -/

variable {r : ℕ} {q : ℂˣ} {v w : ℂ}

/-- **The link without components.**  Its Turaev–Viro invariants are those of the 3-sphere: the
complement is the whole sphere, and the notion gives back the invariant of a closed
3-manifold. -/
theorem isTuraevViroInvariant_iff_of_eq_zero
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (r : ℕ) (q : ℂˣ) (v : ℂ) :
    L.IsTuraevViroInvariant r q v ↔
      IsInvariant (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r q v :=
  ⟨isInvariant_of_homeomorph ((isHomeomorph_mk_of_eq_zero L).homeomorph _).symm,
    isInvariant_of_homeomorph ((isHomeomorph_mk_of_eq_zero L).homeomorph _)⟩

/-- A link has at most one Turaev–Viro invariant at each level and each root of unity. -/
theorem IsTuraevViroInvariant.unique (hv : L.IsTuraevViroInvariant r q v)
    (hw : L.IsTuraevViroInvariant r q w) : v = w :=
  isInvariant_unique hv hw

/-- The invariant is that of the pseudo 3-manifold of the complement: the level is at least `3`,
the square of `q` is a primitive `r`-th root of unity, and the crushed sphere is a pseudo
3-manifold with a triangulation. -/
theorem IsTuraevViroInvariant.three_le_and_isPrimitiveRoot (hv : L.IsTuraevViroInvariant r q v) :
    3 ≤ r ∧ IsPrimitiveRoot (q ^ 2) r ∧ IsPseudoThreeManifold (CrushedSphere L) ∧
      ∃ T : GluedTetrahedra (CrushedSphere L), T.IsPseudoTriangulation :=
  ⟨hv.2.1, hv.2.2.1, hv.1, hv.2.2.2.1⟩

/-- The invariant is computed on any triangulation of the crushed sphere whose vertices include
its singular points: it is the state sum of that triangulation, in which the singular vertices,
the ideal vertices of the corresponding ideal triangulation of the complement, are not
counted. -/
theorem IsTuraevViroInvariant.eq_of_isStateSum (hv : L.IsTuraevViroInvariant r q v)
    {T : GluedTetrahedra (CrushedSphere L)} (hT : T.IsPseudoTriangulation)
    (hw : T.IsStateSum r q w) : v = w :=
  eq_of_isInvariant_of_isStateSum hv hT hw

/-- There is no invariant below the level `3`. -/
theorem not_isTuraevViroInvariant_of_lt_three
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hr : r < 3) (q : ℂˣ) (v : ℂ) :
    ¬ L.IsTuraevViroInvariant r q v :=
  not_isInvariant_of_lt_three hr q v

/-- There is no invariant at `q = 1`. -/
theorem not_isTuraevViroInvariant_one (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (r : ℕ) (v : ℂ) : ¬ L.IsTuraevViroInvariant r 1 v :=
  not_isInvariant_one r v

/-- The notation `TV_r(L)`, the value at `q = exp(2πi/r)`, is available for odd `r` only. -/
theorem IsTuraevViroInvariant.odd_of_expRoot (hv : L.IsTuraevViroInvariant r (expRoot r) v) :
    Odd r :=
  odd_of_isInvariant_expRoot hv

/-- **Value.**  At the level `3` the invariant of the link without components can only be `1/2`,
the state sum of the triangulation of the sphere by two tetrahedra. -/
theorem eq_one_half_of_isTuraevViroInvariant_three
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    (hv : L.IsTuraevViroInvariant 3 q v) : v = 1 / 2 :=
  eq_of_isInvariant_sphere_three ((isTuraevViroInvariant_iff_of_eq_zero L 3 q v).1 hv)

/-- The number `1`, the invariant of the empty space, is not the invariant of the link without
components at the level `3`. -/
theorem not_isTuraevViroInvariant_three_one
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (q : ℂˣ) :
    ¬ L.IsTuraevViroInvariant 3 q 1 := fun h => by
  have := eq_one_half_of_isTuraevViroInvariant_three h
  norm_num at this

/-- **The unknot.**  For the great circle the relation is about state sums alone, its space
being a pseudo 3-manifold: a number is the invariant exactly when the level is at least `3`, the
square of `q` is a primitive `r`-th root of unity, the crushed sphere has a triangulation, and
the state sum of each of its triangulations is that number. -/
theorem isTuraevViroInvariant_greatCircle_iff (r : ℕ) (q : ℂˣ) (v : ℂ) :
    greatCircle.IsTuraevViroInvariant r q v ↔
      3 ≤ r ∧ IsPrimitiveRoot (q ^ 2) r ∧
        (∃ T : GluedTetrahedra (CrushedSphere greatCircle), T.IsPseudoTriangulation) ∧
          ∀ T : GluedTetrahedra (CrushedSphere greatCircle),
            T.IsPseudoTriangulation → T.IsStateSum r q v :=
  ⟨fun h => h.2, fun h => ⟨isPseudoThreeManifold_crushedSphere_greatCircle, h⟩⟩

/-- **The unknot: the crushed circle is a vertex that is not counted.**  In every triangulation
of the crushed sphere of the great circle the point to which the circle is crushed is a vertex,
and it is not an inner vertex: it is the ideal vertex of the corresponding ideal triangulation of
the complement, and the state sum does not count it. -/
theorem mk_greatCircle_mem_vertexPoints {T : GluedTetrahedra (CrushedSphere greatCircle)}
    (hT : T.IsPseudoTriangulation) (t : ℝ) :
    CrushedSphere.mk greatCircle (greatCircle 0 t) ∈ T.vertexPoints ∧
      CrushedSphere.mk greatCircle (greatCircle 0 t) ∉ T.innerVertices := by
  have hs : IsConeSingularPoint (CrushedSphere.mk greatCircle (greatCircle 0 t)) :=
    (isConeSingularPoint_mk_greatCircle_iff _).2 (mem_iUnion.2 ⟨0, mem_range_self t⟩)
  exact ⟨hT.2 _ hs, fun h => h.2 hs⟩

/-- **The unknot: all vertices but one are counted.**  In every triangulation of the crushed
sphere of the great circle the number of inner vertices, the exponent of `η⁻¹` in the state sum,
is the number of vertices less one. -/
theorem ncard_innerVertices_greatCircle {T : GluedTetrahedra (CrushedSphere greatCircle)}
    (hT : T.IsPseudoTriangulation) : T.innerVertices.ncard + 1 = Nat.card T.Vertex := by
  rw [← ncard_innerVertices_add_ncard_singular hT, setOf_isConeSingularPoint_greatCircle,
    ncard_singleton]

/-- **Homeomorphisms.**  Two links that correspond under a homeomorphism of the sphere carrying
components onto components, in any order, have the same Turaev–Viro invariants. -/
theorem isTuraevViroInvariant_iff_of_homeomorph {m : ℕ}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ x y, (∃ i, x ∈ range (L i) ∧ y ∈ range (L i)) ↔
      ∃ j, φ x ∈ range (L' j) ∧ φ y ∈ range (L' j)) (r : ℕ) (q : ℂˣ) (v : ℂ) :
    L.IsTuraevViroInvariant r q v ↔ L'.IsTuraevViroInvariant r q v := by
  obtain ⟨e⟩ := nonempty_homeomorph_crushedSphere φ h
  exact ⟨isInvariant_of_homeomorph e, isInvariant_of_homeomorph e.symm⟩

/-- **The numbering of the components is harmless**: the link with its components relabelled by
a permutation has the same Turaev–Viro invariants. -/
theorem isTuraevViroInvariant_reindex_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n)) (r : ℕ)
    (q : ℂˣ) (v : ℂ) :
    (L.reindex σ).IsTuraevViroInvariant r q v ↔ L.IsTuraevViroInvariant r q v := by
  refine isTuraevViroInvariant_iff_of_homeomorph (Homeomorph.refl _) (fun x y => ?_) r q v
  constructor
  · rintro ⟨i, hx, hy⟩
    exact ⟨σ i, hx, hy⟩
  · rintro ⟨j, hx, hy⟩
    refine ⟨σ.symm j, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hx
      exact ⟨t, by rw [reindex_apply, σ.apply_symm_apply]; exact ht⟩
    · obtain ⟨t, ht⟩ := hy
      exact ⟨t, by rw [reindex_apply, σ.apply_symm_apply]; exact ht⟩

/-- **Isotopy invariance.**  Isotopic links have the same Turaev–Viro invariants: the isotopy
extends to a homeomorphism of the sphere that carries one link to the other. -/
theorem isTuraevViroInvariant_iff_of_isotopicB
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') (r : ℕ)
    (q : ℂˣ) (v : ℂ) : L.IsTuraevViroInvariant r q v ↔ L'.IsTuraevViroInvariant r q v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
  have hrange : ∀ i x, x ∈ range (L i) ↔ φ x ∈ range (L' i) := fun i x => by
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hφ i t).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, φ.injective ((hφ i t).trans ht)⟩
  refine isTuraevViroInvariant_iff_of_homeomorph φ (fun x y => ?_) r q v
  constructor
  · rintro ⟨i, hx, hy⟩
    exact ⟨i, (hrange i x).1 hx, (hrange i y).1 hy⟩
  · rintro ⟨i, hx, hy⟩
    exact ⟨i, (hrange i x).2 hx, (hrange i y).2 hy⟩

end TuraevViroSanity

end Link

end Knot
