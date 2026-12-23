/-
Checks of triangulated cylinders, their orientations, the space of the flat colourings and the
Dijkgraaf–Witten state sum of a cylinder.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.FiniteGauge.CylinderCoboundary
import Canon.Lemmas.FiniteGauge.CylinderDimension
import Canon.Lemmas.FiniteGauge.CylinderEnds
import Canon.Lemmas.FiniteGauge.PrismStateSum
import Canon.Lemmas.FiniteGauge.SphereStateSpace
import Canon.Lemmas.FiniteGauge.StateSpaceIndependence
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.FullSkeletonColouring
import Canon.Lemmas.Triangulation.PrismSimplex
import Canon.Lemmas.Triangulation.Segment
import Canon.Lemmas.Triangulation.SimplexRange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# Checks of triangulated cylinders and of their state sum

* Cylinders: the two ends are disjoint and lie at the heights `0` and `1`, where they are the
  given triangulation; a cylinder over a triangulation of dimension `d` has dimension `d + 1`;
  every triangulation has a cylinder over it, the prism, whose vertices, simplices and number
  of top-dimensional simplices are given; the prism over the `2`-sphere is the example.
* Orientations: a cylinder over a triangulated manifold has at most one orientation; the prism
  has one, with the signs of the prism operator; over a point the sign of the edge is forced by
  the order of its ends; the opposite signs orient the cylinder over the opposite orientation.
* The space of the flat colourings: its dimension, its basis, the value `|G| ^ 3` on the
  `2`-sphere, its dimension on the prism, and that the flatness condition cannot be dropped.
* The state sum: it is the identity on the cylinder over a point, its matrix, its value for the
  trivial group, the effect of reversing the orientation and of a coboundary; the restrictions of
  a colouring to the two ends read its colours at the heights `1` and `0`; on the prism the two
  ends of a flat colouring differ by a gauge transformation, and for the function `ω = 1` the
  state sum is the average over the gauge transformations, a projection onto the invariant
  functions; for every `3`-cocycle the state space of the `2`-sphere has dimension `1`, so the
  state sum is not the identity there; on a surface it is idempotent, and its image does not
  depend on the triangulation or on the cylinder.
-/

namespace TriangulationB

universe u

/-! ### Two examples of cylinders -/

/-- The prism over the `2`-sphere, triangulated as the boundary of the `3`-simplex: a
triangulated cylinder with eight vertices over a closed surface. -/
noncomputable def sphereCylinder : (TriangulationB.simplexBoundaryB 2).Cylinder :=
  (TriangulationB.simplexBoundaryB 2).prism

-- inhabitant: Cylinder sphereCylinder

/-- The orientation of the prism over the `2`-sphere that induces on the top end the orientation
of the boundary of the `3`-simplex in which the triangle omitting the vertex `a` has the sign
`(-1) ^ a`. -/
noncomputable def sphereCylinderOrientation :
    sphereCylinder.Orientation (simplexBoundaryB.orientation 2) :=
  (TriangulationB.simplexBoundaryB 2).prismOrientation (simplexBoundaryB.orientation 2)
    (simplexBoundaryB.card_le 2)

-- inhabitant: Cylinder.Orientation sphereCylinderOrientation

namespace punit

/-- The cylinder over a point, triangulated by one edge: the bottom copy of the vertex is the
first vertex of the edge, at the height `0`, and the top copy is the second, at the height
`1`. -/
noncomputable def cylinder : punit.{u}.Cylinder where
  toTriangulationB := segment.{u}
  bottom := (Fin.castSuccOrderEmb : Fin 1 ↪o Fin 2)
  top := Fin.succOrderEmb 1
  bottom_mem s hs := segment.mem_faces.{u} ((Finset.map_nonempty).2 (punit.nonempty_of_mem s hs))
  top_mem s hs := segment.mem_faces.{u} ((Finset.map_nonempty).2 (punit.nonempty_of_mem s hs))
  toSingular_bottom s p := Prod.ext (Subsingleton.elim _ _)
    (segment.snd_toSingular_of_forall_eq_zero _ (fun i =>
      (Simplex.map_vertex _ _ s i).trans
        (congrArg (Fin.castSuccOrderEmb : Fin 1 ↪o Fin 2) (vertex_eq_zero s i))) p)
  toSingular_top s p := Prod.ext (Subsingleton.elim _ _)
    (segment.snd_toSingular_of_forall_eq_one _ (fun i =>
      (Simplex.map_vertex _ _ s i).trans
        (congrArg (Fin.succOrderEmb 1) (vertex_eq_zero s i))) p)

/-- The orientation of the cylinder over a point that induces the orientation `o` of the point,
in dimension `0`, on the top end: the sign of the edge, which runs from the bottom to the top, is
the sign of the point. -/
noncomputable def cylinderOrientation {o : punit.{u}.Orientation 0} :
    cylinder.{u}.Orientation o where
  sign _ := o.sign vertexSimplex.{u}
  boundary_eq t _ := by
    refine (segment.finsum_boundary.{u} (fun _ => ((o.sign vertexSimplex.{u} : ℤˣ) : ℤ)) t).trans ?_
    rw [finsum_simplex_zero.{u}]
    rfl

end punit

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

namespace Cylinder

/-! ### Cylinders -/

/-- The two ends of a cylinder are disjoint: the bottom copy of a vertex is never the top copy
of a vertex. -/
theorem bottom_ne_top (C : T.Cylinder) (i j : Fin T.numVertices) : C.bottom i ≠ C.top j := by
  intro h
  let si : T.Simplex 0 := ⟨{i}, T.singleton_mem i, Finset.card_singleton i⟩
  let sj : T.Simplex 0 := ⟨{j}, T.singleton_mem j, Finset.card_singleton j⟩
  have hs : si.map C.bottom C.bottom_mem = sj.map C.top C.top_mem := by
    apply Subtype.ext
    change Finset.map C.bottom.toEmbedding {i} = Finset.map C.top.toEmbedding {j}
    rw [Finset.map_singleton, Finset.map_singleton]
    exact congrArg _ h
  have p : stdSimplex ℝ (Fin (0 + 1)) := stdSimplex.vertex 0
  have h0 := C.toSingular_bottom si p
  have h1 := C.toSingular_top sj p
  rw [hs, h1] at h0
  exact zero_ne_one (congrArg (fun q : X × unitInterval => (q.2 : ℝ)) h0).symm

/-- A cylinder over a triangulation with `v` vertices has at least `2 * v` vertices, so the
exponent `V - v` of the normalisation of the state sum counts the vertices of the interior and
of one end. -/
theorem two_mul_numVertices_le_numVertices (C : T.Cylinder) :
    2 * T.numVertices ≤ C.toTriangulationB.numVertices := by
  have hinj : Function.Injective (Sum.elim C.bottom C.top) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (C.bottom.injective h)
    · exact absurd h (C.bottom_ne_top a b)
    · exact absurd h.symm (C.bottom_ne_top b a)
    · exact congrArg Sum.inr (C.top.injective h)
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← two_mul] at this

/-- The bottom copy of a simplex of `T`, as a closed simplex of the cylinder, is the closed
simplex of `T` at the height `0`. -/
theorem simplex_map_bottom (C : T.Cylinder) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    C.toTriangulationB.simplex (s.map C.bottom.toEmbedding) =
      (fun x => (x, (0 : unitInterval))) '' T.simplex s := by
  obtain ⟨d, hd⟩ : ∃ d, s.card = d + 1 :=
    ⟨s.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 (T.nonempty_of_mem s hs))).symm⟩
  let σ : T.Simplex d := ⟨s, hs, hd⟩
  rw [show T.simplex s = Set.range σ.toSingular from σ.range_toSingular_eq_simplex.symm,
    show C.toTriangulationB.simplex (s.map C.bottom.toEmbedding) =
      Set.range (σ.map C.bottom C.bottom_mem).toSingular from
        (σ.map C.bottom C.bottom_mem).range_toSingular_eq_simplex.symm, ← Set.range_comp]
  exact congrArg Set.range (funext fun p => C.toSingular_bottom σ p)

/-- The top copy of a simplex of `T`, as a closed simplex of the cylinder, is the closed simplex
of `T` at the height `1`. -/
theorem simplex_map_top (C : T.Cylinder) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    C.toTriangulationB.simplex (s.map C.top.toEmbedding) =
      (fun x => (x, (1 : unitInterval))) '' T.simplex s := by
  obtain ⟨d, hd⟩ : ∃ d, s.card = d + 1 :=
    ⟨s.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 (T.nonempty_of_mem s hs))).symm⟩
  let σ : T.Simplex d := ⟨s, hs, hd⟩
  rw [show T.simplex s = Set.range σ.toSingular from σ.range_toSingular_eq_simplex.symm,
    show C.toTriangulationB.simplex (s.map C.top.toEmbedding) =
      Set.range (σ.map C.top C.top_mem).toSingular from
        (σ.map C.top C.top_mem).range_toSingular_eq_simplex.symm, ← Set.range_comp]
  exact congrArg Set.range (funext fun p => C.toSingular_top σ p)

/-- The bottom end carries exactly the triangulation `T`: a simplex of the cylinder with a point
at the height `0` all of whose barycentric coordinates are positive is the bottom copy of a
simplex of `T`. -/
theorem exists_eq_map_bottom_of_snd_eq_zero (C : T.Cylinder) {e : ℕ}
    (t : C.toTriangulationB.Simplex e) (p : stdSimplex ℝ (Fin (e + 1))) (hp : ∀ i, 0 < p i)
    (h : (t.toSingular p).2 = 0) : ∃ s : T.Simplex e, t = s.map C.bottom C.bottom_mem :=
  C.exists_eq_map_bottom t p hp h

/-- The top end carries exactly the triangulation `T`: a simplex of the cylinder with a point at
the height `1` all of whose barycentric coordinates are positive is the top copy of a simplex of
`T`. -/
theorem exists_eq_map_top_of_snd_eq_one (C : T.Cylinder) {e : ℕ}
    (t : C.toTriangulationB.Simplex e) (p : stdSimplex ℝ (Fin (e + 1))) (hp : ∀ i, 0 < p i)
    (h : (t.toSingular p).2 = 1) : ∃ s : T.Simplex e, t = s.map C.top C.top_mem :=
  C.exists_eq_map_top t p hp h

/-- The vertices of the cylinder at the height `0` are the bottom copies of the vertices of
`T`. -/
theorem snd_toHomeomorph_vertex_eq_zero_iff (C : T.Cylinder)
    (w : Fin C.toTriangulationB.numVertices) :
    (C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)).2 = 0 ↔
      w ∈ Set.range C.bottom :=
  C.snd_vertex_eq_zero_iff w

/-- The vertices of the cylinder at the height `1` are the top copies of the vertices of `T`. -/
theorem snd_toHomeomorph_vertex_eq_one_iff (C : T.Cylinder)
    (w : Fin C.toTriangulationB.numVertices) :
    (C.toTriangulationB.toHomeomorph (C.toTriangulationB.complex.vertex w)).2 = 1 ↔
      w ∈ Set.range C.top :=
  C.snd_vertex_eq_one_iff w

/-- A triangulated cylinder over a triangulation without simplices of more than `d + 1` vertices
has no simplices of more than `d + 2` vertices, however its interior is triangulated: the
dimension of a cylinder is one more than the dimension of its ends. -/
theorem card_le_add_two (C : T.Cylinder) {d : ℕ} (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    {S : Finset (Fin C.toTriangulationB.numVertices)} (hS : S ∈ C.toTriangulationB.faces) :
    S.card ≤ d + 2 :=
  C.card_le hT S hS

end Cylinder

/-! ### The prism, a cylinder over every triangulation -/

/-- The vertices of the prism over `T` are a bottom copy and a top copy of every vertex of `T`,
and all bottom copies come before all top copies in the order of the vertices. -/
theorem prism_bottom_lt_top_and_range_union_eq_univ (T : TriangulationB X) :
    (∀ i j, T.prism.bottom i < T.prism.top j) ∧
      Set.range T.prism.bottom ∪ Set.range T.prism.top = Set.univ := by
  refine ⟨T.prism_bottom_lt_top, Set.eq_univ_of_forall fun u => ?_⟩
  induction u using Fin.addCases with
  | left a => exact Or.inl ⟨a, rfl⟩
  | right b => exact Or.inr ⟨b, rfl⟩

/-- The prism over a triangulation with `v` vertices has `2 * v` vertices. -/
theorem prism_numVertices_eq_two_mul (T : TriangulationB X) :
    T.prism.toTriangulationB.numVertices = 2 * T.numVertices :=
  (two_mul _).symm

/-- The simplices of the prism over `T`: the sets of the bottom copies of `a` and the top copies
of `b`, where `a ∪ b` is a simplex of `T` and no vertex of `b` comes before a vertex of `a`, as
in the decomposition of the product of a simplex with an interval into simplices. -/
theorem prism_mem_faces_iff_exists (T : TriangulationB X)
    (s : Finset (Fin T.prism.toTriangulationB.numVertices)) :
    s ∈ T.prism.toTriangulationB.faces ↔
      ∃ a b : Finset (Fin T.numVertices),
        s = a.map T.prism.bottom.toEmbedding ∪ b.map T.prism.top.toEmbedding ∧
          a ∪ b ∈ T.faces ∧ ∀ x ∈ a, ∀ y ∈ b, x ≤ y := by
  have key : ∀ a b : Finset (Fin T.numVertices),
      Finset.image (prismProj T.numVertices)
        (a.map (Fin.castAddOrderEmb T.numVertices).toEmbedding ∪
          b.map (Fin.natAddOrderEmb T.numVertices).toEmbedding) = a ∪ b := fun a b => by
    rw [image_prismProj, prismBottom_map_union_map, prismTop_map_union_map]
  constructor
  · intro hs
    have h := (mem_prism_faces_iff (T := T)).1 hs
    refine ⟨prismBottom (n := T.numVertices) s, prismTop (n := T.numVertices) s,
      prism_ext (prismBottom_map_union_map _ _).symm (prismTop_map_union_map _ _).symm, ?_,
      fun x hx y hy => h.2 y x (mem_prismTop.1 hy) (mem_prismBottom.1 hx)⟩
    exact (image_prismProj (n := T.numVertices) s) ▸ h.1
  · rintro ⟨a, b, rfl, hab, hle⟩
    refine (mem_prism_faces_iff (T := T)).2
      ⟨(key a b).symm ▸ hab, fun y x hy hx => hle x ?_ y ?_⟩
    · rw [← prismBottom_map_union_map a b]
      exact mem_prismBottom.2 hx
    · rw [← prismTop_map_union_map a b]
      exact mem_prismTop.2 hy

/-- The prism over a triangulation without simplices of dimension above `d` has `d + 1`
simplices of dimension `d + 1` over every `d`-simplex. -/
theorem natCard_simplex_prism (T : TriangulationB X) {d : ℕ}
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) :
    Nat.card (T.prism.toTriangulationB.Simplex (d + 1)) = Nat.card (T.Simplex d) * (d + 1) :=
  card_simplex_prism hT

namespace Cylinder

/-! ### Orientations of cylinders -/

/-- On a cylinder with two vertices over a triangulation with one vertex, in dimension `0`, the
sign of the edge is forced: it is the sign of the point if the bottom vertex comes first in the
order of the vertices of the cylinder, so that the edge runs from the bottom to the top, and the
opposite sign if the top vertex comes first. -/
theorem Orientation.sign_eq_of_numVertices_eq_two (C : T.Cylinder) (hT : T.numVertices = 1)
    (hC : C.toTriangulationB.numVertices = 2) {o : T.Orientation 0} (ε : C.Orientation o)
    (Δ : C.toTriangulationB.Simplex 1) (v : T.Simplex 0) (a : Fin T.numVertices) :
    ε.sign Δ = if C.bottom a < C.top a then o.sign v else -o.sign v := by
  have hsubT : Subsingleton (T.Simplex 0) := subsingleton_simplex_of_numVertices_eq hT
  have hsubW : Subsingleton (C.toTriangulationB.Simplex 1) :=
    subsingleton_simplex_of_numVertices_eq hC
  have hv : v.1 = {a} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 v.2.2
    rw [hb]
    exact congrArg _ (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  have h := ε.boundary_eq {C.top a} (C.toTriangulationB.singleton_mem _)
  have : Unique (T.Simplex 0) := ⟨⟨v⟩, fun _ => Subsingleton.elim _ _⟩
  have : Unique (C.toTriangulationB.Simplex 1) := ⟨⟨Δ⟩, fun _ => Subsingleton.elim _ _⟩
  rw [finsum_unique, finsum_unique, Subsingleton.elim (default : T.Simplex 0) v,
    Subsingleton.elim (default : C.toTriangulationB.Simplex 1) Δ] at h
  change ∑ i : Fin 2, (if Δ.1.erase (Δ.vertex i) = {C.top a} then
      (-1) ^ (i : ℕ) * ((ε.sign Δ : ℤˣ) : ℤ) else 0) =
    (if v.1.map C.top.toEmbedding = {C.top a} then ((o.sign v : ℤˣ) : ℤ) else 0) -
      (if v.1.map C.bottom.toEmbedding = {C.top a} then ((o.sign v : ℤˣ) : ℤ) else 0) at h
  have hbt := C.bottom_ne_top a a
  rw [Simplex.sum_boundary_edge, hv, Finset.map_singleton, Finset.map_singleton,
    RelEmbedding.coe_toEmbedding, RelEmbedding.coe_toEmbedding, if_pos rfl,
    if_neg (fun h' => hbt (Finset.singleton_injective h')), sub_zero] at h
  have hxy : Δ.vertex 0 < Δ.vertex 1 := Δ.vertex.strictMono (by decide)
  have hx := (Δ.vertex 0).isLt
  have hy := (Δ.vertex 1).isLt
  have hb := (C.bottom a).isLt
  have hc := (C.top a).isLt
  rw [Fin.lt_def] at hxy
  by_cases hlt : C.bottom a < C.top a
  · rw [if_pos hlt]
    rw [Fin.lt_def] at hlt
    have h1 : Δ.vertex 1 = C.top a := Fin.ext (by omega)
    have h0 : Δ.vertex 0 ≠ C.top a := fun h' => by
      rw [Fin.ext_iff] at h'
      omega
    rw [if_pos (congrArg _ h1), if_neg (fun h' => h0 (Finset.singleton_injective h')),
      sub_zero] at h
    exact Units.ext h
  · rw [if_neg hlt]
    rw [Fin.lt_def] at hlt
    have hne : (C.bottom a : ℕ) ≠ C.top a := fun h' => hbt (Fin.ext h')
    have h0 : Δ.vertex 0 = C.top a := Fin.ext (by omega)
    have h1 : Δ.vertex 1 ≠ C.top a := fun h' => by
      rw [Fin.ext_iff] at h'
      omega
    rw [if_neg (fun h' => h1 (Finset.singleton_injective h')), if_pos (congrArg _ h0),
      zero_sub] at h
    apply Units.ext
    rw [Units.val_neg, ← h, neg_neg]

/-- The cylinder over a point with one edge, running from the bottom to the top, is oriented
over every orientation of the point in dimension `0`: the edge gets the sign of the point. -/
theorem Orientation.exists_of_punit (o : punit.{u}.Orientation 0) :
    ∃ (C : punit.{u}.Cylinder) (ε : C.Orientation o), C.toTriangulationB.numVertices = 2 ∧
      (∀ a, C.bottom a < C.top a) ∧ Nonempty (C.toTriangulationB.Simplex 1) ∧
      ∀ Δ v, ε.sign Δ = o.sign v :=
  ⟨punit.cylinder, punit.cylinderOrientation, rfl, fun a => Fin.lt_def.2 (Nat.lt_succ_self a),
    ⟨segment.edge.{u}⟩, fun _ v => congrArg o.sign (punit.eq_vertexSimplex v).symm⟩

/-- The opposite sign is not an orientation: on a cylinder with two vertices over a point whose
edge runs from the bottom to the top, no orientation gives to the edge the opposite of the sign
of the point. -/
theorem Orientation.not_exists_sign_eq_neg (C : T.Cylinder) (hT : T.numVertices = 1)
    (hC : C.toTriangulationB.numVertices = 2) (a : Fin T.numVertices) (hlt : C.bottom a < C.top a)
    {o : T.Orientation 0} (Δ : C.toTriangulationB.Simplex 1) (v : T.Simplex 0) :
    ¬ ∃ ε : C.Orientation o, ε.sign Δ = -o.sign v := by
  rintro ⟨ε, h⟩
  rw [Orientation.sign_eq_of_numVertices_eq_two C hT hC ε Δ v a, if_pos hlt] at h
  exact absurd (congrArg (fun x : ℤˣ => (x : ℤ)) h)
    (by rcases Int.units_eq_one_or (o.sign v) with h1 | h1 <;> rw [h1] <;> decide)

/-- Reversing an orientation of a cylinder: the opposite signs form an orientation of the
cylinder over the opposite orientation of `T`. -/
theorem Orientation.exists_sign_eq_neg (C : T.Cylinder) {d : ℕ} {o : T.Orientation d}
    (ε : C.Orientation o) : ∃ ε' : C.Orientation o.neg, ∀ Δ, ε'.sign Δ = -ε.sign Δ := by
  refine ⟨⟨fun Δ => -ε.sign Δ, fun t ht => ?_⟩, fun _ => rfl⟩
  have h := ε.boundary_eq t ht
  have hT := Fintype.ofFinite (T.Simplex d)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h ⊢
  have hl : ∀ s : C.toTriangulationB.Simplex (d + 1), (∑ i : Fin (d + 2),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * ((-ε.sign s : ℤˣ) : ℤ) else 0)) =
      -∑ i : Fin (d + 2),
        (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * ((ε.sign s : ℤˣ) : ℤ) else 0) := by
    intro s
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Units.val_neg, mul_neg]
    · exact neg_zero.symm
  have hr : ∀ s : T.Simplex d,
      ((if s.1.map C.top.toEmbedding = t then ((o.neg.sign s : ℤˣ) : ℤ) else 0) -
        (if s.1.map C.bottom.toEmbedding = t then ((o.neg.sign s : ℤˣ) : ℤ) else 0)) =
      -((if s.1.map C.top.toEmbedding = t then ((o.sign s : ℤˣ) : ℤ) else 0) -
        (if s.1.map C.bottom.toEmbedding = t then ((o.sign s : ℤˣ) : ℤ) else 0)) := by
    intro s
    rw [Orientation.neg_sign, Units.val_neg]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun s _ => hl s, Finset.sum_congr rfl fun s _ => hr s,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib, h]

/-- A triangulated cylinder over a triangulated manifold has at most one orientation: if the
space is locally Euclidean of dimension `d`, as a surface is for `d = 2`, two orientations of a
cylinder over the same orientation of `T` in dimension `d` are equal, however the interior of
the cylinder is triangulated.  So the signs in the state sum are no additional choice. -/
theorem Orientation.eq_of_chartedSpace {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    {C : T.Cylinder} {o : T.Orientation d} (ε ε' : C.Orientation o) : ε = ε' :=
  (Orientation.subsingleton_of_chartedSpace C o).elim ε ε'

/-- A triangulated cylinder has at most one orientation in the top dimension: if `T` has no
simplices of dimension above `d`, two orientations of a cylinder over the same orientation of
`T` in dimension `d` are equal. -/
theorem Orientation.eq_of_forall_card_le {C : T.Cylinder} {d : ℕ} {o : T.Orientation d}
    (ε ε' : C.Orientation o) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) : ε = ε' :=
  ε.eq_of_base_card_le ε' hT

/-- The prism over a triangulation oriented in dimension `d`, without simplices of higher
dimension, has an orientation. -/
theorem Orientation.nonempty_prism {d : ℕ} (o : T.Orientation d)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) : Nonempty (T.prism.Orientation o) :=
  ⟨T.prismOrientation o hT⟩

/-- The signs of the prism are those of the prism operator: for every orientation of the prism
over `T`, oriented by `o` in dimension `d` and without simplices of higher dimension, the
`(d + 1)`-simplex with the bottom copies of `a` and the top copies of `b` over the `d`-simplex
`s = a ∪ b` has the sign `(-1) ^ (i + 1) * o.sign s`, where `i` is the number of elements of
`a`. -/
theorem Orientation.sign_prism_eq {d : ℕ} {o : T.Orientation d} (ε : T.prism.Orientation o)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (Δ : T.prism.toTriangulationB.Simplex (d + 1))
    (s : T.Simplex d) (a b : Finset (Fin T.numVertices))
    (hΔ : Δ.1 = a.map T.prism.bottom.toEmbedding ∪ b.map T.prism.top.toEmbedding)
    (hs : a ∪ b = s.1) : ε.sign Δ = (-1) ^ (a.card + 1) * o.sign s := by
  have hb : prismBottom (n := T.numVertices) Δ.1 = a :=
    (congrArg prismBottom hΔ).trans (prismBottom_map_union_map a b)
  have ht : prismTop (n := T.numVertices) Δ.1 = b :=
    (congrArg prismTop hΔ).trans (prismTop_map_union_map a b)
  have h := ε.sign_prism hT Δ s ((image_prismProj (n := T.numVertices) Δ.1).trans
    ((congrArg₂ (· ∪ ·) hb ht).trans hs))
  rwa [hb] at h

/-- A cylinder without simplices of dimension `d + 1` over a triangulation without simplices of
dimension `d` is oriented by the empty family of signs: in a dimension `d` above the dimension
of `T` an orientation carries no information. -/
theorem Orientation.nonempty_of_isEmpty (C : T.Cylinder) {d : ℕ} (o : T.Orientation d)
    [IsEmpty (T.Simplex d)] [IsEmpty (C.toTriangulationB.Simplex (d + 1))] :
    Nonempty (C.Orientation o) :=
  ⟨⟨fun Δ => isEmptyElim Δ, fun _ _ => (finsum_of_isEmpty _).trans (finsum_of_isEmpty _).symm⟩⟩

end Cylinder

open simplexBoundaryB in
/-- The prism over the `2`-sphere, the boundary of the `3`-simplex, has twelve tetrahedra, three
over each of the four triangles. -/
theorem sphereCylinder_natCard_simplex :
    Nat.card (sphereCylinder.toTriangulationB.Simplex 3) = 12 :=
  simplexBoundaryB.card_simplex_prism 2

open simplexBoundaryB in
/-- A sign on the prism over the `2`-sphere, whose vertices are the bottom copies `0, …, 3` and
the top copies `4, …, 7` of the vertices of the boundary of the `3`-simplex: for every
orientation over the orientation in which the triangle omitting the vertex `a` has the sign
`(-1) ^ a`, the tetrahedron with the bottom copies of the vertices `0`, `1` and the top copies of
the vertices `1`, `2`, the second of the three tetrahedra over the triangle `012`, has the sign
`1`. -/
theorem sphereCylinder_sign_eq_one
    (ε : sphereCylinder.Orientation (simplexBoundaryB.orientation 2))
    (Δ : sphereCylinder.toTriangulationB.Simplex 3)
    (hΔ : Δ.1 = ({0, 1, 5, 6} : Finset (Fin (4 + 4)))) : ε.sign Δ = 1 := by
  have hs : Finset.image (prismProj 4) Δ.1 = (facet (n := 2) 3).1 := by
    rw [hΔ]
    exact (by decide : Finset.image (prismProj 4) ({0, 1, 5, 6} : Finset (Fin (4 + 4))) =
      (Finset.univ.erase 3 : Finset (Fin 4)))
  have hb : (prismBottom (n := 4) ({0, 1, 5, 6} : Finset (Fin (4 + 4)))).card = 2 := by decide
  rw [Cylinder.Orientation.sign_prism ε (card_le 2) Δ (facet (n := 2) 3) hs,
    orientation_sign_facet, hΔ]
  change (-1 : ℤˣ) ^ ((prismBottom (n := 4) ({0, 1, 5, 6} : Finset (Fin (4 + 4)))).card + 1) *
    (-1) ^ ((3 : Fin 4) : ℕ) = 1
  rw [hb]
  decide

open simplexBoundaryB in
/-- Giving the sign `1` to every tetrahedron of the prism over the `2`-sphere is not an
orientation over the orientation of the boundary of the `3`-simplex. -/
theorem sphereCylinder_not_exists_sign_eq_one :
    ¬ ∃ ε : sphereCylinder.Orientation (simplexBoundaryB.orientation 2), ∀ Δ, ε.sign Δ = 1 := by
  rintro ⟨ε, hε⟩
  have hmem : ({0, 1, 2, 6} : Finset (Fin (4 + 4))) ∈ sphereCylinder.toTriangulationB.faces :=
    (mem_prism_faces_iff (T := TriangulationB.simplexBoundaryB 2)).2
      ⟨⟨(by decide : (Finset.image (prismProj 4)
          ({0, 1, 2, 6} : Finset (Fin (4 + 4)))).Nonempty),
        (by decide : Finset.image (prismProj 4) ({0, 1, 2, 6} : Finset (Fin (4 + 4))) ≠
          (Finset.univ : Finset (Fin 4)))⟩,
        (by decide : ∀ a b : Fin 4, Fin.natAdd 4 a ∈ ({0, 1, 2, 6} : Finset (Fin (4 + 4))) →
          Fin.castAdd 4 b ∈ ({0, 1, 2, 6} : Finset (Fin (4 + 4))) → b ≤ a)⟩
  have hc : ({0, 1, 2, 6} : Finset (Fin (4 + 4))).card = 3 + 1 := by decide
  have hs : Finset.image (prismProj 4) ({0, 1, 2, 6} : Finset (Fin (4 + 4))) =
      (facet (n := 2) 3).1 :=
    (by decide : Finset.image (prismProj 4) ({0, 1, 2, 6} : Finset (Fin (4 + 4))) =
      (Finset.univ.erase 3 : Finset (Fin 4)))
  have hb : (prismBottom (n := 4) ({0, 1, 2, 6} : Finset (Fin (4 + 4)))).card = 3 := by decide
  have h := (hε ⟨_, hmem, hc⟩).symm.trans
    (Cylinder.Orientation.sign_prism ε (card_le 2) ⟨_, hmem, hc⟩ (facet (n := 2) 3) hs)
  rw [orientation_sign_facet] at h
  change (1 : ℤˣ) =
    (-1) ^ ((prismBottom (n := 4) ({0, 1, 2, 6} : Finset (Fin (4 + 4)))).card + 1) *
      (-1) ^ ((3 : Fin 4) : ℕ) at h
  rw [hb] at h
  exact absurd h (by decide)

/-! ### The space of the flat colourings -/

namespace ColouringSpace

/-- For a finite group the dimension of the space of the flat colourings is the number of flat
colourings. -/
theorem finrank_eq [Finite G] (T : TriangulationB X) :
    Module.finrank ℂ (T.ColouringSpace G) = Nat.card (T.FlatColouring G) := by
  have := Cylinder.finite_flatColouring (G := G) T
  have := Fintype.ofFinite (T.FlatColouring G)
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_fintype_fun_eq_card ℂ

/-- For a finite group the flat colourings form a basis of the space of the flat colourings: the
basis vector of a colouring `γ` is the function that is `1` at `γ` and `0` at the other
colourings. -/
theorem exists_basis [Finite G] (T : TriangulationB X) :
    ∃ b : Module.Basis (T.FlatColouring G) ℂ (T.ColouringSpace G),
      ∀ γ γ' : T.FlatColouring G, b γ γ' = open Classical in if γ' = γ then 1 else 0 := by
  classical
  have := Cylinder.finite_flatColouring (G := G) T
  exact ⟨Pi.basisFun ℂ (T.FlatColouring G), fun γ γ' =>
    (congrFun (Pi.basisFun_apply ℂ (T.FlatColouring G) γ) γ').trans (Pi.single_apply γ 1 γ')⟩

/-- The space of the flat colourings of the `2`-sphere, triangulated as the boundary of the
`3`-simplex, by a finite group `G` has dimension `|G| ^ 3`: a flat colouring is given by the
colours of the three edges at one vertex. -/
theorem finrank_of_simplexBoundary [Finite G] (K : AbstractSimplicialComplex (Fin 4))
    (hK : ∀ s : Finset (Fin 4), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) :
    Module.finrank ℂ ((TriangulationB.ofHomeomorph K e).ColouringSpace G) = Nat.card G ^ 3 := by
  rw [finrank_eq]
  refine FlatColouring.natCard_of_forall_card_le_three rfl fun s hs hcard => (hK s).2 ⟨hs, ?_⟩
  rintro rfl
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := rfl
  omega

/-- The space of the flat colourings of the prism over `T` has the dimension of the space of the
flat colourings of `T` times `|G| ^ v`, for the `v` vertices of `T`: a flat colouring of the
prism is given by its restriction to the top end and the colours of the `v` vertical edges. -/
theorem finrank_prism [Finite G] (T : TriangulationB X) :
    Module.finrank ℂ (T.prism.toTriangulationB.ColouringSpace G) =
      Module.finrank ℂ (T.ColouringSpace G) * Nat.card G ^ T.numVertices := by
  have hbij : Function.Bijective
      (fun p : T.FlatColouring G × (Fin T.numVertices → G) => p.1.prismColouring p.2) := by
    constructor
    · rintro ⟨γ, h⟩ ⟨γ', h'⟩ hp
      have hγ : γ = γ' := by
        have h1 := congrArg T.prism.restrictTop hp
        rwa [FlatColouring.restrictTop_prismColouring,
          FlatColouring.restrictTop_prismColouring] at h1
      subst hγ
      exact congrArg (Prod.mk γ) (γ.prismColouring_injective hp)
    · intro c
      exact ⟨(T.prism.restrictTop c, _), c.eq_prismColouring.symm⟩
  rw [finrank_eq, finrank_eq, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod,
    Nat.card_fun, Nat.card_fin]

/-- The flatness condition matters: for a triangulation with a triangle and a finite group with
more than one element, the space of the flat colourings is not isomorphic to the space of the
functions on all colourings of the edges. -/
theorem not_nonempty_linearEquiv [Finite G] [Nontrivial G] (s : T.Simplex 2) :
    ¬ Nonempty (T.ColouringSpace G ≃ₗ[ℂ] ((T.Simplex 1 → G) → ℂ)) := by
  rintro ⟨φ⟩
  have := Fintype.ofFinite G
  have := Cylinder.finite_flatColouring (G := G) T
  have := Fintype.ofFinite (T.FlatColouring G)
  have h := φ.finrank_eq
  rw [finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] at h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine absurd h (Fintype.card_lt_of_injective_of_notMem
    (fun c : T.FlatColouring G => c.1) Subtype.val_injective (b := fun _ => g) ?_).ne
  rintro ⟨c, hc⟩
  have hc' : ∀ t, c.1 t = g := fun t => congrFun hc t
  have hflat : c.1 _ * c.1 _ = c.1 _ := c.2 s
  rw [hc', hc', hc'] at hflat
  exact hg (mul_eq_left.1 hflat)

end ColouringSpace

/-! ### The state sum of a cylinder -/

namespace Cylinder

/-- On a cylinder with two vertices over a triangulation with one vertex, with an edge joining
the two vertices, the state sum is the identity for every finite group `G` and every function
`ω`: the `|G|` flat colourings of the edge have the weight `1`, and the normalisation is
`1 / |G|`. -/
theorem stateSum_eq_id_of_numVertices_eq_two (C : T.Cylinder) (hT : T.numVertices = 1)
    (hC : C.toTriangulationB.numVertices = 2) (Δ : C.toTriangulationB.Simplex 1)
    {o : T.Orientation 2} (ε : C.Orientation o) (G : Type*) [Group G] [Finite G]
    (ω : G → G → G → Circle) : C.stateSum ε ω = LinearMap.id := by
  have hsub : Subsingleton (T.FlatColouring G) :=
    FlatColouring.subsingleton_of_numVertices_le_one hT.le
  have h3 : IsEmpty (C.toTriangulationB.Simplex 3) :=
    isEmpty_simplex_of_numVertices_lt (by omega)
  have := finite_flatColouring (G := G) C.toTriangulationB
  have := Fintype.ofFinite (C.toTriangulationB.FlatColouring G)
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine LinearMap.ext fun f => funext fun γ => ?_
  have hc : ∀ c : C.toTriangulationB.FlatColouring G, C.restrictTop c = γ := fun c =>
    Subsingleton.elim _ _
  have hb : ∀ c : C.toTriangulationB.FlatColouring G, C.restrictBottom c = γ := fun c =>
    Subsingleton.elim _ _
  have hw : ∀ c : C.toTriangulationB.FlatColouring G, ε.weight ω c = 1 := fun c => by
    rw [Orientation.weight, finprod_of_isEmpty]
  rw [stateSum_apply, LinearMap.id_apply]
  simp only [hc, hb, hw, if_true, Circle.coe_one, one_mul]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, FlatColouring.natCard_of_numVertices_eq_two hC Δ,
    hC, hT, show 2 - 1 = 1 from rfl, pow_one]
  exact inv_mul_cancel_left₀ hG _

/-- The cylinder over a point with one edge has an orientation in dimension `2`, and its state
sum is the identity for every finite group and every function `ω`. -/
theorem exists_stateSum_eq_id :
    ∃ (C : punit.{u}.Cylinder) (o : punit.{u}.Orientation 2) (ε : C.Orientation o),
      C.toTriangulationB.numVertices = 2 ∧
      ∀ (G : Type) [Group G] [Finite G] (ω : G → G → G → Circle),
        C.stateSum ε ω = LinearMap.id := by
  have h2 : IsEmpty (punit.{u}.Simplex 2) := punit.isEmpty_simplex (by decide)
  have h3 : IsEmpty (punit.cylinder.{u}.toTriangulationB.Simplex (2 + 1)) :=
    isEmpty_simplex_of_numVertices_lt (by decide)
  obtain ⟨ε⟩ := Orientation.nonempty_of_isEmpty punit.cylinder.{u}
    (punit.orientation.{u} (by decide : 0 < 2))
  exact ⟨punit.cylinder, _, ε, rfl, fun G _ _ ω =>
    stateSum_eq_id_of_numVertices_eq_two _ rfl rfl segment.edge.{u} ε G ω⟩

open Classical in
/-- The matrix of the state sum: the basis vector of a flat colouring `γ` of the bottom end goes
to the function whose value at a flat colouring `γ'` of the top end is the normalised sum of the
weights of the flat colourings of the cylinder that restrict to `γ` at the bottom and to `γ'`
at the top. -/
theorem stateSum_indicator_apply [Finite G] (C : T.Cylinder) {o : T.Orientation 2}
    (ε : C.Orientation o) (ω : G → G → G → Circle) (γ γ' : T.FlatColouring G) :
    C.stateSum ε ω (fun x => if x = γ then 1 else 0) γ' =
      ((Nat.card G : ℂ)⁻¹) ^ (C.toTriangulationB.numVertices - T.numVertices) *
        ∑ᶠ c : C.toTriangulationB.FlatColouring G,
          if C.restrictBottom c = γ ∧ C.restrictTop c = γ' then (ε.weight ω c : ℂ) else 0 := by
  refine (stateSum_apply C ε ω _ γ').trans ?_
  congr 1
  refine finsum_congr fun c => ?_
  by_cases h1 : C.restrictTop c = γ' <;> by_cases h2 : C.restrictBottom c = γ <;> simp [h1, h2]

/-- For the trivial group there is one flat colouring, and the state sum is the multiplication
by the product of the weights `ω (1, 1, 1) ^ ε(Δ)` of the tetrahedra. -/
theorem stateSum_of_subsingleton [Subsingleton G] (C : T.Cylinder) {o : T.Orientation 2}
    (ε : C.Orientation o) (ω : G → G → G → Circle) :
    C.stateSum ε ω =
      ((∏ᶠ s : C.toTriangulationB.Simplex 3, ω 1 1 1 ^ ((ε.sign s : ℤˣ) : ℤ) : Circle) : ℂ) •
        LinearMap.id := by
  have hsubT : Subsingleton (T.FlatColouring G) :=
    ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
  have hsubW : Subsingleton (C.toTriangulationB.FlatColouring G) :=
    ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
  let c₀ : C.toTriangulationB.FlatColouring G := ⟨fun _ => 1, fun _ => mul_one 1⟩
  have : Unique (C.toTriangulationB.FlatColouring G) := ⟨⟨c₀⟩, fun _ => Subsingleton.elim _ _⟩
  refine LinearMap.ext fun f => funext fun γ => ?_
  refine (stateSum_apply C ε ω f γ).trans ?_
  have hw : ε.weight ω default =
      ∏ᶠ s : C.toTriangulationB.Simplex 3, ω 1 1 1 ^ ((ε.sign s : ℤˣ) : ℤ) :=
    finprod_congr fun s => by
      have h1 : ∀ x : G, x = 1 := fun x => Subsingleton.elim x 1
      rw [h1 ((default : C.toTriangulationB.FlatColouring G) (s.edge 0 1 (by decide))),
        h1 ((default : C.toTriangulationB.FlatColouring G) (s.edge 1 2 (by decide))),
        h1 ((default : C.toTriangulationB.FlatColouring G) (s.edge 2 3 (by decide)))]
  rw [finsum_unique, if_pos (Subsingleton.elim _ _),
    Subsingleton.elim (C.restrictBottom default) γ, Nat.card_of_subsingleton (1 : G),
    Nat.cast_one, inv_one, one_pow, one_mul, hw]
  rfl

/-- Reversing the orientation of the cylinder inverts the weights: the state sum for the opposite
signs is the state sum for the inverse function `ω⁻¹`. -/
theorem stateSum_of_sign_eq_neg [Finite G] (C : T.Cylinder) {o o' : T.Orientation 2}
    (ε : C.Orientation o) (ε' : C.Orientation o') (h : ∀ Δ, ε'.sign Δ = -ε.sign Δ)
    (ω : G → G → G → Circle) :
    C.stateSum ε' ω = C.stateSum ε fun a b c => (ω a b c)⁻¹ := by
  have hw : ∀ c, ε'.weight ω c = ε.weight (fun a b c => (ω a b c)⁻¹) c := by
    intro c
    refine finprod_congr fun s => ?_
    rw [h s, Units.val_neg, zpow_neg, inv_zpow]
  refine LinearMap.ext fun f => funext fun γ => ?_
  rw [stateSum_apply, stateSum_apply]
  simp only [hw]

/-- Cohomologous functions have conjugate state sums: for the coboundary
`β (y, z) * β (xy, z)⁻¹ * β (x, yz) * β (x, y)⁻¹` of a function `β` of two group elements the state
sum is the state sum for the constant function `1`, conjugated by the multiplication with the
product `B γ` of the values `β (γ₀₁, γ₁₂) ^ ε(s)` on the triangles `s` of `T`.  With the opposite
exponents in the weights it would be conjugated by the multiplication with the inverse. -/
theorem stateSum_coboundary [Finite G] (C : T.Cylinder) {o : T.Orientation 2}
    (ε : C.Orientation o) (β : G → G → Circle) (B : T.FlatColouring G → Circle)
    (hB : ∀ γ, B γ = ∏ᶠ s : T.Simplex 2, β (γ (s.edge 0 1 (by decide)))
      (γ (s.edge 1 2 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ))
    (f : T.ColouringSpace G) (γ : T.FlatColouring G) :
    C.stateSum ε (fun x y z => β y z * (β (x * y) z)⁻¹ * β x (y * z) * (β x y)⁻¹)
        (fun γ' => (B γ' : ℂ) * f γ') γ =
      (B γ : ℂ) * C.stateSum ε (fun _ _ _ => 1) f γ :=
  stateSum_coboundary_apply C ε β B hB f γ

/-- The restriction to the top end reads the colours at the height `1`: the colour that the
restriction of a flat colouring `c` of the cylinder gives to an edge `e` of `T` is the colour
that `c` gives to the edge of the cylinder that is the edge `e` at the height `1`. -/
theorem restrictTop_apply_of_simplex_eq (C : T.Cylinder) (c : C.toTriangulationB.FlatColouring G)
    (e : T.Simplex 1) (e' : C.toTriangulationB.Simplex 1)
    (h : C.toTriangulationB.simplex e'.1 = (fun x => (x, (1 : unitInterval))) '' T.simplex e.1) :
    C.restrictTop c e = c e' :=
  congrArg c (Subtype.ext (eq_of_simplex_eq (e.map C.top C.top_mem).2.1 e'.2.1
    ((C.simplex_map_top e.2.1).trans h.symm)))

/-- The restriction to the bottom end reads the colours at the height `0`: the colour that the
restriction of a flat colouring `c` of the cylinder gives to an edge `e` of `T` is the colour
that `c` gives to the edge of the cylinder that is the edge `e` at the height `0`. -/
theorem restrictBottom_apply_of_simplex_eq (C : T.Cylinder)
    (c : C.toTriangulationB.FlatColouring G) (e : T.Simplex 1) (e' : C.toTriangulationB.Simplex 1)
    (h : C.toTriangulationB.simplex e'.1 = (fun x => (x, (0 : unitInterval))) '' T.simplex e.1) :
    C.restrictBottom c e = c e' :=
  congrArg c (Subtype.ext (eq_of_simplex_eq (e.map C.bottom C.bottom_mem).2.1 e'.2.1
    ((C.simplex_map_bottom e.2.1).trans h.symm)))

/-- The two ends of a flat colouring of the prism differ by a gauge transformation: the
restriction to the bottom end is `h a * γ_ab * (h b)⁻¹` on the edge `a < b`, for the restriction
`γ` to the top end and a function `h` on the vertices of `T`. -/
theorem exists_restrictBottom_prism_eq (c : T.prism.toTriangulationB.FlatColouring G) :
    ∃ h : Fin T.numVertices → G, ∀ e : T.Simplex 1,
      T.prism.restrictBottom c e =
        h (e.vertex 0) * T.prism.restrictTop c e * (h (e.vertex 1))⁻¹ := by
  refine ⟨fun a => c.pairValue (T.prism.bottom a) (T.prism.top a), fun e => ?_⟩
  have h1 : T.prism.restrictBottom c = (T.prism.restrictTop c).gauge _ :=
    (congrArg T.prism.restrictBottom c.eq_prismColouring).trans
      (FlatColouring.restrictBottom_prismColouring _ _)
  exact congrArg (fun c' : T.FlatColouring G => c' e) h1

/-- The state sum of the prism for the function `ω = 1` is the average over the gauge
transformations: it sends `f` to the function whose value at `γ` is the average of `f` over the
gauge transforms of `γ`, the flat colourings `h a * γ_ab * (h b)⁻¹` for the `|G| ^ v` functions
`h` on the vertices of `T`. -/
theorem exists_stateSum_prism_one_eq_average [Finite G] (T : TriangulationB X) :
    ∃ act : (Fin T.numVertices → G) → T.FlatColouring G → T.FlatColouring G,
      (∀ h γ (e : T.Simplex 1), act h γ e = h (e.vertex 0) * γ e * (h (e.vertex 1))⁻¹) ∧
      ∀ {o : T.Orientation 2} (ε : T.prism.Orientation o) (f : T.ColouringSpace G)
        (γ : T.FlatColouring G),
        T.prism.stateSum ε (fun _ _ _ => 1) f γ =
          (Nat.card G : ℂ)⁻¹ ^ T.numVertices * ∑ᶠ h : Fin T.numVertices → G, f (act h γ) :=
  ⟨fun h γ => γ.gauge h, fun _ _ _ => rfl, fun ε f γ => stateSum_prism_one ε f γ⟩

/-- The state sum of the prism for the function `ω = 1` is idempotent. -/
theorem stateSum_prism_one_isIdempotentElem [Finite G] {o : T.Orientation 2}
    (ε : T.prism.Orientation o) :
    IsIdempotentElem (T.prism.stateSum (G := G) ε fun _ _ _ => 1) :=
  isIdempotentElem_stateSum_prism_one ε

/-- The image of the state sum of the prism for the function `ω = 1`, the state space, consists
of the gauge invariant functions: those with the same value at a flat colouring `γ` and at its
gauge transforms `h a * γ_ab * (h b)⁻¹`. -/
theorem mem_range_stateSum_prism_one_iff [Finite G] {o : T.Orientation 2}
    (ε : T.prism.Orientation o) (f : T.ColouringSpace G) :
    f ∈ LinearMap.range (T.prism.stateSum ε fun _ _ _ => 1) ↔
      ∀ (h : Fin T.numVertices → G) (γ γ' : T.FlatColouring G),
        (∀ e : T.Simplex 1, γ' e = h (e.vertex 0) * γ e * (h (e.vertex 1))⁻¹) → f γ' = f γ := by
  constructor
  · rintro ⟨g, rfl⟩ h γ γ' hγ'
    rw [show γ' = γ.gauge h from FlatColouring.ext' hγ']
    exact stateSum_prism_one_gauge ε g γ h
  · intro hf
    exact ⟨f, stateSum_prism_one_of_gauge_invariant ε f
      fun h γ => hf h γ (γ.gauge h) fun _ => rfl⟩

/-- The state space of the `2`-sphere is one-dimensional: when the surface is triangulated as
the boundary of the `3`-simplex, for every orientation, every triangulated cylinder over it with
an orientation, every finite group and every `3`-cocycle `ω` with values in the circle group,
the image of the state sum has dimension `1`. -/
theorem finrank_range_stateSum_of_simplexBoundary [Finite G]
    {K : AbstractSimplicialComplex (Fin 4)}
    (hK : ∀ s : Finset (Fin 4), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) {o : (TriangulationB.ofHomeomorph K e).Orientation 2}
    (C : (TriangulationB.ofHomeomorph K e).Cylinder) (ε : C.Orientation o)
    {ω : G → G → G → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) :
    Module.finrank ℂ (LinearMap.range (C.stateSum ε ω)) = 1 :=
  finrank_range_stateSum_of_faces_iff hK e C ε hω

/-- The state sum of a triangulated cylinder over a triangulated surface is idempotent for every
`3`-cocycle `ω` with values in the circle group: the normalisation `|G| ^ (-(V - v))` makes it a
projector, whatever the triangulation of the cylinder. -/
theorem stateSum_isIdempotentElem [Finite G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {o : T.Orientation 2} (C : T.Cylinder) (ε : C.Orientation o) {ω : G → G → G → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) : IsIdempotentElem (C.stateSum ε ω) :=
  (FiniteGauge.PrincipalBundleB.isIdempotentElem_and_range_of_apply_colouring hω o _
    (C.stateSum_apply_colouring (fun _ hs => T.card_le_of_chartedSpace hs) ε hω)).1

/-- The state space does not depend on the triangulation: for a `3`-cocycle `ω` and two
triangulations of a surface with orientations that have the same fundamental class, the images
of the state sums of any two triangulated cylinders over them, with any orientations, are
isomorphic.  In particular the triangulation of the interior of the cylinder, the order of the
vertices and the signs of the tetrahedra do not matter. -/
theorem nonempty_range_stateSum_linearEquiv [Finite G] {ω : G → G → G → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {T T' : TriangulationB X} {o : T.Orientation 2} {o' : T'.Orientation 2}
    (h : T.fundamentalClass o = T'.fundamentalClass o') (C : T.Cylinder) (ε : C.Orientation o)
    (C' : T'.Cylinder) (ε' : C'.Orientation o') :
    Nonempty (LinearMap.range (C.stateSum ε ω) ≃ₗ[ℂ] LinearMap.range (C'.stateSum ε' ω)) :=
  FiniteGauge.nonempty_range_stateSum_linearEquiv_of_fundamentalClass_eq hω o o' h C ε C' ε'

end Cylinder

/-- The state space of the `2`-sphere computed on the prism over the boundary of the `3`-simplex
with its orientation: for every finite group and every `3`-cocycle with values in the circle
group the image of the state sum has dimension `1`. -/
theorem sphereCylinder_finrank_range_stateSum [Finite G] {ω : G → G → G → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    Module.finrank ℂ (LinearMap.range (sphereCylinder.stateSum sphereCylinderOrientation ω)) =
      1 :=
  Cylinder.finrank_range_stateSum_simplexBoundary sphereCylinder sphereCylinderOrientation hω

/-- On the `2`-sphere the state sum is not the identity: for a finite group with more than one
element and a `3`-cocycle, the image of the state sum of the prism over the boundary of the
`3`-simplex is a line in the space of the flat colourings, which has the dimension `|G| ^ 3`. -/
theorem sphereCylinder_stateSum_ne_id [Finite G] [Nontrivial G] {ω : G → G → G → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    sphereCylinder.stateSum sphereCylinderOrientation ω ≠ LinearMap.id := by
  intro h
  have h1 := sphereCylinder_finrank_range_stateSum (G := G) hω
  have h3 : Module.finrank ℂ ((TriangulationB.simplexBoundaryB 2).ColouringSpace G) =
      Nat.card G ^ 3 :=
    ColouringSpace.finrank_of_simplexBoundary (AbstractSimplicialComplex.simplexBoundaryB 2)
      (fun _ => Iff.rfl) (Homeomorph.refl _)
  rw [h, LinearMap.range_id, finrank_top, h3] at h1
  exact absurd h1 (Nat.one_lt_pow (by decide) Finite.one_lt_card).ne'

end TriangulationB
