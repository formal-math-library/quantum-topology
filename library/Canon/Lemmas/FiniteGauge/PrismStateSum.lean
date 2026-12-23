/-
The untwisted state sum of the prism is the average over gauge transformations.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.Triangulation.OrdSimplex
import Canon.Lemmas.Triangulation.Prism

/-!
# The state sum of the prism for the trivial cocycle

Let `T` be a triangulation with `v` vertices and `G` a finite group.  A function `h` on the
vertices of `T` acts on the flat `G`-colourings of `T` by the gauge transformation
`γ_ab ↦ h a * γ_ab * (h b)⁻¹`.  A flat colouring of the prism over `T` is determined by its
restriction `γ` to the top end and the colours `h a` of the vertical edges, which are arbitrary;
its restriction to the bottom end is then the gauge transform of `γ` by `h`.  Hence the state sum
operator of the prism for the function `ω = 1`, with any orientation, is the average over the
gauge transformations, the projection onto the gauge invariant functions.

## Main definitions and results

* `TriangulationB.FlatColouring.gauge`: the gauge transform of a flat colouring.
* `TriangulationB.FlatColouring.pairValue`: the colour of a pair of vertices.
* `TriangulationB.FlatColouring.prismColouring`: the flat colouring of the prism with given top
  restriction and vertical colours; `TriangulationB.FlatColouring.eq_prismColouring`,
  `TriangulationB.FlatColouring.prismColouring_injective`,
  `TriangulationB.FlatColouring.range_prismColouring`: these are all the flat colourings of the
  prism, each once.
* `TriangulationB.Cylinder.stateSum_prism_one`: the state sum of the prism for `ω = 1` is the
  average over the gauge transformations.
* `TriangulationB.Cylinder.stateSum_prism_one_gauge`,
  `TriangulationB.Cylinder.stateSum_prism_one_of_gauge_invariant`,
  `TriangulationB.Cylinder.isIdempotentElem_stateSum_prism_one`: it is the projection onto the
  gauge invariant functions.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

namespace FlatColouring

/-- The **gauge transform** of a flat colouring `γ` by a function `h` on the vertices: the edge
from `a` to `b`, `a < b`, gets the colour `h a * γ_ab * (h b)⁻¹`. -/
def gauge (h : Fin T.numVertices → G) (γ : T.FlatColouring G) : T.FlatColouring G :=
  ⟨fun e => h (e.vertex 0) * γ e * (h (e.vertex 1))⁻¹, fun s => by
    simp only [Simplex.edge_vertex_zero, Simplex.edge_vertex_one]
    rw [← γ.2 s]
    group⟩

/-- The colours of the gauge transform of a flat colouring. -/
theorem gauge_apply (h : Fin T.numVertices → G) (γ : T.FlatColouring G) (e : T.Simplex 1) :
    γ.gauge h e = h (e.vertex 0) * γ e * (h (e.vertex 1))⁻¹ :=
  rfl

/-- Gauge transformations compose by multiplying the functions on the vertices. -/
theorem gauge_gauge (h h' : Fin T.numVertices → G) (γ : T.FlatColouring G) :
    (γ.gauge h).gauge h' = γ.gauge (h' * h) := by
  refine FlatColouring.ext' fun e => ?_
  simp only [gauge_apply, Pi.mul_apply, mul_inv_rev]
  group

/-- The colour that a flat colouring gives to the pair of vertices `a`, `b`: the colour of the
edge from `a` to `b` if `a < b` are joined by an edge, and `1` otherwise. -/
noncomputable def pairValue (γ : T.FlatColouring G) (a b : Fin T.numVertices) : G :=
  open Classical in
  if h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces ∧ a < b then
    γ ⟨{a, b}, h.1, Finset.card_pair h.2.ne⟩
  else 1

/-- A vertex is joined to itself by the colour `1`. -/
theorem pairValue_self (γ : T.FlatColouring G) (a : Fin T.numVertices) : γ.pairValue a a = 1 :=
  dif_neg fun h => lt_irrefl a h.2

/-- The colour of a pair of vertices `a < b` joined by an edge is the colour of the edge. -/
theorem pairValue_of_mem (γ : T.FlatColouring G) {a b : Fin T.numVertices} (hab : a < b)
    (h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces) :
    γ.pairValue a b = γ ⟨{a, b}, h, Finset.card_pair hab.ne⟩ :=
  dif_pos ⟨h, hab⟩

/-- The colour of the pair of the vertices of an edge is the colour of the edge. -/
theorem pairValue_vertex (γ : T.FlatColouring G) (e : T.Simplex 1) :
    γ.pairValue (e.vertex 0) (e.vertex 1) = γ e := by
  have hlt : e.vertex 0 < e.vertex 1 := e.vertex.strictMono (by decide)
  rw [γ.pairValue_of_mem hlt (e.pair_vertex ▸ e.2.1)]
  exact congrArg γ.1 (Subtype.ext e.pair_vertex)

/-- On three vertices `a < b < c` of a triangle the colours of the pairs multiply. -/
theorem pairValue_mul (γ : T.FlatColouring G) {a b c : Fin T.numVertices} (hab : a < b)
    (hbc : b < c) (h : ({a, b, c} : Finset (Fin T.numVertices)) ∈ T.complex.faces) :
    γ.pairValue a b * γ.pairValue b c = γ.pairValue a c := by
  have hcard : ({a, b, c} : Finset (Fin T.numVertices)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
  let s : T.Simplex 2 := ⟨{a, b, c}, h, hcard⟩
  have hmono : StrictMono ![a, b, c] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hab | exact hbc | exact hab.trans hbc | exact absurd hij (by decide)
  have hmem : ∀ i, ![a, b, c] i ∈ s.1 := by
    intro i
    change ![a, b, c] i ∈ ({a, b, c} : Finset _)
    fin_cases i <;> simp
  have h0 : s.vertex 0 = a := s.vertex_eq_of_strictMono _ hmono hmem 0
  have h1 : s.vertex 1 = b := s.vertex_eq_of_strictMono _ hmono hmem 1
  have h2 : s.vertex 2 = c := s.vertex_eq_of_strictMono _ hmono hmem 2
  have key := γ.2 s
  rw [← γ.pairValue_vertex, ← γ.pairValue_vertex (s.edge 1 2 _),
    ← γ.pairValue_vertex (s.edge 0 2 _)] at key
  simp only [Simplex.edge_vertex_zero, Simplex.edge_vertex_one, h0, h1, h2] at key
  exact key

end FlatColouring

section Prism

variable (T)

/-- The vertex of `T` under a vertex of the prism over `T`. -/
def prismUnder (u : Fin T.prism.toTriangulationB.numVertices) : Fin T.numVertices :=
  prismProj T.numVertices u

/-- The bottom copy of a vertex lies over it. -/
theorem prismUnder_bottom (a : Fin T.numVertices) : T.prismUnder (T.prism.bottom a) = a :=
  prismProj_castAdd _ a

/-- The top copy of a vertex lies over it. -/
theorem prismUnder_top (a : Fin T.numVertices) : T.prismUnder (T.prism.top a) = a :=
  prismProj_natAdd _ a

/-- The bottom copy of a vertex comes before the top copy of any vertex. -/
theorem prism_bottom_lt_top (a b : Fin T.numVertices) : T.prism.bottom a < T.prism.top b := by
  change Fin.castAdd T.numVertices a < Fin.natAdd T.numVertices b
  rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
  omega

/-- Every vertex of the prism is the bottom copy or the top copy of a vertex of `T`. -/
theorem prism_exists_bottom_or_top (u : Fin T.prism.toTriangulationB.numVertices) :
    (∃ a, T.prism.bottom a = u) ∨ ∃ a, T.prism.top a = u := by
  change Fin (T.numVertices + T.numVertices) at u
  induction u using Fin.addCases with
  | left a => exact Or.inl ⟨a, rfl⟩
  | right a => exact Or.inr ⟨a, rfl⟩

/-- The simplices of the prism: the set of the vertices of `T` under the vertices is a simplex
of `T`, and no top copy comes before a bottom copy. -/
theorem mem_prism_faces_iff_prismUnder {s : Finset (Fin T.prism.toTriangulationB.numVertices)} :
    s ∈ T.prism.toTriangulationB.faces ↔ s.image T.prismUnder ∈ T.faces ∧
      ∀ a b : Fin T.numVertices, T.prism.top a ∈ s → T.prism.bottom b ∈ s → b ≤ a :=
  Iff.rfl

/-- In a simplex of the prism the vertices of `T` under the vertices of the simplex increase
weakly with the vertices. -/
theorem prismUnder_le_of_mem {s : Finset (Fin T.prism.toTriangulationB.numVertices)}
    (hs : s ∈ T.prism.toTriangulationB.faces) {u v : Fin T.prism.toTriangulationB.numVertices}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) : T.prismUnder u ≤ T.prismUnder v := by
  rcases T.prism_exists_bottom_or_top u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases T.prism_exists_bottom_or_top v with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [prismUnder_bottom, prismUnder_bottom]
    exact le_of_lt (T.prism.bottom.lt_iff_lt.1 huv)
  · rw [prismUnder_bottom, prismUnder_top]
    exact (T.mem_prism_faces_iff_prismUnder.1 hs).2 b a hv hu
  · exact absurd huv (not_lt_of_gt (T.prism_bottom_lt_top b a))
  · rw [prismUnder_top, prismUnder_top]
    exact le_of_lt (T.prism.top.lt_iff_lt.1 huv)

/-- The vertical edge of the prism over a vertex of `T` is a simplex of the prism. -/
theorem prism_vertical_mem (a : Fin T.numVertices) :
    ({T.prism.bottom a, T.prism.top a} : Finset (Fin T.prism.toTriangulationB.numVertices)) ∈
      T.prism.toTriangulationB.faces := by
  refine T.mem_prism_faces_iff_prismUnder.2 ⟨?_, fun a' b' ha' hb' => ?_⟩
  · rw [Finset.image_insert, Finset.image_singleton, prismUnder_bottom, prismUnder_top,
      Finset.pair_eq_singleton]
    exact T.singleton_mem a
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with ha' | ha'
    · exact absurd ha'.symm (T.prism_bottom_lt_top _ _).ne
    · rcases hb' with hb' | hb'
      · rw [T.prism.top.injective ha', T.prism.bottom.injective hb']
      · exact absurd hb' (T.prism_bottom_lt_top _ _).ne

/-- Over an edge `a < b` of `T` the prism has the triangle of the bottom copy of `a` and the
top copies of `a` and `b`. -/
theorem prism_lower_triangle_mem {a b : Fin T.numVertices} (hab : a < b)
    (h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) :
    ({T.prism.bottom a, T.prism.top a, T.prism.top b} :
      Finset (Fin T.prism.toTriangulationB.numVertices)) ∈ T.prism.toTriangulationB.faces := by
  refine T.mem_prism_faces_iff_prismUnder.2 ⟨?_, fun a' b' ha' hb' => ?_⟩
  · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, prismUnder_bottom,
      prismUnder_top, prismUnder_top, Finset.insert_eq_of_mem (Finset.mem_insert_self a {b})]
    exact h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    have hb : b' = a := by
      rcases hb' with hb' | hb' | hb'
      · exact T.prism.bottom.injective hb'
      · exact absurd hb' (T.prism_bottom_lt_top _ _).ne
      · exact absurd hb' (T.prism_bottom_lt_top _ _).ne
    rcases ha' with ha' | ha' | ha'
    · exact absurd ha'.symm (T.prism_bottom_lt_top _ _).ne
    · rw [hb, T.prism.top.injective ha']
    · rw [hb, T.prism.top.injective ha']
      exact hab.le

/-- Over an edge `a < b` of `T` the prism has the triangle of the bottom copies of `a` and `b`
and the top copy of `b`. -/
theorem prism_upper_triangle_mem {a b : Fin T.numVertices} (hab : a < b)
    (h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) :
    ({T.prism.bottom a, T.prism.bottom b, T.prism.top b} :
      Finset (Fin T.prism.toTriangulationB.numVertices)) ∈ T.prism.toTriangulationB.faces := by
  refine T.mem_prism_faces_iff_prismUnder.2 ⟨?_, fun a' b' ha' hb' => ?_⟩
  · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, prismUnder_bottom,
      prismUnder_bottom, prismUnder_top, Finset.pair_eq_singleton]
    exact h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    have ha : a' = b := by
      rcases ha' with ha' | ha' | ha'
      · exact absurd ha'.symm (T.prism_bottom_lt_top _ _).ne
      · exact absurd ha'.symm (T.prism_bottom_lt_top _ _).ne
      · exact T.prism.top.injective ha'
    rcases hb' with hb' | hb' | hb'
    · rw [ha, T.prism.bottom.injective hb']
      exact hab.le
    · rw [ha, T.prism.bottom.injective hb']
    · exact absurd hb' (T.prism_bottom_lt_top _ _).ne

/-- The function on the vertices of the prism that is `h` on the bottom copies and `1` on the top
copies. -/
def prismBottomExtend (h : Fin T.numVertices → G) (u : Fin T.prism.toTriangulationB.numVertices) :
    G :=
  Fin.addCases (motive := fun _ => G) h (fun _ => 1) u

/-- The extension by `1` of a function on the bottom copies, at a bottom copy. -/
theorem prismBottomExtend_bottom (h : Fin T.numVertices → G) (a : Fin T.numVertices) :
    T.prismBottomExtend h (T.prism.bottom a) = h a :=
  Fin.addCases_left a

/-- The extension by `1` of a function on the bottom copies, at a top copy. -/
theorem prismBottomExtend_top (h : Fin T.numVertices → G) (a : Fin T.numVertices) :
    T.prismBottomExtend h (T.prism.top a) = 1 :=
  Fin.addCases_right a

end Prism

namespace FlatColouring

/-- The flat colouring of the prism over `T` that restricts to the flat colouring `γ` on the top
end and gives the colour `h a` to the vertical edge over every vertex `a`: an edge of the prism
from `u` to `v`, over the vertices `a ≤ b` of `T`, gets the colour `γ_ab`, multiplied on the left
by `h a` if `u` is a bottom copy and on the right by `(h b)⁻¹` if `v` is a bottom copy. -/
noncomputable def prismColouring (γ : T.FlatColouring G) (h : Fin T.numVertices → G) :
    T.prism.toTriangulationB.FlatColouring G :=
  ⟨fun e => T.prismBottomExtend h (e.vertex 0) *
      γ.pairValue (T.prismUnder (e.vertex 0)) (T.prismUnder (e.vertex 1)) *
      (T.prismBottomExtend h (e.vertex 1))⁻¹, fun s => by
    simp only [Simplex.edge_vertex_zero, Simplex.edge_vertex_one]
    have hmem : ∀ i, s.vertex i ∈ s.1 := fun i => Finset.orderEmbOfFin_mem _ _ _
    have h01 := T.prismUnder_le_of_mem s.2.1 (hmem 0) (hmem 1) (s.vertex.strictMono (by decide))
    have h12 := T.prismUnder_le_of_mem s.2.1 (hmem 1) (hmem 2) (s.vertex.strictMono (by decide))
    have key : γ.pairValue (T.prismUnder (s.vertex 0)) (T.prismUnder (s.vertex 1)) *
        γ.pairValue (T.prismUnder (s.vertex 1)) (T.prismUnder (s.vertex 2)) =
        γ.pairValue (T.prismUnder (s.vertex 0)) (T.prismUnder (s.vertex 2)) := by
      rcases h01.eq_or_lt with h | h
      · rw [h, pairValue_self, one_mul]
      · rcases h12.eq_or_lt with h' | h'
        · rw [← h', pairValue_self, mul_one]
        · refine γ.pairValue_mul h h' (T.down_closed _
            (T.mem_prism_faces_iff_prismUnder.1 s.2.1).1 _ ?_ (Finset.insert_nonempty _ _))
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (hmem _)
    rw [← key]
    group⟩

/-- The colours of the colouring of the prism with given top restriction and vertical
colours. -/
theorem prismColouring_apply (γ : T.FlatColouring G) (h : Fin T.numVertices → G)
    (e : T.prism.toTriangulationB.Simplex 1) :
    γ.prismColouring h e = T.prismBottomExtend h (e.vertex 0) *
      γ.pairValue (T.prismUnder (e.vertex 0)) (T.prismUnder (e.vertex 1)) *
      (T.prismBottomExtend h (e.vertex 1))⁻¹ :=
  rfl

/-- The colouring of the prism with top restriction `γ` and vertical colours `h` restricts to
`γ` on the top end. -/
theorem restrictTop_prismColouring (γ : T.FlatColouring G) (h : Fin T.numVertices → G) :
    T.prism.restrictTop (γ.prismColouring h) = γ := by
  refine FlatColouring.ext' fun e => ?_
  change γ.prismColouring h (e.map T.prism.top T.prism.top_mem) = γ e
  rw [prismColouring_apply, Simplex.map_vertex, Simplex.map_vertex, prismBottomExtend_top,
    prismBottomExtend_top, prismUnder_top, prismUnder_top, pairValue_vertex, one_mul, inv_one,
    mul_one]

/-- The colouring of the prism with top restriction `γ` and vertical colours `h` restricts to
the gauge transform of `γ` by `h` on the bottom end. -/
theorem restrictBottom_prismColouring (γ : T.FlatColouring G) (h : Fin T.numVertices → G) :
    T.prism.restrictBottom (γ.prismColouring h) = γ.gauge h := by
  refine FlatColouring.ext' fun e => ?_
  change γ.prismColouring h (e.map T.prism.bottom T.prism.bottom_mem) = _
  rw [prismColouring_apply, Simplex.map_vertex, Simplex.map_vertex, prismBottomExtend_bottom,
    prismBottomExtend_bottom, prismUnder_bottom, prismUnder_bottom, pairValue_vertex,
    gauge_apply]

/-- The colouring of the prism with top restriction `γ` and vertical colours `h` has the colour
`h a` on the vertical edge over the vertex `a`. -/
theorem pairValue_prismColouring_vertical (γ : T.FlatColouring G) (h : Fin T.numVertices → G)
    (a : Fin T.numVertices) :
    (γ.prismColouring h).pairValue (T.prism.bottom a) (T.prism.top a) = h a := by
  rw [pairValue_of_mem _ (T.prism_bottom_lt_top a a) (T.prism_vertical_mem a),
    prismColouring_apply]
  obtain ⟨h0, h1⟩ := Simplex.vertex_eq_of_eq_pair (T := T.prism.toTriangulationB)
    ⟨{T.prism.bottom a, T.prism.top a}, T.prism_vertical_mem a,
      Finset.card_pair (T.prism_bottom_lt_top a a).ne⟩ (T.prism_bottom_lt_top a a) rfl
  rw [h0, h1, prismBottomExtend_bottom, prismBottomExtend_top, prismUnder_bottom,
    prismUnder_top, pairValue_self, mul_one, inv_one, mul_one]

/-- The colour that the restriction to the top end of a flat colouring of a cylinder gives to
the vertices `a < b` of an edge is the colour of their top copies. -/
theorem pairValue_restrictTop (C : T.Cylinder) (c : C.toTriangulationB.FlatColouring G)
    {a b : Fin T.numVertices} (hab : a < b)
    (h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) :
    (C.restrictTop c).pairValue a b = c.pairValue (C.top a) (C.top b) := by
  obtain ⟨h0, h1⟩ := Simplex.vertex_eq_of_eq_pair (T := T)
    ⟨{a, b}, h, Finset.card_pair hab.ne⟩ hab rfl
  rw [pairValue_of_mem _ hab h]
  change c (Simplex.map C.top C.top_mem ⟨{a, b}, h, Finset.card_pair hab.ne⟩) = _
  rw [← pairValue_vertex, Simplex.map_vertex, Simplex.map_vertex, h0, h1]

/-- In a flat colouring of the prism, the colour of the diagonal edge over an edge `a < b` of
`T` is the colour of the vertical edge over `a` times the colour of the top copy of the edge. -/
theorem pairValue_prism_bottom_top (c : T.prism.toTriangulationB.FlatColouring G)
    {a b : Fin T.numVertices} (hab : a < b)
    (h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) :
    c.pairValue (T.prism.bottom a) (T.prism.top b) =
      c.pairValue (T.prism.bottom a) (T.prism.top a) * (T.prism.restrictTop c).pairValue a b := by
  rw [pairValue_restrictTop _ c hab h]
  exact (c.pairValue_mul (T.prism_bottom_lt_top a a) (T.prism.top.lt_iff_lt.2 hab)
    (T.prism_lower_triangle_mem hab h)).symm

/-- A flat colouring of the prism is determined by its restriction to the top end and the
colours of the vertical edges: the colour of an edge from `u` to `v`, over the vertices `a ≤ b`
of `T`, is the colour of the top copy of the pair `a`, `b`, multiplied on the left by the colour
of the vertical edge over `a` if `u` is a bottom copy, and on the right by the inverse of the
colour of the vertical edge over `b` if `v` is a bottom copy. -/
theorem pairValue_prism (c : T.prism.toTriangulationB.FlatColouring G)
    {u v : Fin T.prism.toTriangulationB.numVertices} (huv : u < v)
    (h : ({u, v} : Finset (Fin T.prism.toTriangulationB.numVertices)) ∈
      T.prism.toTriangulationB.faces) :
    c.pairValue u v =
      T.prismBottomExtend (fun a => c.pairValue (T.prism.bottom a) (T.prism.top a)) u *
        (T.prism.restrictTop c).pairValue (T.prismUnder u) (T.prismUnder v) *
        (T.prismBottomExtend (fun a => c.pairValue (T.prism.bottom a) (T.prism.top a)) v)⁻¹ := by
  have himage := (T.mem_prism_faces_iff_prismUnder.1 h).1
  rw [Finset.image_insert, Finset.image_singleton] at himage
  rcases T.prism_exists_bottom_or_top u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases T.prism_exists_bottom_or_top v with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hab : a < b := T.prism.bottom.lt_iff_lt.1 huv
    rw [prismUnder_bottom, prismUnder_bottom] at himage
    rw [prismBottomExtend_bottom, prismBottomExtend_bottom, prismUnder_bottom,
      prismUnder_bottom, ← pairValue_prism_bottom_top c hab himage]
    exact eq_mul_inv_of_mul_eq (c.pairValue_mul huv (T.prism_bottom_lt_top b b)
      (T.prism_upper_triangle_mem hab himage))
  · have hab : a ≤ b := (T.mem_prism_faces_iff_prismUnder.1 h).2 b a
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
    rw [prismUnder_bottom, prismUnder_top] at himage
    rw [prismBottomExtend_bottom, prismBottomExtend_top, prismUnder_bottom, prismUnder_top,
      inv_one, mul_one]
    rcases hab.eq_or_lt with rfl | hab
    · rw [pairValue_self, mul_one]
    · exact pairValue_prism_bottom_top c hab himage
  · exact absurd huv (not_lt_of_gt (T.prism_bottom_lt_top b a))
  · have hab : a < b := T.prism.top.lt_iff_lt.1 huv
    rw [prismUnder_top, prismUnder_top] at himage
    rw [prismBottomExtend_top, prismBottomExtend_top, prismUnder_top, prismUnder_top, one_mul,
      inv_one, mul_one, pairValue_restrictTop _ c hab himage]

/-- Every flat colouring of the prism is the colouring with its top restriction and its
vertical colours. -/
theorem eq_prismColouring (c : T.prism.toTriangulationB.FlatColouring G) :
    c = (T.prism.restrictTop c).prismColouring
      fun a => c.pairValue (T.prism.bottom a) (T.prism.top a) := by
  refine FlatColouring.ext' fun e => ?_
  rw [prismColouring_apply, ← c.pairValue_vertex e]
  exact pairValue_prism c (e.vertex.strictMono (by decide)) (e.pair_vertex ▸ e.2.1)

/-- The flat colourings of the prism with a given restriction `γ` to the top end correspond to
the functions on the vertices of `T`, the colours of the vertical edges: different functions
give different colourings. -/
theorem prismColouring_injective (γ : T.FlatColouring G) :
    Function.Injective (γ.prismColouring (G := G)) := fun h h' hh => funext fun a => by
  rw [← γ.pairValue_prismColouring_vertical h a, hh, pairValue_prismColouring_vertical]

/-- The flat colourings of the prism with the restriction `γ` to the top end are the colourings
with top restriction `γ` and arbitrary vertical colours. -/
theorem range_prismColouring (γ : T.FlatColouring G) :
    Set.range (γ.prismColouring (G := G)) = {c | T.prism.restrictTop c = γ} := by
  ext c
  constructor
  · rintro ⟨h, rfl⟩
    exact γ.restrictTop_prismColouring h
  · intro hc
    exact ⟨fun a => c.pairValue (T.prism.bottom a) (T.prism.top a), by
      rw [← show T.prism.restrictTop c = γ from hc]
      exact c.eq_prismColouring.symm⟩

end FlatColouring

namespace Cylinder

/-- **The state sum of the prism for the trivial cocycle is the average over the gauge
transformations**: for every orientation of the prism over `T`, the state sum operator for the
function `ω = 1` sends a function `f` of the flat colourings of `T` to the function whose value
at `γ` is `|G| ^ (-v)` times the sum of the values of `f` at the gauge transforms of `γ` by the
functions `h` on the `v` vertices of `T`. -/
theorem stateSum_prism_one [Finite G] {o : T.Orientation 2} (ε : T.prism.Orientation o)
    (f : T.ColouringSpace G) (γ : T.FlatColouring G) :
    T.prism.stateSum ε (fun _ _ _ => 1) f γ =
      (Nat.card G : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ h : Fin T.numVertices → G, f (γ.gauge h) := by
  classical
  have hexp : T.prism.toTriangulationB.numVertices - T.numVertices = T.numVertices :=
    Nat.add_sub_cancel T.numVertices T.numVertices
  have hw : ∀ c : T.prism.toTriangulationB.FlatColouring G,
      ε.weight (fun _ _ _ => (1 : Circle)) c = 1 := fun c => by
    unfold Cylinder.Orientation.weight
    simp only [one_zpow, finprod_one]
  rw [stateSum_apply, hexp]
  congr 1
  have hsum : ∑ᶠ h : Fin T.numVertices → G, f (γ.gauge h) =
      ∑ᶠ c ∈ Set.range (γ.prismColouring (G := G)), f (T.prism.restrictBottom c) := by
    rw [finsum_mem_range γ.prismColouring_injective]
    exact finsum_congr fun h => by rw [FlatColouring.restrictBottom_prismColouring]
  rw [hsum, γ.range_prismColouring]
  refine finsum_congr fun c => ?_
  rw [finsum_eq_if]
  by_cases hc : T.prism.restrictTop c = γ
  · rw [if_pos hc, if_pos (show c ∈ {c | T.prism.restrictTop c = γ} from hc), hw,
      Circle.coe_one, one_mul]
  · rw [if_neg hc, if_neg (show c ∉ {c | T.prism.restrictTop c = γ} from hc)]

/-- The values of the state sum operator of the prism for the trivial cocycle are gauge
invariant functions. -/
theorem stateSum_prism_one_gauge [Finite G] {o : T.Orientation 2} (ε : T.prism.Orientation o)
    (f : T.ColouringSpace G) (γ : T.FlatColouring G) (h : Fin T.numVertices → G) :
    T.prism.stateSum ε (fun _ _ _ => 1) f (γ.gauge h) =
      T.prism.stateSum ε (fun _ _ _ => 1) f γ := by
  rw [stateSum_prism_one, stateSum_prism_one]
  congr 1
  simp only [FlatColouring.gauge_gauge]
  exact finsum_comp_equiv (Equiv.mulRight h) (f := fun k => f (γ.gauge k))

/-- The state sum operator of the prism for the trivial cocycle fixes the gauge invariant
functions. -/
theorem stateSum_prism_one_of_gauge_invariant [Finite G] {o : T.Orientation 2}
    (ε : T.prism.Orientation o) (f : T.ColouringSpace G)
    (hf : ∀ (h : Fin T.numVertices → G) (γ : T.FlatColouring G), f (γ.gauge h) = f γ) :
    T.prism.stateSum ε (fun _ _ _ => 1) f = f := by
  funext γ
  cases nonempty_fintype G
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [stateSum_prism_one, finsum_congr fun h => hf h γ, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hN, one_pow, one_mul]

/-- The state sum operator of the prism for the trivial cocycle is idempotent: it is the
projection onto the gauge invariant functions. -/
theorem isIdempotentElem_stateSum_prism_one [Finite G] {o : T.Orientation 2}
    (ε : T.prism.Orientation o) :
    IsIdempotentElem (T.prism.stateSum (G := G) ε fun _ _ _ => 1) :=
  LinearMap.ext fun f => stateSum_prism_one_of_gauge_invariant ε _
    fun h γ => stateSum_prism_one_gauge ε f γ h

end Cylinder

end TriangulationB
