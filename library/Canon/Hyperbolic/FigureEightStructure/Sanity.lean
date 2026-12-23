/-
Tests for the hyperbolic structure on the complement of the figure-eight knot.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Hyperbolic.FigureEightStructure
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.FigureEightTetrahedra

/-!
# Tests for `Hyperbolic.IsFigureEightStructure`

* The tetrahedron: the vertices are unit vectors at equal distances with sum `0`; the set of the
  Klein coordinates of its points is the Euclidean tetrahedron with its vertices deleted; it is
  cut out by four half-spaces; its centre, and its points on the vertical line through the
  centre, a segment of hyperbolic length `log (2 + √3)`; the dihedral angles are `π/3`.
* The pairings: every face of the second tetrahedron is glued to one face of the first; the
  gluing is compatible with orientations; the ideal vertices form one class; the twelve edges of
  the two tetrahedra are glued in two sets of six; a labelling of the face pairings by elements
  of an abelian group that adds up to zero around both edges is constant on two pairs of faces,
  so that the glued complex has the first homology `ℤ` of a knot complement.
* The gluing: the gluing maps are restrictions of isometries of hyperbolic 3-space that map the
  tetrahedron onto itself and are Euclidean isometries in the Klein model; the centre of a face
  is glued to the centre of a face; points in the interior are identified with nothing.
* The structure: the copies of the two tetrahedra under the group cover hyperbolic 3-space; the
  interiors of the tetrahedra embed in the complement; glued points differ by an element of the
  group; the two tetrahedra may be moved by elements of the group; two tetrahedra in one place
  do not give the structure.

That the complement of the figure-eight knot has such a structure is Thurston's theorem; it is
not proved in this library, and the tests of the structure are consequences of the definition.
-/

noncomputable section

namespace Hyperbolic

open Complex UpperHalfSpace IsFigureEightStructure
open IsBorromeanStructure (kleinCoord)
open scoped Real

/-! ### The tetrahedron -/

/-- The four vertices lie on the unit sphere, the sphere at infinity of the Klein model. -/
theorem IsFigureEightStructure.sum_sq_vertex (i : Fin 4) : ∑ j, vertex i j ^ 2 = 1 := by
  have h := sum_vertex_mul_vertex i i
  simp only [if_true] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The tetrahedron is regular: the square of the distance of two vertices is `8/3`. -/
theorem IsFigureEightStructure.sum_sq_vertex_sub {i i' : Fin 4} (h : i ≠ i') :
    ∑ j, (vertex i j - vertex i' j) ^ 2 = 8 / 3 := by
  have h1 := sum_sq_vertex i
  have h2 := sum_sq_vertex i'
  have h3 := sum_vertex_mul_vertex i i'
  rw [if_neg h] at h3
  simp only [Fin.sum_univ_three] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - 2 * h3

/-- The centre of the tetrahedron is the centre of the ball: the vertices add up to `0`. -/
theorem IsFigureEightStructure.sum_vertex_eq_zero : ∑ i, vertex i = 0 := by
  funext j
  rw [Finset.sum_apply]
  exact sum_vertex j

/-- The vertices are ideal points: no point of hyperbolic 3-space has the Klein coordinates of a
vertex. -/
theorem IsFigureEightStructure.vertex_notMem_range_kleinCoord (i : Fin 4) :
    vertex i ∉ Set.range kleinCoord := by
  rintro ⟨p, hp⟩
  exact kleinCoord_ne_vertex p i hp

/-- **The tetrahedron is the Euclidean tetrahedron with its vertices deleted**: the Klein
coordinates of its points are the points of the convex hull of the four vertices other than the
vertices. -/
theorem IsFigureEightStructure.kleinCoord_image_tetrahedron :
    kleinCoord '' tetrahedron = convexHull ℝ (Set.range vertex) \ Set.range vertex := by
  ext k
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, fun ⟨i, hi⟩ => kleinCoord_ne_vertex p i hi.symm⟩
  · rintro ⟨hk, hv⟩
    have h0 := (mem_convexHull_range_vertex_iff k).1 hk
    have h1 := sum_weight k
    have hlt : ∀ i, weight k i < 1 := by
      intro i
      by_contra hi
      push Not at hi
      refine hv ⟨i, ?_⟩
      have hz : ∀ i' ∈ Finset.univ.erase i, weight k i' = 0 := by
        have hs : ∑ i' ∈ Finset.univ.erase i, weight k i' ≤ 0 := by
          have := Finset.add_sum_erase Finset.univ (weight k) (Finset.mem_univ i)
          linarith
        intro i' hi'
        by_contra hne
        have hpos : 0 < weight k i' := lt_of_le_of_ne (h0 i') (Ne.symm hne)
        have := Finset.single_le_sum (fun x _ => h0 x) hi'
        linarith
      have hi1 : weight k i = 1 := by
        have := Finset.add_sum_erase Finset.univ (weight k) (Finset.mem_univ i)
        rw [Finset.sum_eq_zero hz] at this
        linarith
      rw [← sum_weight_smul_vertex k, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        hi1, one_smul, Finset.sum_eq_zero fun i' hi' => by rw [hz i' hi', zero_smul], add_zero]
    obtain ⟨p, hp, hpk⟩ := exists_mem_tetrahedron_kleinCoord_eq h0 h1 hlt
    exact ⟨p, hp, by rw [hpk, sum_weight_smul_vertex]⟩

/-- The tetrahedron is cut out by four half-spaces of the Klein model: the scalar product of the
Klein coordinates with each vertex is at least `-1/3`.  The face opposite the vertex `i` lies in
the plane on which this scalar product is `-1/3`. -/
theorem IsFigureEightStructure.mem_tetrahedron_iff_forall_le (p : UpperHalfSpace) :
    p ∈ tetrahedron ↔ ∀ i, -1 / 3 ≤ ∑ j, vertex i j * kleinCoord p j := by
  rw [mem_tetrahedron_iff]
  exact forall_congr' fun i => weight_nonneg_iff _ i

/-- The centre `(0, 1)` of the upper half-space is a point of the tetrahedron. -/
theorem IsFigureEightStructure.mk_zero_one_mem_tetrahedron : mk 0 1 one_pos ∈ tetrahedron := by
  rw [mem_tetrahedron_iff_forall_le]
  intro i
  have h : kleinCoord (mk 0 1 one_pos) = 0 := by
    funext j
    fin_cases j <;> simp [kleinCoord]
  rw [h]
  simp
  norm_num

/-- **The points of the tetrahedron on the vertical line through its centre**: the point `(0, t)`
lies in the tetrahedron exactly when `2 - √3 ≤ t² ≤ 2 + √3`.  These points form the common
perpendicular of two opposite edges, a segment of hyperbolic length `log (2 + √3)`. -/
theorem IsFigureEightStructure.mk_zero_mem_tetrahedron_iff (t : ℝ) (ht : 0 < t) :
    mk 0 t ht ∈ tetrahedron ↔ 2 - √3 ≤ t ^ 2 ∧ t ^ 2 ≤ 2 + √3 := by
  have h3 := sqrt_three_mul_self
  have h3p := sqrt_three_pos
  have h3lt : √3 < 3 := by nlinarith
  have hp : (0 : ℝ) < t ^ 2 + 1 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t ^ 2 - 1) / (t ^ 2 + 1) := ⟨_, rfl⟩
  have hk : kleinCoord (mk 0 t ht) = ![0, 0, s] := by
    funext j
    fin_cases j <;> simp [kleinCoord, hs]
  have hv : ∀ i, ∑ j, vertex i j * (![0, 0, s] : Fin 3 → ℝ) j = ![1, -1, -1, 1] i * s / √3 := by
    intro i
    fin_cases i <;> simp [vertex, Fin.sum_univ_three] <;> ring
  have e1 : -1 / 3 ≤ s / √3 ↔ 2 - √3 ≤ t ^ 2 := by
    rw [le_div_iff₀ h3p, hs, le_div_iff₀ hp]
    constructor
    · intro h
      refine le_of_mul_le_mul_left (a := 1 + √3 / 3) ?_ (by positivity)
      nlinarith
    · intro h
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + √3 / 3) (sub_nonneg.2 h)]
  have e2 : s / √3 ≤ 1 / 3 ↔ t ^ 2 ≤ 2 + √3 := by
    rw [div_le_iff₀ h3p, hs, div_le_iff₀ hp]
    constructor
    · intro h
      refine le_of_mul_le_mul_left (a := 1 - √3 / 3) ?_ (by linarith)
      nlinarith
    · intro h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - √3 / 3) (sub_nonneg.2 h)]
  have e3 : (-1 : ℝ) * s / √3 = -(s / √3) := by ring
  have e4 : -s / √3 = -(s / √3) := by ring
  rw [mem_tetrahedron_iff_forall_le, hk, ← e1, ← e2]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [hv] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h1, h2⟩ i
    rw [hv]
    fin_cases i <;> simp <;> linarith

/-- **The dihedral angles of the tetrahedron are `π/3`.**  The face opposite the vertex `c` lies
in the plane `⟨vertex c, k⟩ = -1/3` of the Klein model, and the angle `θ` between two planes
`⟨n, k⟩ = -d` and `⟨n', k⟩ = -d'` that bound the half-spaces `⟨n, k⟩ ≥ -d` and `⟨n', k⟩ ≥ -d'`
is given by `cos θ = -(⟨n, n'⟩ - d d') / √((⟨n, n⟩ - d²) (⟨n', n'⟩ - d'²))`. -/
theorem IsFigureEightStructure.cos_dihedral_angle {c d : Fin 4} (h : c ≠ d) :
    -(∑ j, vertex c j * vertex d j - 1 / 3 * (1 / 3)) /
        √((∑ j, vertex c j * vertex c j - 1 / 3 * (1 / 3)) *
          (∑ j, vertex d j * vertex d j - 1 / 3 * (1 / 3))) = Real.cos (π / 3) := by
  rw [sum_vertex_mul_vertex, sum_vertex_mul_vertex, sum_vertex_mul_vertex, if_neg h, if_pos rfl,
    if_pos rfl, Real.cos_pi_div_three,
    show ((1 : ℝ) - 1 / 3 * (1 / 3)) * (1 - 1 / 3 * (1 / 3)) = (8 / 9) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### The pairings -/

/-- Every face of the second tetrahedron is glued to exactly one face of the first. -/
theorem IsFigureEightStructure.bijective_pairing_self :
    Function.Bijective fun c : Fin 4 => pairing c c := by
  decide

/-- The gluing is compatible with orientations: every pairing is an odd bijection of the
vertices, so that the two tetrahedra, oriented in the same way, induce opposite orientations on
each pair of glued faces. -/
theorem IsFigureEightStructure.sign_pairing (c : Fin 4) : Equiv.Perm.sign (pairing c) = -1 := by
  revert c
  decide

/-- The eight ideal vertices of the two tetrahedra form one class: a set of vertices that
contains, with a vertex of a face, the vertex to which the pairing of the face carries it, and
conversely, is empty or contains every vertex.  The glued complex has one ideal vertex, the
knot. -/
theorem IsFigureEightStructure.eq_univ_of_forall_pairing_mem (s : Finset (Fin 2 × Fin 4))
    (hs : s.Nonempty)
    (h : ∀ c i : Fin 4, i ≠ c → ((0, i) ∈ s ↔ (1, pairing c i) ∈ s)) : s = Finset.univ := by
  revert s
  set_option maxRecDepth 100000 in decide

/-- The first edge of the glued complex: seen from the second tetrahedron, the edge `01` of the
first tetrahedron behind the face `2` is the edge `21` behind the face `0`, the edge `21` behind
the face `3` is the edge `23` behind the face `1`, and the edge `23` behind the face `0` is the
edge `01` behind the face `3`.  So the edges `01`, `21`, `23` of the first tetrahedron and three
edges of the second are glued to one edge, at which six corners of the tetrahedra meet. -/
theorem IsFigureEightStructure.pairing_edge_cycle_one :
    (pairing 2 0 = pairing 0 2 ∧ pairing 2 1 = pairing 0 1) ∧
      (pairing 3 2 = pairing 1 2 ∧ pairing 3 1 = pairing 1 3) ∧
      (pairing 0 2 = pairing 3 0 ∧ pairing 0 3 = pairing 3 1) := by
  decide

/-- The second edge of the glued complex: the edges `02`, `13`, `03` of the first tetrahedron
and three edges of the second are glued to one edge, at which six corners meet. -/
theorem IsFigureEightStructure.pairing_edge_cycle_two :
    (pairing 1 0 = pairing 2 1 ∧ pairing 1 2 = pairing 2 3) ∧
      (pairing 0 1 = pairing 1 0 ∧ pairing 0 3 = pairing 1 3) ∧
      (pairing 2 0 = pairing 3 0 ∧ pairing 2 3 = pairing 3 2) := by
  decide

/-- **The first homology of the glued complex is that of a knot complement.**  Label the four
face pairings by elements `l c` of an abelian group.  A closed walk around an edge of the glued
complex starts at an edge `i₀ j₀` of the first tetrahedron, leaves the tetrahedron through a face
`a₀` that contains the edge, comes back through another face `b₀` to the edge `i₁ j₁`, and so on;
after three such round trips it is back at the edge `i₀ j₀`.  If the labels, with the sign `+`
for leaving and `-` for coming back, add up to `0` along every such walk, then the faces `1` and
`2` have the same label, and so have the faces `0` and `3`.  With
`IsFigureEightStructure.sum_edge_walk_eq_zero` this says that the first cohomology group of the
glued complex with coefficients in `A` is `A`: its first homology group is `ℤ`.  (The other
orientable gluing of two tetrahedra with one ideal vertex and two edges of order six, the sister
of the figure-eight knot complement, has the first homology group `ℤ ⊕ ℤ/5`.) -/
theorem IsFigureEightStructure.eq_of_sum_edge_walk_eq_zero {A : Type*} [AddCommGroup A]
    (l : Fin 4 → A)
    (h : ∀ i₀ j₀ : Fin 4, i₀ ≠ j₀ → ∀ a₀, a₀ ≠ i₀ → a₀ ≠ j₀ → ∀ b₀, b₀ ≠ a₀ →
      ∀ i₁, pairing b₀ i₁ = pairing a₀ i₀ → ∀ j₁, pairing b₀ j₁ = pairing a₀ j₀ →
      b₀ ≠ i₁ → b₀ ≠ j₁ → ∀ a₁, a₁ ≠ i₁ → a₁ ≠ j₁ → a₁ ≠ b₀ → ∀ b₁, b₁ ≠ a₁ →
      ∀ i₂, pairing b₁ i₂ = pairing a₁ i₁ → ∀ j₂, pairing b₁ j₂ = pairing a₁ j₁ →
      b₁ ≠ i₂ → b₁ ≠ j₂ → ∀ a₂, a₂ ≠ i₂ → a₂ ≠ j₂ → a₂ ≠ b₁ → ∀ b₂, b₂ ≠ a₂ → b₂ ≠ a₀ →
      pairing b₂ i₀ = pairing a₂ i₂ → pairing b₂ j₀ = pairing a₂ j₂ → b₂ ≠ i₀ → b₂ ≠ j₀ →
      l a₀ - l b₀ + l a₁ - l b₁ + l a₂ - l b₂ = 0) :
    l 2 = l 1 ∧ l 3 = l 0 := by
  have hA := h 0 1 (by decide) 2 (by decide) (by decide) 0 (by decide) 2 (by decide) 1
    (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide) 1 (by decide) 2
    (by decide) 3 (by decide) (by decide) (by decide) 0 (by decide) (by decide) (by decide) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB := h 0 2 (by decide) 1 (by decide) (by decide) 2 (by decide) 1 (by decide) 3
    (by decide) (by decide) (by decide) 0 (by decide) (by decide) (by decide) 1 (by decide) 0
    (by decide) 3 (by decide) (by decide) (by decide) 2 (by decide) (by decide) (by decide) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  constructor
  · rw [← sub_eq_zero, ← hA]
    abel
  · rw [← sub_eq_zero, ← neg_eq_zero, ← hB]
    abel

/-- A labelling of the four face pairings that is constant on the faces `1`, `2` and on the
faces `0`, `3` adds up to `0` along every closed walk around an edge of the glued complex. -/
theorem IsFigureEightStructure.sum_edge_walk_eq_zero {A : Type*} [AddCommGroup A]
    (l : Fin 4 → A) (h21 : l 2 = l 1) (h30 : l 3 = l 0) :
    ∀ i₀ j₀ : Fin 4, i₀ ≠ j₀ → ∀ a₀, a₀ ≠ i₀ → a₀ ≠ j₀ → ∀ b₀, b₀ ≠ a₀ →
      ∀ i₁, pairing b₀ i₁ = pairing a₀ i₀ → ∀ j₁, pairing b₀ j₁ = pairing a₀ j₀ →
      b₀ ≠ i₁ → b₀ ≠ j₁ → ∀ a₁, a₁ ≠ i₁ → a₁ ≠ j₁ → a₁ ≠ b₀ → ∀ b₁, b₁ ≠ a₁ →
      ∀ i₂, pairing b₁ i₂ = pairing a₁ i₁ → ∀ j₂, pairing b₁ j₂ = pairing a₁ j₁ →
      b₁ ≠ i₂ → b₁ ≠ j₂ → ∀ a₂, a₂ ≠ i₂ → a₂ ≠ j₂ → a₂ ≠ b₁ → ∀ b₂, b₂ ≠ a₂ → b₂ ≠ a₀ →
      pairing b₂ i₀ = pairing a₂ i₂ → pairing b₂ j₀ = pairing a₂ j₂ → b₂ ≠ i₀ → b₂ ≠ j₀ →
      l a₀ - l b₀ + l a₁ - l b₁ + l a₂ - l b₂ = 0 := by
  have D : ∀ i₀ j₀ : Fin 4, i₀ ≠ j₀ → ∀ a₀, a₀ ≠ i₀ → a₀ ≠ j₀ → ∀ b₀, b₀ ≠ a₀ →
      ∀ i₁, pairing b₀ i₁ = pairing a₀ i₀ → ∀ j₁, pairing b₀ j₁ = pairing a₀ j₀ →
      b₀ ≠ i₁ → b₀ ≠ j₁ → ∀ a₁, a₁ ≠ i₁ → a₁ ≠ j₁ → a₁ ≠ b₀ → ∀ b₁, b₁ ≠ a₁ →
      ∀ i₂, pairing b₁ i₂ = pairing a₁ i₁ → ∀ j₂, pairing b₁ j₂ = pairing a₁ j₁ →
      b₁ ≠ i₂ → b₁ ≠ j₂ → ∀ a₂, a₂ ≠ i₂ → a₂ ≠ j₂ → a₂ ≠ b₁ → ∀ b₂, b₂ ≠ a₂ → b₂ ≠ a₀ →
      pairing b₂ i₀ = pairing a₂ i₂ → pairing b₂ j₀ = pairing a₂ j₂ → b₂ ≠ i₀ → b₂ ≠ j₀ →
      (![0, 1, 1, 0] a₀ - ![0, 1, 1, 0] b₀ + ![0, 1, 1, 0] a₁ - ![0, 1, 1, 0] b₁ +
        ![0, 1, 1, 0] a₂ - ![0, 1, 1, 0] b₂ : ℤ) = 0 := by
    set_option synthInstance.maxSize 4096 in
    set_option synthInstance.maxHeartbeats 400000 in
    set_option maxRecDepth 100000 in
    decide
  have key : ∀ c : Fin 4, l c = l 0 + (![0, 1, 1, 0] c : ℤ) • (l 1 - l 0) := by
    intro c
    fin_cases c <;> simp [h21, h30]
  intro i₀ j₀ h1 a₀ h2 h3 b₀ h4 i₁ h5 j₁ h6 h7 h8 a₁ h9 h10 h11 b₁ h12 i₂ h13 j₂ h14 h15 h16 a₂
    h17 h18 h19 b₂ h20 h21' h22 h23 h24 h25
  have hD := D i₀ j₀ h1 a₀ h2 h3 b₀ h4 i₁ h5 j₁ h6 h7 h8 a₁ h9 h10 h11 b₁ h12 i₂ h13 j₂ h14 h15
    h16 a₂ h17 h18 h19 b₂ h20 h21' h22 h23 h24 h25
  have e : l a₀ - l b₀ + l a₁ - l b₁ + l a₂ - l b₂ =
      (![0, 1, 1, 0] a₀ - ![0, 1, 1, 0] b₀ + ![0, 1, 1, 0] a₁ - ![0, 1, 1, 0] b₁ +
        ![0, 1, 1, 0] a₂ - ![0, 1, 1, 0] b₂ : ℤ) • (l 1 - l 0) := by
    rw [key a₀, key b₀, key a₁, key b₁, key a₂, key b₂]
    module
  rw [e, hD, zero_smul]

/-- **The pairings are those of the library's gluing pattern of the figure-eight knot
complement**: the pairing of the face opposite `c` is the vertex bijection of the face `c` of the
first tetrahedron in `FigureEightKnot.gluing`, which glues this face to the face
`pairing c c` of the second tetrahedron. -/
theorem IsFigureEightStructure.pairing_eq_gluing (c : Fin 4) :
    FigureEightKnot.gluing.vertexMap (0, c) = pairing c ∧
      FigureEightKnot.gluing.partner (0, c) = (1, pairing c c) := by
  revert c
  decide

/-! ### The gluing -/

/-- **The gluing maps are restrictions of isometries of hyperbolic 3-space.**  There are four
isometries `h c` of hyperbolic 3-space that map the tetrahedron onto itself and are Euclidean
isometries in Klein coordinates, such that a point `a` of the first tetrahedron is glued to a
point `b` of the second exactly when `a` lies on the face opposite a vertex `c` and
`b = h c a`. -/
theorem IsFigureEightStructure.exists_isometry_gluing :
    ∃ h : Fin 4 → UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∀ c, h c '' tetrahedron = tetrahedron) ∧
      (∀ c p q, ∑ j, (kleinCoord (h c p) j - kleinCoord (h c q) j) ^ 2 =
        ∑ j, (kleinCoord p j - kleinCoord q j) ^ 2) ∧
      ∀ a b : ↥tetrahedron × Fin 2, Gluing a b ↔ a.2 = 0 ∧ b.2 = 1 ∧
        ∃ c, ∑ j, vertex c j * kleinCoord a.1 j = -1 / 3 ∧ (b.1 : UpperHalfSpace) = h c a.1 :=
  ⟨faceIsometry, faceIsometry_image_tetrahedron, sum_sq_kleinCoord_faceIsometry_sub, fun a b => by
    rw [gluing_iff_faceIsometry]
    simp only [weight_eq_zero_iff]⟩

/-- The centre of each face is a point of the tetrahedron: the point with the Klein coordinates
`-1/3` times the opposite vertex. -/
theorem IsFigureEightStructure.exists_mem_tetrahedron_face_centre (c : Fin 4) :
    ∃ p ∈ tetrahedron, kleinCoord p = (-1 / 3 : ℝ) • vertex c := by
  have hk : ∑ j, ((-1 / 3 : ℝ) • vertex c) j ^ 2 < 1 := by
    have h := sum_vertex_mul_vertex c c
    rw [if_pos rfl] at h
    have e : ∑ j, ((-1 / 3 : ℝ) • vertex c) j ^ 2 = 1 / 9 * ∑ j, vertex c j * vertex c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, h]
    norm_num
  obtain ⟨p, hp⟩ := exists_kleinCoord_eq hk
  refine ⟨p, ?_, hp⟩
  rw [mem_tetrahedron_iff, hp]
  intro i
  rw [weight_face_centre]
  split_ifs <;> norm_num

/-- **A pair of glued points**: the centre of the face of the first tetrahedron opposite the
vertex `c` is glued to the centre of the face of the second tetrahedron opposite the vertex
`pairing c c`. -/
theorem IsFigureEightStructure.gluing_face_centre (c : Fin 4) (a b : ↥tetrahedron)
    (ha : kleinCoord a = (-1 / 3 : ℝ) • vertex c)
    (hb : kleinCoord b = (-1 / 3 : ℝ) • vertex (pairing c c)) : Gluing (a, 0) (b, 1) := by
  rw [gluing_iff]
  refine ⟨rfl, rfl, c, ?_, fun i => ?_⟩
  · change weight (kleinCoord (a : UpperHalfSpace)) c = 0
    rw [ha, weight_face_centre, if_pos rfl]
  · change weight (kleinCoord (b : UpperHalfSpace)) (pairing c i) =
      weight (kleinCoord (a : UpperHalfSpace)) i
    rw [ha, hb, weight_face_centre, weight_face_centre]
    simp only [(pairing c).injective.eq_iff]

/-- The centre of a face of the first tetrahedron is not glued to the centre of a face of the
second tetrahedron other than the one opposite `pairing c c`. -/
theorem IsFigureEightStructure.not_gluing_face_centre (c d : Fin 4) (hd : d ≠ pairing c c)
    (a b : ↥tetrahedron) (ha : kleinCoord a = (-1 / 3 : ℝ) • vertex c)
    (hb : kleinCoord b = (-1 / 3 : ℝ) • vertex d) : ¬ Gluing (a, 0) (b, 1) := by
  rw [gluing_iff]
  rintro ⟨-, -, c', hc', h⟩
  change weight (kleinCoord (a : UpperHalfSpace)) c' = 0 at hc'
  rw [ha, weight_face_centre] at hc'
  have hcc : c' = c := by
    by_contra hne
    rw [if_neg hne] at hc'
    norm_num at hc'
  subst hcc
  have h1 := h c'
  change weight (kleinCoord (b : UpperHalfSpace)) (pairing c' c') =
    weight (kleinCoord (a : UpperHalfSpace)) c' at h1
  rw [ha, hb, weight_face_centre, weight_face_centre, if_pos rfl, if_neg (Ne.symm hd)] at h1
  norm_num at h1

/-- Glued points lie on faces of the two tetrahedra. -/
theorem IsFigureEightStructure.exists_face_of_gluing {a b : ↥tetrahedron × Fin 2}
    (h : Gluing a b) :
    (∃ c, ∑ j, vertex c j * kleinCoord a.1 j = -1 / 3) ∧
      ∃ c, ∑ j, vertex c j * kleinCoord b.1 j = -1 / 3 := by
  obtain ⟨c, hc⟩ := h.exists_weight_left_eq_zero
  obtain ⟨d, hd⟩ := h.exists_weight_right_eq_zero
  exact ⟨⟨c, (weight_eq_zero_iff _ c).1 hc⟩, ⟨d, (weight_eq_zero_iff _ d).1 hd⟩⟩

/-- **Points in the interior of a tetrahedron are identified with nothing**: a point off the
four face planes is equivalent, for the equivalence relation generated by the gluing, only to
itself. -/
theorem IsFigureEightStructure.eqvGen_gluing_iff_eq {a : ↥tetrahedron × Fin 2}
    (ha : ∀ i, -1 / 3 < ∑ j, vertex i j * kleinCoord a.1 j) (b : ↥tetrahedron × Fin 2) :
    Relation.EqvGen Gluing a b ↔ a = b := by
  constructor
  · intro h
    exact eqvGen_gluing_eq_of_pos h (Or.inl fun i => (weight_pos_iff _ i).2 (ha i))
  · rintro rfl
    exact Relation.EqvGen.refl _

/-! ### The structure -/

variable {S : CompleteStructure ↥Knot.figureEight.toSphere.complement}
  {g : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- **The copies of the two tetrahedra under the group cover hyperbolic 3-space**: every point is
moved by an element of the group of the structure into one of the two placed tetrahedra. -/
theorem IsFigureEightStructure.exists_mem_Γ_mem_image (h : IsFigureEightStructure S g)
    (p : UpperHalfSpace) : ∃ γ ∈ S.Γ, ∃ k, γ p ∈ g k '' tetrahedron := by
  obtain ⟨a, ha⟩ := h.1 (S.proj p)
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 ha.symm
  exact ⟨γ, hγ, a.2, a.1, a.1.2, hγp.symm⟩

/-- **The interiors of the two tetrahedra embed in the complement**: a point in the interior of
one of the placed tetrahedra has the same image as a point of the placed tetrahedra only if the
two are the same point of the same tetrahedron. -/
theorem IsFigureEightStructure.eq_of_proj_eq (h : IsFigureEightStructure S g)
    {a b : ↥tetrahedron × Fin 2} (ha : ∀ i, -1 / 3 < ∑ j, vertex i j * kleinCoord a.1 j)
    (hab : S.proj (g a.2 a.1) = S.proj (g b.2 b.1)) : a = b :=
  (eqvGen_gluing_iff_eq ha b).1 ((h.2 a b).1 hab)

/-- The interior of a placed tetrahedron meets none of its other copies under the group: an
element of the group that maps a point in the interior of a placed tetrahedron into the same
placed tetrahedron is the identity. -/
theorem IsFigureEightStructure.eq_one_of_apply_eq (h : IsFigureEightStructure S g) (k : Fin 2)
    {p q : ↥tetrahedron} (hp : ∀ i, -1 / 3 < ∑ j, vertex i j * kleinCoord p j)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (e : γ (g k p) = g k q) : γ = 1 := by
  have hab : S.proj (g k p) = S.proj (g k q) := S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, e⟩
  have hpq : ((p, k) : ↥tetrahedron × Fin 2) = (q, k) := h.eq_of_proj_eq (a := (p, k)) hp hab
  have hpq' : p = q := congrArg Prod.fst hpq
  subst hpq'
  exact S.free γ hγ _ e

/-- The interiors of the two placed tetrahedra are disjoint, and so are the interior of the first
and the copies of the second under the group. -/
theorem IsFigureEightStructure.apply_ne (h : IsFigureEightStructure S g) {p q : ↥tetrahedron}
    (hp : ∀ i, -1 / 3 < ∑ j, vertex i j * kleinCoord p j)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) : γ (g 0 p) ≠ g 1 q := by
  intro e
  have hab : S.proj (g 0 p) = S.proj (g 1 q) := S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, e⟩
  have hpq : ((p, 0) : ↥tetrahedron × Fin 2) = (q, 1) := h.eq_of_proj_eq (a := (p, 0)) hp hab
  exact zero_ne_one (congrArg Prod.snd hpq)

/-- **Glued points differ by an element of the group**: if the point `a` of the first tetrahedron
is glued to the point `b` of the second, an element of the group of the structure maps the
placed point `a` to the placed point `b`. -/
theorem IsFigureEightStructure.exists_mem_Γ_of_gluing (h : IsFigureEightStructure S g)
    {a b : ↥tetrahedron × Fin 2} (hab : Gluing a b) : ∃ γ ∈ S.Γ, γ (g 0 a.1) = g 1 b.1 := by
  have e := (h.2 a b).2 (Relation.EqvGen.rel _ _ hab)
  rw [hab.1, hab.2.1] at e
  exact S.proj_eq_iff_exists_mem.1 e

/-- The two tetrahedra may be moved by elements of the group: the structure is also obtained
from the tetrahedra placed by `γ 0 * g 0` and `γ 1 * g 1`, for elements `γ 0`, `γ 1` of its
group. -/
theorem IsFigureEightStructure.mul_left (h : IsFigureEightStructure S g)
    (γ : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace) (hγ : ∀ k, γ k ∈ S.Γ) :
    IsFigureEightStructure S fun k => γ k * g k := by
  have e : ∀ (k : Fin 2) (p : UpperHalfSpace), S.proj ((γ k * g k) p) = S.proj (g k p) :=
    fun k p => S.proj_apply_of_mem (hγ k) (g k p)
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · obtain ⟨a, ha⟩ := h.1 x
    exact ⟨a, by rw [e, ha]⟩
  · rw [e, e]
    exact h.2 a b

/-- **Two tetrahedra in one place do not give the structure**: no complete hyperbolic structure
on the complement is obtained from the two tetrahedra placed by the same isometry. -/
theorem IsFigureEightStructure.not_const
    (S : CompleteStructure ↥Knot.figureEight.toSphere.complement)
    (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) : ¬ IsFigureEightStructure S fun _ => f := by
  intro h
  have hc : mk 0 1 one_pos ∈ tetrahedron := by
    rw [mem_tetrahedron_iff]
    intro i
    have h0 : kleinCoord (mk 0 1 one_pos) = 0 := by
      funext j
      fin_cases j <;> simp [kleinCoord]
    rw [h0]
    simp [weight]
  have hi : ∀ i, -1 / 3 < ∑ j, vertex i j * kleinCoord (mk 0 1 one_pos) j := by
    intro i
    have h0 : kleinCoord (mk 0 1 one_pos) = 0 := by
      funext j
      fin_cases j <;> simp [kleinCoord]
    rw [h0]
    simp
    norm_num
  have hab := h.eq_of_proj_eq (a := (⟨_, hc⟩, 0)) (b := (⟨_, hc⟩, 1)) hi rfl
  exact zero_ne_one (congrArg Prod.snd hab)

end Hyperbolic

end
