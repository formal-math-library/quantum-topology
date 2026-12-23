import Canon.GarsideBaxter.SeedQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for seeds of `m`-triangulations with their frozen vertices

On the inner vertices the matrix is the exchange matrix of the `m`-triangulation.  A triangle has
seven seed vertices for `m = 3`, one of them exchangeable, and three frozen ones for `m = 2`; the
quadrilateral for `m = 2` has the diagonal and four frozen sides.
-/

namespace GarsideBaxter.SeedQuiverSanity

open Cluster

section Eval

variable {S F E : Type*} [TopologicalSpace S] {m : ℕ}

/-- Property: on the inner vertices it is the exchange matrix of the `m`-triangulation. -/
theorem seedExchange_inner [Fintype F] (T : Surface.IdealTriangulation S F E)
    (u w : InnerVertex T.side m) :
    seedExchange T m (.ofInner u) (.ofInner w) = mTriangulationExchange T m u w :=
  rfl

/-- Property: distinct inner vertices are distinct seed vertices. -/
theorem ofInner_injective (side : F → Fin 3 → E) :
    Function.Injective (SeedVertex.ofInner (side := side) (m := m)) :=
  fun _ _ h => Subtype.ext h

/-- Property: the exchangeable vertices are the inner ones. -/
theorem innerSeedVertices_eq_range [Fintype F] (side : F → Fin 3 → E) :
    (innerSeedVertices side m : Set (SeedVertex side m)) = Set.range SeedVertex.ofInner :=
  (Finset.coe_image ..).trans ((congrArg _ Finset.coe_univ).trans Set.image_univ)

/-- Property: the exchangeable vertices are those all of whose sides are glued to others. -/
theorem mem_innerSeedVertices_iff [Fintype F] (side : F → Fin 3 → E) (v : SeedVertex side m) :
    v ∈ innerSeedVertices side m ↔ ∀ a : F × TriangleVertex m, Quot.mk _ a = v → ∀ k : Fin 3,
      faceWeight a.2 (k + 2) = 0 → ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side q.1 q.2 = side a.1 k := by
  simp only [innerSeedVertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    exact u.2
  · exact fun h => ⟨⟨v, h⟩, rfl⟩

open Classical in
/-- The weight of a seed vertex at the point of a vertex of a face. -/
theorem weight_smallVertex (T : Surface.IdealTriangulation S F E) (u : SeedVertex T.side m)
    (f : F) (p : TriangleVertex m) :
    u.weight T (T.smallVertex f p.toSmallVertex) = if Quot.mk _ (f, p) = u then 1 else 0 := by
  rw [SeedVertex.weight, Set.indicator_apply]
  refine if_congr ⟨?_, fun h => ⟨(f, p), h, rfl⟩⟩ rfl rfl
  rintro ⟨a, ha, h⟩
  rw [← (DonaldsonThomas.mk_eq_mk_iff T).2
    ((DonaldsonThomas.smallVertex_eq_smallVertex_iff T (a := a) (b := (f, p))).1 h)]
  exact ha

open Classical in
/-- Property: the matrix is the sum over the faces of the arrows inside them. -/
theorem seedExchange_apply [Fintype F] (T : Surface.IdealTriangulation S F E)
    (u w : SeedVertex T.side m) :
    seedExchange T m u w = ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m,
      if Quot.mk _ (f, p) = u ∧ Quot.mk _ (f, r) = w then
        Surface.triangleExchange p.toSmallVertex r.toSmallVertex else 0 := by
  simp only [seedExchange, Surface.IdealTriangulation.exchangeForm, Matrix.of_apply,
    AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (DonaldsonThomas.toSmallVertexEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (DonaldsonThomas.toSmallVertexEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show DonaldsonThomas.toSmallVertexEquiv m p = p.toSmallVertex from rfl,
    show DonaldsonThomas.toSmallVertexEquiv m r = r.toSmallVertex from rfl, weight_smallVertex,
    weight_smallVertex, ite_and]
  split_ifs <;> simp

/-- Property: the matrix is skew-symmetric, frozen vertices included. -/
theorem seedExchange_skew [Fintype F] (T : Surface.IdealTriangulation S F E)
    (u w : SeedVertex T.side m) : seedExchange T m u w = -seedExchange T m w u := by
  classical
  simp only [seedExchange_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases h : Quot.mk (VertexGlued T.side m) (f, r) = u ∧
      Quot.mk (VertexGlued T.side m) (f, p) = w
  · rw [if_pos h, if_pos h.symm]
    simp only [Surface.triangleExchange, ← Finset.sum_neg_distrib, neg_sub]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), neg_zero]

/-- Property: every seed vertex is at a vertex of some face. -/
theorem ofFace_surjective (side : F → Fin 3 → E) (u : SeedVertex side m) :
    ∃ f p, SeedVertex.ofFace f p = u :=
  let ⟨⟨f, p⟩, h⟩ := Quot.exists_rep u
  ⟨f, p, h⟩

/-- Property: the seed vertex at a vertex of a face lies at that point of the surface. -/
theorem weight_ofFace (T : Surface.IdealTriangulation S F E) (f : F) (p : TriangleVertex m) :
    (SeedVertex.ofFace (side := T.side) f p).weight T (T.smallVertex f p.toSmallVertex) = 1 := by
  classical
  exact (weight_smallVertex T _ f p).trans (if_pos rfl)

/-- Property: two vertices of faces give one seed vertex exactly when they are one point of the
surface. -/
theorem ofFace_eq_iff (T : Surface.IdealTriangulation S F E) (f g : F) (p r : TriangleVertex m) :
    (SeedVertex.ofFace f p : SeedVertex T.side m) = SeedVertex.ofFace g r ↔
      T.smallVertex f p.toSmallVertex = T.smallVertex g r.toSmallVertex :=
  (DonaldsonThomas.mk_eq_mk_iff T).trans
    (DonaldsonThomas.smallVertex_eq_smallVertex_iff T (a := (f, p)) (b := (g, r))).symm

/-- Property: the seed vertices are the small vertices of the triangulated surface. -/
theorem exists_bijective_smallVertices (T : Surface.IdealTriangulation S F E) :
    ∃ e : SeedVertex T.side m → T.smallVertices m, Function.Bijective e ∧
      ∀ f (p : TriangleVertex m), e (Quot.mk _ (f, p)) = T.smallVertex f p.toSmallVertex := by
  refine ⟨Quot.lift (fun a : F × TriangleVertex m => T.smallVertex a.1 a.2.toSmallVertex)
    fun a b h => (DonaldsonThomas.smallVertex_eq_smallVertex_iff T).2 (Or.inr h),
    ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact (DonaldsonThomas.mk_eq_mk_iff T).2
      ((DonaldsonThomas.smallVertex_eq_smallVertex_iff T).1 h)
  · rintro ⟨_, ⟨f, v⟩, rfl⟩
    exact ⟨Quot.mk _ (f, (DonaldsonThomas.toSmallVertexEquiv m).symm v),
      congrArg (T.smallVertex f) ((DonaldsonThomas.toSmallVertexEquiv m).apply_symm_apply v)⟩

end Eval

/-! ### One triangle -/

/-- The triangle with three boundary sides. -/
def oneTriangle : Fin 1 → Fin 3 → Fin 3 := fun _ k => k

/-- The triangle as a triangulated surface. -/
noncomputable def triangleSurface :
    Surface.IdealTriangulation (Surface.IdealRealization oneTriangle) (Fin 1) (Fin 3) :=
  .ofSide oneTriangle (by decide +kernel) (by unfold Surface.SideLeTwo; decide +kernel)

theorem not_glued {m : ℕ} (a b : Fin 1 × TriangleVertex m) : ¬ VertexGlued oneTriangle m a b := by
  rintro ⟨k, l, hne, hs, -⟩
  exact hne (Prod.ext (Subsingleton.elim _ _) hs)

/-- The seed vertex at a point of the triangle. -/
def point {m : ℕ} (p : TriangleVertex m) : SeedVertex oneTriangle m :=
  Quot.mk _ ((0 : Fin 1), p)

theorem mk_eq_point_iff {m : ℕ} (a : Fin 1 × TriangleVertex m) (p : TriangleVertex m) :
    Quot.mk (VertexGlued oneTriangle m) a = point p ↔ a.2 = p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg (Quot.lift Prod.snd fun a b e => (not_glued a b e).elim) h
  · exact congrArg (Quot.mk _) (Prod.ext (Subsingleton.elim _ _) h)

theorem point_bijective (m : ℕ) : Function.Bijective (point (m := m)) := by
  refine ⟨fun p r h => (mk_eq_point_iff (0, p) r).1 h, fun v => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep v
  exact ⟨a.2, ((mk_eq_point_iff a _).2 rfl).symm⟩

/-- A triangle has seven seed vertices for `m = 3`, three for `m = 2`. -/
theorem card_triangle :
    Fintype.card (SeedVertex oneTriangle 3) = 7 ∧ Fintype.card (SeedVertex oneTriangle 2) = 3 := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (point_bijective 3)),
    ← Fintype.card_congr (Equiv.ofBijective _ (point_bijective 2))]
  decide +kernel

/-- In a triangle the exchangeable vertices are the points with three positive weights. -/
theorem point_mem_inner_iff {m : ℕ} (p : TriangleVertex m) :
    point p ∈ innerSeedVertices oneTriangle m ↔ 0 < p.x ∧ 0 < p.y ∧ 0 < p.z := by
  rw [mem_innerSeedVertices_iff]
  refine ⟨fun h => ?_, fun h a ha k hk => ?_⟩
  · have hk : ∀ k : Fin 3, faceWeight p (k + 2) ≠ 0 := by
      intro k hk
      obtain ⟨q, hne, hs⟩ := h (0, p) rfl k hk
      exact hne (Prod.ext (Subsingleton.elim _ _) hs)
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp [faceWeight] at h0 h1 h2
    omega
  · rw [(mk_eq_point_iff a p).1 ha] at hk
    exfalso
    fin_cases k <;> simp [faceWeight] at hk <;> omega

/-- For `m = 3` the centre is the one exchangeable vertex, for `m = 2` there is none. -/
theorem inner_triangle :
    innerSeedVertices oneTriangle 3 = {point (.of 1 1 1 (by decide))} ∧
      innerSeedVertices oneTriangle 2 = ∅ := by
  refine ⟨Finset.ext fun v => ?_, Finset.eq_empty_of_forall_notMem fun v => ?_⟩
  · obtain ⟨p, rfl⟩ := (point_bijective 3).2 v
    rw [point_mem_inner_iff, Finset.mem_singleton, (point_bijective 3).1.eq_iff]
    revert p
    decide +kernel
  · obtain ⟨p, rfl⟩ := (point_bijective 2).2 v
    rw [point_mem_inner_iff]
    revert p
    decide +kernel

theorem seedExchange_point {m : ℕ} (p r : TriangleVertex m) :
    seedExchange triangleSurface m (point p) (point r) =
      Surface.triangleExchange p.toSmallVertex r.toSmallVertex := by
  classical
  refine (seedExchange_apply triangleSurface (point p) (point r)).trans ?_
  rw [Fintype.sum_unique, Finset.sum_eq_single p, Finset.sum_eq_single r]
  · exact if_pos ⟨(mk_eq_point_iff _ _).2 rfl, (mk_eq_point_iff _ _).2 rfl⟩
  · exact fun r' _ h => if_neg fun e => h ((mk_eq_point_iff _ _).1 e.2)
  · exact fun h => (h (Finset.mem_univ _)).elim
  · exact fun p' _ h => Finset.sum_eq_zero fun r' _ =>
      if_neg fun e => h ((mk_eq_point_iff _ _).1 e.1)
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- For `m = 3` an arrow leaves the centre parallel to the side `01` and one enters it so; the
edge between the two points of the side `01` is no arrow, and the edge that cuts off the corner
`0` runs like the side `12`. -/
theorem exchange_triangle_three :
    seedExchange triangleSurface 3 (point (.of 1 1 1 (by decide))) (point (.of 0 1 2 (by decide)))
        = 1 ∧
      seedExchange triangleSurface 3 (point (.of 1 1 1 (by decide))) (point (.of 2 1 0 (by decide)))
        = -1 ∧
      seedExchange triangleSurface 3 (point (.of 2 0 1 (by decide))) (point (.of 1 0 2 (by decide)))
        = 0 ∧
      seedExchange triangleSurface 3 (point (.of 2 0 1 (by decide))) (point (.of 2 1 0 (by decide)))
        = 1 := by
  simp only [seedExchange_point]
  decide +kernel

/-- For `m = 4` the three inner vertices keep the arrows between them. -/
theorem exchange_inner_triangle_four (u w : InnerVertex oneTriangle 4) :
    seedExchange triangleSurface 4 (.ofInner u) (.ofInner w) =
      mTriangulationExchange triangleSurface 4 u w :=
  seedExchange_inner triangleSurface u w

/-- The middle of the side `k`. -/
def mid : Fin 3 → TriangleVertex 2 :=
  ![.of 1 0 1 (by decide), .of 0 1 1 (by decide), .of 1 1 0 (by decide)]

/-- For `m = 2` the three frozen vertices form a cycle: from the middle of the side `k + 1` to
that of the side `k`. -/
theorem exchange_triangle_two (k : Fin 3) :
    seedExchange triangleSurface 2 (point (mid (k + 1))) (point (mid k)) = 1 ∧
      seedExchange triangleSurface 2 (point (mid k)) (point (mid k)) = 0 := by
  simp only [seedExchange_point]
  revert k
  decide +kernel

/-- The vertex of the triangle next to the corner `0` on the side `01`. -/
def nearCorner : TriangleVertex 3 :=
  .of 2 0 1 (by decide)

/-- In a triangle the seed vertex at the point next to the corner `0` on the side `01` lies
there. -/
theorem ofFace_triangle :
    (SeedVertex.ofFace (side := triangleSurface.side) 0 nearCorner).weight triangleSurface
      (triangleSurface.smallVertex 0 nearCorner.toSmallVertex) = 1 :=
  weight_ofFace triangleSurface 0 nearCorner

/-- In a triangle for `m = 3` the two vertices of the side `01` are frozen, the centre is not. -/
theorem ofFace_inner_triangle :
    SeedVertex.ofFace (side := oneTriangle) 0 nearCorner ∉ innerSeedVertices oneTriangle 3 ∧
      SeedVertex.ofFace (side := oneTriangle) 0 (.of 1 1 1 (by decide)) ∈
        innerSeedVertices oneTriangle 3 :=
  ⟨fun h => absurd ((point_mem_inner_iff nearCorner).1 h) (by decide),
    (point_mem_inner_iff _).2 (by decide)⟩

/-! ### A quadrilateral -/

/-- The quadrilateral `0123` cut along `02`: the edge `4` is the diagonal. -/
def square : Fin 2 → Fin 3 → Fin 5 :=
  ![![0, 1, 4], ![4, 2, 3]]

/-- The quadrilateral as a triangulated surface. -/
noncomputable def squareSurface :
    Surface.IdealTriangulation (Surface.IdealRealization square) (Fin 2) (Fin 5) :=
  .ofSide square (by decide +kernel) (by unfold Surface.SideLeTwo; decide +kernel)

/-- The edge on which a vertex of the `2`-triangulation lies. -/
def squareEdge (a : Fin 2 × TriangleVertex 2) : Fin 5 :=
  square a.1 (if a.2.y = 0 then 0 else if a.2.x = 0 then 1 else 2)

theorem squareEdge_glued (a b : Fin 2 × TriangleVertex 2) (h : VertexGlued square 2 a b) :
    squareEdge a = squareEdge b := by
  obtain ⟨k, l, -, hs, hk, hl, -⟩ := h
  have key : ∀ (p : TriangleVertex 2) (k : Fin 3), faceWeight p (k + 2) = 0 →
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k := by decide +kernel
  rw [squareEdge, squareEdge, key _ _ hk, key _ _ hl, hs]

theorem glued_of_squareEdge (a b : Fin 2 × TriangleVertex 2) (h : squareEdge a = squareEdge b) :
    a = b ∨ VertexGlued square 2 a b := by
  revert h a b
  unfold VertexGlued
  decide +kernel

/-- A vertex in a face on the edge `i`. -/
def onEdge : Fin 5 → Fin 2 × TriangleVertex 2 :=
  ![(0, mid 0), (0, mid 1), (1, mid 1), (1, mid 2), (0, mid 2)]

/-- The seed vertex on the edge `i`. -/
def edgePoint (i : Fin 5) : SeedVertex square 2 :=
  Quot.mk _ (onEdge i)

theorem mk_eq_edgePoint_iff (a : Fin 2 × TriangleVertex 2) (i : Fin 5) :
    Quot.mk (VertexGlued square 2) a = edgePoint i ↔ squareEdge a = i := by
  have hi : ∀ i, squareEdge (onEdge i) = i := by decide +kernel
  refine ⟨fun h => (congrArg (Quot.lift squareEdge squareEdge_glued) h).trans (hi i), fun h => ?_⟩
  rcases glued_of_squareEdge a (onEdge i) (h.trans (hi i).symm) with rfl | e
  exacts [rfl, Quot.sound e]

/-- The exchangeable vertex of the quadrilateral is the middle of the diagonal. -/
theorem inner_square (i : Fin 5) : edgePoint i ∈ innerSeedVertices square 2 ↔ i = 4 := by
  rw [mem_innerSeedVertices_iff]
  simp only [mk_eq_edgePoint_iff]
  revert i
  decide +kernel

/-- The quadrilateral has five seed vertices for `m = 2`, the two middles of the diagonal being
one of them. -/
theorem card_square : Fintype.card (SeedVertex square 2) = 5 := by
  have hi : ∀ i, squareEdge (onEdge i) = i := by decide +kernel
  refine (Fintype.card_congr (Equiv.ofBijective edgePoint ⟨fun i j h => ?_, fun v => ?_⟩)).symm
  · exact (hi i).symm.trans ((mk_eq_edgePoint_iff (onEdge i) j).1 h)
  · obtain ⟨a, rfl⟩ := Quot.exists_rep v
    exact ⟨squareEdge a, ((mk_eq_edgePoint_iff a _).2 rfl).symm⟩

/-- The matrix of the quadrilateral: the sides alternate in and out of the diagonal. -/
theorem exchange_square (i j : Fin 5) :
    seedExchange squareSurface 2 (edgePoint i) (edgePoint j) =
      !![0, -1, 0, 0, 1;
         1, 0, 0, 0, -1;
         0, 0, 0, -1, 1;
         0, 0, 1, 0, -1;
         -1, 1, -1, 1, 0] i j := by
  have hs : seedExchange squareSurface 2 (edgePoint i) (edgePoint j) =
      ∑ f : Fin 2, ∑ p : TriangleVertex 2, ∑ r : TriangleVertex 2,
        if squareEdge (f, p) = i ∧ squareEdge (f, r) = j then
          Surface.triangleExchange p.toSmallVertex r.toSmallVertex else 0 := by
    classical
    refine (seedExchange_apply squareSurface (edgePoint i) (edgePoint j)).trans ?_
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun r _ => if_congr ?_ rfl rfl
    exact and_congr (mk_eq_edgePoint_iff _ i) (mk_eq_edgePoint_iff _ j)
  rw [hs]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Each seed vertex of the quadrilateral lies at one small vertex for `m = 3`: the vertices that
are identified are the same point of the surface. -/
theorem square_weight_existsUnique (u : SeedVertex squareSurface.side 3) :
    ∃! p, u.weight squareSurface p ≠ 0 := by
  classical
  obtain ⟨⟨f, a⟩, rfl⟩ := Quot.exists_rep u
  refine ⟨squareSurface.smallVertex f a.toSmallVertex, ?_, fun p hp => ?_⟩
  · exact ne_of_eq_of_ne
      ((weight_smallVertex squareSurface _ f a).trans (if_pos rfl)) one_ne_zero
  · obtain ⟨⟨g, b⟩, hb, rfl⟩ := Set.mem_of_indicator_ne_zero hp
    exact (DonaldsonThomas.smallVertex_eq_smallVertex_iff squareSurface (a := (g, b)) (b := (f, a))).2
      ((DonaldsonThomas.mk_eq_mk_iff squareSurface).1 hb)

/-- For `m = 3` the gluing reverses the side: the point of the diagonal next to the corner `0` in
one face is the point next to the corner `0` in the other. -/
theorem glue_square :
    (Quot.mk _ ((0 : Fin 2), TriangleVertex.of 2 1 0 (by decide)) : SeedVertex square 3) =
      Quot.mk _ ((1 : Fin 2), TriangleVertex.of 2 0 1 (by decide)) :=
  Quot.sound (by unfold VertexGlued; decide +kernel)

/-- For `m = 3` the point of the diagonal next to the corner `0` is one seed vertex, seen from
the two faces. -/
theorem ofFace_square :
    SeedVertex.ofFace (side := square) (0 : Fin 2) (TriangleVertex.of (m := 3) 2 1 0 (by decide)) =
      SeedVertex.ofFace (1 : Fin 2) (TriangleVertex.of (m := 3) 2 0 1 (by decide)) :=
  glue_square

/-! ### The punctured torus -/

/-- The punctured torus: two faces with the same three edges. -/
def torus : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The punctured torus as a triangulated surface. -/
noncomputable def torusSurface :
    Surface.IdealTriangulation (Surface.IdealRealization torus) (Fin 2) (Fin 3) :=
  .ofSide torus (by decide +kernel) (by unfold Surface.SideLeTwo; decide +kernel)

/-- The edge on which a vertex of the `2`-triangulation lies. -/
def torusEdge (a : Fin 2 × TriangleVertex 2) : Fin 3 :=
  if a.2.y = 0 then 0 else if a.2.x = 0 then 1 else 2

theorem torusEdge_glued (a b : Fin 2 × TriangleVertex 2) (h : VertexGlued torus 2 a b) :
    torusEdge a = torusEdge b := by
  obtain ⟨k, l, -, hs, hk, hl, -⟩ := h
  obtain rfl : k = l := hs
  have key : ∀ (p : TriangleVertex 2) (k : Fin 3), faceWeight p (k + 2) = 0 →
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k := by decide +kernel
  rw [torusEdge, torusEdge, key _ _ hk, key _ _ hl]

theorem glued_of_torusEdge (a b : Fin 2 × TriangleVertex 2) (h : torusEdge a = torusEdge b) :
    a = b ∨ VertexGlued torus 2 a b := by
  revert h a b
  unfold VertexGlued
  decide +kernel

theorem mk_eq_mk_torus_iff (a b : Fin 2 × TriangleVertex 2) :
    Quot.mk (VertexGlued torus 2) a = Quot.mk _ b ↔ torusEdge a = torusEdge b := by
  refine ⟨fun h => congrArg (Quot.lift torusEdge torusEdge_glued) h, fun h => ?_⟩
  rcases glued_of_torusEdge a b h with rfl | e
  exacts [rfl, Quot.sound e]

/-- On the punctured torus every edge is internal, so all three seed vertices for `m = 2` are
exchangeable. -/
theorem inner_torus : innerSeedVertices torus 2 = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun v => (mem_innerSeedVertices_iff torus v).2 fun a _ k _ => ?_
  exact ⟨(a.1 + 1, k),
    fun h => (by decide : ∀ f : Fin 2, f + 1 ≠ f) _ (congrArg Prod.fst h), rfl⟩

/-- The two faces of the punctured torus give two arrows from each edge to the one before it. -/
theorem exchange_torus :
    seedExchange torusSurface 2 (Quot.mk _ ((0 : Fin 2), mid 1))
      (Quot.mk _ ((0 : Fin 2), mid 0)) = 2 := by
  classical
  refine ((seedExchange_apply torusSurface _ _).trans (Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => if_congr
      (and_congr (mk_eq_mk_torus_iff _ _) (mk_eq_mk_torus_iff _ _)) rfl rfl)).trans ?_
  decide +kernel

end GarsideBaxter.SeedQuiverSanity
