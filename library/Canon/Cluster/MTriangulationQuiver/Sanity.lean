import Canon.Cluster.MTriangulationQuiver
import Canon.GarsideBaxter.SeedQuiver
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the quivers of `m`-triangulations of surfaces

A triangle for `m = 3` has one inner vertex and for `m = 2` none; the pentagon for `m = 2` has
the quiver `A₂`; the sphere with three
punctures for `m = 2` has no arrow; for `m = 3` the two points of a diagonal stay apart.
-/

namespace Cluster.MTriangulationQuiverSanity

section Eval

variable {S F E J : Type*} [TopologicalSpace S] [DecidableEq J] {m : ℕ}

theorem toSmallVertex_point (p : TriangleVertex m) (k : Fin 3) :
    (p.toSmallVertex.point : Fin 3 → ℝ) k = (faceWeight p k : ℝ) / m := by
  fin_cases k <;> rfl

/-- The points of the faces with equal images are the equal and the glued vertices. -/
theorem smallVertex_eq_iff (T : Surface.IdealTriangulation S F E) (a b : F × TriangleVertex m) :
    T.smallVertex a.1 a.2.toSmallVertex = T.smallVertex b.1 b.2.toSmallVertex ↔
      a = b ∨ VertexGlued T.side m a b := by
  have hm : (m : ℝ) ≠ 0 := by
    have := a.2.x_lt
    exact_mod_cast (by omega : m ≠ 0)
  have heq : ∀ u v : ℕ, (u : ℝ) / m = v / m ↔ u = v := fun u v => by
    rw [div_left_inj' hm, Nat.cast_inj]
  have h0 : ∀ u : ℕ, (u : ℝ) / m = 0 ↔ u = 0 := fun u => by simp [hm]
  have hinj : a.2.toSmallVertex.point = b.2.toSmallVertex.point ↔ a.2 = b.2 := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have e : ∀ k, faceWeight a.2 k = faceWeight b.2 k := fun k => (heq _ _).1 (by
      rw [← toSmallVertex_point, ← toSmallVertex_point, h])
    exact TriangleVertex.ext (e 0) (e 2) (e 1)
  rw [Subtype.ext_iff]
  change T.faceMap a.1 a.2.toSmallVertex.point = T.faceMap b.1 b.2.toSmallVertex.point ↔ _
  rw [T.faceMap_eq_faceMap_iff, hinj, Prod.ext_iff]
  simp only [Surface.SideGlued, VertexGlued, toSmallVertex_point, heq, h0]

/-- The weight of a vertex is one at the points of the classes glued to it and zero elsewhere. -/
theorem weight_apply (T : Surface.IdealTriangulation S F E) (lab : F × TriangleVertex m → J)
    (h : ∀ a b, VertexGlued T.side m a b → lab a = lab b)
    (h' : ∀ a b, lab a = lab b → a = b ∨ VertexGlued T.side m a b)
    (u : InnerVertex T.side m) (a c : F × TriangleVertex m) (ha : Quot.mk _ a = u.1) :
    u.weight T (T.smallVertex c.1 c.2.toSmallVertex) = if lab c = lab a then 1 else 0 := by
  classical
  have key : ∀ p : F × TriangleVertex m, Quot.mk (VertexGlued T.side m) p = u.1 ↔
      lab p = lab a := by
    refine fun p => ⟨fun e => congrArg (Quot.lift lab h) (e.trans ha.symm), fun e => ?_⟩
    rw [← ha]
    rcases h' p a e with rfl | e
    · rfl
    · exact Quot.sound e
  rw [InnerVertex.weight, Set.indicator_apply]
  refine if_congr ⟨?_, fun e => ⟨c, (key c).2 e, rfl⟩⟩ rfl rfl
  rintro ⟨d, hd, hdc⟩
  rw [Set.mem_ofPred_eq, key] at hd
  rcases (smallVertex_eq_iff T d c).1 hdc with rfl | e
  · exact hd
  · exact (h d c e).symm.trans hd

/-- A labelling of the vertices that names exactly the glued classes evaluates the matrix. -/
theorem exchange_eq [Fintype F] (T : Surface.IdealTriangulation S F E)
    (lab : F × TriangleVertex m → J)
    (h : ∀ a b, VertexGlued T.side m a b → lab a = lab b)
    (h' : ∀ a b, lab a = lab b → a = b ∨ VertexGlued T.side m a b)
    (u w : InnerVertex T.side m) (a b : F × TriangleVertex m) (ha : Quot.mk _ a = u.1)
    (hb : Quot.mk _ b = w.1) :
    mTriangulationExchange T m u w = ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m,
      if lab (f, p) = lab a ∧ lab (f, r) = lab b then
        Surface.triangleExchange p.toSmallVertex r.toSmallVertex
      else 0 := by
  let e : TriangleVertex m ≃ Surface.SmallVertex m :=
    { toFun := TriangleVertex.toSmallVertex
      invFun := fun s => .of (s.1 0) (s.1 2) (s.1 1)
        ⟨by have := s.2; omega, (s.1 0).2, (s.1 2).2, (s.1 1).2⟩
      left_inv := fun p => TriangleVertex.ext rfl rfl rfl
      right_inv := fun s => Subtype.ext (funext fun k => by fin_cases k <;> rfl) }
  simp only [mTriangulationExchange, Surface.IdealTriangulation.exchangeForm, Matrix.of_apply,
    AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ * u.weight T (T.smallVertex (f, p).1 (f, p).2.toSmallVertex) *
    w.weight T (T.smallVertex (f, r).1 (f, r).2.toSmallVertex) = _
  rw [weight_apply T lab h h' u a (f, p) ha, weight_apply T lab h h' w b (f, r) hb]
  split_ifs <;> simp_all [e]

/-- Property: the entry is Fock and Goncharov's form of the triangulated surface at the points
where the two vertices lie, which do not depend on the vertices of the faces that name them. -/
theorem exchange_eq_exchangeForm [Fintype F] {T : Surface.IdealTriangulation S F E}
    [DecidableEq (T.smallVertices m)] (u w : InnerVertex T.side m)
    (a b : F × TriangleVertex m) (ha : Quot.mk _ a = u.1) (hb : Quot.mk _ b = w.1) :
    mTriangulationExchange T m u w =
      T.exchangeForm m (Pi.single (T.smallVertex a.1 a.2.toSmallVertex) 1)
        (Pi.single (T.smallVertex b.1 b.2.toSmallVertex) 1) := by
  have hw : ∀ (v : InnerVertex T.side m) c, Quot.mk _ c = v.1 →
      v.weight T = Pi.single (T.smallVertex c.1 c.2.toSmallVertex) 1 := by
    intro v c hc
    funext x
    obtain ⟨⟨g, s⟩, hx⟩ := x.2
    obtain rfl : x = T.smallVertex g s := Subtype.ext hx.symm
    obtain ⟨p, rfl⟩ : ∃ p : TriangleVertex m, p.toSmallVertex = s :=
      ⟨.of (s.1 0) (s.1 2) (s.1 1)
        ⟨by have := s.2; omega, (s.1 0).2, (s.1 2).2, (s.1 1).2⟩,
        Subtype.ext (funext fun k => by fin_cases k <;> rfl)⟩
    rw [weight_apply T (fun d : F × TriangleVertex m => T.smallVertex d.1 d.2.toSmallVertex)
      (fun d e h => (smallVertex_eq_iff T d e).2 (Or.inr h))
      (fun d e => (smallVertex_eq_iff T d e).1) v c (g, p) hc, Pi.single_apply]
  change T.exchangeForm m (u.weight T) (w.weight T) = _
  rw [hw u a ha, hw w b hb]

/-- Property: the matrix is skew-symmetric. -/
theorem exchange_skew [Fintype F] {T : Surface.IdealTriangulation S F E}
    (u w : InnerVertex T.side m) :
    mTriangulationExchange T m u w = -mTriangulationExchange T m w u := by
  simp only [mTriangulationExchange, Surface.IdealTriangulation.exchangeForm, Matrix.of_apply,
    AddMonoidHom.mk'_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  have : Surface.triangleExchange r p = -Surface.triangleExchange p r := by
    simp [Surface.triangleExchange, ← Finset.sum_neg_distrib]
  rw [this]
  ring

/-- Property: it is the inner block of `ε` on the vertices off the marked points, frozen ones
included, along the inclusion of `J_m^T` in `I_m^T`, which is injective. -/
theorem exchange_eq_seedExchange [Fintype F] (T : Surface.IdealTriangulation S F E) :
    Function.Injective (GarsideBaxter.SeedVertex.ofInner (side := T.side) (m := m)) ∧
      mTriangulationExchange T m = (GarsideBaxter.seedExchange T m).submatrix
        GarsideBaxter.SeedVertex.ofInner GarsideBaxter.SeedVertex.ofInner :=
  ⟨fun _ _ h => Subtype.ext h, Matrix.ext fun _ _ => rfl⟩

/-- Property: without boundary intervals, that is when each side is glued to another one, the
inner vertices are all the vertices off the marked points, so nothing of `ε` is left out there. -/
theorem ofInner_bijective_of_closed {side : F → Fin 3 → E}
    (h : ∀ (f : F) (k : Fin 3), ∃ q : F × Fin 3, q ≠ (f, k) ∧ side q.1 q.2 = side f k) :
    Function.Bijective (GarsideBaxter.SeedVertex.ofInner (side := side) (m := m)) :=
  ⟨fun _ _ h => Subtype.ext h, fun u => ⟨⟨u, fun a _ k _ => h a.1 k⟩, rfl⟩⟩

/-- Property: with boundary the block is proper: the triangle has seed vertices for `m = 2`, and
none of them is inner. -/
theorem not_surjective_ofInner {side : Unit → Fin 3 → Fin 3}
    (h : Function.Injective fun k => side () k) :
    ¬ Function.Surjective (GarsideBaxter.SeedVertex.ofInner (side := side) (m := 2)) := by
  intro hs
  obtain ⟨u, -⟩ := hs (Quot.mk _ ((), .of 1 1 0 (by decide)))
  obtain ⟨⟨f, p⟩, ha⟩ := Quot.exists_rep u.1
  have hk : ∃ k : Fin 3, faceWeight p (k + 2) = 0 := by
    have := p.sum_eq
    have := p.x_lt
    have := p.z_lt
    have := p.y_lt
    by_cases hx : p.x = 0
    · exact ⟨1, by simp [faceWeight, hx]⟩
    · by_cases hy : p.y = 0
      · exact ⟨0, by simp [faceWeight, hy]⟩
      · exact ⟨2, by simp [faceWeight]; omega⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨⟨g, l⟩, hne, he⟩ := u.2 (f, p) ha k hk
  exact hne (Prod.ext (Subsingleton.elim g f) (h he))

end Eval

/-- The triangle with three boundary sides. -/
def oneTriangle : Fin 1 → Fin 3 → Fin 3 := fun _ k => k

/-- A triangle has no vertex with a coordinate for `m = 2`. -/
theorem isEmpty_triangle_two : IsEmpty (InnerVertex oneTriangle 2) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨⟨f, p⟩, hp⟩ := Quot.exists_rep v.1
  obtain ⟨k, hk⟩ := (by decide +kernel :
    ∀ p : TriangleVertex 2, ∃ k : Fin 3, faceWeight p (k + 2) = 0) p
  obtain ⟨⟨g, l⟩, hne, hq⟩ := v.2 (f, p) hp k hk
  exact hne (Prod.ext (Subsingleton.elim _ _) hq)

/-- The centre of a `3`-triangulated triangle has a coordinate. -/
theorem nonempty_triangle_three : Nonempty (InnerVertex oneTriangle 3) := by
  refine ⟨⟨Quot.mk _ (0, .of 1 1 1 (by decide)), fun a ha k hk => ?_⟩⟩
  have h : ∀ a b, VertexGlued oneTriangle 3 a b → False := by
    rintro a b ⟨k, l, hne, hs, -⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) hs)
  have : a = ((0 : Fin 1), TriangleVertex.of 1 1 1 (by decide)) :=
    congrArg (Quot.lift id fun a b e => (h a b e).elim) ha
  subst this
  revert hk; revert k; decide +kernel

/-- The source's set for one triangle: the inner vertices are the points with three positive
weights, at every `m`, the points on the three boundary intervals being left out. -/
theorem exists_equiv_oneTriangle (m : ℕ) :
    ∃ e : InnerVertex oneTriangle m ≃ {p : TriangleVertex m // 0 < p.x ∧ 0 < p.y ∧ 0 < p.z},
      ∀ v, v.1 = Quot.mk _ ((0 : Fin 1), (e v).1) := by
  have h : ∀ a b, ¬ VertexGlued oneTriangle m a b := by
    rintro a b ⟨k, l, hne, hs, -⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) hs)
  let pt : Quot (VertexGlued oneTriangle m) → TriangleVertex m :=
    Quot.lift Prod.snd fun a b e => (h a b e).elim
  have hpt : ∀ v, v = Quot.mk _ ((0 : Fin 1), pt v) := by
    rintro ⟨f, p⟩
    exact congrArg (Quot.mk _) (Prod.ext (Subsingleton.elim _ _) rfl)
  have pos : ∀ v : InnerVertex oneTriangle m,
      0 < (pt v.1).x ∧ 0 < (pt v.1).y ∧ 0 < (pt v.1).z := by
    intro v
    have hk : ∀ k : Fin 3, faceWeight (pt v.1) (k + 2) ≠ 0 := by
      intro k hk
      obtain ⟨q, hne, hs⟩ := v.2 _ (hpt v.1).symm k hk
      exact hne (Prod.ext (Subsingleton.elim _ _) hs)
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp [faceWeight] at h0 h1 h2
    omega
  refine ⟨⟨fun v => ⟨pt v.1, pos v⟩, fun p => ⟨Quot.mk _ (0, p.1), fun a ha k hk => ?_⟩,
    fun v => Subtype.ext (hpt v.1).symm, fun p => rfl⟩, fun v => hpt v.1⟩
  have e : a.2 = p.1 := congrArg pt ha
  rw [e] at hk
  exfalso
  obtain ⟨hx, hy, hz⟩ := p.2
  fin_cases k <;> simp [faceWeight] at hk <;> omega

/-- The pentagon with the vertices `0, …, 4` counterclockwise and the diagonals `02`, `03`: the
faces `012`, `023`, `034`. The edges `5` and `6` are the diagonals, the others the sides. -/
def pentagon : Fin 3 → Fin 3 → Fin 7 :=
  ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- The label of a vertex of the `2`-triangulation: the edge on which it lies. -/
def midEdge {F E : Type*} (side : F → Fin 3 → E) (a : F × TriangleVertex 2) : E :=
  side a.1 (if a.2.y = 0 then 0 else if a.2.x = 0 then 1 else 2)

/-- The middle of the side `k`. -/
def mid : Fin 3 → TriangleVertex 2 :=
  ![.of 1 0 1 (by decide), .of 0 1 1 (by decide), .of 1 1 0 (by decide)]

theorem midEdge_glued {F E : Type*} (side : F → Fin 3 → E) (a b : F × TriangleVertex 2)
    (h : VertexGlued side 2 a b) : midEdge side a = midEdge side b := by
  obtain ⟨k, l, -, hs, hk, hl, -⟩ := h
  have key : ∀ (p : TriangleVertex 2) (k : Fin 3), faceWeight p (k + 2) = 0 →
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k := by decide +kernel
  rw [midEdge, midEdge, key _ _ hk, key _ _ hl, hs]

theorem glued_of_midEdge {F E : Type*} (side : F → Fin 3 → E) (a b : F × TriangleVertex 2)
    (h : midEdge side a = midEdge side b) : a = b ∨ VertexGlued side 2 a b := by
  have key : ∀ p : TriangleVertex 2, ∃ k : Fin 3,
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k ∧ p = mid k ∧
        faceWeight p (k + 2) = 0 ∧ faceWeight p k = 1 ∧ faceWeight p (k + 1) = 1 := by
    decide +kernel
  obtain ⟨k, hk, hk', hk0, hk1, hk2⟩ := key a.2
  obtain ⟨l, hl, hl', hl0, hl1, hl2⟩ := key b.2
  by_cases he : (a.1, k) = (b.1, l)
  · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 he
    exact Or.inl (Prod.ext h1 (hk'.trans hl'.symm))
  · refine Or.inr ⟨k, l, he, ?_, hk0, hl0, hl1.trans hk2.symm, hl2.trans hk1.symm⟩
    rw [← hk, ← hl]
    exact h

/-- A vertex on an edge that is two sides is inner. -/
theorem inner_mid {F E : Type*} {side : F → Fin 3 → E} (f : F) (k : Fin 3)
    (h : ∀ q : F × Fin 3, side q.1 q.2 = side f k → ∃ q', q' ≠ q ∧ side q'.1 q'.2 = side q.1 q.2)
    (a : F × TriangleVertex 2) (ha : Quot.mk (VertexGlued side 2) a = Quot.mk _ (f, mid k))
    (l : Fin 3) (hl : faceWeight a.2 (l + 2) = 0) :
    ∃ q : F × Fin 3, q ≠ (a.1, l) ∧ side q.1 q.2 = side a.1 l := by
  refine h (a.1, l) ?_
  have key : ∀ (p : TriangleVertex 2) (k : Fin 3), faceWeight p (k + 2) = 0 →
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k := by decide +kernel
  have hm : ∀ k : Fin 3, faceWeight (mid k) (k + 2) = 0 := by decide +kernel
  have e := congrArg (Quot.lift (midEdge side) (midEdge_glued side)) ha
  simpa [midEdge, key _ _ hl, key _ _ (hm k)] using e

/-- The diagonal `02` of the pentagon. -/
def diagonalOne : InnerVertex pentagon 2 :=
  ⟨Quot.mk _ (0, mid 2), inner_mid 0 2 (by decide +kernel)⟩

/-- The diagonal `03` of the pentagon. -/
def diagonalTwo : InnerVertex pentagon 2 :=
  ⟨Quot.mk _ (2, mid 0), inner_mid 2 0 (by decide +kernel)⟩

/-- The pentagon as a triangulated surface. -/
noncomputable def pentagonTriangulation :
    Surface.IdealTriangulation (Surface.IdealRealization pentagon) (Fin 3) (Fin 7) :=
  .ofSide pentagon (by decide +kernel) (by unfold Surface.SideLeTwo; decide +kernel)

/-- For the pentagon and `m = 2` the quiver is `A₂`: one arrow between the diagonals, and it
runs inside their common face `023` from `02` to `03`, parallel to the side `23`. -/
theorem exchange_pentagon :
    mTriangulationExchange pentagonTriangulation 2 diagonalOne diagonalTwo = 1 ∧
      mTriangulationExchange pentagonTriangulation 2 diagonalTwo diagonalOne = -1 ∧
      mTriangulationExchange pentagonTriangulation 2 diagonalOne diagonalOne = 0 := by
  have H := exchange_eq pentagonTriangulation (midEdge pentagon) (midEdge_glued _)
    (glued_of_midEdge _)
  rw [H diagonalTwo diagonalOne (2, mid 0) (0, mid 2) rfl rfl,
    H diagonalOne diagonalTwo (0, mid 2) (2, mid 0) rfl rfl,
    H diagonalOne diagonalOne (0, mid 2) (0, mid 2) rfl rfl]
  decide +kernel

/-- The middles of the diagonal `02` in the faces `012` and `023` are glued. -/
theorem vertexGlued_pentagon :
    VertexGlued pentagon 2 ((0 : Fin 3), mid 2) ((1 : Fin 3), mid 0) :=
  ⟨2, 0, by decide +kernel⟩

/-- The quadrilateral `0123` cut along `02`. -/
def square : Fin 2 → Fin 3 → Fin 5 :=
  ![![0, 1, 4], ![4, 2, 3]]

/-- For `m = 3` the point of the diagonal `02` nearer to `0` in the face `012` is glued to the
one nearer to `0` in the face `023`, and not to the one nearer to `2`. -/
theorem vertexGlued_square_three :
    VertexGlued square 3 ((0 : Fin 2), .of 2 1 0 (by decide)) ((1 : Fin 2), .of 2 0 1 (by decide)) ∧
      ¬ VertexGlued square 3 ((0 : Fin 2), .of 2 1 0 (by decide))
        ((1 : Fin 2), .of 1 0 2 (by decide)) := by
  refine ⟨⟨2, 0, by decide +kernel⟩, ?_⟩
  rintro ⟨k, l, h⟩
  revert h
  revert k l
  decide +kernel

/-- For `m = 3` the two points of the diagonal `02` are different vertices: a side is not glued
to itself. -/
theorem ne_square_three :
    Quot.mk (VertexGlued square 3) ((0 : Fin 2), .of 2 1 0 (by decide)) ≠
      Quot.mk (VertexGlued square 3) ((0 : Fin 2), .of 1 2 0 (by decide)) := by
  let lab : Fin 2 × TriangleVertex 3 → Bool := fun a =>
    decide (((a.1 = 0 ∧ a.2.z = 0) ∨ (a.1 = 1 ∧ a.2.y = 0)) ∧ a.2.x = 2)
  have h : ∀ a b, VertexGlued square 3 a b → lab a = lab b := by
    rintro a b ⟨k, l, h⟩
    revert h
    revert k l a b
    decide +kernel
  intro e
  have hl : lab ((0 : Fin 2), .of 2 1 0 (by decide)) = lab ((0 : Fin 2), .of 1 2 0 (by decide)) :=
    congrArg (Quot.lift lab h) e
  revert hl
  clear h e
  decide +kernel

/-- For `m = 2` the middle of the diagonal is the only inner vertex of a quadrilateral. -/
theorem subsingleton_square : Subsingleton (InnerVertex square 2) := by
  have key : ∀ v : InnerVertex square 2, ∃ a, Quot.mk _ a = v.1 ∧ midEdge square a = 4 := by
    intro v
    obtain ⟨⟨f, p⟩, hp⟩ := Quot.exists_rep v.1
    obtain ⟨k, hk, hw⟩ := (by decide +kernel : ∀ p : TriangleVertex 2, ∃ k : Fin 3,
      (if p.y = 0 then (0 : Fin 3) else if p.x = 0 then 1 else 2) = k ∧
        faceWeight p (k + 2) = 0) p
    obtain ⟨⟨g, l⟩, hne, hs⟩ := v.2 (f, p) hp k hw
    refine ⟨(f, p), hp, ?_⟩
    simp only [midEdge, hk]
    change square g l = square f k at hs
    change (g, l) ≠ (f, k) at hne
    revert hne hs
    clear hp hw hk
    revert f k g l
    decide +kernel
  refine ⟨fun u w => Subtype.ext ?_⟩
  obtain ⟨a, ha, ha'⟩ := key u
  obtain ⟨b, hb, hb'⟩ := key w
  rw [← ha, ← hb]
  rcases glued_of_midEdge square a b (ha'.trans hb'.symm) with rfl | h
  · rfl
  · exact Quot.sound h

/-- The quiver of the pentagon has an arrow of weight one. -/
theorem exists_entry_one :
    ∃ u w : InnerVertex pentagon 2, mTriangulationExchange pentagonTriangulation 2 u w = 1 :=
  ⟨diagonalOne, diagonalTwo, exchange_pentagon.1⟩

/-- The sphere with three punctures: two faces with the same three edges. -/
def threeSphere : Fin 2 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![2, 1, 0]]

/-- The sphere with three punctures as a triangulated surface. -/
noncomputable def threeSphereTriangulation :
    Surface.IdealTriangulation (Surface.IdealRealization threeSphere) (Fin 2) (Fin 3) :=
  .ofSide threeSphere (by decide +kernel) (by unfold Surface.SideLeTwo; decide +kernel)

/-- For the sphere with three punctures and `m = 2` there are no arrows. -/
theorem exchange_threeSphere (u w : InnerVertex threeSphere 2) :
    mTriangulationExchange threeSphereTriangulation 2 u w = 0 := by
  obtain ⟨a, ha⟩ := Quot.exists_rep u.1
  obtain ⟨b, hb⟩ := Quot.exists_rep w.1
  rw [exchange_eq threeSphereTriangulation (midEdge threeSphere) (midEdge_glued _)
    (glued_of_midEdge _) u w a b ha hb]
  exact (by decide +kernel : ∀ a b : Fin 2 × TriangleVertex 2,
    (∑ f, ∑ p : TriangleVertex 2, ∑ r : TriangleVertex 2,
      if midEdge threeSphere (f, p) = midEdge threeSphere a ∧
          midEdge threeSphere (f, r) = midEdge threeSphere b then
        Surface.triangleExchange p.toSmallVertex r.toSmallVertex
      else 0) = 0) a b

end Cluster.MTriangulationQuiverSanity
