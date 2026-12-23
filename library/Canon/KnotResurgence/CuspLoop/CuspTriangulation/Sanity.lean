/-
Tests for the cusp triangulation of an ideal triangulation.
-/
import Canon.KnotResurgence.CuspLoop.CuspTriangulation
import Canon.Lemmas.ComparisonTheorems.OneCusped.CuspTriangulation
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Lemmas.TopManifold.Closed
import Canon.TuraevViro.GluedTetrahedra.Sanity

/-!
# Tests for the cusp triangulation

* Its triangles are the truncation triangles, and its vertices are the places where the edges are
  cut off, different ones for different ends of edges.
* Its sides are glued as the faces of the tetrahedra are, so there are six for each tetrahedron.
* Every oriented ideal triangulation has one, which is `Published2.cuspTriangulation` at each cusp.
* For the figure-eight knot it is a torus with eight triangles, twelve sides and four vertices.
* A triangulation with a vertex that is not cut off has none, and no triangulation of the 3-sphere
  has one, as there is no boundary.
-/

namespace ComparisonTheorems.OneCusped.CuspTriangulation.Sanity

open Set Surface TuraevViro TuraevViro.GluedTetrahedra SpineCalculus SpineCalculus.Peripheral
open Equiv (Perm)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {S : Type*}
  (C : CuspTriangulation T S)

/-! ### The triangles and the vertices -/

/-- The corners of a triangle are numbered by the other vertices of its tetrahedron, and the
coordinates of its points are those of the truncation triangle. -/
theorem exists_numbering (t : T.Tet) (a : Fin 4) : ∃ π : Perm (Fin 4), π 0 = a ∧
    (∀ x : stdSimplex ℝ (Fin 3), ∃ p : TuraevViro.truncatedTetrahedron (T.ideal t),
      p.1 a = 2 / 3 ∧ ∀ k : Fin 3, p.1 (π k.succ) = x.1 k / 3) ∧
    (∀ (x : stdSimplex ℝ (Fin 3)) (p : TuraevViro.truncatedTetrahedron (T.ideal t)),
      p.1 a = 2 / 3 → (∀ k : Fin 3, p.1 (π k.succ) = x.1 k / 3) →
        C.triangulation.toHomeomorph (.mk _ (t, a) x) = T.homeo (Quot.mk _ ⟨t, p⟩)) ∧
    ∀ (k : Fin 3) (h : a ≠ π k.succ), C.triangulation.toHomeomorph
      (.mk _ (t, a) (triangleCorner k)) = C.vertex (T.vertexAt ⟨(t, a, π k.succ), h⟩) := by
  obtain ⟨π, rfl, h1, h2⟩ := C.truncation (t, a)
  have key : ∀ (x : stdSimplex ℝ (Fin 3)) (k : Fin 3),
      ![2 / 3, x.1 0 / 3, x.1 1 / 3, x.1 2 / 3] k.succ = x.1 k / 3 := fun x k => by
    fin_cases k <;> rfl
  refine ⟨π, rfl, fun x => ?_, fun x p hp hx => ?_, fun k _ => h2 k⟩
  · obtain ⟨p, hp, -⟩ := h1 x
    exact ⟨p, congrFun hp 0, fun k => (congrFun hp k.succ).trans (key x k)⟩
  · obtain ⟨p', hp', e⟩ := h1 x
    have : p' = p := Subtype.ext (π.surjective.injective_comp_right (hp'.trans (funext fun b =>
      Fin.cases hp.symm (fun k => (key x k).trans (hx k).symm) b)))
    rw [← this, e]

/-- Property. The triangle of the vertex `a` of a tetrahedron covers the truncation triangle at
which `a` is cut off. -/
theorem range_triangle (t : T.Tet) (a : Fin 4) :
    range (fun x => (C.triangulation.toHomeomorph (.mk _ (t, a) x) : M)) =
      {y | ∃ p : TuraevViro.truncatedTetrahedron (T.ideal t), p.1 a = 2 / 3 ∧
        T.homeo (Quot.mk _ ⟨t, p⟩) = y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨π, rfl, h, -⟩ := C.truncation (t, a)
    obtain ⟨p, hp, e⟩ := h x
    exact ⟨p, congrFun hp 0, e.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨π, rfl, -, h1, -⟩ := exists_numbering C t a
    have hs := p.2.1.2
    rw [← Equiv.sum_comp π, Fin.sum_univ_succ, hp] at hs
    refine ⟨⟨fun k => 3 * p.1 (π k.succ), fun k => mul_nonneg (by norm_num) (p.2.1.1 _), ?_⟩,
      h1 _ p hp fun k => (mul_div_cancel_left₀ _ three_ne_zero).symm⟩
    rw [← Finset.mul_sum]
    linarith

/-- Property. The vertex at the end of the edge from `a` to `c` is the point at which this edge is
cut off at `a`. -/
theorem vertex_vertexAt {t : T.Tet} {a c : Fin 4} (h : a ≠ c)
    (p : TuraevViro.truncatedTetrahedron (T.ideal t)) (ha : p.1 a = 2 / 3) (hc : p.1 c = 1 / 3) :
    (C.vertex (T.vertexAt ⟨(t, a, c), h⟩) : M) = T.homeo (Quot.mk _ ⟨t, p⟩) := by
  obtain ⟨π, rfl, -, h1, h2⟩ := exists_numbering C t a
  obtain ⟨b, rfl⟩ := π.surjective c
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 fun e => h (congrArg π e).symm
  rw [← h2 k h]
  refine h1 _ p ha fun l => ?_
  change _ = (triangleCorner k : Fin 3 → ℝ) l / 3
  rw [triangleCorner_apply]
  split_ifs with hl
  · rw [hl, hc]
  · have hs := p.2.1.2
    rw [← Equiv.sum_comp π, Fin.sum_univ_succ, ha, Fin.sum_univ_three] at hs
    have h1 := p.2.1.1 (π 1)
    have h2 := p.2.1.1 (π 2)
    have h3 := p.2.1.1 (π 3)
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hl | skip
    all_goals
      simp at hc hs h1 h2 h3 ⊢
      linarith

/-- Property. For an oriented ideal triangulation there are two vertices for each edge. -/
theorem card_vertices (hT : T.IsOrientedIdeal) :
    Nat.card (range C.vertex) = 2 * Fintype.card T.Edge := by
  have h : C.vertex = vertexPoint hT := by
    funext v
    obtain ⟨⟨⟨t, a, c⟩, h⟩, rfl⟩ := Quot.exists_rep v
    exact Subtype.ext (vertex_vertexAt C h
      ⟨_, trianglePoints_subset_truncated _ _ (cornerDot a c).2⟩ (cornerDot a c).2.2
        (by simp [cornerDot, Ne.symm h]))
  rw [Nat.card_range_of_injective (h ▸ injective_vertexPoint hT), Nat.card_eq_fintype_card,
    card_cuspVertex hT]

/-! ### The sides -/

/-- The middle of the side `k` of the standard triangle. -/
noncomputable def sideMiddle (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => if i = k + 2 then 0 else 1 / 2, fun i => by dsimp only; split_ifs <;> norm_num, by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- Two sides of triangles are glued exactly when their middles are. -/
theorem side_eq_iff_sideMiddle {F E : Type*} {side : F → Fin 3 → E} (hs : SideLeTwo side)
    {f g : F} {k l : Fin 3} : side f k = side g l ↔
      ClosedRealization.mk side f (sideMiddle k) = ClosedRealization.mk side g (sideMiddle l) := by
  have hc : ∀ {k j : Fin 3}, (sideMiddle k).1 (j + 2) = 0 → j = k := by
    intro k j h
    change (if j + 2 = k + 2 then (0 : ℝ) else 1 / 2) = 0 at h
    split_ifs at h with e
    · exact add_right_cancel e
    · norm_num at h
  have hn : ∀ k, ¬ ∃ i, (sideMiddle k : Fin 3 → ℝ) i = 1 := by
    rintro k ⟨i, h⟩
    change (if i = k + 2 then (0 : ℝ) else 1 / 2) = 1 at h
    split_ifs at h <;> norm_num at h
  have h1 : ∀ l : Fin 3, l ≠ l + 2 ∧ l + 1 ≠ l + 2 := by decide
  constructor
  · intro h
    by_cases e : (f, k) = (g, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
    · exact ClosedRealization.mk_eq_mk_of_glued ⟨k, l, e, h, if_pos rfl, if_pos rfl,
        (if_neg (h1 l).1).trans (if_neg (h1 k).2).symm,
        (if_neg (h1 l).2).trans (if_neg (h1 k).1).symm⟩
  · intro h
    rw [← toSimplex_ofSimplex (sideMiddle k) (hn k), ← toSimplex_ofSimplex (sideMiddle l) (hn l),
      ClosedRealization.mk_toSimplex_eq_iff, IdealRealization.mk_eq_mk_iff hs] at h
    rcases h with ⟨rfl, e⟩ | ⟨k', l', -, e, hk, hl, -, -⟩
    · have e : (sideMiddle k).1 (l + 2) = (sideMiddle l).1 (l + 2) :=
        congrFun (congrArg (fun z : idealTriangle => z.1) e) (l + 2)
      rw [hc (e.trans (if_pos rfl))]
    · rw [← hc hk, ← hc hl]
      exact e

/-- The middles of two sides of truncation triangles agree when the sides are equal or glued. -/
theorem surfaceMap_midDot_eq_iff {t t' : T.Tet} {a a' b b' : Fin 4} (h : b ≠ a) (h' : b' ≠ a') :
    surfaceMap T ⟨(t, a), midDot a b⟩ = surfaceMap T ⟨(t', a'), midDot a' b'⟩ ↔
      (t', a', b') = (t, a, b) ∨ (t', a', b') = gluedTriangleSide T (t, a, b) := by
  have h0 : ∀ {a b d : Fin 4}, b ≠ a → (midDot a b).1 d = 0 → d = b := by
    intro a b d h hd
    simp only [midDot, if_neg h] at hd
    split_ifs at hd with h1 h2
    · norm_num at hd
    · exact h2
    · norm_num at hd
  constructor
  · intro e
    let F : SurfacePoint T → Set (T.Tet × Fin 4 × Fin 4) := fun p =>
      {s | ∃ b, b ≠ p.1.2 ∧ p.2.1 = (midDot p.1.2 b).1 ∧
        (s = (p.1.1, p.1.2, b) ∨ s = gluedTriangleSide T (p.1.1, p.1.2, b))}
    have key := eq_of_surfaceMap_eq F (fun f a x y ha hx hy => ?_) e
    · have h1 : (t', a', b') ∈ F ⟨(t', a'), midDot a' b'⟩ := ⟨b', h', rfl, Or.inl rfl⟩
      rw [← key] at h1
      obtain ⟨c, hc, hm, h1⟩ := h1
      obtain rfl : b = c := h0 hc (hm ▸ midDot_apply_apex h)
      exact h1
    have hg : gluedTriangleSide T ((T.side (f, false)).1, a, (T.side (f, false)).2) =
        ((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2) := by
      simp only [gluedTriangleSide, neighbourSide_side_false, gluingPerm_side_false]
    have hg' : gluedTriangleSide T ((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2) =
        ((T.side (f, false)).1, a, (T.side (f, false)).2) := by
      rw [← hg, gluedTriangleSide_involutive]
    ext s
    constructor
    · rintro ⟨b, hb, hxb, hs⟩
      dsimp only at hb hxb hs
      obtain rfl : (T.side (f, false)).2 = b := h0 hb (hxb ▸ hx)
      refine ⟨(T.side (f, true)).2, T.perm_apex f ▸ (T.perm f).injective.ne hb, ?_, ?_⟩
      · dsimp only
        rw [hy, hxb, ← T.perm_apex, midDot_map]
      · exact hg'.symm ▸ (hg ▸ hs).symm
    · rintro ⟨b, hb, hyb, hs⟩
      obtain ⟨b, rfl⟩ := (T.perm f).surjective b
      have hb' : b ≠ a := fun e => hb (congrArg _ e)
      have hxb : x.1 = (midDot a b).1 := by
        rw [hy, midDot_map] at hyb
        exact (T.perm f).symm.surjective.injective_comp_right hyb
      obtain rfl : (T.side (f, false)).2 = b := h0 hb' (hxb ▸ hx)
      refine ⟨_, hb', hxb, ?_⟩
      dsimp only at hs ⊢
      rw [T.perm_apex, hg'] at hs
      exact hg.symm ▸ hs.symm
  · rintro (e | e)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rfl
    · simp only [gluedTriangleSide, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine surfaceMap_gluing t b a _ _ (midDot_apply_apex h) ?_
      rw [← gluingPerm_apply_self, midDot_map]

/-- Property. The sides are glued as the faces are.  The three sides of the triangle at the vertex
`a` of `t` lie in the three faces of `t` at `a`, and each is glued to the side to which the gluing
of its face carries it. -/
theorem exists_side_eq_iff : ∃ β : T.Tet × Fin 4 → Fin 3 → Fin 4,
    (∀ q, Function.Injective (β q)) ∧
    (∀ q k, β q k ≠ q.2 ∧ ∀ x : stdSimplex ℝ (Fin 3), x.1 (k + 2) = 0 →
      ∃ p : TuraevViro.truncatedTetrahedron (T.ideal q.1), p.1 (β q k) = 0 ∧
        C.triangulation.toHomeomorph (.mk _ q x) = T.homeo (Quot.mk _ ⟨q.1, p⟩)) ∧
    ∀ q k q' k', C.triangulation.side q k = C.triangulation.side q' k' ↔
      (q', k') = (q, k) ∨ (q'.1, q'.2, β q' k') = gluedTriangleSide T (q.1, q.2, β q k) := by
  choose π h0 hp h1 _ using fun q : T.Tet × Fin 4 => exists_numbering C q.1 q.2
  have hne : ∀ (q) (k : Fin 3), π q k.succ ≠ q.2 := fun q k e =>
    Fin.succ_ne_zero k ((π q).injective (e.trans (h0 q).symm))
  have hmid : ∀ q k, (C.triangulation.toHomeomorph (.mk _ q (sideMiddle k)) : M) =
      surfaceMap T ⟨q, midDot q.2 (π q (k + 2 : Fin 3).succ)⟩ := fun q k => by
    refine h1 q _ ⟨_, trianglePoints_subset_truncated _ _ (midDot _ _).2⟩ (midDot _ _).2.2
      fun l => ?_
    simp only [midDot, if_neg (hne q _), (π q).injective.eq_iff, Fin.succ_inj, sideMiddle]
    split_ifs <;> norm_num
  have hinj : ∀ q, Function.Injective fun k => π q (k + 2 : Fin 3).succ := fun q k k' e =>
    add_right_cancel (Fin.succ_injective _ ((π q).injective e))
  refine ⟨fun q k => π q (k + 2 : Fin 3).succ, hinj, fun q k => ⟨hne q _, fun x hx => ?_⟩,
    fun q k q' k' => ?_⟩
  · obtain ⟨p, h2, h3⟩ := hp q x
    exact ⟨p, (h3 _).trans (by rw [hx, zero_div]), h1 q x p h2 h3⟩
  · rw [side_eq_iff_sideMiddle C.triangulation.side_le_two,
      ← C.triangulation.toHomeomorph.injective.eq_iff, ← Subtype.coe_inj, hmid, hmid,
      surfaceMap_midDot_eq_iff (hne q _) (hne q' _)]
    refine or_congr_left ⟨fun e => ?_, fun e => ?_⟩
    · simp only [Prod.mk.injEq] at e
      obtain rfl : q' = q := Prod.ext e.1 e.2.1
      rw [hinj _ e.2.2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl

include C in
/-- Property. There are six sides for each tetrahedron. -/
theorem card_side : Nat.card S = 6 * Fintype.card T.Tet := by
  classical
  obtain ⟨β, hinj, hβ, hs⟩ := exists_side_eq_iff C
  have hsurj : ∀ q, ∀ b ≠ q.2, ∃ k, β q k = b := fun q b hb => by
    have h : Function.Bijective fun k => (⟨β q k, (hβ q k).1⟩ : {b // b ≠ q.2}) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun k k' e => hinj q (congrArg Subtype.val e), by simp⟩
    obtain ⟨k, hk⟩ := h.2 ⟨b, hb⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  let f : (T.Tet × Fin 4) × Fin 3 → S := fun p => C.triangulation.side p.1 p.2
  have hf : Function.Surjective f := fun s => by
    obtain ⟨q, k, h⟩ := C.triangulation.side_surjective s
    exact ⟨(q, k), h⟩
  have := Fintype.ofSurjective f hf
  have hfib : ∀ s, (Finset.univ.filter fun p => f p = s).card = 2 := by
    intro s
    obtain ⟨⟨q, k⟩, rfl⟩ := hf s
    obtain ⟨k', hk'⟩ := hsurj ((T.neighbourSide q.1 (β q k)).1, T.gluingPerm q.1 (β q k) q.2)
      (T.neighbourSide q.1 (β q k)).2 (by
        rw [← gluingPerm_apply_self]
        exact (T.gluingPerm _ _).injective.ne (hβ q k).1)
    set q' : T.Tet × Fin 4 :=
      ((T.neighbourSide q.1 (β q k)).1, T.gluingPerm q.1 (β q k) q.2)
    have hne : (q, k) ≠ (q', k') := by
      intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine T.neighbourSide_ne q.1 (β q k) (Prod.ext (congrArg Prod.fst e1).symm ?_)
      rw [← hk', ← e1, ← e2]
    rw [← Finset.card_pair hne]
    congr 1
    ext ⟨r, l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm]
    refine (hs q k r l).trans (or_congr_right ⟨fun e => ?_, fun e => ?_⟩)
    · simp only [gluedTriangleSide, Prod.mk.injEq] at e
      obtain rfl : r = q' := Prod.ext e.1 e.2.1
      rw [hinj _ (e.2.2.trans hk'.symm)]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [hk']
      rfl
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  rw [Finset.sum_congr rfl fun s _ => hfib s] at h
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.sum_const,
    smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-! ### Examples -/

/-- Link. Every oriented ideal triangulation has a cusp triangulation, which restricts to the
triangulation `Published2.cuspTriangulation` of the cusp torus at each cusp. -/
theorem exists_of_isOrientedIdeal (hT : T.IsOrientedIdeal) :
    ∃ (S : Type) (C : CuspTriangulation T S), ∀ h : T.Cusp,
      ∃ e : ClosedRealization (Published2.cuspTriangulation T h) ≃ₜ T.cuspTorus h,
        ∀ q x, (e (.mk _ q x) : M) = C.triangulation.toHomeomorph (.mk _ q.1 x) := by
  obtain ⟨C, -, -, hC⟩ := exists_cuspTriangulation hT
  refine ⟨_, C, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_closedRealization_homeomorph hT h
  exact ⟨e, fun q x => (he q x).trans (hC q.1 x).symm⟩

/-- Example. The cusp triangulation of the figure-eight knot is a torus with eight triangles, twelve
sides and four vertices. -/
theorem figureEight : ∃ (S : Type) (C : CuspTriangulation IdealExamples.figureEight S),
    Nonempty (TopManifold.boundary 3 (GluedSpace IdealExamples.figureEightSide
      IdealExamples.figureEightPerm fun _ _ => True) ≃ₜ Circle × Circle) ∧
    Fintype.card (IdealExamples.figureEight.Tet × Fin 4) = 8 ∧ Nat.card S = 12 ∧
      Nat.card (range C.vertex) = 4 := by
  have h := FigureEightQuads.isOneCusped_standard
  obtain ⟨C, -⟩ := exists_cuspTriangulation h.1
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨e⟩ := nonempty_homeomorph_cuspTorus
    (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped h)
    (IdealExamples.figureEight.cuspAt x.1 x.2)
  refine ⟨_, C, ⟨(Homeomorph.setCongr (cuspTorus_eq_boundary h.1 hx)).symm.trans e⟩, rfl,
    (card_side C).trans rfl, ?_⟩
  rw [card_vertices C h.1, h.2.2.1]
  rfl

/-! ### Triangulations without a cusp triangulation -/

/-- Non-example. A triangulation with a vertex that is not cut off has no cusp triangulation. -/
theorem isEmpty_of_not_ideal {t : T.Tet} {a : Fin 4} (h : ¬T.ideal t a) :
    IsEmpty (CuspTriangulation T S) :=
  ⟨fun C => h (C.isIdeal.1 t a)⟩

/-- Non-example. A triangulation of a space without boundary has no cusp triangulation. -/
theorem isEmpty_of_boundary_eq_empty [Nonempty T.Tet] (h : TopManifold.boundary 3 M = ∅) :
    IsEmpty (CuspTriangulation T S) :=
  ⟨fun C => h.le (C.triangulation.toHomeomorph
    (.mk _ (Classical.arbitrary T.Tet, 0) (triangleCorner 0))).2⟩

/-- Non-example. The triangulation of the 3-sphere by two tetrahedra, whose vertices are not cut
off, has no cusp triangulation. -/
theorem isEmpty_sphere : IsEmpty (CuspTriangulation (doubledTetrahedron fun _ => False) S) := by
  obtain ⟨e⟩ := GluedTetrahedraSanity.nonempty_realization_doubledTetrahedron_homeomorph_sphere
  have : Nonempty (doubledTetrahedron fun _ => False).Tet := ⟨true⟩
  exact isEmpty_of_boundary_eq_empty
    ((TopManifold.isClosedManifold_sphere 3).of_homeomorph e.symm).boundary_eq_empty

end ComparisonTheorems.OneCusped.CuspTriangulation.Sanity
