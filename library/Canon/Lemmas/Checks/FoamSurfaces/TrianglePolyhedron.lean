/-
The polyhedron of a closed oriented triangle surface is a closed orientable surface.
-/
import Canon.Lemmas.Checks.FoamSurfaces.TriangleDisc
import Canon.Lemmas.LinkPoly.FoamEvaluation.SurfaceEuler
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.TopManifold.Closed

/-!
# The polyhedron of a triangle surface

A finite family of triangles, each given by its three vertices, has a polyhedron: the union of the
triangles spanned by the unit vectors of the vertices.  Triangles with common vertices are glued in
it along the common sides or corners.

## Main results

* `Checks.TriangleSurface.polyhedron`: the polyhedron.
* `Checks.TriangleSurface.IsClosedTriangulation.isClosedManifold`,
  `Checks.TriangleSurface.IsClosedTriangulation.nonempty_orientation`: for coherently oriented
  triangles that close up around every vertex it is a closed orientable surface.
* `Checks.TriangleSurface.IsClosedTriangulation.eulerCharacteristic_polyhedron`: its Euler
  characteristic is the number of vertices, less that of edges, plus that of triangles.
-/

open Set Metric Surface LinkPoly.FoamEvaluation NormalSurfaces

namespace Checks.TriangleSurface

variable {T V : Type} [DecidableEq V]

/-- The polyhedron of a family of triangles: the union of the triangles spanned by the unit vectors
of the three vertices. -/
def polyhedron (p : T → Fin 3 → V) : Set (V → ℝ) :=
  ⋃ t, convexHull ℝ (range fun k => Pi.single (p t k) (1 : ℝ))

/-- The point with given barycentric coordinates in the triangle with given vertices. -/
noncomputable def trianglePoint (q : Fin 3 → V) (y : Fin 3 → ℝ) : V → ℝ :=
  ∑ k, y k • Pi.single (q k) (1 : ℝ)

/-- The points of a triangle by their coordinates. -/
theorem mem_triangle_iff {q : Fin 3 → V} {x : V → ℝ} :
    x ∈ convexHull ℝ (range fun k => Pi.single (q k) (1 : ℝ)) ↔
      ∃ y ∈ stdSimplex ℝ (Fin 3), trianglePoint q y = x := by
  have h : (range fun k => Pi.single (q k) (1 : ℝ)) =
      Fintype.linearCombination ℝ (fun k => (Pi.single (q k) (1 : ℝ) : V → ℝ)) ''
        range fun i j => if i = j then (1 : ℝ) else 0 := by
    rw [← range_comp]
    congr 1
    funext k
    simp [Fintype.linearCombination_apply]
  rw [h, ← LinearMap.image_convexHull, convexHull_basis_eq_stdSimplex]
  rfl

/-- The points of the polyhedron. -/
theorem mem_polyhedron_iff {p : T → Fin 3 → V} {x : V → ℝ} :
    x ∈ polyhedron p ↔ ∃ t, ∃ y ∈ stdSimplex ℝ (Fin 3), trianglePoint (p t) y = x := by
  simp only [polyhedron, mem_iUnion, mem_triangle_iff]

/-- The point depends continuously on its coordinates. -/
theorem continuous_trianglePoint (q : Fin 3 → V) : Continuous (trianglePoint q) := by
  unfold trianglePoint
  fun_prop

/-- The value at a vertex of the triangle. -/
theorem trianglePoint_vertex {q : Fin 3 → V} (hq : Function.Injective q) (y : Fin 3 → ℝ)
    (k : Fin 3) : trianglePoint q y (q k) = y k := by
  simp only [trianglePoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne (hq.ne hl).symm, mul_zero])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, mul_one]

/-- The value at other vertices. -/
theorem trianglePoint_of_notMem {q : Fin 3 → V} (y : Fin 3 → ℝ) {v : V} (hv : v ∉ range q) :
    trianglePoint q y v = 0 := by
  simp only [trianglePoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun k _ => by
    rw [Pi.single_eq_of_ne (fun h => hv ⟨k, h.symm⟩), mul_zero]

/-- A vertex at which a common point of two triangles does not vanish is one of both. -/
theorem exists_vertex_eq {q r : Fin 3 → V} (hq : Function.Injective q) {y z : Fin 3 → ℝ}
    (h : trianglePoint r z = trianglePoint q y) {k : Fin 3} (hk : y k ≠ 0) : ∃ l, r l = q k := by
  by_contra hno
  have h1 := congrFun h (q k)
  rw [trianglePoint_vertex hq, trianglePoint_of_notMem z fun ⟨l, hl⟩ => hno ⟨l, hl⟩] at h1
  exact hk h1.symm

/-- A closed triangle surface whose triangles are told apart by their vertices. -/
structure IsClosedTriangulation (p : T → Fin 3 → V) : Prop extends IsTriangleSurface p where
  closed : ∀ x, ¬ IsBoundarySide p x
  range_injective : ∀ s t, range (p s) = range (p t) → s = t

/-- The disc onto the standard triangle that is used for all triangles. -/
noncomputable def triangleDisc : ℂ → Fin 3 → ℝ := exists_triangle_disc.choose

/-- The disc goes into the triangle. -/
theorem triangleDisc_mem (z : ℂ) : triangleDisc z ∈ stdSimplex ℝ (Fin 3) :=
  exists_triangle_disc.choose_spec.1 z

/-- The disc is continuous. -/
theorem continuousOn_triangleDisc : ContinuousOn triangleDisc (closedBall 0 1) :=
  exists_triangle_disc.choose_spec.2.1

/-- The disc is injective. -/
theorem injOn_triangleDisc : InjOn triangleDisc (closedBall 0 1) :=
  exists_triangle_disc.choose_spec.2.2.1

/-- The disc covers the triangle. -/
theorem surjOn_triangleDisc : SurjOn triangleDisc (closedBall 0 1) (stdSimplex ℝ (Fin 3)) :=
  exists_triangle_disc.choose_spec.2.2.2.1

/-- The open disc goes to the inner points. -/
theorem triangleDisc_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (k : Fin 3) : 0 < triangleDisc z k :=
  (exists_triangle_disc.choose_spec.2.2.2.2.1 z (ball_subset_closedBall hz)).2
    (mem_ball_zero_iff.1 hz) k

/-- The circle runs evenly along the sides. -/
theorem triangleDisc_rim (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleDisc (rim 3 ((k : ℕ) + t)) = sideCoords k t :=
  exists_triangle_disc.choose_spec.2.2.2.2.2 k t ht

/-- The point of a side in the polyhedron. -/
theorem trianglePoint_sideCoords (q : Fin 3 → V) (k : Fin 3) (t : ℝ) :
    trianglePoint q (sideCoords k t) =
      (1 - t) • Pi.single (q k) (1 : ℝ) + t • Pi.single (q (k + 1)) (1 : ℝ) := by
  rw [trianglePoint, Finset.sum_eq_add_of_mem k (k + 1) (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp), sideCoords_self, sideCoords_succ]
  rintro l - ⟨h1, h2⟩
  obtain rfl : l = k + 2 := by omega
  rw [sideCoords_opposite, zero_smul]

/-- A triangle contains an inner point of a segment only as a point of a side. -/
theorem exists_side_of_mem {q : Fin 3 → V} (hq : Function.Injective q) {y : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) {v w : V} (hvw : v ≠ w) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : trianglePoint q y = (1 - t) • Pi.single v (1 : ℝ) + t • Pi.single w (1 : ℝ)) :
    ∃ k, (q k = v ∧ q (k + 1) = w ∧ y = sideCoords k t) ∨
      (q k = w ∧ q (k + 1) = v ∧ y = sideCoords k (1 - t)) := by
  have hv : trianglePoint q y v = 1 - t := by rw [h]; simp [hvw]
  have hw : trianglePoint q y w = t := by rw [h]; simp [hvw.symm]
  obtain ⟨a, rfl⟩ : v ∈ range q := by
    by_contra hn
    rw [trianglePoint_of_notMem y hn] at hv
    linarith [ht.2]
  obtain ⟨b, rfl⟩ : w ∈ range q := by
    by_contra hn
    rw [trianglePoint_of_notMem y hn] at hw
    linarith [ht.1]
  rw [trianglePoint_vertex hq] at hv hw
  have hab : a ≠ b := fun e => hvw (congrArg q e)
  have hs := hy.2
  rcases (show b = a + 1 ∨ a = b + 1 by omega) with rfl | rfl
  · have h0 : y (a + 2) = 0 := by
      have : y a + y (a + 1) + y (a + 2) = 1 := by
        rw [← hs, Fin.sum_univ_three]
        fin_cases a <;> simp <;> ring
      linarith
    exact ⟨a, Or.inl ⟨rfl, rfl, by rw [← hw]; exact eq_sideCoords hy h0⟩⟩
  · have h0 : y (b + 2) = 0 := by
      have : y b + y (b + 1) + y (b + 2) = 1 := by
        rw [← hs, Fin.sum_univ_three]
        fin_cases b <;> simp <;> ring
      linarith
    exact ⟨b, Or.inr ⟨rfl, rfl, by rw [← hv]; exact eq_sideCoords hy h0⟩⟩

namespace IsClosedTriangulation

variable {p : T → Fin 3 → V}

omit [DecidableEq V] in
/-- The vertices of a triangle differ. -/
theorem injective (h : IsClosedTriangulation p) (t : T) : Function.Injective (p t) :=
  fun k l hkl => by
    by_contra hne
    rcases (show l = k + 1 ∨ k = l + 1 by omega) with rfl | rfl
    · exact h.side_ne (t, k) hkl
    · exact h.side_ne (t, l) hkl.symm

omit [DecidableEq V] in
/-- Every side has an opposite one. -/
theorem exists_opposite (h : IsClosedTriangulation p) (x : T × Fin 3) :
    ∃ y, triSide p y = (triSide p x).swap := by
  simpa [IsBoundarySide] using h.closed x

/-- The opposite side. -/
noncomputable def opposite (h : IsClosedTriangulation p) (x : T × Fin 3) : T × Fin 3 :=
  (h.exists_opposite x).choose

omit [DecidableEq V] in
/-- The ends of the opposite side. -/
theorem triSide_opposite (h : IsClosedTriangulation p) (x : T × Fin 3) :
    triSide p (h.opposite x) = (triSide p x).swap :=
  (h.exists_opposite x).choose_spec

omit [DecidableEq V] in
/-- A side that runs backwards along a side is the opposite one. -/
theorem eq_opposite (h : IsClosedTriangulation p) {x y : T × Fin 3}
    (hy : triSide p y = (triSide p x).swap) : y = h.opposite x :=
  h.side_injective (hy.trans (h.triSide_opposite x).symm)

omit [DecidableEq V] in
/-- Passing to the opposite side twice leads back. -/
theorem opposite_opposite (h : IsClosedTriangulation p) (x : T × Fin 3) :
    h.opposite (h.opposite x) = x :=
  (h.eq_opposite (by rw [h.triSide_opposite, Prod.swap_swap])).symm

omit [DecidableEq V] in
/-- No side is opposite to itself. -/
theorem opposite_ne (h : IsClosedTriangulation p) (x : T × Fin 3) : h.opposite x ≠ x := fun e => by
  have h1 := h.triSide_opposite x
  rw [e] at h1
  exact h.side_ne x (congrArg Prod.fst h1)

/-- **The polyhedron as a space made of polygons.** -/
noncomputable def presentation (h : IsClosedTriangulation p) :
    PolygonPresentation (polyhedron p) T where
  sides _ := 3
  two_le _ := by norm_num
  map t z := ⟨trianglePoint (p t) (triangleDisc z),
    mem_polyhedron_iff.2 ⟨t, _, triangleDisc_mem z, rfl⟩⟩
  continuousOn t := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_trianglePoint (p t)).comp
      (continuousOn_iff_continuous_domRestrict.1 continuousOn_triangleDisc)).subtype_mk _
  partner s := ⟨(h.opposite (s.1, s.2)).1, (h.opposite (s.1, s.2)).2⟩
  partner_partner := fun ⟨t, k⟩ => by simp only [Prod.mk.eta, h.opposite_opposite]
  partner_ne := fun ⟨t, k⟩ e => h.opposite_ne (t, k) (by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 e
    exact Prod.ext h1 (eq_of_heq h2))
  flipped _ := true
  glue := fun ⟨t, k⟩ u hu => by
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := h.triSide_opposite (t, k)
    refine Subtype.ext ?_
    simp only [turnParam, if_true]
    rw [triangleDisc_rim k hu, triangleDisc_rim _ hu', trianglePoint_sideCoords,
      trianglePoint_sideCoords, show p (h.opposite (t, k)).1 (h.opposite (t, k)).2 = p t (k + 1)
        from congrArg Prod.fst h1, show p (h.opposite (t, k)).1 ((h.opposite (t, k)).2 + 1) = p t k
        from congrArg Prod.snd h1, sub_sub_cancel, add_comm]
  cover := fun ⟨x, hx⟩ => by
    obtain ⟨t, y, hy, rfl⟩ := mem_polyhedron_iff.1 hx
    obtain ⟨z, hz, rfl⟩ := surjOn_triangleDisc hy
    exact ⟨t, z, hz, rfl⟩
  interior_inj t z hz t' w hw e := by
    have e1 : trianglePoint (p t') (triangleDisc w) = trianglePoint (p t) (triangleDisc z) :=
      congrArg Subtype.val e
    have hsub : range (p t) ⊆ range (p t') := by
      rintro _ ⟨k, rfl⟩
      exact exists_vertex_eq (h.injective t) e1 (triangleDisc_pos hz k).ne'
    have ht : t' = t := (h.range_injective t t' (Set.eq_of_subset_of_ncard_le hsub (by
      rw [← image_univ, ← image_univ, ncard_image_of_injective _ (h.injective t),
        ncard_image_of_injective _ (h.injective t')]))).symm
    subst ht
    refine ⟨rfl, injOn_triangleDisc hw (ball_subset_closedBall hz) (funext fun k => ?_)⟩
    exact (trianglePoint_vertex (h.injective t') _ k).symm.trans
      ((congrFun e1 _).trans (trianglePoint_vertex (h.injective t') _ k))
  side_inj := fun ⟨t, k⟩ u hu t' w hw e => by
    have hu0 := Ioo_subset_Icc_self hu
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have e1 : trianglePoint (p t') (triangleDisc w) =
        trianglePoint (p t) (triangleDisc (rim 3 ((k : ℕ) + u))) := congrArg Subtype.val e
    rw [triangleDisc_rim k hu0, trianglePoint_sideCoords] at e1
    obtain ⟨l, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := exists_side_of_mem (h.injective t')
      (triangleDisc_mem w) (h.side_ne (t, k)) hu e1
    · have hs : (t', l) = (t, k) := h.side_injective (Prod.ext h1 h2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact Or.inl ⟨rfl, injOn_triangleDisc hw (rim_mem_closedBall _ _)
        (h3.trans (triangleDisc_rim l hu0).symm)⟩
    · have hs : (t', l) = h.opposite (t, k) := h.eq_opposite (Prod.ext h1 h2)
      refine Or.inr ⟨congrArg Prod.fst hs, injOn_triangleDisc hw (rim_mem_closedBall _ _) ?_⟩
      simp only [turnParam, if_true]
      rw [triangleDisc_rim _ hu', h3, ← hs]

/-- The points of the sides. -/
theorem presentation_point (h : IsClosedTriangulation p) (t : T) (k : Fin 3) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ((h.presentation.point ⟨t, k⟩ u : polyhedron p) : V → ℝ) =
      (1 - u) • Pi.single (p t k) (1 : ℝ) + u • Pi.single (p t (k + 1)) (1 : ℝ) := by
  rw [← trianglePoint_sideCoords, ← triangleDisc_rim k hu]
  rfl

/-- The polygons cover the polyhedron. -/
theorem carrier_presentation (h : IsClosedTriangulation p) :
    carrier h.presentation univ = univ := eq_univ_of_forall fun x => by
  obtain ⟨t, z, hz, hx⟩ := h.presentation.cover x
  exact ⟨t, trivial, z, hz, hx⟩

section Surface

variable [Fintype T]

/-- **The ends at a vertex are joined** through the triangles around it. -/
theorem joinedCorners (h : IsClosedTriangulation p) : JoinedCorners h.presentation univ := by
  set P := h.presentation with hP
  let R : P.Side × Bool → P.Side × Bool → Prop :=
    fun c d => d = cornerSwap P c ∨ d = glueEnd P univ c
  have hR : Std.Symm R := ⟨by
    rintro c d (rfl | rfl)
    · exact Or.inl (cornerSwap_cornerSwap c).symm
    · exact Or.inr (glueEnd_glueEnd (mem_univ _)).symm⟩
  have hsymm : ∀ {c d}, Relation.ReflTransGen R c d → Relation.ReflTransGen R d c :=
    fun {c d} => (Relation.ReflTransGen.stdSymm (r := R)).symm c d
  let A : T × Fin 3 → P.Side × Bool := fun a => (⟨a.1, a.2⟩, false)
  have hA : ∀ t : T, ∀ k : Fin 3, cornerSwap P (⟨t, k⟩, true) = A (t, k + 1) := fun t k => rfl
  have hglue : ∀ t : T, ∀ k : Fin 3, ∀ b, glueEnd P univ (⟨t, k⟩, b) =
      (⟨(h.opposite (t, k)).1, (h.opposite (t, k)).2⟩, !b) := fun t k b => by
    rw [glueEnd_of_mem (mem_univ _)]
    exact Prod.ext rfl (Bool.xor_true b)
  have h23 : ∀ k : Fin 3, k + 2 + 1 = k := fun k => by omega
  have hturn : ∀ a b : T × Fin 3, p a.1 a.2 = p b.1 b.2 → p a.1 (a.2 + 1) = p b.1 (b.2 + 2) →
      Relation.ReflTransGen R (A a) (A b) := fun a b h1 h2 => by
    have ho : (b.1, b.2 + 2) = h.opposite a :=
      h.eq_opposite (Prod.ext h2.symm (by simp only [triSide, h23]; exact h1.symm))
    refine .head (Or.inr rfl) (.single (Or.inl ?_))
    rw [show A a = (⟨a.1, a.2⟩, false) from rfl, hglue a.1 a.2 false, ← ho]
    exact ((hA b.1 (b.2 + 2)).trans (by rw [h23])).symm
  have hcorner : ∀ a b, Relation.EqvGen (CornerAdj p) a b →
      Relation.ReflTransGen R (A a) (A b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨h1, h2 | h2 | h2 | h2⟩ := hab
      · rw [h.side_injective (Prod.ext h1 h2)]
      · exact hturn a b h1 h2
      · exact hsymm (hturn b a h1.symm h2.symm)
      · have := h.side_injective (a₁ := (a.1, a.2 + 2)) (a₂ := (b.1, b.2 + 2))
          (Prod.ext h2 (by simpa only [triSide, h23] using h1))
        obtain ⟨h3, h4⟩ := Prod.mk.inj this
        rw [Prod.ext h3 (add_right_cancel h4)]
    | refl a => exact .refl
    | symm a b _ ih => exact hsymm ih
    | trans a b c _ _ h1 h2 => exact h1.trans h2
  have hend : ∀ (t : T) (k : Fin 3) (b : Bool), ∃ a : T × Fin 3,
      Relation.ReflTransGen R (⟨t, k⟩, b) (A a) ∧
        ((endPoint P (⟨t, k⟩, b) 0 : polyhedron p) : V → ℝ) = Pi.single (p a.1 a.2) 1 := by
    rintro t k (_ | _)
    · refine ⟨(t, k), .refl, (h.presentation_point t k (by simp [turnParam])).trans ?_⟩
      simp [turnParam]
    · exact ⟨(t, k + 1), .single (Or.inl (hA t k).symm),
        (h.presentation_point t k (by simp [turnParam])).trans (by simp [turnParam])⟩
  intro e e' _ _ hee'
  obtain ⟨a, ha, hae⟩ := hend e.1.1 e.1.2 e.2
  obtain ⟨b, hb, hbe⟩ := hend e'.1.1 e'.1.2 e'.2
  have hab : p a.1 a.2 = p b.1 b.2 := by
    have := hae.symm.trans ((congrArg Subtype.val hee').trans hbe)
    by_contra hne
    simpa [hne] using congrFun this (p a.1 a.2)
  exact ha.trans ((hcorner a b (h.link_connected a b hab)).trans (hsymm hb))

/-- The polygons of the presentation make up the polyhedron. -/
noncomputable def carrierHomeomorph (h : IsClosedTriangulation p) :
    carrier h.presentation univ ≃ₜ polyhedron p :=
  (Homeomorph.setCongr h.carrier_presentation).trans (Homeomorph.Set.univ _)

/-- **The polyhedron is a closed surface.** -/
theorem isClosedManifold (h : IsClosedTriangulation p) :
    TopManifold.IsClosedManifold 2 (polyhedron p) := by
  have : CompactSpace (polyhedron p) := isCompact_iff_compactSpace.1
    (isCompact_iUnion fun t => (finite_range _).isCompact_convexHull ℝ)
  refine TopManifold.isClosedManifold_of_compactSpace fun x => ?_
  obtain ⟨e, he⟩ := exists_planeChart_univ h.joinedCorners (h.carrierHomeomorph.symm x)
  exact ⟨h.carrierHomeomorph.symm.toOpenPartialHomeomorph.trans
    (e.symm.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph), ⟨mem_univ _, he⟩⟩

/-- **The polyhedron is orientable.** -/
theorem nonempty_orientation (h : IsClosedTriangulation p) :
    Nonempty (TopManifold.Orientation 2 (polyhedron p)) :=
  (nonempty_orientation_congr h.carrierHomeomorph).1 <|
    (nonempty_orientation_carrier_iff h.joinedCorners).2
      ⟨fun _ => true, fun _ _ _ => by simp [presentation]⟩

omit [DecidableEq V] in
/-- Every edge has two sides. -/
theorem two_mul_card_edges (h : IsClosedTriangulation p) :
    2 * Nat.card (range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) = 3 * Nat.card T := by
  classical
  let f : T × Fin 3 → Sym2 V := fun x => s(p x.1 x.2, p x.1 (x.2 + 1))
  have hf : ∀ x y, f y = f x ↔ y = x ∨ y = h.opposite x := fun x y => by
    constructor
    · intro e
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h.side_injective (Prod.ext h1 h2))
      · exact Or.inr (h.eq_opposite (Prod.ext h1 h2))
    · rintro (rfl | rfl)
      · rfl
      · have := h.triSide_opposite x
        exact Sym2.eq_iff.2 (Or.inr ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)
  have h1 : (Finset.univ : Finset (T × Fin 3)).card = (Finset.univ.image f).card * 2 := by
    rw [Finset.card_eq_sum_card_image f, Finset.sum_const_nat]
    intro e he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    rw [← Finset.card_pair (h.opposite_ne x).symm]
    congr 1
    ext y
    simp [hf]
  have h2 : Nat.card (range f) = (Finset.univ.image f).card := by
    rw [Nat.card_coe_set_eq, ← image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      ncard_coe_finset]
  rw [show Nat.card (range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) =
    (Finset.univ.image f).card from h2, mul_comm, ← h1]
  simp [mul_comm]

/-- **The Euler characteristic of the polyhedron**: the vertices, less the edges, plus the
triangles. -/
theorem eulerCharacteristic_polyhedron (h : IsClosedTriangulation p) :
    AlgebraicTopology.eulerCharacteristic (polyhedron p) =
      (Nat.card (range fun x : T × Fin 3 => p x.1 x.2) : ℤ) -
        Nat.card (range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) + Nat.card T := by
  have hχ := two_mul_eulerCharacteristic_carrier (P := h.presentation) univ
  have h0 : {s : h.presentation.Side | s.1 ∈ (univ : Set T) ∧
      (h.presentation.partner s).1 ∉ (univ : Set T)} = ∅ := by simp
  have h1 : {s : h.presentation.Side | s.1 ∈ (univ : Set T)}.ncard = 3 * Nat.card T := by
    simp only [mem_univ, ofPred_true, ncard_univ, Nat.card_eq_fintype_card]
    exact Fintype.card_sigma.trans
      ((Finset.sum_congr rfl fun _ _ => Fintype.card_fin 3).trans (by simp [mul_comm]))
  have hv : Function.Injective fun v : V => (Pi.single v (1 : ℝ) : V → ℝ) := fun v w e => by
    by_contra hne
    simpa [hne] using congrFun e v
  have h2 : (cornerSet h.presentation univ).ncard =
      Nat.card (range fun x : T × Fin 3 => p x.1 x.2) := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, Nat.card_coe_set_eq,
      ← ncard_image_of_injective _ hv]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨⟨t, k⟩, -, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t, k), rfl⟩, ((h.presentation_point t k (by simp)).trans (by simp)).symm⟩
    · rintro ⟨_, ⟨⟨t, k⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨t, k⟩, trivial, rfl⟩, (h.presentation_point t k (by simp)).trans (by simp)⟩
  have h3 := h.two_mul_card_edges
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph h.carrierHomeomorph, h0, h1, h2,
    ncard_empty, ncard_univ] at hχ
  push_cast at hχ
  have h4 : (2 * Nat.card (range fun x : T × Fin 3 => s(p x.1 x.2, p x.1 (x.2 + 1))) : ℤ) =
    3 * Nat.card T := by exact_mod_cast h3
  linarith

end Surface

end IsClosedTriangulation

end Checks.TriangleSurface
