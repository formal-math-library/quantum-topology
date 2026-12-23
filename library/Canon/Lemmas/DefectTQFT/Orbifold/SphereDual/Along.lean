/-
A ribbon graph along the dual of the boundary of the 4-simplex.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Graph

/-!
# Ribbon graphs along the dual of the boundary of the 4-simplex

The 3-sphere, triangulated by the boundary of the 4-simplex, has ribbon graphs along the lines and
points of the dual, with any colours of the lines and points.  A line may also have no ribbon.

## Main definitions

* `DefectTQFT.SphereDual.emptySurface A`: the empty surface, with the marked points `A`.

## Main results

* `DefectTQFT.SphereDual.isAlongDual_diagram`, `DefectTQFT.SphereDual.exists_isAlongDual`: the
  ribbon graphs.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB Set CategoryTheory MonoidalCategory FurtherTheory.DualSphere
  FurtherTheory.Orbifold DefectTQFT.SpecialOrbifoldDatum TriangulationB.simplexBoundaryB

noncomputable section

universe v u

namespace DefectTQFT.SphereDual

/-! ### Coordinates -/

/-- The sign of a tetrahedron. -/
theorem sign_cell (m : Fin 5) : SphereModel.bordism.sign (cell m) = (-1) ^ (m : ℕ) :=
  orientation_sign_facet (n := 3) m

/-- The vertices of a tetrahedron. -/
theorem vertex_cell (m : Fin 5) (k : Fin 4) : (cell m).vertex k = m.succAbove k :=
  facet_vertex (n := 3) m k

/-- The points of the tetrahedron opposite to `m`. -/
theorem mem_simplex_cell_iff {m : Fin 5} {x : (BordismB.sphere 2).carrier} :
    x ∈ SphereModel.bordism.toTriangulation.simplex (cell m).1 ↔ coord x m = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : coord (SphereModel.bordism.toTriangulation.toHomeomorph y) = y.1 :=
      congrArg Subtype.val (Homeomorph.symm_apply_apply _ y)
    rw [e]
    exact hy.2 m (Finset.notMem_erase m _)
  · intro h
    refine ⟨SphereModel.bordism.toTriangulation.toHomeomorph.symm x,
      ⟨?_, fun i hi => ?_⟩, Homeomorph.apply_symm_apply _ x⟩
    · obtain ⟨s, -, hs⟩ := mem_iUnion₂.1
        (SphereModel.bordism.toTriangulation.toHomeomorph.symm x).2
      exact hs.1
    · obtain rfl : i = m := by
        by_contra hne
        exact hi (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      exact h

/-- The coordinates in the tetrahedron opposite to `m` of the point that is drawn at `p`. -/
def corner (m : Fin 5) (p : ℝ × ℝ × ℝ) (k : Fin 4) : ℝ := coord (chart p) (m.succAbove k)

/-- The differentials of the coordinates at a point inside a tetrahedron. -/
theorem fderiv_corner_draw {w : Fin 5 → ℝ} (h : IsDrawn w) {m : Fin 5}
    (hm : ∀ j, j ≠ m → w m < w j) (ξ : Fin 5 → ℝ) :
    fderiv ℝ (corner m) (draw w) (fderiv ℝ draw w ξ) = fun k =>
      ((ξ (m.succAbove k) - ξ m) * excess m w - (w (m.succAbove k) - w m) * excess m ξ) /
        excess m w ^ 2 := by
  have hd : ∀ k, DifferentiableAt ℝ (fun p => corner m p k) (draw w) := fun k => by
    have hopen : IsOpen {u : Fin 5 → ℝ | ∀ j, j ≠ m → u m < u j} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_apply _) (continuous_apply _)
    have hle : ∀ {u : Fin 5 → ℝ}, (∀ j, j ≠ m → u m < u j) → ∀ j, u m ≤ u j := fun hu j => by
      rcases eq_or_ne j m with rfl | hj
      · exact le_rfl
      · exact (hu j hj).le
    have hW : ∀ j, j ≠ m → weights (draw w) m < weights (draw w) j := fun j hj => by
      have hg := gap_pos w
      rw [weights_draw h, weights_draw h]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hm j hj) _) (by positivity)
    have hexc : ContDiff ℝ ∞ (excess m) :=
      ContDiff.sum fun i _ => (contDiff_apply _ _ _).sub (contDiff_apply _ _ _)
    have hpos : 0 < excess m (weights (draw w)) := Finset.sum_pos'
      (fun i _ => sub_nonneg.2 (hle hW i)) ⟨m + 1, Finset.mem_univ _, sub_pos.2 (hW _ (by simp))⟩
    have hj := contDiff_pi.1 contDiff_weights
    exact ((((hj (m.succAbove k)).sub (hj m)).contDiffAt.div
      (hexc.comp contDiff_weights).contDiffAt hpos.ne').differentiableAt
        (by simp)).congr_of_eventuallyEq
      ((contDiff_weights.continuous.continuousAt.eventually (hopen.mem_nhds hW)).mono
        fun p hp => coord_chart (hle hp) _)
  funext k
  rw [show corner m = fun p k => corner m p k from rfl, fderiv_pi hd]
  exact fderiv_coord_draw h hm ξ _

/-- The ribbons are framed by the normals of the discs. -/
theorem isInFront_ray {m : Fin 5} {i : Fin 4} {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 2))
    (h : ∀ k, 0 < corner m (draw (ray m (m.succAbove i) v)) k) (δ : Fin 4 → ℝ) :
    IsInFront i δ (fderiv ℝ (corner m) (draw (ray m (m.succAbove i) v))
      (fderiv ℝ draw (ray m (m.succAbove i) v) fun j => tilt m (m.succAbove i) j)) := by
  have hne : m ≠ m.succAbove i := (Fin.succAbove_ne m i).symm
  have hp : 0 < 4 * (4 - 5 * v) := by linarith [hv.2]
  have ht : ∑ j, (tilt m (m.succAbove i) j : ℝ) = 0 := by
    exact_mod_cast (by decide : ∀ m o, m ≠ o → ∑ j, tilt m o j = 0) m _ hne
  have hE : excess m (ray m (m.succAbove i) v) = 4 * (4 - 5 * v) := by
    rw [excess_eq (sum_ray _ _ _), ray_self hne]
    ring
  have hξ : excess m (fun j => (tilt m (m.succAbove i) j : ℝ)) = 0 := by
    simp only [excess, Finset.sum_sub_distrib, ht, (by decide : ∀ m o, tilt m o m = 0) m]
    simp
  refine ⟨(4 * (4 - 5 * v))⁻¹, inv_pos.2 hp, 0, 0, ?_⟩
  rw [fderiv_corner_draw (isDrawn_ray hne ⟨hv.1, hv.2.trans (by norm_num)⟩).1 (fun j hj => ?_),
    hE, hξ]
  · funext k
    have e := (by decide : ∀ (m : Fin 5) (i k : Fin 4), tilt m (m.succAbove i) (m.succAbove k) =
      (Pi.single (i.succAbove 2) 1 - Pi.single (i.succAbove 0) 1 : Fin 4 → ℤ) k) m i k
    have e' : (tilt m (m.succAbove i) (m.succAbove k) : ℝ) =
        (Pi.single (i.succAbove 2) 1 - Pi.single (i.succAbove 0) 1 : Fin 4 → ℝ) k := by
      rw [e]
      simp [Pi.single_apply]
    rw [(by decide : ∀ m o, tilt m o m = 0) m, e']
    simp
    field_simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have h1 := h k
    rw [corner, coord_ray hne hv, div_pos_iff_of_pos_right hp] at h1
    exact sub_pos.1 h1

/-- The triangle through which a ribbon runs is a face of the tetrahedra at its ends. -/
theorem face_cell {m : Fin 5} {i : Fin 4} {r : Fin 10} {e : Bool} (hm : ends r e = m)
    (hi : ends r (!e) = m.succAbove i) : (cell m).face i = ridge r :=
  Subtype.ext ((congrArg (Finset.erase _) (vertex_cell m i)).trans
    ((by decide : ∀ r e m i, ends r e = m → ends r (!e) = m.succAbove i →
      (Finset.univ.erase m).erase (m.succAbove i) =
        (Finset.univ.erase (ends r false)).erase (ends r true)) r e m i hm hi))

/-- The ribbons at a coupon are in the order of the faces of its tetrahedron. -/
theorem map_ridge_ports (m : Fin 5) (top : Bool) : (ports m top).map ridge =
    (legFaces (SphereModel.bordism.sign (cell m)) top).map (cell m).face := by
  rw [sign_cell]
  obtain ⟨r, r', i, i', h1, h2, h3, h4, h5, h6⟩ := (by decide : ∀ m top, ∃ r r' i i',
    ports m top = [r, r'] ∧ legFaces ((-1) ^ (m : ℕ)) top = [i, i'] ∧ ends r (!top) = m ∧
      ends r' (!top) = m ∧ ends r (!!top) = m.succAbove i ∧ ends r' (!!top) = m.succAbove i') m top
  rw [h1, h2, List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons,
    List.map_nil, face_cell h3 h5, face_cell h4 h6]

/-- The coordinates of a point in a tetrahedron. -/
theorem coordinates_cell (m : Fin 5) : (fun p k => coordinates SphereModel.bordism.toTriangulation
    (chart p) ((cell m).vertex k)) = corner m :=
  funext fun p => funext fun k => congrArg (coord (chart p)) (vertex_cell m k)

/-- A coupon is an upright rectangle at the centre of its tetrahedron. -/
theorem inCube_draw_square (m : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    chart (draw (square m q)) ∈ SphereModel.bordism.toTriangulation.simplex (cell m).1 ∧
      inCube (SphereModel.bordism.sign (cell m)) (fun k => coordinates
        SphereModel.bordism.toTriangulation (chart (draw (square m q))) ((cell m).vertex k)) =
          (2 * size * (2 * q.1 - 1), size * (2 * q.2 - 1), 0) := by
  refine ⟨mem_simplex_cell_iff.2 (by rw [coord_square m hq, sub_self, zero_div]), ?_⟩
  rw [congrFun (coordinates_cell m) (draw (square m q)),
    ← inCube_square (m := m) (ε := SphereModel.bordism.sign (cell m)) (by rw [sign_cell]; simp) q]
  exact congrArg _ (funext fun k => coord_square m hq _)

/-- A ribbon runs along the line dual to its triangle. -/
theorem exists_inCube_draw_curve (r : Fin 10) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ (s : SphereModel.bordism.toTriangulation.Simplex 3) (i : Fin 4), s.face i = ridge r ∧
      chart (draw (curve r u)) ∈ SphereModel.bordism.toTriangulation.simplex s.1 ∧
      let κ : ℝ × ℝ × ℝ → Fin 4 → ℝ := fun p k =>
        coordinates SphereModel.bordism.toTriangulation (chart p) (s.vertex k)
      (∃ d ∈ Icc (2 * size) 1, inCube (SphereModel.bordism.sign s) (κ (draw (curve r u))) =
        legCurve size (-inCube (SphereModel.bordism.sign s) (Pi.single i 1)) d) ∧
      ((∀ k, 0 < κ (draw (curve r u)) k) → ∀ δ, IsInFront i δ
        (fderiv ℝ κ (draw (curve r u)) (normal r u))) := by
  obtain ⟨e, v, hv, -, hc⟩ := exists_half r hu
  have hv0 : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_trans (by norm_num [foot]) hv.1, hv.2⟩
  have hne := ends_ne r e
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne.symm
  have ht : (fun j => (tilt (ends r false) (ends r true) j : ℝ)) =
      fun j => (tilt (ends r e) (ends r (!e)) j : ℝ) := by
    cases e
    · rfl
    · rw [tilt_comm (ends r false)]
      rfl
  rw [← hi] at hc ht hne
  rw [normal, ht, hc]
  refine ⟨cell (ends r e), i, face_cell rfl hi.symm, mem_simplex_cell_iff.2 (by
    rw [coord_ray hne hv0, sub_self, zero_div]), ?_⟩
  intro κ
  have hκ : κ = corner (ends r e) := coordinates_cell _
  clear_value κ
  subst hκ
  refine ⟨⟨depth v, ⟨two_mul_size_le_depth hv, ?_⟩, ?_⟩, isInFront_ray hv0⟩
  · rw [depth, div_le_one (by linarith [hv.2])]
    linarith [hv.2]
  · rw [← inCube_ray (m := ends r e) _ i hv.2]
    exact congrArg _ (funext fun k => coord_ray hne hv0 _)

/-! ### The graph in the 3-sphere -/

variable {C : Type u} (x : SphereModel.bordism.toTriangulation.Simplex 2 → Option C)

/-- The ribbons of the triangles with a colour. -/
def coloured : Finset (Fin 10) := Finset.univ.filter fun r => (x (ridge r)).isSome

theorem mem_coloured {r : Fin 10} : r ∈ coloured x ↔ (x (ridge r)).isSome := by
  simp [coloured]

/-- The colours of these ribbons. -/
def colour (i : Fin (coloured x).card) : C :=
  (x (ridge ((coloured x).orderEmbOfFin rfl i))).get
    ((mem_coloured x).1 (Finset.orderEmbOfFin_mem _ _ _))

theorem some_colour (i : Fin (coloured x).card) :
    x (ridge ((coloured x).orderEmbOfFin rfl i)) = some (colour x i) :=
  (Option.some_get _).symm

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The empty surface with the marked points `A`, of which there is none. -/
abbrev emptySurface (A : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface)) :
    DGGPR.DecoratedSurface C where
  toExtendedSurface := ExtendedSurface.empty
  marks := A
  finite_marks := (eq_empty_of_forall_notMem fun (p : DGGPR.MarkedPoint C _) _ =>
    isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt : A = ∅) ▸ finite_empty
  injOn_pt p := isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt

/-- A drawing without ends, put into the 3-sphere. -/
def inSphere (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2) where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := G
  nhd := univ
  chart _ := chart
  isOpen_nhd := isOpen_univ
  support_subset_nhd := subset_univ _
  contMDiffOn_chart _ := contMDiff_chart.contMDiffOn
  injOn_chart _ := injective_chart.injOn
  preservesAt_chart _ p _ := preserves_chart p
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p := isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p := isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt

/-- The colours at a base of a coupon are those of the triangles there. -/
theorem baseColour_colour (m : Fin 5) (top : Bool) :
    (graph (coloured x)).baseColour (colour x) m top =
      tensorList (((legFaces (SphereModel.bordism.sign (cell m)) top).map
        (cell m).face).filterMap x) := by
  rw [← map_ridge_ports, baseColour]
  congr 1
  change ((ports m top).filterMap (leg (coloured x) !top)).map _ = _
  induction ports m top with
  | nil => rfl
  | cons r l ih =>
    by_cases h : r ∈ coloured x
    · obtain ⟨b, hb⟩ : ∃ b, leg (coloured x) (!top) r = some b := ⟨_, dif_pos h⟩
      obtain ⟨h1, h2⟩ := leg_eq_some.1 hb
      have h3 := some_colour x b.1
      rw [h1] at h3
      rw [List.filterMap_cons_some hb, List.map_cons, ih, List.map_cons,
        List.filterMap_cons_some h3, legColour, if_pos]
      rw [upward, h2]
      cases top <;> rfl
    · rw [List.filterMap_cons_none (dif_neg h), ih, List.map_cons, List.filterMap_cons_none]
      rwa [mem_coloured, Option.not_isSome_iff_eq_none] at h

/-- The ribbons with the colours `x` and any fitting colours `f` of the points. -/
theorem exists_colouring (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList (((legFaces (SphereModel.bordism.sign s) false).map s.face).filterMap x) ⟶
        tensorList (((legFaces (SphereModel.bordism.sign s) true).map s.face).filterMap x)) :
    ∃ K : (graph (coloured x)).Colouring C, K.ribbon = colour x ∧
      ∀ m, Arrow.mk (K.coupon m) = Arrow.mk (f (cell m)) := by
  have key : ∀ {X Y X' Y' : C} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    rintro X Y _ _ rfl rfl g
    simp
  exact ⟨{ ribbon := colour x
           coupon := fun m => eqToHom (baseColour_colour x m false) ≫ f (cell m) ≫
            eqToHom (baseColour_colour x m true).symm }, rfl, fun _ => key _ _ _⟩

/-- The triangles of the ribbons. -/
def ribbonLine (I : Finset (Fin 10)) :
    Fin I.card ↪ SphereModel.bordism.toTriangulation.Simplex 2 :=
  (I.orderEmbOfFin rfl).toEmbedding.trans ridge.toEmbedding

theorem ridge_mem_range_ribbonLine {I : Finset (Fin 10)} {r : Fin 10} :
    ridge r ∈ range (ribbonLine I) ↔ r ∈ I := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin I rfl]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, ridge.injective hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg ridge hi⟩⟩

/-- **The ribbon diagrams run along the dual of the boundary of the 4-simplex.** -/
theorem isAlongDual_diagram (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    {I : Finset (Fin 10)} (K : (graph I).Colouring C) :
    IsAlongDual (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism
      (inSphere A A' (diagram K)) (ribbonLine I) cell := by
  classical
  have hlegs : ∀ (m : Fin 5) (top : Bool), ((graph I).legs m top).map
      (fun b => ribbonLine I b.1) = ((legFaces (SphereModel.bordism.sign (cell m)) top).map
        (cell m).face).filter (· ∈ range (ribbonLine I)) := fun m top => by
    have h := congrArg (List.map fun b => ridge b.1) (map_legs (I := I) m top)
    rw [List.map_map, List.map_map] at h
    rw [← map_ridge_ports, List.filter_map]
    refine h.trans (congrArg (List.map ridge) (List.filter_congr fun r _ => ?_))
    exact decide_eq_decide.2 ridge_mem_range_ribbonLine.symm
  refine ⟨SphereModel.bordism.toTriangulation.toHomeomorph, size, SphereModel.bordism.isOfClass,
    fun _ _ _ => rfl, by norm_num [size], fun m top => ⟨hlegs m top, fun b hb => ?_⟩,
    fun _ m q hq => inCube_draw_square m hq, fun _ i u hu _ => ?_⟩
  · have h := (mem_legs_iff.1 hb).2
    change ((b.2 == true) == !top) = true
    rw [h]
    cases top <;> rfl
  · obtain ⟨s, j, h1, h2, h3, h4⟩ := exists_inCube_draw_curve (I.orderEmbOfFin rfl i) hu
    exact ⟨s, j, h1, h2, h3, fun hpos => h4 hpos _⟩

/-- **The 3-sphere has ribbon graphs along the dual of the boundary of the 4-simplex**, with any
colours `x` of some of the lines and any fitting colours `f` of the points, drawn in one chart. -/
theorem exists_isAlongDual_inSphere
    (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList (((legFaces (SphereModel.bordism.sign s) false).map s.face).filterMap x) ⟶
        tensorList (((legFaces (SphereModel.bordism.sign s) true).map s.face).filterMap x)) :
    ∃ (K : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (line : Fin K.graph.ribbons ↪ SphereModel.bordism.toTriangulation.Simplex 2)
      (point : Fin K.graph.coupons ≃ SphereModel.bordism.toTriangulation.Simplex 3),
      IsAlongDual (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism
          (inSphere A A' K) line point ∧
        (∀ ρ, x (line ρ) = some (K.colouring.ribbon ρ)) ∧ (∀ F ∉ range line, x F = none) ∧
        ∀ c, Arrow.mk (K.colouring.coupon c) = Arrow.mk (f (point c)) := by
  obtain ⟨K, hK, hf⟩ := exists_colouring x f
  refine ⟨diagram K, ribbonLine (coloured x), cell, isAlongDual_diagram A A' K,
    fun ρ => (some_colour x ρ).trans (congrArg some (congrFun hK ρ).symm), fun F hF => ?_, hf⟩
  obtain ⟨r, rfl⟩ := ridge.surjective F
  have h : r ∉ coloured x := fun hr => hF (ridge_mem_range_ribbonLine.2 hr)
  rwa [mem_coloured, Option.not_isSome_iff_eq_none] at h

/-- The same without the chart. -/
theorem exists_isAlongDual (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList (((legFaces (SphereModel.bordism.sign s) false).map s.face).filterMap x) ⟶
        tensorList (((legFaces (SphereModel.bordism.sign s) true).map s.face).filterMap x)) :
    ∃ (G : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2))
      (line : Fin G.diagram.graph.ribbons ↪ SphereModel.bordism.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ SphereModel.bordism.toTriangulation.Simplex 3),
      IsAlongDual (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism G line point ∧
        (∀ ρ, x (line ρ) = some (G.diagram.colouring.ribbon ρ)) ∧ (∀ F ∉ range line, x F = none) ∧
        ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (f (point c)) :=
  let ⟨K, line, point, h⟩ := exists_isAlongDual_inSphere x A A' f
  ⟨inSphere A A' K, line, point, h⟩

end DefectTQFT.SphereDual
