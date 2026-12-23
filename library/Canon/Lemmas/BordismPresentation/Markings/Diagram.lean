/-
A marking has finitely many pieces, seams and points, and their union is a simple diagram.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.MarkedSurface.StarRigidity

/-!
# The diagram of a marking

The curves and seams of a marking are images of paths between distinguished points which meet
one another only there; with one further marked point in the middle of each they form a simple
diagram on the marked surface.  A marking has finitely many pairs of pants, seams and points.

## Main results

* `BordismPresentation.Markings.exists_halfChart`, `mem_boundary_iff_of_halfChart`: charts.
* `BordismPresentation.Markings.finite_isPants`, `finite_seams`, `finite_vertices`.
* `BordismPresentation.Markings.exists_piecePath`, `inter_subset_vertices`: curves and seams.
* `BordismPresentation.Markings.exists_diagram`: the simple diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter MarkedSurface Topology

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ}

/-! ### Charts -/

/-- The domain of a planar chart avoids the boundary. -/
theorem notMem_boundary_of_planarChart (X : ESurface I S) (e : OpenPartialHomeomorph S ℂ) {x : S}
    (hx : x ∈ e.source) : x ∉ I.boundary S := by
  rw [Surface.boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
  exact fun h => h ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, hx⟩

/-- An interior point has a planar chart centred at it. -/
theorem exists_planarChart (X : ESurface I S) {x : S} (hx : x ∉ I.boundary S) :
    ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∧ e x = 0 := by
  obtain ⟨e, hxe⟩ := isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
    ((I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)
  set e' := e.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm with he'
  refine ⟨e'.transHomeomorph (Homeomorph.addRight (-e' x)), hxe, ?_⟩
  show e' x + -e' x = 0
  exact add_neg_cancel _

/-- In a half-planar chart the boundary lies on the bounding line, and only it. -/
theorem mem_boundary_iff_of_halfChart (X : ESurface I S) (e : OpenPartialHomeomorph S halfPlane)
    {x : S} (hx : x ∈ e.source) : x ∈ I.boundary S ↔ (e x : ℂ).im = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨f, hf, -⟩ := exists_planarChart_of_im_pos e hx (lt_of_le_of_ne (e x).2 (Ne.symm h0))
    exact notMem_boundary_of_planarChart X f hf h
  · intro h
    by_contra h'
    obtain ⟨f, hf, -⟩ := exists_planarChart X h'
    exact (im_pos_of_planarChart e f hx hf).ne' h

/-- A surface of finite type is charted over the half space, with the same boundary. -/
theorem exists_chartedSpace_halfSpace (X : ESurface I S) (hS : IsOfType S g n 0) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) S, (𝓡∂ 2).boundary S = I.boundary S := by
  obtain ⟨-, -, ⟨c⟩⟩ :=
    TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hS.isTopologicalManifold
  refine ⟨c, ?_⟩
  rw [← TopManifold.boundary_eq_modelBoundary, hS.topManifold_boundary_eq_setOf_not_isPlanarAt,
    Surface.boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]

/-- A boundary point has a half-planar chart centred at it. -/
theorem exists_halfChart (X : ESurface I S) (hS : IsOfType S g n 0) {x : S}
    (hx : x ∈ I.boundary S) :
    ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source ∧ (e x : ℂ) = 0 := by
  obtain ⟨c, hc⟩ := exists_chartedSpace_halfSpace X hS
  exact exists_halfPlanarChart_of_mem_boundary (hc.symm ▸ hx)

/-- Small discs of a centred planar chart lie in a given neighbourhood of the centre. -/
theorem exists_closedBall_chart {T : Type*} [TopologicalSpace T] (e : OpenPartialHomeomorph T ℂ)
    {x : T} (hx : x ∈ e.source) (hx0 : e x = 0) {O : Set T} (hO : O ∈ 𝓝 x) :
    ∃ r > 0, closedBall 0 r ⊆ e.target ∧ e.symm '' closedBall 0 r ⊆ O := by
  have h : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (0 : ℂ) := by
    rw [← hx0]
    exact inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨r / 2, half_pos hr, fun z hz => (hsub ?_).1, ?_⟩
  · exact closedBall_subset_ball (half_lt_self hr) hz
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub (closedBall_subset_ball (half_lt_self hr) hz)).2

/-- Small half discs of a centred half-planar chart lie in a given neighbourhood of the centre. -/
theorem exists_halfDisc_chart {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph T halfPlane) {x : T} (hx : x ∈ e.source) (hx0 : (e x : ℂ) = 0)
    {O : Set T} (hO : O ∈ 𝓝 x) :
    ∃ r > 0, {w : halfPlane | ‖(w : ℂ)‖ ≤ r} ⊆ e.target ∧
      e.symm '' {w : halfPlane | ‖(w : ℂ)‖ ≤ r} ⊆ O := by
  have h : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h
  have hball : ∀ w : halfPlane, ‖(w : ℂ)‖ ≤ r / 2 → w ∈ ball (e x) r := fun w hw => by
    rw [Metric.mem_ball, Subtype.dist_eq, hx0, dist_zero_right]
    linarith
  refine ⟨r / 2, half_pos hr, fun w hw => (hsub (hball w hw)).1, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hsub (hball w hw)).2

/-! ### Finiteness -/

/-- A subset of a compact space which is locally covered by finitely many of its preconnected
subsets has finitely many components. -/
theorem finite_componentsIn {T : Type*} [TopologicalSpace T] [CompactSpace T] {A : Set T}
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∃ F : Set (Set T), F.Finite ∧ (∀ s ∈ F, IsPreconnected s ∧ s ⊆ A) ∧
      A ∩ W ⊆ ⋃₀ F) :
    (connectedComponentIn A '' A).Finite := by
  choose W hW F hF hFs hFc using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun x _ => hW x
  have hfin : (⋃ x ∈ t, F x).Finite := t.finite_toSet.biUnion fun x _ => hF x
  refine (hfin.biUnion fun s hs => ?_).subset
    (s := ⋃ s ∈ ⋃ x ∈ t, F x, connectedComponentIn A '' s) ?_
  · obtain ⟨x, -, hx⟩ := mem_iUnion₂.1 hs
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_eq
      ((hFs x s hx).1.subset_connectedComponentIn hz (hFs x s hx).2 hy) |>.symm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨s, hs, hys⟩ := hFc x ⟨hy, hyW⟩
    exact mem_iUnion₂.2 ⟨s, mem_iUnion₂.2 ⟨x, hxt, hs⟩, y, hys, rfl⟩

/-- A marking has finitely many chosen points. -/
theorem finite_points (M : Marking X) : M.points.Finite := by
  refine (M.finite_curves.biUnion fun c hc => ?_).subset (s := ⋃ c ∈ M.curves, M.points ∩ c) ?_
  · exact Set.Subsingleton.finite fun x hx y hy =>
      (M.existsUnique_point c hc).unique hx hy
  · intro p hp
    obtain ⟨c, hc, hpc⟩ := M.points_subset hp
    exact mem_iUnion₂.2 ⟨c, hc, hp, hpc⟩

/-- An e-surface of finite type has finitely many marked points. -/
theorem finite_markedPoints (X : ESurface I S) (hS : IsOfType S g n 0) :
    X.markedPoints.Finite := by
  have := X.compactSpace
  have hloc : ∀ x, ∃ W ∈ 𝓝 x, ∃ F : Set (Set S), F.Finite ∧
      (∀ s ∈ F, IsPreconnected s ∧ s ⊆ I.boundary S) ∧ I.boundary S ∩ W ⊆ ⋃₀ F := by
    intro x
    by_cases hx : x ∈ I.boundary S
    · obtain ⟨e, hxe, he0⟩ := exists_halfChart X hS hx
      obtain ⟨r, hr, hrt, -⟩ := exists_halfDisc_chart e hxe he0 (Filter.univ_mem)
      have hO : e.source ∩ e ⁻¹' {w | ‖(w : ℂ)‖ < r} ∈ 𝓝 x :=
        (e.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
          ⟨hxe, by show ‖(e x : ℂ)‖ < r; rwa [he0, norm_zero]⟩
      refine ⟨_, hO, {e.symm '' {w | ‖(w : ℂ)‖ < r ∧ (w : ℂ).im = 0}}, finite_singleton _, ?_, ?_⟩
      · rintro s rfl
        refine ⟨?_, ?_⟩
        · refine IsPreconnected.image ?_ e.symm
            (e.continuousOn_symm.mono fun w hw => hrt (le_of_lt hw.1))
          rw [← IsInducing.subtypeVal.isPreconnected_image]
          have : ((↑) : halfPlane → ℂ) '' {w | ‖(w : ℂ)‖ < r ∧ (w : ℂ).im = 0} =
              ball 0 r ∩ {z | z.im = 0} := by
            ext z
            exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨mem_ball_zero_iff.2 hw.1, hw.2⟩,
              fun hz => ⟨⟨z, le_of_eq hz.2.symm⟩, ⟨mem_ball_zero_iff.1 hz.1, hz.2⟩, rfl⟩⟩
          rw [this]
          exact ((convex_ball 0 r).inter
            (convex_hyperplane Complex.imLm.isLinear 0)).isPreconnected
        · rintro _ ⟨w, hw, rfl⟩
          have hwt := hrt (show ‖(w : ℂ)‖ ≤ r from le_of_lt hw.1)
          refine (mem_boundary_iff_of_halfChart X e (e.map_target hwt)).2 ?_
          rw [e.right_inv hwt]
          exact hw.2
      · rintro y ⟨hy, hye, hyr⟩
        exact ⟨_, rfl, e y, ⟨hyr, (mem_boundary_iff_of_halfChart X e hye).1 hy⟩, e.left_inv hye⟩
    · exact ⟨(I.boundary S)ᶜ,
        (ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞)
          (by simp)).isOpen_compl.mem_nhds hx,
        ∅, finite_empty, fun s hs => absurd hs (notMem_empty s), fun y hy => absurd hy.1 hy.2⟩
  refine Set.Finite.of_finite_image
    (f := connectedComponentIn (I.boundary S))
    ((finite_componentsIn hloc).subset (image_mono X.markedPoints_subset)) ?_
  intro p hp q hq hpq
  exact (X.existsUnique_markedPoint p (X.markedPoints_subset hp)).unique
    ⟨hp, mem_connectedComponentIn (X.markedPoints_subset hp)⟩
    ⟨hq, hpq ▸ mem_connectedComponentIn (X.markedPoints_subset hq)⟩

/-- A marking has finitely many distinguished points. -/
theorem finite_vertices (M : Marking X) (hS : IsOfType S g n 0) :
    (M.points ∪ X.markedPoints).Finite :=
  (finite_points M).union (finite_markedPoints X hS)

/-! ### Paths along curves and seams -/

/-- A simple closed curve is the image of a loop at each of its points, injective in between. -/
theorem exists_loop {T : Type*} [TopologicalSpace T] {c : Set T} (hc : IsSimpleClosedCurve c)
    {p : T} (hp : p ∈ c) :
    ∃ γ : unitInterval → T, Continuous γ ∧ range γ = c ∧ γ 0 = p ∧ γ 1 = p ∧
      (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t, t ≠ 0 → t ≠ 1 → γ t ≠ p := by
  obtain ⟨δ, hδ, rfl⟩ := hc
  obtain ⟨θ, rfl⟩ := hp
  set γ : unitInterval → T := fun t => δ (θ * Circle.exp (2 * Real.pi * t)) with hγ
  have hpi := Real.pi_pos
  have hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (hδ.injective h))
    have hst : (s : ℝ) = t + m := by
      have h2 : (2 * Real.pi) * (s : ℝ) = (2 * Real.pi) * (t + m) := by rw [hm]; ring
      exact mul_left_cancel₀ (by positivity) h2
    have h1 : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 :=
      ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by
      have h3 : -1 ≤ m := by exact_mod_cast h1.1
      have h4 : m ≤ 1 := by exact_mod_cast h1.2
      omega
    rcases hm' with rfl | rfl | rfl
    · push_cast at hst
      exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2]),
        Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])⟩)
    · exact Or.inl (Subtype.ext (by simpa using hst))
    · push_cast at hst
      exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1]),
        Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])⟩)
  have h0 : γ 0 = δ θ := by simp [hγ]
  refine ⟨γ, ?_, ?_, h0, ?_, hinj, fun t ht0 ht1 h => ?_⟩
  · exact hδ.continuous.comp (continuous_const.mul (Circle.exp.continuous.comp (by fun_prop)))
  · refine subset_antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, hlo, hhi, ha⟩ : ∃ a : ℝ, -Real.pi < a ∧ a ≤ Real.pi ∧ Circle.exp a = θ⁻¹ * z :=
      ⟨_, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, Circle.exp_arg (θ⁻¹ * z)⟩
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * u) = θ⁻¹ * z := by
      rcases le_or_gt 0 a with h | h
      · refine ⟨a / (2 * Real.pi), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩,
          ?_⟩
        rw [mul_div_cancel₀ _ (by positivity), ha]
      · refine ⟨(a + 2 * Real.pi) / (2 * Real.pi),
          ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩,
          ?_⟩
        rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.exp_two_pi, mul_one, ha]
    exact ⟨⟨u, hu⟩, by simp [hγ, hu']⟩
  · simp [hγ, Circle.exp_two_pi]
  · rcases hinj t 0 (h.trans h0.symm) with h' | ⟨-, h'⟩ | ⟨h', -⟩
    exacts [ht0 h', zero_ne_one h', ht1 h']

/-- The seams of the standard pair of pants are arcs between lowest points of its circles. -/
theorem exists_pantsArc {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) {A : Set ℂ} (hA : A ∈ T) :
    ∃ p ∈ Planar.vertices 2 Planar.pantsHoles, ∃ q ∈ Planar.vertices 2 Planar.pantsHoles,
      Planar.IsPantsArc A p q := by
  obtain ⟨A₁, B₁, C₁, h1, h2, h3, -, -, -, rfl⟩ := hT
  have hv : Planar.leftPoint ∈ Planar.vertices 2 Planar.pantsHoles ∧
      Planar.rightPoint ∈ Planar.vertices 2 Planar.pantsHoles ∧
      Planar.outerPoint ∈ Planar.vertices 2 Planar.pantsHoles := by
    simp [PantsModel.vertices_eq]
  rcases hA with rfl | rfl | rfl
  exacts [⟨_, hv.1, _, hv.2.1, h1⟩, ⟨_, hv.1, _, hv.2.2, h2⟩, ⟨_, hv.2.1, _, hv.2.2, h3⟩]

/-- Two seams of the standard pair of pants meet only at lowest points of the circles. -/
theorem pantsSeams_inter {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) {A B : Set ℂ}
    (hA : A ∈ T) (hB : B ∈ T) (hne : A ≠ B) :
    A ∩ B ⊆ Planar.vertices 2 Planar.pantsHoles := by
  obtain ⟨A₁, B₁, C₁, -, -, -, hab, hac, hbc, rfl⟩ := hT
  have hab' : B₁ ∩ A₁ = {Planar.leftPoint} := by rw [inter_comm, hab]
  have hac' : C₁ ∩ A₁ = {Planar.rightPoint} := by rw [inter_comm, hac]
  have hbc' : C₁ ∩ B₁ = {Planar.outerPoint} := by rw [inter_comm, hbc]
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    simp_all [PantsModel.vertices_eq]

variable {M : Marking X}

/-- A distinguished point of a marking on one of its curves is the point of that curve. -/
theorem eq_point_of_mem {c : Set S} (hc : c ∈ M.curves) {p x : S} (hp : p ∈ M.points ∧ p ∈ c)
    (hx : x ∈ M.points ∪ X.markedPoints) (hxc : x ∈ c) : x = p := by
  rcases hx with hx | hx
  · exact (M.existsUnique_point c hc).unique ⟨hx, hxc⟩ hp
  · exact absurd (X.markedPoints_subset hx) (disjoint_left.1 (M.disjoint_boundary c hc) hxc)

/-- A seam is, off the distinguished points, in the interior off the curves. -/
theorem seam_mem_region {A : Set S} (hA : A ∈ M.seams) {x : S} (hx : x ∈ A)
    (hxV : x ∉ M.points ∪ X.markedPoints) : x ∈ region I M.curves := by
  obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M hA
  exact subset_region hP (((seam_pants hP ⟨hA, hne⟩).1 hx).resolve_right hxV)

/-- **Curves and seams are paths between distinguished points.** -/
theorem exists_piecePath {A : Set S} (hA : A ∈ M.curves ∪ M.seams) :
    ∃ γ : unitInterval → S, Continuous γ ∧ range γ = A ∧ γ 0 ∈ M.points ∪ X.markedPoints ∧
      γ 1 ∈ M.points ∪ X.markedPoints ∧
      (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.points ∪ X.markedPoints ∧ γ t ∉ I.boundary S := by
  rcases hA with hc | hA
  · obtain ⟨p, hp, -⟩ := M.existsUnique_point A hc
    obtain ⟨γ, hγ, hr, h0, h1, hinj, hne⟩ := exists_loop (M.isSimpleClosedCurve A hc) hp.2
    refine ⟨γ, hγ, hr, Or.inl (by rw [h0]; exact hp.1), Or.inl (by rw [h1]; exact hp.1), hinj,
      fun t ht0 ht1 => ⟨fun h => hne t ht0 ht1 ?_, ?_⟩⟩
    · exact eq_point_of_mem hc hp h (hr ▸ mem_range_self t)
    · exact disjoint_left.1 (M.disjoint_boundary A hc) (hr ▸ mem_range_self t)
  · obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M hA
    obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
    obtain ⟨s, hsT, hsA⟩ : A ∈ (fun s => φ '' s) '' T := hs ▸ ⟨hA, hne⟩
    obtain ⟨p, hp, q, hq, γ, hγ, hγs, h0, h1, hi⟩ := exists_pantsArc hT hsT
    have hv : Planar.vertices 2 Planar.pantsHoles ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
      fun z hz => PantsModel.carrier_eq ▸ (PantsModel.vertices_subset hz).1
    have hin : ∀ t, γ t ∈ Planar.holedDisc 2 Planar.pantsHoles := fun t => by
      by_cases ht0 : t = 0
      · exact hv (by rw [ht0, h0]; exact hp)
      by_cases ht1 : t = 1
      · exact hv (by rw [ht1, h1]; exact hq)
      exact openHoledDisc_subset 2 _ (hi t ht0 ht1)
    have hreg : ∀ t, t ≠ 0 → t ≠ 1 → φ (γ t) ∈ region I M.curves := fun t ht0 ht1 =>
      subset_region hP (hφP ▸ mem_image_of_mem φ (hi t ht0 ht1))
    have hend : ∀ t, (t = 0 ∨ t = 1) → φ (γ t) ∈ M.points ∪ X.markedPoints := by
      rintro t (rfl | rfl)
      · exact hφ.2.2.2.2.2 (h0.symm ▸ hp)
      · exact hφ.2.2.2.2.2 (h1.symm ▸ hq)
    refine ⟨φ ∘ γ, hφ.1.comp_continuous hγ.continuous hin, by rw [range_comp, hγs]; exact hsA,
      hend 0 (Or.inl rfl), hend 1 (Or.inr rfl), fun a b hab => ?_, fun t ht0 ht1 =>
      ⟨fun h => notMem_region_of_mem_vertices M h (hreg t ht0 ht1),
        (mem_region.1 (hreg t ht0 ht1)).1⟩⟩
    by_cases ha : a = 0 ∨ a = 1 <;> by_cases hb : b = 0 ∨ b = 1
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl]
    · rw [not_or] at hb
      exact absurd ((show φ (γ a) = φ (γ b) from hab) ▸ hend a ha)
        fun h => notMem_region_of_mem_vertices M h (hreg b hb.1 hb.2)
    · rw [not_or] at ha
      exact absurd ((show φ (γ b) = φ (γ a) from hab.symm) ▸ hend b hb)
        fun h => notMem_region_of_mem_vertices M h (hreg a ha.1 ha.2)
    · rw [not_or] at ha hb
      exact Or.inl (hγ.injective (hφ.2.1 (hi a ha.1 ha.2) (hi b hb.1 hb.2) hab))

/-- **Two different curves or seams meet only in distinguished points.** -/
theorem inter_subset_vertices {A B : Set S} (hA : A ∈ M.curves ∪ M.seams)
    (hB : B ∈ M.curves ∪ M.seams) (hne : A ≠ B) : A ∩ B ⊆ M.points ∪ X.markedPoints := by
  rintro x ⟨hxA, hxB⟩
  by_contra hxV
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact disjoint_left.1 (M.pairwise_disjoint hA hB hne) hxA hxB
  · exact (mem_region.1 (seam_mem_region hB hxB hxV)).2 A hA hxA
  · exact (mem_region.1 (seam_mem_region hA hxA hxV)).2 B hB hxB
  · obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (seam_mem_region hA hxA hxV)
    obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
    obtain ⟨s, hsT, rfl⟩ : A ∈ (fun s => φ '' s) '' T := hs ▸ ⟨hA, x, hxA, hxP⟩
    obtain ⟨s', hs'T, rfl⟩ : B ∈ (fun s => φ '' s) '' T := hs ▸ ⟨hB, x, hxB, hxP⟩
    obtain ⟨z, hz, rfl⟩ := hxA
    obtain ⟨z', hz', hzz⟩ := hxB
    have hin : ∀ {s : Set ℂ}, s ∈ T → ∀ {w : ℂ}, w ∈ s → φ w ∉ M.points ∪ X.markedPoints →
        w ∈ Planar.openHoledDisc 2 Planar.pantsHoles := fun hs w hw hwV =>
      ((isPantsSeams_subset hT hs).1 hw).resolve_right fun h => hwV (hφ.2.2.2.2.2 h)
    have he : z' = z := hφ.2.1 (hin hs'T hz' (hzz.symm ▸ hxV)) (hin hsT hz hxV) hzz
    subst he
    exact hxV (hφ.2.2.2.2.2 (pantsSeams_inter hT hsT hs'T (fun h => hne (h ▸ rfl)) ⟨hz, hz'⟩))

/-- A curve or seam without the distinguished points is preconnected. -/
theorem isPreconnected_piece_diff {A : Set S} (hA : A ∈ M.curves ∪ M.seams) :
    IsPreconnected (A \ (M.points ∪ X.markedPoints)) := by
  obtain ⟨γ, hγ, rfl, h0, h1, -, hint⟩ := exists_piecePath hA
  have he : range γ \ (M.points ∪ X.markedPoints) = γ '' {t | t ≠ 0 ∧ t ≠ 1} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      exact ⟨t, ⟨fun h => hx (h ▸ h0), fun h => hx (h ▸ h1)⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨mem_range_self t, (hint t ht0 ht1).1⟩
  have hI : IsPreconnected {t : unitInterval | t ≠ 0 ∧ t ≠ 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have : ((↑) : unitInterval → ℝ) '' {t : unitInterval | t ≠ 0 ∧ t ≠ 1} = Ioo 0 1 := by
      ext t
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨unitInterval.pos_iff_ne_zero.2 hu0, unitInterval.lt_one_iff_ne_one.2 hu1⟩
      · exact fun ht => ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨fun h => ht.1.ne' (congrArg Subtype.val h),
          fun h => ht.2.ne (congrArg Subtype.val h)⟩, rfl⟩
    rw [this]
    exact isPreconnected_Ioo
  rw [he]
  exact hI.image γ hγ.continuousOn

/-- A marking has finitely many pairs of pants. -/
theorem finite_isPants (M : Marking X) (hS : IsOfType S g n 0) : {P | IsPants M P}.Finite := by
  have := X.compactSpace
  have := X.t2Space
  have hopen := isOpen_region M (Subset.refl M.curves)
  have hcl : ∀ C ⊆ M.curves, IsClosed (⋃₀ C) := fun C hC => by
    rw [sUnion_eq_biUnion]
    exact (M.finite_curves.subset hC).isClosed_biUnion fun c hc => isClosed_curve M (hC hc)
  have hloc : ∀ x, ∃ W ∈ 𝓝 x, ∃ F : Set (Set S), F.Finite ∧
      (∀ s ∈ F, IsPreconnected s ∧ s ⊆ region I M.curves) ∧ region I M.curves ∩ W ⊆ ⋃₀ F := by
    intro x
    by_cases hx : x ∈ region I M.curves
    · have := locallyConnectedSpace I S
      exact ⟨_, connectedComponentIn_mem_nhds (hopen.mem_nhds hx),
        {connectedComponentIn (region I M.curves) x}, finite_singleton _,
        by rintro s rfl; exact ⟨isPreconnected_connectedComponentIn,
          connectedComponentIn_subset _ _⟩,
        fun y hy => ⟨_, rfl, hy.2⟩⟩
    by_cases hxb : x ∈ I.boundary S
    · obtain ⟨e, hxe, he0⟩ := exists_halfChart X hS hxb
      have hO : (⋃₀ M.curves)ᶜ ∈ 𝓝 x := (hcl _ Subset.rfl).isOpen_compl.mem_nhds fun h => by
        obtain ⟨c, hc, hxc⟩ := h
        exact disjoint_left.1 (M.disjoint_boundary c hc) hxc hxb
      obtain ⟨r, hr, hrt, hrO⟩ := exists_halfDisc_chart e hxe he0 hO
      have hW : e.source ∩ e ⁻¹' {w | ‖(w : ℂ)‖ < r} ∈ 𝓝 x :=
        (e.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
          ⟨hxe, by show ‖(e x : ℂ)‖ < r; rwa [he0, norm_zero]⟩
      refine ⟨_, hW, {e.symm '' {w | ‖(w : ℂ)‖ < r ∧ 0 < (w : ℂ).im}}, finite_singleton _, ?_, ?_⟩
      · rintro s rfl
        refine ⟨?_, ?_⟩
        · refine IsPreconnected.image ?_ e.symm
            (e.continuousOn_symm.mono fun w hw => hrt (le_of_lt hw.1))
          rw [← IsInducing.subtypeVal.isPreconnected_image]
          have : ((↑) : halfPlane → ℂ) '' {w | ‖(w : ℂ)‖ < r ∧ 0 < (w : ℂ).im} =
              ball 0 r ∩ {z | 0 < z.im} := by
            ext z
            exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨mem_ball_zero_iff.2 hw.1, hw.2⟩,
              fun hz => ⟨⟨z, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩,
                ⟨mem_ball_zero_iff.1 hz.1, hz.2⟩, rfl⟩⟩
          rw [this]
          exact ((convex_ball 0 r).inter (convex_halfSpace_im_gt 0)).isPreconnected
        · rintro _ ⟨w, hw, rfl⟩
          have hwt := hrt (show ‖(w : ℂ)‖ ≤ r from le_of_lt hw.1)
          refine mem_region.2 ⟨fun h => hw.2.ne' ?_, fun c hc hwc => ?_⟩
          · rw [← e.right_inv hwt]
            exact (mem_boundary_iff_of_halfChart X e (e.map_target hwt)).1 h
          · exact hrO (mem_image_of_mem _ (show ‖(w : ℂ)‖ ≤ r from le_of_lt hw.1)) ⟨c, hc, hwc⟩
      · rintro y ⟨hy, hye, hyr⟩
        refine ⟨_, rfl, e y, ⟨hyr, lt_of_le_of_ne (e y).2 fun h => ?_⟩, e.left_inv hye⟩
        exact (mem_region.1 hy).1 ((mem_boundary_iff_of_halfChart X e hye).2 h.symm)
    · obtain ⟨c, hc, hxc⟩ : ∃ c ∈ M.curves, x ∈ c := by
        by_contra h
        exact hx (mem_region.2 ⟨hxb, fun c hc hxc => h ⟨c, hc, hxc⟩⟩)
      obtain ⟨c', hc'⟩ := exists_chartedSpace_halfSpace X hS
      obtain ⟨q, hqc, hqx⟩ : ∃ q ∈ c, q ≠ x := by
        by_contra h
        push Not at h
        exact (M.isSimpleClosedCurve c hc).infinite ((finite_singleton x).subset h)
      obtain ⟨γ, hγ, hr, h0, h1, hinj, hne⟩ := exists_loop (M.isSimpleClosedCurve c hc) hqc
      obtain ⟨e, hxe, he0, heK⟩ := planarAt_line_range (M := {q}) hγ h0 h1 hinj
        (fun t ht0 ht1 => ⟨hne t ht0 ht1, by
          rw [hc']
          exact disjoint_left.1 (M.disjoint_boundary c hc) (hr ▸ mem_range_self t)⟩)
        (hr.symm ▸ hxc) hqx.symm
      rw [hr] at heK
      have hO : (I.boundary S ∪ ⋃₀ (M.curves \ {c}))ᶜ ∈ 𝓝 x :=
        ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union
          (hcl _ sdiff_subset)).isOpen_compl.mem_nhds fun h => h.elim hxb fun ⟨d, hd, hxd⟩ =>
            disjoint_left.1 (M.pairwise_disjoint hd.1 hc hd.2) hxd hxc
      obtain ⟨r, hr0, hrt, hrO⟩ := exists_closedBall_chart e hxe he0 hO
      have hW : e.source ∩ e ⁻¹' ball 0 r ∈ 𝓝 x :=
        (e.isOpen_inter_preimage isOpen_ball).mem_nhds
          ⟨hxe, by show e x ∈ ball 0 r; rw [he0]; exact mem_ball_self hr0⟩
      have hoff : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → e.symm z ∈ region I M.curves := by
        intro z hz hz0
        have hzr := ball_subset_closedBall hz
        refine mem_region.2 ⟨fun h => hrO (mem_image_of_mem _ hzr) (Or.inl h), fun d hd hzd => ?_⟩
        by_cases hdc : d = c
        · subst hdc
          have h := heK.subset (mem_image_of_mem e
            (show e.symm z ∈ d ∩ e.source from ⟨hzd, e.map_target (hrt hzr)⟩))
          rw [e.right_inv (hrt hzr)] at h
          exact hz0 h.1
        · exact hrO (mem_image_of_mem _ hzr) (Or.inr ⟨d, ⟨hd, hdc⟩, hzd⟩)
      refine ⟨_, hW, {e.symm '' (ball 0 r ∩ {z | 0 < z.im}),
        e.symm '' (ball 0 r ∩ {z | z.im < 0})}, toFinite _, ?_, ?_⟩
      · have hcont : ContinuousOn e.symm (ball 0 r) :=
          e.continuousOn_symm.mono (ball_subset_closedBall.trans hrt)
        rintro s (rfl | rfl)
        · refine ⟨(((convex_ball 0 r).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _
            (hcont.mono inter_subset_left), ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          exact hoff z hz.1 (ne_of_gt hz.2)
        · refine ⟨(((convex_ball 0 r).inter (convex_halfSpace_im_lt 0)).isPreconnected).image _
            (hcont.mono inter_subset_left), ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          exact hoff z hz.1 (ne_of_lt hz.2)
      · rintro y ⟨hy, hye, hyr⟩
        have hy0 : (e y).im ≠ 0 := fun h => by
          obtain ⟨w, hw, hwy⟩ := heK.superset ⟨h, e.map_source hye⟩
          exact (mem_region.1 hy).2 c hc (e.injOn hw.2 hye hwy ▸ hw.1)
        rcases lt_or_gt_of_ne hy0 with h | h
        · exact ⟨_, Or.inr rfl, e y, ⟨hyr, h⟩, e.left_inv hye⟩
        · exact ⟨_, Or.inl rfl, e y, ⟨hyr, h⟩, e.left_inv hye⟩
  refine (finite_componentsIn hloc).subset ?_
  rintro P ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- A marking has finitely many seams. -/
theorem finite_seams (M : Marking X) (hS : IsOfType S g n 0) : M.seams.Finite := by
  refine ((finite_isPants M hS).biUnion fun P hP => ?_).subset
    (s := ⋃ P ∈ {P | IsPants M P}, seamsIn M.seams P) fun A hA => ?_
  · obtain ⟨φ, T, -, -, hT, hs⟩ := IsPants.exists_chart hP
    obtain ⟨A, B, C, -, -, -, -, -, -, rfl⟩ := hT
    exact hs ▸ (toFinite _).image _
  · obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M hA
    exact mem_iUnion₂.2 ⟨P, hP, hA, hne⟩

/-- The shape of a set in a planar chart at `p` depends only on the set near `p`. -/
private theorem planarAt_of_inter_eq {T : Type*} [TopologicalSpace T] {K K' U : Set T} {p : T}
    {A : Set ℂ} (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hxK, hxs⟩, rfl⟩
    have hx : x ∈ e.source ∧ x ∈ U := hxs
    have hxK' : x ∈ K ∩ U := h.superset ⟨hxK, hx.2⟩
    have hm : e x ∈ A ∩ e.target :=
      hKe.subset (mem_image_of_mem e (show x ∈ K ∩ e.source from ⟨hxK'.1, hx.1⟩))
    exact ⟨hm.1, (e.restrOpen U hU).map_source hxs⟩
  · rintro ⟨hzA, hzt⟩
    obtain ⟨x, hxs, rfl⟩ : ∃ x ∈ (e.restrOpen U hU).source, e x = z :=
      ⟨_, (e.restrOpen U hU).map_target hzt, (e.restrOpen U hU).right_inv hzt⟩
    have hx : x ∈ e.source ∧ x ∈ U := hxs
    obtain ⟨w, hw, hwx⟩ :=
      hKe.superset (show e x ∈ A ∩ e.target from ⟨hzA, e.map_source hx.1⟩)
    have hxK : x ∈ K := e.injOn hw.2 hx.1 hwx ▸ hw.1
    have hxK' : x ∈ K' ∩ U := h.subset ⟨hxK, hx.2⟩
    exact ⟨x, ⟨hxK'.1, hxs⟩, rfl⟩

/-- Finitely many simple paths between marked points which avoid the marked points and the
boundary in between and meet one another in marked points only form a simple diagram. -/
theorem isSimpleDiagram_iUnion_range {T : Type*} [TopologicalSpace T] [T2Space T]
    [ChartedSpace (EuclideanHalfSpace 2) T] {Q : Set T} {κ : Type*} [Finite κ]
    {γ : κ → unitInterval → T} (hγ : ∀ i, Continuous (γ i)) (h0 : ∀ i, γ i 0 ∈ Q)
    (h1 : ∀ i, γ i 1 ∈ Q)
    (hinj : ∀ i s t, γ i s = γ i t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ Q ∧ γ i t ∉ (𝓡∂ 2).boundary T)
    (hdisj : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) ⊆ Q) :
    IsSimpleDiagram Q (⋃ i, range (γ i)) := by
  refine ⟨isCurveDiagram_iUnion_range hγ h0 h1 hinj hint hdisj, fun p hp => ?_⟩
  obtain ⟨hp, hpQ, e₂, he₂, he₂0, he₂K⟩ := hp
  obtain ⟨i, hpi⟩ := mem_iUnion.1 hp
  have hline : PlanarAt (⋃ j, range (γ j)) p {z | z.im = 0} := by
    refine planarAt_of_inter_eq (K := range (γ i)) (U := (⋃ j ∈ {j | j ≠ i}, range (γ j))ᶜ)
      (planarAt_line_range (hγ i) (h0 i) (h1 i) (hinj i) (hint i) hpi hpQ)
      ((Set.toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (hγ j)).isClosed).isOpen_compl (fun h => ?_) ?_
    · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
      exact hpQ (hdisj j i hj ⟨hpj, hpi⟩)
    · ext y
      constructor
      · exact fun hy => ⟨mem_iUnion.2 ⟨i, hy.1⟩, hy.2⟩
      · rintro ⟨hy, hyU⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        by_cases hji : j = i
        · exact ⟨hji ▸ hj, hyU⟩
        · exact absurd (mem_biUnion (s := {j | j ≠ i}) hji hj) hyU
  obtain ⟨e₁, he₁, he₁0, he₁K⟩ := hline
  exact not_line_and_cross e₁ e₂ he₁ he₁0 he₁K he₂ he₂0 he₂K

/-- **The diagram of a marking.**  With one marked point inside each curve and seam added to the
distinguished points, the curves and seams of a marking form a simple diagram. -/
theorem exists_diagram (M : Marking X) (hS : IsOfType S g n 0) :
    ∃ Q : Set S, Q.Finite ∧ M.points ∪ X.markedPoints ⊆ Q ∧
      (∀ A ∈ M.curves ∪ M.seams, ∃ m ∈ A, m ∈ Q ∧ m ∉ M.points ∪ X.markedPoints) ∧
      IsSimpleDiagram Q (⋃₀ (M.curves ∪ M.seams)) := by
  have := X.t2Space
  obtain ⟨c, hc⟩ := exists_chartedSpace_halfSpace X hS
  have hfin : (M.curves ∪ M.seams).Finite := M.finite_curves.union (finite_seams M hS)
  have : Finite ↥(M.curves ∪ M.seams) := hfin
  choose γ hγ hr h0 h1 hinj hint using fun A : ↥(M.curves ∪ M.seams) => exists_piecePath A.2
  set mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hmid
  have hm0 : mid ≠ 0 := fun h => by simpa [hmid] using congrArg Subtype.val h
  have hm1 : mid ≠ 1 := fun h => by simpa [hmid] using congrArg Subtype.val h
  set V := M.points ∪ X.markedPoints with hV
  set Q := V ∪ range fun A => γ A mid with hQ
  have huniq : ∀ A B t, t ≠ 0 → t ≠ 1 → γ A t ∈ range (γ B) → A = B := by
    intro A B t ht0 ht1 h
    by_contra hne
    rw [hr] at h
    exact (hint A t ht0 ht1).1 (inter_subset_vertices A.2 B.2 (fun he => hne (Subtype.ext he))
      ⟨hr A ▸ mem_range_self t, h⟩)
  have hin : ∀ A t, t ≠ 0 → t ≠ 1 → γ A t ∈ Q → t = mid := by
    intro A t ht0 ht1 h
    rcases h with h | ⟨B, hB⟩
    · exact absurd h (hint A t ht0 ht1).1
    · obtain rfl := huniq A B t ht0 ht1 ⟨mid, hB⟩
      rcases hinj A _ _ hB with h | ⟨h, -⟩ | ⟨h, -⟩
      exacts [h.symm, absurd h hm0, absurd h hm1]
  let half : Bool → unitInterval → unitInterval := fun b t => bif b then
    ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ else
    ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hhalf : ∀ b t, ((half b t : unitInterval) : ℝ) = ((t : ℝ) + bif b then 1 else 0) / 2 :=
    fun b t => by cases b <;> simp [half]
  have he0 : ∀ b, half b 0 = bif b then mid else 0 := fun b => Subtype.ext (by
    rw [hhalf]; cases b <;> simp [hmid])
  have he1 : ∀ b, half b 1 = bif b then 1 else mid := fun b => Subtype.ext (by
    rw [hhalf]; cases b <;> simp [hmid])
  have hinner : ∀ b t, t ≠ 0 → t ≠ 1 → half b t ≠ 0 ∧ half b t ≠ 1 ∧ half b t ≠ mid := by
    intro b t ht0 ht1
    have h0' := unitInterval.pos_iff_ne_zero.2 ht0
    have h1' := unitInterval.lt_one_iff_ne_one.2 ht1
    have h0'' : (0 : ℝ) < t := h0'
    have h1'' : (t : ℝ) < 1 := h1'
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := congrArg Subtype.val h
      rw [hhalf] at this
      cases b <;> simp only [hmid, cond_true, cond_false, Set.Icc.coe_zero, Set.Icc.coe_one,
        add_zero] at this <;> linarith
  have hcomp : ⋃₀ (M.curves ∪ M.seams) =
      ⋃ p : ↥(M.curves ∪ M.seams) × Bool, range (fun t => γ p.1 (half p.2 t)) := by
    ext x
    constructor
    · rintro ⟨A, hA, hxA⟩
      obtain ⟨t, rfl⟩ : x ∈ range (γ ⟨A, hA⟩) := (hr ⟨A, hA⟩).symm ▸ hxA
      rcases le_total (t : ℝ) (1 / 2) with h | h
      · exact mem_iUnion.2 ⟨(⟨A, hA⟩, false), ⟨2 * t, by linarith [t.2.1], by linarith⟩,
          congrArg _ (Subtype.ext (by rw [hhalf]; simp))⟩
      · exact mem_iUnion.2 ⟨(⟨A, hA⟩, true), ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩,
          congrArg _ (Subtype.ext (by rw [hhalf]; simp))⟩
    · intro hx
      obtain ⟨⟨A, b⟩, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨A, A.2, hr A ▸ mem_range_self _⟩
  refine ⟨Q, (finite_vertices M hS).union (finite_range _), subset_union_left, fun A hA =>
    ⟨γ ⟨A, hA⟩ mid, (hr ⟨A, hA⟩).subset (mem_range_self mid), Or.inr ⟨⟨A, hA⟩, rfl⟩,
      (hint ⟨A, hA⟩ mid hm0 hm1).1⟩, ?_⟩
  rw [hcomp]
  refine isSimpleDiagram_iUnion_range ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, b⟩
    refine (hγ A).comp (continuous_induced_rng.2 ?_)
    simp only [Function.comp_def, hhalf]
    fun_prop
  · rintro ⟨A, _ | _⟩ <;> simp only [he0, cond_true, cond_false]
    exacts [Or.inl (h0 A), Or.inr ⟨A, rfl⟩]
  · rintro ⟨A, _ | _⟩ <;> simp only [he1, cond_true, cond_false]
    exacts [Or.inr ⟨A, rfl⟩, Or.inl (h1 A)]
  · rintro ⟨A, b⟩ s t h
    rcases hinj A _ _ h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · left
      have := congrArg Subtype.val h
      rw [hhalf, hhalf] at this
      exact Subtype.ext (by linarith)
    all_goals
      have e := congrArg Subtype.val h
      have e' := congrArg Subtype.val h'
      rw [hhalf] at e e'
      exfalso
      cases b <;> simp at e e' <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  · rintro ⟨A, b⟩ t ht0 ht1
    obtain ⟨ha, hb, hm⟩ := hinner b t ht0 ht1
    exact ⟨fun h => hm (hin A _ ha hb h), hc ▸ (hint A _ ha hb).2⟩
  · rintro ⟨A, b⟩ ⟨B, b'⟩ hne x ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    by_contra hxQ
    simp only at hs ht
    have hs0 : half b s ≠ 0 := fun h => hxQ (Or.inl (hs ▸ h ▸ h0 A))
    have hs1 : half b s ≠ 1 := fun h => hxQ (Or.inl (hs ▸ h ▸ h1 A))
    obtain rfl := huniq A B _ hs0 hs1 ⟨half b' t, ht.trans hs.symm⟩
    rcases hinj A _ _ (hs.trans ht.symm) with h | ⟨h, -⟩ | ⟨h, -⟩
    · have h' := congrArg Subtype.val h
      rw [hhalf, hhalf] at h'
      have hval : (half b s : ℝ) = 1 / 2 := by
        rw [hhalf]
        cases b <;> cases b' <;> simp at hne h' ⊢ <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
      exact hxQ (Or.inr ⟨A, by rw [← hs, (Subtype.ext hval : half b s = mid)]⟩)
    · exact hs0 h
    · exact hs1 h

end BordismPresentation.Markings
