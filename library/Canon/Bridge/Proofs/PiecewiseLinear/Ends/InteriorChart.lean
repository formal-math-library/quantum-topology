/-
Interior charts of cells and of spheres.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellBoundary

/-!
# Interior charts

A cell has an interior chart at each point off its boundary, so its piecewise-linear boundary is
exactly its boundary.  The surface of a cube has an interior chart at each point, and so has each
piecewise-affine image of it.

## Main results

* `Canon.Ends.IsPLCell.exists_interior_chart`, `Canon.Ends.IsPLCell.plBoundary_eq`: cells.
* `Canon.Ends.exists_interior_chart_of_plSphere`: spheres.
-/

noncomputable section

open Set Topology

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {B R : Set E}

omit [FiniteDimensional ℝ E] in
/-- A piecewise-affine bijection with an inverse carries an interior chart over. -/
theorem exists_interior_chart_image {X : Set (Fin (n + 1) → ℝ)} {p : E → Fin (n + 1) → ℝ}
    {j : (Fin (n + 1) → ℝ) → E} (hp : IsPiecewiseAffineBijOn p B X) (hj : ContinuousOn j X)
    (hjm : MapsTo j X B) (hpj : InvOn p j X B) {x : E} (hx : x ∈ B) {m : ℕ} [NeZero m]
    {U : Set (Fin (n + 1) → ℝ)} {f : (Fin (n + 1) → ℝ) → Fin m → ℝ} (hf : IsPLChartOn m X U f)
    (hxU : p x ∈ U) (h0 : 0 < f (p x) 0) :
    ∃ V g, IsPLChartOn m B V g ∧ x ∈ V ∧ 0 < g x 0 := by
  obtain ⟨V, hV, hVeq⟩ := hf.transfer (X := B) (W := univ) (W' := univ) isOpen_univ isOpen_univ
    (by rw [inter_univ]; exact hp.isPiecewiseAffineOn) (by rw [inter_univ]; exact hj)
    (by rw [inter_univ, inter_univ]; exact hp.bijOn.mapsTo)
    (by rw [inter_univ, inter_univ]; exact hjm)
    (by rw [inter_univ]; exact hpj.2) (by rw [inter_univ]; exact hpj.1)
  exact ⟨V, _, hV, (hVeq.symm.subset ⟨⟨hx, trivial⟩, hxU⟩).2, h0⟩

/-- A point of the cube off its boundary has an interior chart. -/
theorem exists_interior_chart_plBall {x : Fin (n + 1) → ℝ} (hx : x ∈ plBall (n + 1))
    (hx' : x ∉ plSphere n) :
    ∃ U f, IsPLChartOn (n + 1) (plBall (n + 1)) U f ∧ x ∈ U ∧ 0 < f x 0 := by
  have hball : ∀ y : Fin (n + 1) → ℝ, ‖y‖ < 1 → y ∈ plBall (n + 1) := fun y hy ↦ by
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff]
    exact hy.le
  have hxb : ‖x‖ < 1 := by
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hx
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hx'
    exact hx.lt_of_ne hx'
  let c : Fin (n + 1) → ℝ := fun _ ↦ 2
  refine ⟨Metric.ball 0 1, fun y ↦ c + y, ?_, mem_ball_zero_iff.2 hxb, ?_⟩
  · refine isPLChartOn_of_leftInvOn (S := fun u ↦ u - c) (W := Metric.ball c 1)
      Metric.isOpen_ball Metric.isOpen_ball
      ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ _ c + ContinuousAffineMap.id ℝ _) _).congr fun y _ ↦ by simp)
      (by fun_prop) (fun y hy ↦ ?_) (fun u hu ↦ ?_) (fun y _ ↦ add_sub_cancel_left c y)
      fun u _ ↦ add_sub_cancel c u
    · have hy' := mem_ball_zero_iff.1 hy.2
      refine ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hy', ?_⟩
      show 0 ≤ 2 + y 0
      have := abs_le.1 ((hball y hy') 0)
      linarith
    · have hu' : ‖u - c‖ < 1 := mem_ball_iff_norm.1 hu.1
      exact ⟨hball _ hu', mem_ball_zero_iff.2 hu'⟩
  · show 0 < 2 + x 0
    have := abs_le.1 (hx 0)
    linarith

namespace IsPLCell

/-- A point of a cell off its boundary has an interior chart. -/
theorem exists_interior_chart (h : IsPLCell n B R) {x : E} (hx : x ∈ B) (hx' : x ∉ R) :
    ∃ U f, IsPLChartOn (n + 1) B U f ∧ x ∈ U ∧ 0 < f x 0 := by
  obtain ⟨j, p, hj, hp, hpj, hjs, -⟩ := h.exists_chart
  have hout : p x ∉ plSphere n := fun h ↦ hx' <| by
    rw [← hpj.2 hx]
    exact hjs.bijOn.mapsTo h
  obtain ⟨U, f, hf, hxU, h0⟩ := exists_interior_chart_plBall (hp.bijOn.mapsTo hx) hout
  exact exists_interior_chart_image hp hj.isPiecewiseAffineOn.1 hj.bijOn.mapsTo hpj hx hf hxU h0

/-- The piecewise-linear boundary of a cell is its boundary. -/
theorem plBoundary_eq (h : IsPLCell n B R) : plBoundary (n + 1) B = R := by
  refine Subset.antisymm (fun x hx ↦ by_contra fun hxR ↦ ?_) h.subset_plBoundary
  obtain ⟨U, f, hf, hxU, h0⟩ := h.exists_interior_chart hx.1 hxR
  exact h0.ne' ((hf.mem_plBoundary_iff ⟨hx.1, hxU⟩).1 hx)

end IsPLCell

/-- The surface of the cube has an interior chart at each point. -/
theorem exists_interior_chart_cubeSurface [NeZero n] {w : Fin (n + 1) → ℝ} (hw : w ∈ plSphere n) :
    ∃ U f, IsPLChartOn n (plSphere n) U f ∧ w ∈ U ∧ 0 < f w 0 := by
  obtain ⟨U, T, hT, hwU, hw0⟩ := exists_chart_plSphere hw
  have hcube : IsPLCell n (plBall (n + 1)) (plSphere n) :=
    ⟨ContinuousAffineMap.id ℝ _, .of_affine _ (bijOn_id _), image_id _⟩
  have hzero : ∀ u ∈ plBall (n + 1), u ∈ U → (u ∈ plSphere n ↔ T u 0 = 0) := fun u hu huU ↦ by
    rw [← hcube.plBoundary_eq]
    exact hT.mem_plBoundary_iff ⟨hu, huU⟩
  let tail : (Fin (n + 1) → ℝ) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i : Fin n ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i.succ
  let c : Fin n → ℝ := fun _ ↦ 1 - T w (Fin.succ 0)
  let f : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun u ↦ c + tail (T u)
  have hsub : plSphere n ∩ U ⊆ plBall (n + 1) ∩ U :=
    inter_subset_inter_left _ (plSphere_subset_plBall n)
  have hfpl : IsPiecewiseAffineOn f (plSphere n ∩ U) :=
    ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ c +
      tail.toContinuousAffineMap) univ).comp (hT.isPiecewiseAffineOn.mono hsub)
      (mapsTo_univ _ _)).congr fun u _ ↦ by simp [f]
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1
    ((continuous_apply (0 : Fin n)).comp_continuousOn hfpl.1) (Ioi 0) isOpen_Ioi
  have hcons : ∀ u ∈ plSphere n ∩ U, (Fin.cons 0 (f u - c) : Fin (n + 1) → ℝ) = T u := by
    intro u hu
    conv_rhs => rw [← Fin.cons_self_tail (T u), (hzero u hu.1.1 hu.2).1 hu.1]
    exact congrArg _ (funext fun i ↦ by simp [f, tail, Fin.tail])
  have hf0 : f w 0 = 1 := by simp [f, c, tail]
  obtain ⟨W, hW, himg⟩ := hT.exists_isOpen
  have hsub' : plSphere n ∩ (U ∩ O) ⊆ plSphere n ∩ U := inter_subset_inter_right _ inter_subset_left
  refine ⟨U ∩ O, f,
    { isOpen := hT.isOpen.inter hO
      isPiecewiseAffineOn := hfpl.mono hsub'
      isEmbedding := ?_
      exists_isOpen := ⟨{z | (Fin.cons 0 (z - c) : Fin (n + 1) → ℝ) ∈ W} ∩ {z | 0 < z 0}, ?_, ?_⟩ },
    ⟨hwU, (hOeq.subset ⟨show 0 < f w 0 by rw [hf0]; exact one_pos, hw, hwU⟩).1⟩,
    by rw [hf0]; exact one_pos⟩
  · have hemb : IsEmbedding fun u : ↥(plSphere n ∩ (U ∩ O)) ↦ T u :=
      hT.isEmbedding.comp (IsEmbedding.inclusion (hsub'.trans hsub))
    refine IsEmbedding.of_comp ((hfpl.1.mono hsub').domRestrict) (g := fun z : Fin n → ℝ ↦
      (Fin.cons 0 (z - c) : Fin (n + 1) → ℝ)) (by fun_prop) ?_
    convert hemb using 1
    funext u
    exact hcons u (hsub' u.2)
  · exact (hW.preimage (by fun_prop)).inter (isOpen_lt continuous_const (continuous_apply _))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h0 : 0 < f u 0 := (hOeq.superset ⟨hu.2.2, hsub' hu⟩).1
      refine ⟨⟨?_, h0⟩, h0.le⟩
      show (Fin.cons 0 (f u - c) : Fin (n + 1) → ℝ) ∈ W
      rw [hcons u (hsub' hu)]
      exact (himg.subset (mem_image_of_mem T (hsub (hsub' hu)))).1
    · rintro z ⟨⟨hzW, hz0⟩, -⟩
      obtain ⟨u, hu, hue⟩ := himg.superset
        ⟨hzW, show 0 ≤ (Fin.cons 0 (z - c) : Fin (n + 1) → ℝ) 0 by rw [Fin.cons_zero]⟩
      have hus : u ∈ plSphere n := (hzero u hu.1 hu.2).2 (by rw [hue, Fin.cons_zero])
      have hfu : f u = z := by
        have := Fin.cons_right_injective (α := fun _ ↦ ℝ) (0 : ℝ) ((hcons u ⟨hus, hu.2⟩).trans hue)
        exact sub_left_injective this
      exact ⟨u, ⟨hus, hu.2, (hOeq.subset
        ⟨show 0 < f u 0 by rw [hfu]; exact hz0, hus, hu.2⟩).1⟩, hfu⟩

/-- A piecewise-affine image of the surface of a cube has an interior chart at each point. -/
theorem exists_interior_chart_of_plSphere [NeZero n] {φ : (Fin (n + 1) → ℝ) → E}
    (hφ : IsPiecewiseAffineBijOn φ (plSphere n) B) {x : E} (hx : x ∈ B) :
    ∃ U f, IsPLChartOn n B U f ∧ x ∈ U ∧ 0 < f x 0 := by
  -- the facets are convex and compact
  let C : Fin (n + 1) × Bool → Set (Fin (n + 1) → ℝ) :=
    fun q ↦ plBall (n + 1) ∩ {y | y q.1 = if q.2 then 1 else -1}
  have hC : plSphere n = ⋃ q, C q := by
    ext y
    simp only [plSphere, mem_ofPred_eq, mem_iUnion, C, mem_inter_iff, Prod.exists]
    constructor
    · rintro ⟨hy, i, hi⟩
      rcases eq_or_eq_neg_of_abs_eq hi with h | h
      exacts [⟨i, true, hy, h⟩, ⟨i, false, hy, h⟩]
    · rintro ⟨i, b, hy, h⟩
      exact ⟨hy, i, by cases b <;> simp_all⟩
  obtain ⟨p, hp, hpφ⟩ := exists_symm (C := C)
    (fun q ↦ (convex_plBall _).inter (convex_hyperplane
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) q.1).isLinear _))
    (fun q ↦ (isCompact_plBall _).inter_right (isClosed_eq (continuous_apply _) continuous_const))
    hC hφ
  obtain ⟨U, f, hf, hxU, h0⟩ := exists_interior_chart_cubeSurface (hp.bijOn.mapsTo hx)
  exact exists_interior_chart_image hp hφ.isPiecewiseAffineOn.1 hφ.bijOn.mapsTo hpφ hx hf hxU h0

end Canon.Ends
