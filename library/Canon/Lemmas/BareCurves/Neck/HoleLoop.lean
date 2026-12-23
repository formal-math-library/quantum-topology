/-
Frames around a hole near a node close up.
-/
import Canon.Lemmas.BareCurves.Linear.FrameCircles
import Canon.Lemmas.BareCurves.Neck.NodeSigns

/-!
# Frames around a hole near a node

The boundary of a small hole near a node is almost a circle.  Let frames along it begin with the
tangent, and let the other two vectors be the radius and the normal vector of the plane of this
circle, turned once.  Such frames close up.

## Main result

* `BareCurves.IsFlatChart.exists_forall_closes`
-/

open Manifold Metric Set SkeinCount
open scoped ContDiff unitInterval

namespace BareCurves

/-- The coordinates of the frame at the point `z` of the circle. -/
private def circleMatrix (z : ℂ) (b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![b * z.im, -(b * z.re), 0; z.re * z.re, z.re * z.im, z.im * c;
    -(z.im * z.re), -(z.im * z.im), z.re * c]

private theorem re_mul_re_add (z : Circle) :
    (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 :=
  (Complex.normSq_apply _).symm.trans (Circle.normSq_coe z)

private theorem det_circleMatrix (z : Circle) (b c : ℝ) : (circleMatrix z b c).det = b * c := by
  rw [circleMatrix, Matrix.det_fin_three]
  simp
  linear_combination b * c * ((z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im + 1) *
    re_mul_re_add z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {J₀ : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {x : X}

/-- Near a point at which flat coordinates are positive let frames along a circle have these
coordinates at `α + i β`: the first vector is a positive multiple of the tangent `(β, -α, 0)`, and
the others are `(α, β, 0)` and a positive multiple of `(0, 0, 1)`, turned once.  Such frames close
up. -/
theorem IsFlatChart.exists_forall_closes (h : IsFlatChart J₀ i φ U)
    (hE : Module.finrank ℝ E = 6) (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hx : ((0 : ℝ), x) ∈ U) (h0 : φ 0 x = 0) (hp : IsPositiveAt (E := E) o i (φ 0) x)
    (hc : IsSpinTest closes) :
    ∃ δ > 0, ∀ r ∈ ball (0 : ℝ) δ, ∀ f : C(Circle, OrientedFrameBundle o),
      (∀ z : Circle, (r, i (f z).1.1) ∈ U ∧ ‖φ r (i (f z).1.1)‖ < δ ∧ ∃ b > (0 : ℝ), ∃ c > (0 : ℝ),
        let α : ℂ := (z : ℂ).re
        let β : ℂ := (z : ℂ).im
        let ζ (k) := chartVector (E := E) (φ r) (i (f z).1.1) (frameVector i (f z) k)
        ζ 0 = (b : ℂ) • ![β, -α, 0] ∧ ζ 1 = α • ![α, β, 0] + β • ![0, 0, (c : ℂ)] ∧
          ζ 2 = α • ![0, 0, (c : ℂ)] - β • ![α, β, 0]) → closes f := by
  obtain ⟨δ, hδ, F, hF⟩ := h.exists_coordinateFrames hE hi hx h0 hp
  refine ⟨δ, hδ, fun r hr f hf => ?_⟩
  -- the coordinates of the points and vectors
  let y (z : Circle) : Fin 3 → ℝ := fun j => (φ r (i (f z).1.1) j).re
  let ζ (z : Circle) (k : Fin 3) : Fin 3 → ℂ :=
    chartVector (E := E) (φ r) (i (f z).1.1) (frameVector i (f z) k)
  let b (z : Circle) : ℝ := (z : ℂ).im * (ζ z 0 0).re - (z : ℂ).re * (ζ z 0 1).re
  let c (z : Circle) : ℝ := (z : ℂ).im * (ζ z 1 2).re + (z : ℂ).re * (ζ z 2 2).re
  have hζ (z) : 0 < b z ∧ 0 < c z ∧
      ∀ k, (fun j => (circleMatrix z (b z) (c z) k j : ℂ)) = ζ z k := by
    obtain ⟨-, -, b', hb, c', hc, h1, h2, h3⟩ := hf z
    have hb' : b z = b' := by
      simp only [b, ζ, h1]
      simp
      linear_combination b' * re_mul_re_add z
    have hc' : c z = c' := by
      simp only [c, ζ, h2, h3]
      simp
      linear_combination c' * re_mul_re_add z
    rw [hb', hc']
    refine ⟨hb, hc, Fin.forall_fin_succ.2 ⟨.trans ?_ h1.symm,
      Fin.forall_fin_two.2 ⟨.trans ?_ h2.symm, .trans ?_ h3.symm⟩⟩⟩ <;>
    ext j <;> fin_cases j <;> simp [circleMatrix]
  have hy (z) : (fun j => (y z j : ℂ)) = φ r (i (f z).1.1) := funext fun j =>
    Complex.ext rfl ((h.mem_range_iff _ (hf z).1).1 ⟨_, rfl⟩ j).symm
  have hyδ (z) : ‖y z‖ < δ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ j)).trans_lt (hf z).2.1
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun z => by
    have h1 : Continuous fun (z : Fin 3 → ℂ) j => (z j).re := by fun_prop
    have h2 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hf z).1)).continuousAt
    exact h1.continuousAt.comp (h2.comp (f := fun z : Circle => (r, i (f z).1.1))
      (continuous_const.prodMk (hi.contMDiff.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp f.continuous)))).continuousAt)
  have hζc (k) : Continuous fun z => ζ z k := continuous_iff_continuousAt.2 fun z =>
    (h.continuousAt_chartVector hi.contMDiff (q := (r, f z)) (hf z).1 k).comp
      (f := fun z => (r, f z)) (continuous_const.prodMk f.continuous).continuousAt
  have hz : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hbc : Continuous b := by fun_prop
  have hcc : Continuous c := by fun_prop
  -- the homotopy
  have hA : Continuous fun q : ℂ × ℝ × ℝ => circleMatrix q.1 q.2.1 q.2.2 :=
    continuous_matrix fun j k => by
      fin_cases j <;> fin_cases k <;> simp [circleMatrix] <;> fun_prop
  let G : C(I × Circle, {q : ℝ × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ //
      |q.1| < δ ∧ ‖q.2.1‖ < δ ∧ 0 < q.2.2.det}) :=
    { toFun w := ⟨(w.1 * r, (w.1 : ℝ) • y w.2,
          circleMatrix w.2 (w.1 * b w.2 + (1 - w.1)) (w.1 * c w.2 + (1 - w.1))), by
        have h1 (a : ℝ) (ha : 0 < a) : 0 < w.1 * a + (1 - w.1) := by
          simpa using convex_Ioi (0 : ℝ) ha (mem_Ioi.2 one_pos) w.1.2.1 (sub_nonneg.2 w.1.2.2)
            (add_sub_cancel ..)
        refine ⟨?_, ?_, (mul_pos (h1 _ (hζ _).1) (h1 _ (hζ _).2.1)).trans_eq
          (det_circleMatrix ..).symm⟩
        · rw [abs_mul, abs_of_nonneg w.1.2.1]
          exact (mul_le_of_le_one_left (abs_nonneg r) w.1.2.2).trans_lt (mem_ball_zero_iff.1 hr)
        · rw [norm_smul, Real.norm_of_nonneg w.1.2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) w.1.2.2).trans_lt (hyδ _)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop }
  let p := F (G (0, 1))
  let e : Fin 3 → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  refine hc.of_homotopic _ _ ⟨⟨F.comp G, fun z => ?_, fun z => ?_⟩⟩
    (hc.closes_of_two_turns p (e := e) rfl (by simp [e]) (by simp [e]))
  · have h1 (z) : (G (0, z)).1 = (0, 0, circleMatrix z 1 1) := by simp [G]
    have h2 (z) := hF (G (0, z))
    simp only [h1] at h2
    refine h.frame_ext hi (t := 0) (h2 z).1 (h2 1).1 ((h2 z).2.1.trans (h2 1).2.1.symm) fun k => ?_
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ :=
      (chartVector (φ 0) (i p.1.1)).comp (threefoldDeriv (E := E) i p.1.1)
    let a (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := p.vec (e k)
    have hL (k) : L (a k) = fun j => (circleMatrix 1 1 1 k j : ℂ) := (h2 1).2.2 k
    refine ((h2 z).2.2 k).trans (Eq.symm ?_)
    let α := (z : ℂ).re
    let β := (z : ℂ).im
    fin_cases k
    on_goal 1 => change L (α • a 0 + β • a 1) = _
    on_goal 2 => change L (α • (-β • a 0 + α • a 1) + β • a 2) = _
    on_goal 3 => change L (-β • (-β • a 0 + α • a 1) + α • a 2) = _
    all_goals
      simp only [map_add, map_smul, hL]
      ext j
      fin_cases j <;> simp [circleMatrix, α, β]
  · have h1 : (G (1, z)).1 = (r, y z, circleMatrix z (b z) (c z)) := by simp [G]
    have h2 := hF (G (1, z))
    rw [h1] at h2
    exact h.frame_ext hi h2.1 (hf z).1 (h2.2.1.trans (hy z)) fun k =>
      (h2.2.2 k).trans ((hζ z).2.2 k)

end BareCurves
