/-
The interior of the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Surface
import Canon.Lemmas.DefectTQFT.AGS.DiscComplementPuncture
import Canon.Lemmas.Published5.HoledTorus

/-!
# The one-holed torus without its boundary

The hole of the surface `13 Re u + 38 Re w ≤ 39` in the torus is an open disc about `(1, 1)`, so
the surface without its boundary is the torus without a point.

## Main results

* `ComplementaryLemmas.OneHoledTorus.nonempty_interior_homeomorph`
-/

open Set Metric Topology BordismPresentation.OneHoledTorus Published5.HoledTorus
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.OneHoledTorus

/-- The half axes `√(12 / 13)` and `√(6 / 19)` of the hole, in the coordinates `arcCoord`. -/
def axis : Fin 2 → ℝ :=
  ![√(12 / 13), √(6 / 19)]

/-- The weighted distance of the real parts from `1`; the closed hole is where it is at most `12`. -/
def defect (p : Circle × Circle) : ℝ :=
  13 * (1 - (p.1 : ℂ).re) + 38 * (1 - (p.2 : ℂ).re)

/-- The plane as a neighbourhood of the closed hole, which is the image of the closed unit disc. -/
def disc (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (arcPoint (axis 0 * Surface.radialShrinkTo √2 v 0),
    arcPoint (axis 1 * Surface.radialShrinkTo √2 v 1))

/-- The half axes are positive. -/
theorem axis_pos (i : Fin 2) : 0 < axis i := by
  fin_cases i <;> simp [axis]

/-- The square of the first half axis. -/
theorem axis_zero_sq : axis 0 ^ 2 = 12 / 13 :=
  Real.sq_sqrt (by norm_num)

/-- The square of the second half axis. -/
theorem axis_one_sq : axis 1 ^ 2 = 6 / 19 :=
  Real.sq_sqrt (by norm_num)

/-- The arguments of `arcPoint` in `disc` are small. -/
theorem axis_mul_shrink_sq_lt (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (axis i * Surface.radialShrinkTo √2 v i) ^ 2 < 2 := by
  have h := norm_shrink_sq_lt v
  rw [norm_shrink_sq] at h
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [mul_pow, axis_zero_sq]
    nlinarith [sq_nonneg (Surface.radialShrinkTo √2 v 1)]
  · rw [mul_pow, axis_one_sq]
    nlinarith [sq_nonneg (Surface.radialShrinkTo √2 v 0)]

/-- The defect grows with the radius. -/
theorem defect_disc (v : EuclideanSpace ℝ (Fin 2)) :
    defect (disc v) = 12 * ‖Surface.radialShrinkTo √2 v‖ ^ 2 := by
  rw [defect, disc, re_arcPoint (axis_mul_shrink_sq_lt v 0).le,
    re_arcPoint (axis_mul_shrink_sq_lt v 1).le, norm_shrink_sq, mul_pow, mul_pow, axis_zero_sq,
    axis_one_sq]
  ring

/-- The defect is continuous. -/
theorem continuous_defect : Continuous defect := by
  unfold defect
  fun_prop

/-- The disc is an open embedding onto the points of defect less than `24`. -/
theorem isOpenEmbedding_disc_and :
    IsOpenEmbedding disc ∧ ∀ p, defect p < 24 → ∃ v, disc v = p := by
  have hre : ∀ z : Circle, (z : ℂ).re ≤ 1 := fun z =>
    ((le_abs_self _).trans (Complex.abs_re_le_norm (z : ℂ))).trans_eq (Circle.norm_coe _)
  have hcoord : ∀ p ∈ {p | defect p < 24}, -1 < (p.1 : ℂ).re ∧ -1 < (p.2 : ℂ).re := by
    intro p hp
    have hp : 13 * (1 - (p.1 : ℂ).re) + 38 * (1 - (p.2 : ℂ).re) < 24 := hp
    constructor <;> linarith [hre p.1, hre p.2]
  let g : Circle × Circle → EuclideanSpace ℝ (Fin 2) := fun p =>
    !₂[arcCoord p.1 / axis 0, arcCoord p.2 / axis 1]
  have hnorm : ∀ p ∈ {p | defect p < 24}, ‖g p‖ < √2 := by
    intro p hp
    rw [Real.lt_sqrt (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [div_pow, div_pow, arcCoord_sq (hcoord p hp).1, arcCoord_sq (hcoord p hp).2, axis_zero_sq,
      axis_one_sq]
    have hp : 13 * (1 - (p.1 : ℂ).re) + 38 * (1 - (p.2 : ℂ).re) < 24 := hp
    linarith
  have hright : ∀ p ∈ {p | defect p < 24}, disc (Surface.radialStretchFrom √2 (g p)) = p := by
    intro p hp
    rw [disc, Surface.radialShrinkTo_radialStretchFrom one_lt_sqrt_two (hnorm p hp)]
    refine Prod.ext ?_ ?_
    · show arcPoint (axis 0 * (arcCoord p.1 / axis 0)) = _
      rw [mul_div_cancel₀ _ (axis_pos 0).ne', arcPoint_arcCoord (hcoord p hp).1]
    · show arcPoint (axis 1 * (arcCoord p.2 / axis 1)) = _
      rw [mul_div_cancel₀ _ (axis_pos 1).ne', arcPoint_arcCoord (hcoord p hp).2]
  refine ⟨Surface.isOpenEmbedding_of_continuousOn_leftInverse
    (g := fun p => Surface.radialStretchFrom √2 (g p)) (W := {p | defect p < 24})
    (isOpen_lt continuous_defect continuous_const) ?_ ?_ (fun v => ?_) (fun v => ?_) hright,
    fun p hp => ⟨_, hright p hp⟩⟩
  · have h := Surface.continuous_radialShrinkTo (V := EuclideanSpace ℝ (Fin 2)) one_lt_sqrt_two
    exact (continuous_arcPoint.comp (by fun_prop)).prodMk (continuous_arcPoint.comp (by fun_prop))
  · refine Surface.continuousOn_radialStretchFrom.comp ?_ fun p hp =>
      mem_ball_zero_iff.2 (hnorm p hp)
    have h : ∀ f : Circle × Circle → Circle, Continuous f →
        (∀ p ∈ {p | defect p < 24}, -1 < (f p : ℂ).re) →
        ContinuousOn (fun p => arcCoord (f p)) {p | defect p < 24} := fun f hf hf' =>
      ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
        (Real.sqrt_pos.2 (by linarith [hf' p hp])).ne'
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact (h _ continuous_fst fun p hp => (hcoord p hp).1).div_const _
    · exact (h _ continuous_snd fun p hp => (hcoord p hp).2).div_const _
  · show defect (disc v) < 24
    rw [defect_disc]
    linarith [norm_shrink_sq_lt v]
  · have e : g (disc v) = Surface.radialShrinkTo √2 v := by
      ext i
      fin_cases i
      · show arcCoord (arcPoint _) / axis 0 = _
        rw [arcCoord_arcPoint (axis_mul_shrink_sq_lt v 0), mul_div_cancel_left₀ _ (axis_pos 0).ne']
        rfl
      · show arcCoord (arcPoint _) / axis 1 = _
        rw [arcCoord_arcPoint (axis_mul_shrink_sq_lt v 1), mul_div_cancel_left₀ _ (axis_pos 1).ne']
        rfl
    simp only [e]
    exact Surface.radialStretchFrom_radialShrinkTo one_lt_sqrt_two v

/-- The centre of the hole. -/
theorem disc_zero : disc 0 = (1, 1) := by
  have h : arcPoint 0 = 1 := by simp [arcPoint]
  simp [disc, Surface.radialShrinkTo, h]

/-- The closed unit disc is carried onto the closed hole. -/
theorem image_disc_closedBall : disc '' closedBall 0 1 = {p | defect p ≤ 12} := by
  have key : ∀ v, defect (disc v) ≤ 12 ↔ ‖v‖ ≤ 1 := fun v => by
    have h2 := one_lt_sqrt_two
    have h : ‖Surface.radialShrinkTo √2 v‖ ≤ 1 ↔ ‖v‖ ≤ 1 := by
      rw [Surface.norm_radialShrinkTo h2, div_le_one (by linarith [norm_nonneg v])]
      constructor <;> intro h <;> nlinarith [norm_nonneg v]
    rw [defect_disc, ← h, ← sq_le_one_iff₀ (norm_nonneg (Surface.radialShrinkTo √2 v))]
    constructor <;> intro h <;> linarith
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (key v).2 (mem_closedBall_zero_iff.1 hv)
  · intro hp
    have hp : defect p ≤ 12 := hp
    obtain ⟨v, rfl⟩ := isOpenEmbedding_disc_and.2 p (by linarith)
    exact ⟨v, mem_closedBall_zero_iff.2 ((key v).1 hp), rfl⟩

/-- The inclusion in the torus carries the interior onto the complement of the closed hole. -/
theorem image_toTorus_interior :
    toTorus '' (𝓡∂ 2).interior Body = (disc '' closedBall 0 1)ᶜ := by
  rw [image_disc_closedBall, ← ModelWithCorners.compl_boundary, boundary_eq]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    have h : defect (toTorus x) ≤ 12 := h
    have h0 : 0 ≤ level x := x.2.2
    refine hx (le_antisymm ?_ h0)
    rw [defect, coe_toTorus_fst, coe_toTorus_snd] at h
    unfold level
    linarith
  · intro h
    have h : ¬ defect p ≤ 12 := h
    rw [defect, not_le] at h
    have hl : 0 < level (coords p) := by
      unfold level coords
      linarith
    exact ⟨⟨coords p, torusEqn_eq_zero.2 ⟨Circle.norm_coe _, Circle.norm_coe _⟩, hl.le⟩, hl.ne',
      rfl⟩

/-- **The one-holed torus without its boundary is the torus without a point.** -/
theorem nonempty_interior_homeomorph :
    Nonempty (↥((𝓡∂ 2).interior Body) ≃ₜ ↥({(1, 1)}ᶜ : Set (Circle × Circle))) := by
  obtain ⟨h⟩ := DefectTQFT.AGS.nonempty_homeomorph_compl_disc_compl_centre
    isOpenEmbedding_disc_and.1
  rw [disc_zero] at h
  exact ⟨(isEmbedding_toTorus.homeomorphImage _).trans
    ((Homeomorph.setCongr image_toTorus_interior).trans h)⟩

end ComplementaryLemmas.OneHoledTorus

end
