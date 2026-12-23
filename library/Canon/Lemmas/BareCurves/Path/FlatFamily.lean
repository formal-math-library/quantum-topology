/-
Paths from the complex structure of the resolved conifold to flat structures.
-/
import Canon.Lemmas.BareCurves.Path.ConePath
import Canon.Lemmas.BareCurves.Path.FlatStructure
import Canon.Lemmas.BareCurves.Path.StandardPath

/-!
# Paths to flat structures

Cayley's path leads from the complex structure of the resolved conifold to structures that are flat,
with any slope, over any ball of three-space, off the zero section.

## Main results

* `BareCurves.exists_isConePath_flat`
-/

open KnotContact Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A smooth function that cuts off a part of the cotangent bundle over a ball. -/
private def cutoff (h R : ℝ) (q : Phase) : ℝ :=
  Real.smoothTransition (2 - ‖q.1‖ ^ 2 / R ^ 2) *
    Real.smoothTransition (4 / 3 * (‖q.2‖ ^ 2 / h ^ 2) - 1 / 3)

private theorem cutoff_mem (h R : ℝ) (q : Phase) : cutoff h R q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private theorem cutoff_eq_one {h R : ℝ} (hh : 0 < h) (hR : 0 < R) {q : Phase} (hq : ‖q.1‖ ≤ R)
    (hq' : h ≤ ‖q.2‖) : cutoff h R q = 1 := by
  have h1 : ‖q.1‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    gcongr
  have h2 : 1 ≤ ‖q.2‖ ^ 2 / h ^ 2 := by
    rw [one_le_div (by positivity)]
    gcongr
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem cutoff_eq_zero {h R : ℝ} (hh : 0 < h) (hR : 0 < R) {q : Phase}
    (hq : ¬ (‖q.1‖ ≤ 2 * R ∧ h / 2 ≤ ‖q.2‖)) : cutoff h R q = 0 := by
  rw [cutoff, mul_eq_zero]
  refine (not_and_or.1 hq).imp (fun h1 => ?_) fun h1 => ?_ <;>
    refine Real.smoothTransition.zero_of_nonpos ?_
  · have h2 : 2 ≤ ‖q.1‖ ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [not_le.1 h1]
    linarith
  · have h2 : ‖q.2‖ ^ 2 / h ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [not_le.1 h1, norm_nonneg q.2]
    linarith

/-- The values of the symplectic form for different slopes are comparable. -/
private theorem phaseForm_slopeStructure_le {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Icc m m⁻¹) (y : Space)
    (v : Phase) : phaseForm ![v, slopeStructure (1 * ‖y‖) v] ≤
      m⁻¹ * phaseForm ![v, slopeStructure (κ * ‖y‖) v] := by
  have hκ0 : 0 < κ := hm.trans_le hκ.1
  have h1 : 1 ≤ m⁻¹ * κ := by
    rw [inv_mul_eq_div, one_le_div hm]
    exact hκ.1
  have h2 : 1 ≤ m⁻¹ * κ⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hκ0]
    exact hκ.2
  rw [phaseForm_apply_slopeStructure, phaseForm_apply_slopeStructure, mul_inv, mul_add, one_mul]
  refine add_le_add ((le_mul_of_one_le_left (by positivity) h2).trans_eq (by ring))
    ((le_mul_of_one_le_left (by positivity) h1).trans_eq (by ring))

private theorem contDiffAt_cutoff (h : ℝ) {p : ℝ × Phase} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Phase => cutoff h p.1 p.2) p := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Phase => ‖p.2.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × Phase => ‖p.2.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp (by fun_prop)
  refine .mul ?_ ?_
  · exact Real.smoothTransition.contDiff.contDiffAt.comp p (contDiffAt_const.sub
      (h1.contDiffAt.div (contDiff_fst.pow 2).contDiffAt (pow_ne_zero 2 hp)))
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (h2.div_const _)).sub
      contDiff_const)).contDiffAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}

/-- **The paths to flat structures** with the slope `κ` over the ball of radius `R` are compatible
with the form of the cone. -/
theorem exists_isConePath_flat (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = ConifoldTransition.resolvedConifold) {J : EndoField E X} (hJ : IsStandard e J)
    {h : ℝ} (hh : 0 < h) : ∃ J' : ℝ → ℝ → ℝ → EndoField E X, (∀ κ R, J' 0 κ R = J) ∧
      (∀ κ > 0, ∀ R > 0, IsFlatOn e (J' 1 κ R) κ {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖}) ∧
      ∀ {r m : ℝ}, 0 < r → r ≤ h / 2 → 0 < m → ∃ C > 0, ∀ {θ κ R : ℝ → ℝ}, ContDiff ℝ ∞ θ →
        ContDiff ℝ ∞ κ → ContDiff ℝ ∞ R →
        (∀ t, θ t ∈ Icc 0 1 ∧ κ t ∈ Icc m m⁻¹ ∧ R t ∈ Icc m m⁻¹) →
          IsConePath e J (fun t => J' (θ t) (κ t) (R t)) r C := by
  classical
  have hJa := hJ.isAlmostComplexStructure he hr
  have hJJ (x : X) (v : E) : J x (J x v) = -v := congrArg (· v) (hJa.comp_self x)
  obtain ⟨U, ψ, hU, hψ, hψe, hψU⟩ := exists_flatCoordinates he hr
  obtain ⟨G, hG, hGh, hG0, -, -⟩ := exists_smoothNorm Space (half_pos hh)
  have hG0' (y : Space) : 0 < G y := (half_pos (half_pos hh)).trans_le (hG0 y)
  obtain ⟨B, hB, hBs⟩ := exists_flatStructure he hr hU hψ hψe
  -- the two structures on the open part
  have hl {x : X} (hx : x ∈ U) : ‖(ψ x).2‖ ≤ level (e x) := by
    rw [(hψe x hx).2, level_flatPoint (hψe x hx).1]
    nlinarith [mul_nonneg (sq_nonneg ‖(ψ x).1‖) (norm_nonneg (ψ x).2)]
  have hJp {x : X} (hx : x ∈ U) (v : E) (hv : v ≠ 0) : 0 < conePullback e x ![v, J x v] := by
    refine hJ.conePullback_pos he hr (fun h => ?_) hv
    have h1 := (norm_pos_iff.2 (hψe x hx).1).trans_le (hl hx)
    simp [level, h] at h1
  have hBf {c : ℝ} (hc : 0 < c) {x : X} (hx : x ∈ U) : (∀ v : E, B c x (B c x v) = -v) ∧
      (∀ v w : E, conePullback e x ![B c x v, B c x w] = conePullback e x ![v, w]) ∧
        (∀ v : E, conePullback e x ![v, B c x v] = phaseForm
          ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v : Phase), slopeStructure c
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v)]) ∧
          ∀ v : E, v ≠ 0 → 0 < conePullback e x ![v, B c x v] := by
    have hi := injective_mfderiv_flatCoordinates he hU hψ hψe hx
    have h1 (v w : E) : conePullback e x ![v, w] = phaseForm
        ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v : Phase), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x w] :=
      (conePullback_apply e x v w).trans ((congrArg₂
        (fun a b => ConifoldTransition.ResolvedConifoldTest.coneForm ![a, b])
        (fderiv_flatPoint_mfderiv hU hψ hψe hx v).symm
        (fderiv_flatPoint_mfderiv hU hψ hψe hx w).symm).trans (coneForm_flatPoint (hψe x hx).1 _ _))
    have h2 (v : E) := (h1 v (B c x v)).trans (congrArg (fun a : Phase => phaseForm
      ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v : Phase), a]) (hB c x hx v))
    refine ⟨fun v => hi ?_, fun v w => ?_, h2, fun v hv => ?_⟩
    · exact (hB c x hx _).trans ((congrArg _ (hB c x hx v)).trans
        ((slopeStructure_slopeStructure hc.ne' _).trans (map_neg _ _).symm))
    · exact (h1 _ _).trans ((congrArg₂ (fun a b : Phase => phaseForm ![a, b]) (hB c x hx v)
        (hB c x hx w)).trans ((phaseForm_slopeStructure hc.ne' _ _).trans (h1 v w).symm))
    · exact (phaseForm_slopeStructure_pos hc fun h =>
        hv (hi (h.trans (map_zero _).symm))).trans_eq (h2 v).symm
  -- the structures
  let b (R : ℝ) (x : X) : ℝ := if x ∈ U then cutoff h R (ψ x) else 0
  have hbI (R : ℝ) (x : X) : b R x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ U
    · simpa only [b, if_pos hx] using cutoff_mem h R (ψ x)
    · simp [b, hx]
  have hb0 {R : ℝ} (hR : 0 < R) {x : X}
      (hx : ¬ (x ∈ U ∧ ‖(ψ x).1‖ ≤ 2 * R ∧ h / 2 ≤ ‖(ψ x).2‖)) : b R x = 0 := by
    by_cases hxU : x ∈ U
    · exact (if_pos hxU).trans (cutoff_eq_zero hh hR fun h => hx ⟨hxU, h⟩)
    · exact if_neg hxU
  let J' (θ κ R : ℝ) : EndoField E X := fun x =>
    cayleyPath (E := E) (J x) (B (κ * G (ψ x).2) x) (θ * b R x)
  have hJ'J {θ κ R : ℝ} {x : X} (hx : θ * b R x = 0) : J' θ κ R x = J x := by
    simp only [J', hx]
    exact cayleyPath_zero (E := E) _ _
  refine ⟨J', fun κ R => funext fun x => hJ'J (zero_mul _), fun κ hκ R hR => ?_,
    fun {r m} hr0 hrh hm => ?_⟩
  · rintro q ⟨hq1, hq2⟩ x hx v u hu
    have hq0 : q.2 ≠ 0 := norm_pos_iff.1 (hh.trans_le hq2)
    have hxU := hψU x q hq0 hx
    obtain rfl : ψ x = q := injOn_flatPoint (hψe x hxU).1 hq0 ((hψe x hxU).2.symm.trans hx)
    obtain ⟨h1, h2, -, h4⟩ := hBf (mul_pos hκ (hG0' (ψ x).2)) hxU
    have h5 : J' 1 κ R x = B (κ * G (ψ x).2) x := by
      simp only [J', b, if_pos hxU, cutoff_eq_one hh hR hq1 hq2, mul_one]
      exact cayleyPath_one (E := E) (hJJ x) (hJ.conePullback_map x) (hJp hxU) h1 h2 h4
    have h6 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x u : Phase) = v := injective_fderiv_flatPoint hq0
      ((fderiv_flatPoint_mfderiv hU hψ hψe hxU u).trans hu)
    rw [h5, ← fderiv_flatPoint_mfderiv hU hψ hψe hxU, hB _ x hxU, h6,
      hGh _ ((half_le_self hh.le).trans hq2)]
  obtain ⟨C₁, hC₁, hC⟩ := exists_forall_sq_norm_fderiv_flatPoint_le one_pos (half_pos hh) (2 * m⁻¹)
  refine ⟨2 * (max 2 (4 / r) + C₁ * m⁻¹), by positivity, fun {θ κ R} hθ hκ hR H => ?_⟩
  have hκ0 (t : ℝ) : 0 < κ t := hm.trans_le (H t).2.1.1
  have hR0 (t : ℝ) : 0 < R t := hm.trans_le (H t).2.2.1
  have hI (t : ℝ) (x : X) : θ t * b (R t) x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (H t).1.1 (hbI _ x).1, mul_le_one₀ (H t).1.2 (hbI _ x).1 (hbI _ x).2⟩
  let F : Set X := {x | x ∈ U ∧ ‖(ψ x).1‖ ≤ 2 * m⁻¹ ∧ h / 2 ≤ ‖(ψ x).2‖}
  have hF : IsClosed F := isClosed_flatCoordinates he hψe hψU _ (half_pos hh)
  have hbF (t : ℝ) {x : X} (hx : x ∉ F) : b (R t) x = 0 :=
    hb0 (hR0 t) fun h => hx ⟨h.1, h.2.1.trans (by gcongr; exact (H t).2.2.2), h.2.2⟩
  have hbs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × X => b (R q.1) q.2 := by
    intro q
    by_cases hq : q.2 ∈ U
    · refine ((contDiffAt_cutoff h (p := (R q.1, ψ q.2)) (hR0 q.1).ne').contMDiffAt.comp q
        ((hR.contMDiff.contMDiffAt.comp q contMDiffAt_fst).prodMk_space
          ((hψ.contMDiffAt (hU.mem_nhds hq)).comp q contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hq)] with q hq
      exact if_pos hq
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (hF.isOpen_compl.mem_nhds fun h : q.2 ∈ F => hq h.1)] with q hq
      exact hbF q.1 hq
  refine ⟨isSmoothFamily_cayleyPath (A := fun _ => J) (B := fun t x => B (κ t * G (ψ x).2) x)
    (θ := fun t x => θ t * b (R t) x) hU hF (fun x hx => hx.1) (isSmoothFamily_const hJa)
    (hBs (f := fun q => κ q.1 * G (ψ q.2).2) ?_ fun q _ => (mul_pos (hκ0 _) (hG0' _)).ne')
    (fun t x hx => ?_) ((hθ.contMDiff.comp contMDiff_fst).mul hbs) hI
    fun t x hx => by rw [hbF t hx, mul_zero], fun t x hx => hJ'J ?_, fun t x => ?_,
      fun t x hrx v => ?_⟩
  · exact (hκ.contMDiff.comp contMDiff_fst).contMDiffOn.mul (hG.contMDiff.comp_contMDiffOn
      (contDiff_snd.contMDiff.comp_contMDiffOn (hψ.comp contMDiffOn_snd fun q hq => hq.2)))
  · obtain ⟨h1, h2, -, h4⟩ := hBf (mul_pos (hκ0 t) (hG0' (ψ x).2)) hx
    exact ⟨h1, conePullback e x, hJ.conePullback_map x, hJp hx, h2, h4⟩
  · rw [hbF t fun h1 => ?_, mul_zero]
    linarith [hl h1.1, h1.2.2]
  · by_cases hx : x ∈ F
    · obtain ⟨h1, h2, -, h4⟩ := hBf (mul_pos (hκ0 t) (hG0' (ψ x).2)) hx.1
      exact (cayleyPath_spec (E := E) (hJJ x) (hJ.conePullback_map x) (hJp hx.1) h1 h2 h4
        (hI t x)).2.2.2.1
    · rw [hJ'J (by rw [hbF t hx, mul_zero])]
      exact hJ.conePullback_map x
  · have h0 := hJ.sq_norm_le he hr hr0 hrx
    by_cases hx : x ∈ F
    · obtain ⟨h1, h2, h3, h4⟩ := hBf (mul_pos (hκ0 t) (hG0' (ψ x).2)) hx.1
      let D : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x
      refine sq_norm_le_cayleyPath (E := E) (D := D) (hJJ x) (hJ.conePullback_map x) (hJp hx.1) h1
        h2 h4 (by positivity) h0 (by positivity) (fun v => ?_) (hI t x) v
      have h5 := (h3 v).trans (congrArg (fun c => phaseForm ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v :
        Phase), slopeStructure (κ t * c) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v)]) (hGh _ hx.2.2))
      refine (congrArg (‖·‖ ^ 2) (fderiv_flatPoint_mfderiv hU hψ hψe hx.1 v)).ge.trans
        (((hC (ψ x) hx.2.1 hx.2.2 _).trans (mul_le_mul_of_nonneg_left
          (phaseForm_slopeStructure_le hm (H t).2.1 _ _) hC₁)).trans_eq ?_)
      exact (mul_assoc _ _ _).symm.trans (congrArg (C₁ * m⁻¹ * ·) h5.symm)
    · rw [hJ'J (by rw [hbF t hx, mul_zero])]
      refine (h0 v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · have : 0 ≤ C₁ * m⁻¹ := by positivity
        linarith [le_max_left 2 (4 / r)]
      · rw [hJ.conePullback_self]
        exact level_nonneg _

end BareCurves
