/-
Frame fields of the plane with given values outside a square.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.FrameFields
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.PlaneFrames

/-!
# Filling frame fields

A complex frame field along a map of the plane, given outside a square only, may turn round the
frames of the whole map.  If there are framed spheres with every number of turns, then the map and
the frames can be changed inside a larger square such that the frames are defined everywhere.

## Main results

* `FarFloer.Signs.exists_framedFilling`: the new map with its frame field.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.Orientation

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-! ### Functions of the line and the plane -/

/-- The function that is one up to the distance `r` from zero and zero from `r + 1` on. -/
def plateau (r t : ℝ) : ℝ :=
  Real.smoothTransition (r + 1 - t) * Real.smoothTransition (r + 1 + t)

theorem plateau_of_le {r t : ℝ} (h : |t| ≤ r) : plateau r t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem plateau_of_ge {r t : ℝ} (h : r + 1 ≤ |t|) : plateau r t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := r + 1 + t) (by linarith), mul_zero]

theorem contDiff_plateau (r : ℝ) : ContDiff ℝ ∞ (plateau r) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- The function of the plane that is one on the square of half the side `r` and zero outside that
of half the side `r + 1`. -/
def squareBump (r : ℝ) (p : ℝ × ℝ) : ℝ := plateau r p.1 * plateau r p.2

theorem squareBump_of_le {r : ℝ} {p : ℝ × ℝ} (h : ‖p‖ ≤ r) : squareBump r p = 1 := by
  rw [squareBump, plateau_of_le ((norm_fst_le p).trans h), plateau_of_le ((norm_snd_le p).trans h),
    one_mul]

theorem squareBump_of_ge {r : ℝ} {p : ℝ × ℝ} (h : r + 1 ≤ |p.1| ∨ r + 1 ≤ |p.2|) :
    squareBump r p = 0 := by
  rcases h with h | h
  · rw [squareBump, plateau_of_ge h, zero_mul]
  · rw [squareBump, plateau_of_ge h, mul_zero]

theorem contDiff_squareBump (r : ℝ) : ContDiff ℝ ∞ (squareBump r) :=
  ((contDiff_plateau r).comp contDiff_fst).mul ((contDiff_plateau r).comp contDiff_snd)

/-- The map of the plane into the square of half the side twenty that is the identity on the square
of half that size. -/
def clampPoint (p : ℝ × ℝ) : ℝ × ℝ := (10 * clampHeight (p.1 / 10), 10 * clampHeight (p.2 / 10))

theorem contDiff_clampPoint : ContDiff ℝ ∞ clampPoint :=
  (contDiff_const.mul (contDiff_clampHeight.comp (contDiff_fst.div_const 10))).prodMk
    (contDiff_const.mul (contDiff_clampHeight.comp (contDiff_snd.div_const 10)))

theorem clampHeight_of_abs_le {t : ℝ} (h : |t| ≤ 1) : clampHeight t = t :=
  blend_of_abs_le (by rw [abs_div, abs_two]; linarith)

theorem clampPoint_of_le {p : ℝ × ℝ} (h : ‖p‖ ≤ 10) : clampPoint p = p := by
  have key : ∀ t : ℝ, |t| ≤ 10 → 10 * clampHeight (t / 10) = t := fun t ht => by
    rw [clampHeight_of_abs_le (by rw [abs_div, abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
                                  linarith)]
    ring
  exact Prod.ext (key _ ((norm_fst_le p).trans h)) (key _ ((norm_snd_le p).trans h))

theorem norm_clampPoint_le (p : ℝ × ℝ) : ‖clampPoint p‖ ≤ 20 := by
  have key : ∀ t : ℝ, |10 * clampHeight (t / 10)| ≤ 20 := fun t => by
    obtain ⟨⟨h1, h2⟩, -⟩ := clampHeight_spec (t / 10)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact norm_prod_le_iff.2 ⟨key _, key _⟩

theorem lt_norm_clampPoint {p : ℝ × ℝ} (h : 5 < ‖p‖) : 5 < ‖clampPoint p‖ := by
  have key : ∀ t : ℝ, 5 < |t| → 5 < |10 * clampHeight (t / 10)| := fun t ht => by
    rcases le_or_gt |t| 10 with h10 | h10
    · rw [clampHeight_of_abs_le (by rw [abs_div, abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
                                    linarith)]
      rwa [mul_div_cancel₀ _ (by norm_num)]
    · obtain ⟨-, h1, h2⟩ := clampHeight_spec (t / 10)
      rcases lt_abs.1 h10 with h | h
      · exact lt_abs.2 (Or.inl (by linarith [h1 (by linarith)]))
      · exact lt_abs.2 (Or.inr (by linarith [h2 (by linarith)]))
  rcases lt_max_iff.1 (Prod.norm_def p ▸ h) with h | h
  · exact (key _ h).trans_le (norm_fst_le (clampPoint p))
  · exact (key _ h).trans_le (norm_snd_le (clampPoint p))

/-- Two frame fields that agree on a square ring are joined. -/
theorem exists_joinedFrame {G₁ G₂ : ℝ × ℝ → X} {E₁ E₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {r s : ℝ} (hrs : r < s) (h₁ : ∀ p, ‖p‖ < s → IsFrameAt G₁ E₁ p)
    (h₂ : ∀ p, r < ‖p‖ → IsFrameAt G₂ E₂ p)
    (e : ∀ p, r ≤ ‖p‖ → ‖p‖ < s → G₁ p = G₂ p ∧ E₁ p = E₂ p) :
    ∃ (G : ℝ × ℝ → X) (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ p, IsFrameAt G E p) ∧ ∀ p, r ≤ ‖p‖ → G p = G₂ p ∧ E p = E₂ p := by
  have key : ∀ p, r ≤ ‖p‖ → (if ‖p‖ < s then G₁ p else G₂ p) = G₂ p ∧
      (if ‖p‖ < s then E₁ p else E₂ p) = E₂ p := fun p hp => by
    split_ifs with h
    · exact e p hp h
    · exact ⟨rfl, rfl⟩
  refine ⟨fun p => if ‖p‖ < s then G₁ p else G₂ p, fun p => if ‖p‖ < s then E₁ p else E₂ p,
    fun p => ?_, key⟩
  rcases lt_or_ge ‖p‖ s with h | h
  · refine (h₁ p h).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h] with q hq
    exact ⟨if_pos hq, if_pos hq⟩
  · refine (h₂ p (hrs.trans_le h)).congr ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (hrs.trans_le h)] with q hq
    exact key q (le_of_lt hq)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Along a smooth map of the plane, held to a square, there is a complex frame field. -/
theorem exists_clampedFrame [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {H : ℝ × ℝ → X}
    (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ H) :
    ∃ Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ p, IsFrameAt (H ∘ clampPoint) Θ p := by
  set v : ℝ × ℝ → X := fun q => H (squareBump 20 ((21 : ℝ) • q) • (21 : ℝ) • q) with hv
  have hvs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v := hH.comp (contMDiff_iff_contDiff.2
    (((contDiff_squareBump 20).comp (contDiff_const_smul (21 : ℝ))).smul
      (contDiff_const_smul (21 : ℝ))))
  obtain ⟨Φ, hΦu, hΦs, -⟩ := exists_planeFrame (x := H 0) hvs fun p hp => by
    have h : ∀ t : ℝ, 1 ≤ |t| → 20 + 1 ≤ |21 * t| := fun t ht => by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith
    show H (squareBump 20 ((21 : ℝ) • p) • (21 : ℝ) • p) = H 0
    rw [squareBump_of_ge (hp.imp (h _) (h _)), zero_smul]
  refine ⟨fun p => Φ ((1 / 21 : ℝ) • clampPoint p), fun p => ?_⟩
  have h := (show IsFrameAt v Φ ((1 / 21 : ℝ) • clampPoint p) from
    ⟨hvs _, (hΦu _).1, (hΦu _).2, hΦs _⟩).comp
    (f := fun p => (1 / 21 : ℝ) • clampPoint p) (contDiff_clampPoint.const_smul _).contDiffAt
  refine h.congr (Eventually.of_forall fun q => ⟨?_, rfl⟩)
  show H (clampPoint q) = H (squareBump 20 ((21 : ℝ) • (1 / 21 : ℝ) • clampPoint q) •
    (21 : ℝ) • (1 / 21 : ℝ) • clampPoint q)
  rw [smul_smul (21 : ℝ), show (21 : ℝ) * (1 / 21) = 1 by norm_num, one_smul,
    squareBump_of_le (norm_clampPoint_le q), one_smul]

/-! ### The filling -/

/-- The map of the plane that collapses the square of half the side four. -/
def collapsePoint (p : ℝ × ℝ) : ℝ × ℝ := (1 - squareBump 4 p) • p

theorem contDiff_collapsePoint : ContDiff ℝ ∞ collapsePoint :=
  (contDiff_const.sub (contDiff_squareBump 4)).smul contDiff_id

theorem collapsePoint_of_le {p : ℝ × ℝ} (h : ‖p‖ ≤ 4) : collapsePoint p = 0 := by
  rw [collapsePoint, squareBump_of_le h, sub_self, zero_smul]

theorem collapsePoint_of_ge {p : ℝ × ℝ} (h : 5 ≤ ‖p‖) : collapsePoint p = p := by
  rw [collapsePoint, squareBump_of_ge, sub_zero, one_smul]
  rcases le_max_iff.1 (Prod.norm_def p ▸ h) with h | h
  · exact Or.inl (by rw [Real.norm_eq_abs] at h; linarith)
  · exact Or.inr (by rw [Real.norm_eq_abs] at h; linarith)

/-- The map of the plane to the points outside a square that moves no point beside or below a
larger square. -/
def pushPoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (1 - plateau 6 p.1) * p.2 + plateau 6 p.1 *
    (Real.smoothTransition (-6 - p.2) * p.2 + (1 - Real.smoothTransition (-6 - p.2)) * -6))

theorem contDiff_pushPoint : ContDiff ℝ ∞ pushPoint := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => plateau 6 p.1 := (contDiff_plateau 6).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (-6 - p.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)
  exact contDiff_fst.prodMk (((contDiff_const.sub h1).mul contDiff_snd).add
    (h1.mul ((h2.mul contDiff_snd).add ((contDiff_const.sub h2).mul contDiff_const))))

theorem pushPoint_eq {p : ℝ × ℝ} (h : 7 ≤ |p.1| ∨ p.2 ≤ -7) : pushPoint p = p := by
  rcases h with h | h
  · rw [pushPoint, plateau_of_ge (by linarith)]
    simp
  · rw [pushPoint, Real.smoothTransition.one_of_one_le (by linarith)]
    refine Prod.ext rfl ?_
    simp only
    ring

theorem lt_norm_pushPoint (p : ℝ × ℝ) : 5 < ‖pushPoint p‖ := by
  rcases lt_or_ge 5 |p.1| with h | h
  · exact h.trans_le (norm_fst_le (pushPoint p))
  · refine lt_of_lt_of_le ?_ (norm_snd_le (pushPoint p))
    rw [Real.norm_eq_abs, pushPoint, plateau_of_le (by linarith)]
    refine lt_abs.2 (Or.inr ?_)
    have h0 := Real.smoothTransition.nonneg (-6 - p.2)
    rcases le_total p.2 (-6) with h2 | h2
    · nlinarith
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num

variable [NeZero d]

/-- The turns of the first coordinate above the line `ℝ × {0}`. -/
def halfTurn (d : ℕ) [NeZero d] (k : ℤ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  firstScale d (Complex.exp (2 * Real.pi * Complex.I * k *
    ((if 0 < p.2 then phaseStep p.1 else 0 : ℝ) : ℂ)))

theorem halfTurn_eq_one {k : ℤ} {p : ℝ × ℝ} (h : 1 ≤ |p.1| ∨ p.2 ≤ 0) : halfTurn d k p = 1 := by
  have : Complex.exp (2 * Real.pi * Complex.I * k *
      ((if 0 < p.2 then phaseStep p.1 else 0 : ℝ) : ℂ)) = 1 := by
    refine Complex.exp_eq_one_iff.2 ?_
    split_ifs with hp
    · rcases phaseStep_eq_zero_or_one (h.resolve_right hp.not_ge) with e | e
      · exact ⟨0, by simp [e]⟩
      · exact ⟨k, by simp [e]; ring⟩
    · exact ⟨0, by simp⟩
  rw [halfTurn, this, firstScale_one]

theorem contDiffAt_halfTurn (k : ℤ) {p : ℝ × ℝ} (h : 3 < ‖p‖) :
    ContDiffAt ℝ ∞ (halfTurn d k) p := by
  rcases lt_or_ge 0 p.2 with hp | hp
  · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => firstScale d (Complex.exp (2 * Real.pi * Complex.I * k *
        ((phaseStep p.1 : ℝ) : ℂ))) := contDiff_firstScale
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_phaseStep.comp
        contDiff_fst))).cexp
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hp] with q hq
    rw [halfTurn, if_pos hq]
  · refine (contDiffAt_const (c := (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr_of_eventuallyEq ?_
    rcases hp.lt_or_eq with hp | hp
    · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const hp] with q hq
      exact halfTurn_eq_one (Or.inr (le_of_lt hq))
    · have h1 : 1 < |p.1| := by
        rcases lt_max_iff.1 (Prod.norm_def p ▸ h) with h | h
        · rw [Real.norm_eq_abs] at h
          linarith
        · rw [hp, norm_zero] at h
          linarith
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_abs.comp continuous_fst).continuousAt h1] with q hq
      exact halfTurn_eq_one (Or.inl (le_of_lt hq))

/-- The point above or at the height eight that is `p` from the height nine on. -/
def liftPoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, Real.smoothTransition (p.2 - 8) * p.2 + (1 - Real.smoothTransition (p.2 - 8)) * 8)

theorem contDiff_liftPoint : ContDiff ℝ ∞ liftPoint := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (p.2 - 8) :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)
  exact contDiff_fst.prodMk ((h.mul contDiff_snd).add ((contDiff_const.sub h).mul contDiff_const))

theorem liftPoint_of_le {p : ℝ × ℝ} (h : p.2 ≤ 8) : liftPoint p = (p.1, 8) := by
  rw [liftPoint, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem liftPoint_of_ge {p : ℝ × ℝ} (h : 9 ≤ p.2) : liftPoint p = p := by
  rw [liftPoint, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

theorem lt_norm_liftPoint (p : ℝ × ℝ) : 5 < ‖liftPoint p‖ := by
  refine lt_of_lt_of_le ?_ ((Real.le_norm_self _).trans (norm_snd_le (liftPoint p)))
  rcases le_total p.2 8 with h | h
  · rw [liftPoint_of_le h]
    norm_num
  · have h0 := Real.smoothTransition.nonneg (p.2 - 8)
    simp only [liftPoint]
    nlinarith

/-- The filling along a map with a frame field. -/
theorem exists_framedFilling_of_frame {H : ℝ × ℝ → X}
    {Θ E₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hΘ : ∀ p, IsFrameAt H Θ p)
    (hE₀ : ∀ p, 5 < ‖p‖ → IsFrameAt H E₀ p)
    (hS : ∀ (k : ℤ) (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsUnit B → Commute B (Gauge.mulI d) →
      ∃ (v : ℝ × ℝ → X) (Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
        (∀ p, IsFrameAt v Ψ p) ∧ (∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = H 0) ∧
        ∀ p : ℝ × ℝ, 2 ≤ |p.1| ∨ p.2 ≤ -2 ∨ 3 ≤ p.2 → Ψ p = B * halfTurn d k p) :
    ∃ (G : ℝ × ℝ → X) (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ p, IsFrameAt G E p) ∧ ∀ p, 9 ≤ ‖p‖ → G p = H p ∧ E p = E₀ p := by
  -- the given frames against those of the whole map
  set C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => Ring.inverse (Θ q) * E₀ q with hC
  have hCs : ∀ q, 5 < ‖q‖ → ContDiffAt ℝ ∞ C q := fun q hq =>
    (hΘ q).contDiffAt_inverse_mul (hE₀ q hq)
  have hCu : ∀ q, 5 < ‖q‖ → IsUnit (C q) ∧ Commute (C q) (Gauge.mulI d) := fun q hq =>
    ⟨(hΘ q).isUnit.ringInverse.mul (hE₀ q hq).isUnit,
      (commute_inverse (hΘ q).commute (hΘ q).isUnit).mul_left (hE₀ q hq).commute⟩
  have hΘC : ∀ q, Θ q * C q = E₀ q := fun q => by
    rw [hC, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ q).isUnit, one_mul]
  -- their extension, and what is left above
  set D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => C (pushPoint p)
  have hDu : ∀ p, IsUnit (D p) ∧ Commute (D p) (Gauge.mulI d) := fun p =>
    hCu _ (lt_norm_pushPoint p)
  have hDs : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.2 fun p =>
    (hCs _ (lt_norm_pushPoint p)).comp p contDiff_pushPoint.contDiffAt
  set M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => Ring.inverse (D q) * C q
  have hMs : ∀ q, 5 < ‖q‖ → ContDiffAt ℝ ∞ M q := fun q hq => by
    obtain ⟨u, hu⟩ := (hDu q).1
    exact ((hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (D q)).comp q
      hDs.contDiffAt).mul (hCs q hq)
  have hMu : ∀ q, 5 < ‖q‖ → IsUnit (M q) ∧ Commute (M q) (Gauge.mulI d) := fun q hq =>
    ⟨(hDu q).1.ringInverse.mul (hCu q hq).1,
      (commute_inverse (hDu q).2 (hDu q).1).mul_left (hCu q hq).2⟩
  have hDM : ∀ q, D q * M q = C q := fun q => by
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hDu q).1, one_mul]
  have hM1 : ∀ q : ℝ × ℝ, 7 ≤ |q.1| → M q = 1 := fun q hq => by
    have : D q = C q := congrArg C (pushPoint_eq (Or.inl hq))
    rw [show M q = Ring.inverse (D q) * C q from rfl, ← this, Ring.inverse_mul_cancel _ (hDu q).1]
  -- the loop at the height eight
  have h8 : ∀ t : ℝ, 5 < ‖((t, 8) : ℝ × ℝ)‖ := fun t =>
    lt_of_lt_of_le (by norm_num) (norm_snd_le ((t, 8) : ℝ × ℝ))
  set L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t => M (t, 8)
  have hLs : ContDiff ℝ ∞ L := contDiff_iff_contDiffAt.2 fun t =>
    (hMs _ (h8 t)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨m, P, hPs, hPu, hP0, hP1, hPout⟩ := exists_loop_homotopy (T := 7) hLs
    (fun t => (hMu _ (h8 t)).1) (fun t => (hMu _ (h8 t)).2) (fun t ht => hM1 _ ht)
    contDiff_phaseStep (fun t ht => blend_of_le (by linarith))
    (fun t ht => blend_of_ge (by linarith))
  obtain ⟨v, Ψ, hΨ, hv, hΨB⟩ := hS m (Θ 0 * D 0) ((hΘ 0).isUnit.mul (hDu 0).1)
    ((hΘ 0).commute.mul_left (hDu 0).2)
  -- the frames outside the sphere
  set ζ : ℝ → ℝ := fun b => Real.smoothTransition (b - 5)
  set Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    P (ζ p.2, p.1) * halfTurn d m p * Ring.inverse (L p.1) * M (liftPoint p) with hQ
  have hQs : ∀ p, 3 < ‖p‖ → IsFrameAt (fun q => H (collapsePoint q))
      (fun q => Θ (collapsePoint q) * D (collapsePoint q) * Q q) p := fun p hp => by
    obtain ⟨u, hu⟩ := (hMu _ (h8 p.1)).1
    refine (((hΘ (collapsePoint p)).mul hDs.contDiffAt (hDu _).1 (hDu _).2).comp
      contDiff_collapsePoint.contDiffAt).mul (Q := Q) ?_ ?_ ?_
    · refine (((hPs.comp ((Real.smoothTransition.contDiff.comp
        (contDiff_snd.sub contDiff_const)).prodMk contDiff_fst)).contDiffAt.mul
        (contDiffAt_halfTurn m hp)).mul ?_).mul
        ((hMs _ (lt_norm_liftPoint p)).comp p contDiff_liftPoint.contDiffAt)
      exact (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (M (p.1, 8))).comp p
        (hLs.comp contDiff_fst).contDiffAt
    · exact (((hPu _).1.mul (isUnit_firstScale (Complex.exp_ne_zero _))).mul
        (hMu _ (h8 p.1)).1.ringInverse).mul (hMu _ (lt_norm_liftPoint p)).1
    · exact (((hPu _).2.mul_left (commute_firstScale_mulI _)).mul_left
        (commute_inverse (hMu _ (h8 p.1)).2 (hMu _ (h8 p.1)).1)).mul_left
        (hMu _ (lt_norm_liftPoint p)).2
  have hlow : ∀ p : ℝ × ℝ, p.2 ≤ 5 → Q p = halfTurn d m p := fun p hp => by
    rw [hQ]
    simp only
    rw [show ζ p.2 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hP0, one_mul,
      liftPoint_of_le (by linarith), mul_assoc, Ring.inverse_mul_cancel _ (hMu _ (h8 p.1)).1,
      mul_one]
  obtain ⟨G, E, hE, hGE⟩ := exists_joinedFrame (r := 3) (s := 4) (by norm_num)
    (fun p _ => hΨ p) hQs fun p h3 h4 => by
      have hp : 3 ≤ |p.1| ∨ p.2 ≤ -3 ∨ 3 ≤ p.2 := by
        rcases le_max_iff.1 (Prod.norm_def p ▸ h3) with h | h
        · exact Or.inl h
        · rcases le_abs.1 (Real.norm_eq_abs _ ▸ h) with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (by linarith))
      have hp5 : p.2 ≤ 5 := by
        have := (Real.le_norm_self p.2).trans (norm_snd_le p)
        linarith
      rw [collapsePoint_of_le h4.le, hlow p hp5]
      refine ⟨hv p (hp.imp (fun h => by linarith) fun h => ?_), hΨB p (hp.imp (fun h => by linarith)
        fun h => h.imp (fun h => by linarith) id)⟩
      rcases h with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
  refine ⟨G, E, hE, fun p hp => ?_⟩
  obtain ⟨hG, hE'⟩ := hGE p (by linarith)
  rw [hG, hE', collapsePoint_of_ge (by linarith)]
  refine ⟨rfl, ?_⟩
  rcases le_or_gt 7 |p.1| with h1 | h1
  · have : Q p = 1 := by
      rw [hQ]
      simp only
      rw [hPout _ _ h1, halfTurn_eq_one (Or.inl (by linarith)), show L p.1 = 1 from hM1 _ h1,
        hM1 (liftPoint p) h1, Ring.inverse_one, one_mul, one_mul, one_mul]
    rw [this, mul_one, show D p = C p from congrArg C (pushPoint_eq (Or.inl h1)), hΘC]
  have h2 : 9 ≤ |p.2| := by
    rcases le_max_iff.1 (Prod.norm_def p ▸ hp) with h | h
    · rw [Real.norm_eq_abs] at h
      linarith
    · exact h
  rcases le_abs.1 h2 with h2 | h2
  · have : Q p = M p := by
      rw [hQ]
      simp only
      rw [show ζ p.2 = 1 from Real.smoothTransition.one_of_one_le (by linarith), hP1,
        endRotation_smul, mul_one, endRotation_shiftEnd_zero, halfTurn, if_pos (by linarith),
        mul_assoc (L p.1), firstScale_mul, ← Complex.exp_add, liftPoint_of_ge h2]
      rw [show 2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (phaseStep p.1 : ℂ) +
        2 * Real.pi * Complex.I * (m : ℂ) * (phaseStep p.1 : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero, firstScale_one, mul_one, Ring.mul_inverse_cancel _ (hMu _ (h8 p.1)).1,
        one_mul]
    rw [this, mul_assoc, hDM, hΘC]
  · rw [hlow p (by linarith), halfTurn_eq_one (Or.inr (by linarith)), mul_one,
      show D p = C p from congrArg C (pushPoint_eq (Or.inr (by linarith))), hΘC]

/-- **Filling a frame field.**  Let frames be given along a map of the plane outside a square, and
let there be framed spheres with every number of turns.  Then the map and the frames can be changed
inside a larger square such that the frames are defined on the whole plane. -/
theorem exists_framedFilling [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {H : ℝ × ℝ → X}
    {E₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ H) (hE₀ : ∀ p, 5 < ‖p‖ → IsFrameAt H E₀ p)
    (hS : ∀ (k : ℤ) (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsUnit B → Commute B (Gauge.mulI d) →
      ∃ (v : ℝ × ℝ → X) (Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
        (∀ p, IsFrameAt v Ψ p) ∧ (∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = H 0) ∧
        ∀ p : ℝ × ℝ, 2 ≤ |p.1| ∨ p.2 ≤ -2 ∨ 3 ≤ p.2 → Ψ p = B * halfTurn d k p) :
    ∃ (G : ℝ × ℝ → X) (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ p, IsFrameAt G E p) ∧ ∀ p, 9 ≤ ‖p‖ → G p = H p ∧ E p = E₀ p := by
  obtain ⟨Θ, hΘ⟩ := exists_clampedFrame hH
  have h0 : clampPoint 0 = 0 := clampPoint_of_le (by simp)
  obtain ⟨G, E, hE, hGE⟩ := exists_framedFilling_of_frame hΘ (E₀ := E₀ ∘ clampPoint)
    (fun p hp => (hE₀ _ (lt_norm_clampPoint hp)).comp contDiff_clampPoint.contDiffAt)
    (by simpa only [Function.comp_apply, h0] using hS)
  refine exists_joinedFrame (r := 9) (s := 10) (by norm_num) (fun p _ => hE p)
    (fun p hp => hE₀ p (by linarith)) fun p h9 h10 => ?_
  obtain ⟨h1, h2⟩ := hGE p h9
  rw [h1, h2, Function.comp_apply, Function.comp_apply, clampPoint_of_le h10.le]
  exact ⟨rfl, rfl⟩

end FarFloer.Signs
