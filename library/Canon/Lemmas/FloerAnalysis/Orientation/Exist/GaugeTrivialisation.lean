/-
A frame along a representative in a complex manifold that is complex linear everywhere.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Complex linear frames along representatives

The complex structure read in the frame of a representative is a smooth field of square roots of
minus one.  Turning it onward in small steps of time, from the chart at the left end to the one
at the right end, gives a field of invertible maps that carries `i` to it and is the inverse of
the frame in the charts near both ends, on the right up to a constant.

## Main definitions

* `FloerAnalysis.Orientation.frameStructure`: the complex structure read in the frame.
* `FloerAnalysis.Orientation.turn`: the map carrying one square root of minus one to another.

## Main results

* `FloerAnalysis.Orientation.exists_trivialisation`: the global frame.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Carries the square root `A` of minus one to `A'`, when they are near. -/
def turn (A' A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 / 2 : ℝ) • (1 - A' * A)

/-- The turn intertwines the two. -/
theorem mul_turn {A' A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h' : A' * A' = -1) (h : A * A = -1) :
    A' * turn A' A = turn A' A * A := by
  ext v : 1
  have h1 : ∀ w, A' (A' w) = -w := fun w => DFunLike.congr_fun h' w
  have h2 : A (A v) = -v := DFunLike.congr_fun h v
  show A' ((1 / 2 : ℝ) • (v - A' (A v))) = (1 / 2 : ℝ) • (A v - A' (A (A v)))
  rw [map_smul, map_sub, h1, h2, map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- The turn of near ones is invertible. -/
theorem isUnit_turn {A' A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : A * A = -1)
    (hn : ‖A' - A‖ * ‖A‖ < 2) : IsUnit (turn A' A) := by
  have e : turn A' A = 1 - (1 / 2 : ℝ) • ((A' - A) * A) := by
    rw [turn, sub_mul, h]
    module
  have hn' : ‖(1 / 2 : ℝ) • ((A' - A) * A)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_mul_le (A' - A) A]
  rw [e, ← Units.val_oneSub _ hn']
  exact (Units.oneSub _ hn').isUnit

/-- The time `t`, settling down to `a` between `a - 1` and `a`. -/
def settle (a t : ℝ) : ℝ :=
  a + (1 - Real.smoothTransition (t - (a - 1))) * (t - a)

/-- Settling is smooth. -/
theorem contDiff_settle (a : ℝ) : ContDiff ℝ ∞ (settle a) :=
  contDiff_const.add ((contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).mul
      (contDiff_id.sub contDiff_const))

/-- Early times stay. -/
theorem settle_of_le {a t : ℝ} (h : t ≤ a - 1) : settle a t = t := by
  simp [settle, Real.smoothTransition.zero_of_nonpos (show t - (a - 1) ≤ 0 by linarith)]

/-- Late times settle. -/
theorem settle_of_ge {a t : ℝ} (h : a ≤ t) : settle a t = a := by
  simp [settle, Real.smoothTransition.one_of_one_le (show 1 ≤ t - (a - 1) by linarith)]

/-- Settled times are at most the limit. -/
theorem settle_le (a t : ℝ) : settle a t ≤ a := by
  rcases le_total a t with h | h
  · rw [settle_of_ge h]
  · have := Real.smoothTransition.le_one (t - (a - 1))
    simp only [settle]
    nlinarith

/-- Settled times are at least the time or the limit. -/
theorem min_le_settle (a t : ℝ) : min a t ≤ settle a t := by
  rcases le_total a t with h | h
  · rw [settle_of_ge h]; exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    have := Real.smoothTransition.nonneg (t - (a - 1))
    simp only [settle]
    nlinarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {p : ℝ × ℝ}

/-- The complex structure `i` read in the frame. -/
def frameStructure (r : StripRep d X) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r.coframe p).comp ((Gauge.mulI d).comp (r.frame p))

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Applied to a vector. -/
@[simp]
theorem frameStructure_apply (r : StripRep d X) (p : ℝ × ℝ) (v : Fin d → ℂ) :
    frameStructure r p v = r.coframe p (Complex.I • r.frame p v) :=
  rfl

/-- The frame carries it to `i`. -/
theorem frame_frameStructure (hr : r.IsOver φ) (hp : p ∈ HeegaardFloer.strip) (v : Fin d → ℂ) :
    r.frame p (frameStructure r p v) = Complex.I • r.frame p v := by
  simpa using DFunLike.congr_fun (hr.2.1 p hp).1 (Complex.I • r.frame p v)

/-- It squares to minus one. -/
theorem frameStructure_mul_self (hr : r.IsOver φ) (hp : p ∈ HeegaardFloer.strip) :
    frameStructure r p * frameStructure r p = -1 := by
  ext v : 1
  show r.coframe p (Complex.I • r.frame p (frameStructure r p v)) = -v
  rw [frame_frameStructure hr hp, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (hr.2.1 p hp).2 v)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- The frame in a chart carries it to `i`. -/
theorem frameInChart_mul_frameStructure (hr : r.IsOver φ) (hp : p ∈ HeegaardFloer.strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    r.frameInChart z p * frameStructure r p = Gauge.mulI d * r.frameInChart z p := by
  ext v : 1
  show chartDeriv z (r.map p) (r.frame p (frameStructure r p v)) = _
  rw [frame_frameStructure hr hp, chartDeriv_smul_I hz]
  rfl

/-- It is the chart's frame conjugate of `i`. -/
theorem frameStructure_eq (hr : r.IsOver φ) (hp : p ∈ HeegaardFloer.strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    frameStructure r p = Ring.inverse (r.frameInChart z p) * Gauge.mulI d * r.frameInChart z p := by
  rw [mul_assoc, ← frameInChart_mul_frameStructure hr hp hz, ← mul_assoc,
    Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 p hp) hz), one_mul]

/-- A complex linear map moved by the inverse of the chart's frame intertwines `i` with it. -/
theorem frameStructure_mul_inverse (hr : r.IsOver φ) (hp : p ∈ HeegaardFloer.strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : Commute C (Gauge.mulI d)) :
    frameStructure r p * (Ring.inverse (r.frameInChart z p) * C) =
      Ring.inverse (r.frameInChart z p) * C * Gauge.mulI d := by
  have hu := frameInChart_inverse (hr.2.1 p hp) hz
  rw [frameStructure_eq hr hp hz, mul_assoc _ (r.frameInChart z p),
    ← mul_assoc (r.frameInChart z p), Ring.mul_inverse_cancel _ hu, one_mul, mul_assoc,
    mul_assoc, hC.eq]

/-- An intertwiner read in the chart is complex linear. -/
theorem commute_frameInChart_mul (hr : r.IsOver φ) (hp : p ∈ HeegaardFloer.strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : frameStructure r p * G = G * Gauge.mulI d) :
    Commute (r.frameInChart z p * G) (Gauge.mulI d) := by
  show r.frameInChart z p * G * Gauge.mulI d = Gauge.mulI d * (r.frameInChart z p * G)
  rw [mul_assoc, ← hG, ← mul_assoc, frameInChart_mul_frameStructure hr hp hz, mul_assoc]

/-- It is smooth on the strip. -/
theorem contDiffOn_frameStructure (hr : r.IsOver φ) :
    ContDiffOn ℝ ∞ (frameStructure r) HeegaardFloer.strip := by
  intro p hp
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).source := mem_extChartAt_source _
  obtain ⟨hf, hev⟩ := contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q))
      HeegaardFloer.strip p :=
    ((hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
      (r.frameInChart (r.map p) p)).comp_contDiffWithinAt p hf)
  refine ((hi.clm_comp contDiffWithinAt_const).clm_comp hf).congr_of_eventuallyEq ?_
    (frameStructure_eq hr hp hz)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact frameStructure_eq hr hqs hq

/-- **The frame.** A smooth field of invertible maps intertwines `i` with the complex structure in
the frame; in the chart at the left end it is eventually the inverse of the frame, in that at the
right end eventually that inverse times a constant. -/
theorem exists_trivialisation (hr : r.IsOver φ) :
    ∃ (Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ),
      ContDiffOn ℝ ∞ Θ HeegaardFloer.strip ∧
      (∀ p ∈ HeegaardFloer.strip,
        IsUnit (Θ p) ∧ frameStructure r p * Θ p = Θ p * Gauge.mulI d) ∧
      IsUnit c ∧ Commute c (Gauge.mulI d) ∧
      (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -T → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source ∧
        Θ p = Ring.inverse (r.frameInChart x p)) ∧
      ∀ p ∈ HeegaardFloer.strip, T ≤ p.2 → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) y).source ∧
        Θ p = Ring.inverse (r.frameInChart y p) * c := by
  obtain ⟨Rx, -, hRx, -⟩ := exists_rep_end hr hr.2.2.2.2.2.1
  obtain ⟨Ry, -, hRy, -⟩ := exists_rep_end hr hr.2.2.2.2.2.2
  set T₁ := max (max Rx Ry) 0 with hT₁
  have hT0 : 0 ≤ T₁ := le_max_right _ _
  have hx : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -T₁ →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source := fun p hp ht => by
    refine hRx p hp ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    linarith [le_max_left Rx Ry, le_max_left (max Rx Ry) 0]
  have hy : ∀ p ∈ HeegaardFloer.strip, T₁ ≤ p.2 →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) y).source := fun p hp ht => by
    refine hRy p hp ?_
    simp only [Units.val_one, Int.cast_one, one_mul]
    linarith [le_max_right Rx Ry, le_max_left (max Rx Ry) 0]
  -- the number of steps
  set a := -T₁ with ha
  set b := T₁ + 2 with hb
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (a - 1) b with hK
  have hKs : K ⊆ HeegaardFloer.strip := fun q hq => ⟨hq.1, mem_univ _⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hjc : ContinuousOn (frameStructure r) K :=
    (contDiffOn_frameStructure hr).continuousOn.mono hKs
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hjc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hjc) (1 / (|C| + 1)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a + 1) / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos (by linarith) hδ) hn
  -- the steps
  set τ : ℕ → ℝ → ℝ := fun k t => settle a t + (k / n : ℝ) * (t - settle a t) with hτ
  have hτs : ∀ k, ContDiff ℝ ∞ (τ k) := fun k =>
    (contDiff_settle a).add (contDiff_const.mul (contDiff_id.sub (contDiff_settle a)))
  have hτ0 : ∀ t, τ 0 t = settle a t := fun t => by simp [hτ]
  have hτn : ∀ t, τ n t = t := fun t => by simp [hτ, div_self hn0.ne']
  have hτl : ∀ k t, t ≤ a - 1 → τ k t = t := fun k t ht => by simp [hτ, settle_of_le ht]
  set D : Set (ℝ × ℝ) := HeegaardFloer.strip ∩ {q | q.2 ≤ b} with hD
  have hstep : ∀ k, k + 1 ≤ n → ∀ q ∈ D, ‖frameStructure r (q.1, τ (k + 1) q.2) -
      frameStructure r (q.1, τ k q.2)‖ * ‖frameStructure r (q.1, τ k q.2)‖ < 2 := by
    intro k hk q hq
    rcases le_total q.2 (a - 1) with ht | ht
    · simp [hτl _ _ ht]
    · have hsI : settle a q.2 ∈ Icc (a - 1) b :=
        ⟨(le_min (by linarith) ht).trans (min_le_settle a q.2),
          (settle_le a q.2).trans (by linarith)⟩
      have hmem : ∀ j, j ≤ n → (q.1, τ j q.2) ∈ K := fun j hj => by
        have hj1 : (j / n : ℝ) ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hj)
        have hj0 : 0 ≤ (j / n : ℝ) := by positivity
        have hq2 : q.2 ≤ b := hq.2
        refine ⟨hq.1.1, ?_, ?_⟩ <;> simp only [hτ] <;>
          nlinarith [hsI.1, hsI.2, mul_nonneg hj0 (sub_nonneg.2 ht),
            mul_nonneg hj0 (sub_nonneg.2 hq2),
            mul_nonneg (sub_nonneg.2 hj1) (sub_nonneg.2 hsI.1),
            mul_nonneg (sub_nonneg.2 hj1) (sub_nonneg.2 hsI.2)]
      have hd : dist ((q.1, τ (k + 1) q.2) : ℝ × ℝ) (q.1, τ k q.2) < δ := by
        have e : τ (k + 1) q.2 - τ k q.2 = (q.2 - settle a q.2) / n := by
          simp only [hτ]; push_cast; ring
        have hle : |q.2 - settle a q.2| ≤ b - a + 1 :=
          abs_le.2 ⟨by linarith [hsI.2, ht], by linarith [hsI.1, show q.2 ≤ b from hq.2]⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, e, max_eq_right (abs_nonneg _), abs_div,
          abs_of_pos hn0, div_lt_iff₀ hn0]
        refine hle.trans_lt ?_
        rw [div_lt_iff₀ hδ] at hn
        linarith
      have h1 := hδ' _ (hmem (k + 1) hk) _ (hmem k (by omega)) hd
      rw [dist_eq_norm] at h1
      calc _ ≤ 1 / (|C| + 1) * (|C| + 1) := by
            gcongr
            exact ((hC _ (hmem k (by omega))).trans (le_abs_self C)).trans (by linarith)
        _ < 2 := by rw [div_mul_cancel₀ _ (by positivity)]; norm_num
  -- the products
  set Φ : ℕ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k q => Nat.rec
    (Ring.inverse (r.frameInChart x (q.1, settle a q.2)))
    (fun j P =>
      turn (frameStructure r (q.1, τ (j + 1) q.2)) (frameStructure r (q.1, τ j q.2)) * P) k
    with hΦdef
  have hΦ : ∀ k, k ≤ n → ContDiffOn ℝ ∞ (Φ k) D ∧ ∀ q ∈ D, IsUnit (Φ k q) ∧
      frameStructure r (q.1, τ k q.2) * Φ k q = Φ k q * Gauge.mulI d ∧
      (q.2 ≤ a - 1 → Φ k q = Ring.inverse (r.frameInChart x q)) := by
    intro k hk
    induction k with
    | zero =>
      have hst : ∀ q ∈ D, (q.1, settle a q.2) ∈ HeegaardFloer.strip := fun q hq =>
        ⟨hq.1.1, mem_univ _⟩
      have hsrc : ∀ q ∈ D, r.map (q.1, settle a q.2) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source :=
        fun q hq => hx _ (hst q hq) (settle_le a q.2)
      refine ⟨contDiffOn_inverse (fun q hq => ?_) fun q hq =>
        frameInChart_inverse (hr.2.1 _ (hst q hq)) (hsrc q hq), fun q hq => ⟨?_, ?_, fun ht => ?_⟩⟩
      · exact (contDiffWithinAt_frameInChart hr (hst q hq) (hsrc q hq)).1.comp q
          (contDiff_fst.prodMk ((contDiff_settle a).comp contDiff_snd)).contDiffAt.contDiffWithinAt
          hst
      · exact (frameInChart_inverse (hr.2.1 _ (hst q hq)) (hsrc q hq)).ringInverse
      · show frameStructure r (q.1, τ 0 q.2) * Ring.inverse (r.frameInChart x (q.1, settle a q.2)) =
          Ring.inverse (r.frameInChart x (q.1, settle a q.2)) * Gauge.mulI d
        rw [hτ0]
        simpa using frameStructure_mul_inverse hr (hst q hq) (hsrc q hq) (Commute.one_left _)
      · show Ring.inverse (r.frameInChart x (q.1, settle a q.2)) = _
        rw [settle_of_le ht]
    | succ k ih =>
      obtain ⟨hs, hp⟩ := ih (by omega)
      have hjs : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => frameStructure r (q.1, τ j q.2)) D :=
        fun j => (contDiffOn_frameStructure hr).comp
          (contDiff_fst.prodMk ((hτs j).comp contDiff_snd)).contDiffOn
          fun q hq => ⟨hq.1.1, mem_univ _⟩
      have hst : ∀ j, ∀ q ∈ D, (q.1, τ j q.2) ∈ HeegaardFloer.strip := fun j q hq =>
        ⟨hq.1.1, mem_univ _⟩
      refine ⟨((contDiffOn_const (c := (1 / 2 : ℝ))).smul
        (contDiffOn_const.sub ((hjs (k + 1)).clm_comp (hjs k)))).clm_comp hs, fun q hq => ?_⟩
      obtain ⟨hu, hi, hl⟩ := hp q hq
      have hsq := frameStructure_mul_self hr (hst k q hq)
      refine ⟨(isUnit_turn hsq (hstep k hk q hq)).mul hu, ?_, fun ht => ?_⟩
      · show frameStructure r (q.1, τ (k + 1) q.2) * (turn _ _ * Φ k q) = turn _ _ * Φ k q * _
        rw [← mul_assoc, mul_turn (frameStructure_mul_self hr (hst _ q hq)) hsq, mul_assoc, hi,
          mul_assoc]
      · show turn _ _ * Φ k q = _
        rw [hl ht, hτl _ _ ht, hτl _ _ ht]
        have := frameStructure_mul_self hr hq.1
        simp only [turn, Prod.mk.eta, this]
        rw [show (1 / 2 : ℝ) • ((1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - -1) = 1 by module, one_mul]
  obtain ⟨hΦs, hΦp⟩ := hΦ n le_rfl
  have hΦi : ∀ q ∈ D, frameStructure r q * Φ n q = Φ n q * Gauge.mulI d := fun q hq => by
    have := (hΦp q hq).2.1
    rwa [hτn] at this
  -- settling at the right end
  set lam : ℝ → ℝ := fun t => Real.smoothTransition (t - (T₁ + 1)) with hlam
  set g : ℝ × ℝ → ℝ × ℝ := fun q => ((1 - lam q.2) * q.1, settle b q.2) with hg
  have hlams : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hgs : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub (hlams.comp contDiff_snd)).mul contDiff_fst).prodMk
      ((contDiff_settle b).comp contDiff_snd)
  set E : Set (ℝ × ℝ) := HeegaardFloer.strip ∩ {q | T₁ ≤ q.2} with hE
  have hgD : ∀ q ∈ E, g q ∈ D ∧ T₁ ≤ (g q).2 := fun q hq => by
    have h0 := Real.smoothTransition.nonneg (q.2 - (T₁ + 1))
    have h1 := Real.smoothTransition.le_one (q.2 - (T₁ + 1))
    refine ⟨⟨⟨⟨?_, ?_⟩, mem_univ _⟩, settle_le b q.2⟩,
      (le_min (by linarith) hq.2).trans (min_le_settle b q.2)⟩ <;>
      simp only [hg, hlam] <;> nlinarith [hq.1.1.1, hq.1.1.2]
  set Cy : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => r.frameInChart y q * Φ n q with hCy
  set Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    Ring.inverse (r.frameInChart y q) * Cy (g q) with hΨ
  have hEy : ∀ q ∈ E, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) y).source := fun q hq =>
    hy q hq.1 hq.2
  have hCu : ∀ q ∈ E, q ∈ D → IsUnit (Cy q) ∧ Commute (Cy q) (Gauge.mulI d) := fun q hq hqD =>
    ⟨(frameInChart_inverse (hr.2.1 q hq.1) (hEy q hq)).mul (hΦp q hqD).1,
      commute_frameInChart_mul hr hq.1 (hEy q hq) (hΦi q hqD)⟩
  have hfs : ContDiffOn ℝ ∞ (r.frameInChart y) E := fun q hq =>
    (contDiffWithinAt_frameInChart hr hq.1 (hEy q hq)).1.mono inter_subset_left
  have hΨs : ContDiffOn ℝ ∞ Ψ E := by
    refine (contDiffOn_inverse hfs fun q hq =>
      frameInChart_inverse (hr.2.1 q hq.1) (hEy q hq)).clm_comp ?_
    exact ((hfs.mono inter_subset_left).clm_comp (hΦs.mono inter_subset_right) :
      ContDiffOn ℝ ∞ Cy (E ∩ D)).comp hgs.contDiffOn
        fun q hq => ⟨⟨(hgD q hq).1.1, (hgD q hq).2⟩, (hgD q hq).1⟩
  have hΨΦ : ∀ q ∈ E, q.2 ≤ T₁ + 1 → Ψ q = Φ n q := fun q hq ht => by
    have e : g q = q := by
      simp [hg, hlam, Real.smoothTransition.zero_of_nonpos (show q.2 - (T₁ + 1) ≤ 0 by linarith),
        settle_of_le (show q.2 ≤ b - 1 by linarith)]
    simp only [hΨ, hCy, e]
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 q hq.1) (hEy q hq)),
      one_mul]
  set Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if q.2 ≤ T₁ + 1 / 2 then Φ n q else Ψ q with hΘ
  have hc0 : ((0, b) : ℝ × ℝ) ∈ E ∧ ((0, b) : ℝ × ℝ) ∈ D :=
    ⟨⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, show T₁ ≤ b by linarith⟩,
      ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, le_refl b⟩⟩
  refine ⟨Θ, Cy (0, b), b, fun q hq => ?_, fun q hq => ?_, (hCu _ hc0.1 hc0.2).1,
    (hCu _ hc0.1 hc0.2).2, fun q hq ht => ⟨hx q hq (by linarith), ?_⟩,
    fun q hq ht => ⟨hy q hq (by linarith), ?_⟩⟩
  · rcases lt_or_ge q.2 (T₁ + 1) with ht | ht
    · have hev : Θ =ᶠ[𝓝[HeegaardFloer.strip] q] Φ n := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds ht)] with u hu hut
        by_cases h : u.2 ≤ T₁ + 1 / 2
        · simp only [hΘ, if_pos h]
        · simp only [hΘ, if_neg h]
          exact hΨΦ u ⟨hu, show T₁ ≤ u.2 by linarith [not_le.1 h]⟩ (le_of_lt hut)
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.eq_of_nhdsWithin hq)
      refine (hΦs q ⟨hq, show q.2 ≤ b by linarith⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (Filter.mem_of_superset ((isOpen_lt continuous_snd continuous_const).mem_nhds ht)
          fun u (hu : u.2 < T₁ + 1) => show u.2 ≤ b by linarith))
    · have hev : Θ =ᶠ[𝓝[HeegaardFloer.strip] q] Ψ := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show T₁ + 1 / 2 < q.2 by linarith))] with u hu
        simp only [hΘ, if_neg (not_le.2 (show T₁ + 1 / 2 < u.2 from hu))]
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.eq_of_nhdsWithin hq)
      refine (hΨs q ⟨hq, show T₁ ≤ q.2 by linarith⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show T₁ < q.2 by linarith)) fun u (hu : T₁ < u.2) => hu.le))
  · by_cases ht : q.2 ≤ T₁ + 1 / 2
    · have hqD : q ∈ D := ⟨hq, show q.2 ≤ b by linarith⟩
      simp only [hΘ, if_pos ht]
      exact ⟨(hΦp q hqD).1, hΦi q hqD⟩
    · have hqE : q ∈ E := ⟨hq, show T₁ ≤ q.2 by linarith⟩
      obtain ⟨hgu, hgc⟩ := hCu (g q) ⟨(hgD q hqE).1.1, (hgD q hqE).2⟩ (hgD q hqE).1
      simp only [hΘ, if_neg ht, hΨ]
      exact ⟨((frameInChart_inverse (hr.2.1 q hq) (hEy q hqE)).ringInverse).mul hgu,
        frameStructure_mul_inverse hr hq (hEy q hqE) hgc⟩
  · simp only [hΘ, if_pos (show q.2 ≤ T₁ + 1 / 2 by linarith)]
    exact (hΦp q ⟨hq, show q.2 ≤ b by linarith⟩).2.2 (by linarith)
  · have e : g q = (0, b) := by
      simp [hg, hlam, Real.smoothTransition.one_of_one_le (show 1 ≤ q.2 - (T₁ + 1) by linarith),
        settle_of_ge ht]
    simp only [hΘ, if_neg (not_le.2 (show T₁ + 1 / 2 < q.2 by linarith)), hΨ, e]

end FloerAnalysis.Orientation
