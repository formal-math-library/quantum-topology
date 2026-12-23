/-
A complex linear field on the triangle with given edges and rotations at the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fold
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Filling the triangle

Near the middle corner, in its coordinates, the paths on the two edges are joined by convex
combinations and a rotation.  The corrected paths form one smooth path along the edge `s = 0`,
which bounds with the other edge a field on the strip.

## Main results

* `FarFloer.Signs.exists_triangle_fill`: the field.
-/

open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate halfPlanePoint)
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Signs

/-- The middle corner reads the edge after the origin at `σ = 0`, before it at `σ = 1`. -/
theorem cornerCoordinate_edge {t : ℝ} :
    (0 < t → (cornerCoordinate (0, t)).1 = 0) ∧ (t < 0 → (cornerCoordinate (0, t)).1 = 1) := by
  have h0 : halfPlanePoint (0, t) = ((Real.exp (-(Real.pi * t)) : ℝ) : ℂ) := by
    rw [ContactIndependence.halfPlanePoint, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (Real.pi : ℂ) * t * Complex.I_mul_I
  set w := Real.exp (-(Real.pi * t))
  have e : (cornerCoordinate (0, t)).1 =
      Complex.arg (((1 + w) / (1 - w) : ℝ) : ℂ) / Real.pi := by
    rw [cornerCoordinate, fst_equivRealProd_log, h0]
    push_cast
    rfl
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have hw : w < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos ht))
    rw [e, Complex.arg_ofReal_of_nonneg (div_nonneg (by positivity) (sub_nonneg.2 hw.le)), zero_div]
  · have hw : 1 < w := Real.one_lt_exp_iff.2 (neg_pos.2 (mul_neg_of_pos_of_neg Real.pi_pos ht))
    rw [e, Complex.arg_ofReal_of_neg (div_neg_of_pos_of_neg
        (add_pos zero_lt_one (zero_le_one.trans_lt hw)) (sub_neg.2 hw)),
      div_self Real.pi_ne_zero]

/-- Points of the edge `s = 0` other than the origin lie in the triangle left of the middle. -/
theorem edge_mem_triangleStrip {t : ℝ} (ht : t ≠ 0) :
    ((0, t) : ℝ × ℝ) ∈ triangleStrip ∧ ((0, t) : ℝ × ℝ).1 < 1 / 2 :=
  ⟨⟨⟨by simp, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h) :)⟩, by norm_num⟩

variable {d : ℕ}

/-- Small perturbations of an invertible map are invertible. -/
theorem exists_isUnit_of_near {α : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hα : IsUnit α) :
    ∃ η > 0, ∀ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ‖A - α‖ ≤ η → IsUnit A := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 Units.isOpen α hα
  exact ⟨ε / 2, half_pos hε, fun A hA => h (mem_ball_iff_norm.2 (hA.trans_lt (half_lt_self hε)))⟩

/-- A rotation by a fraction of the speeds is the rotation at that time. -/
theorem endRotation_smul_speed (σ : ℝ) (θ : Fin d → ℝ) :
    FloerAnalysis.TR.endRotation (σ • θ) 1 = FloerAnalysis.TR.endRotation θ σ := by
  ext w j
  simp [mul_left_comm, mul_comm]

/-- A rotation by no speed is the identity. -/
theorem endRotation_zero_left (s : ℝ) :
    FloerAnalysis.TR.endRotation (0 : Fin d → ℝ) s = 1 := by
  ext w j
  simp

/-- **The middle corner.** Paths `a` and `b` along the edge `s = 0` with limits at the middle
corner differing by a rotation are a path `ã` along the whole edge, constant near the origin,
times a field `M` on the triangle that is `1` away from the origin and is the rotation at the
corner. -/
theorem exists_corner_patch {a b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {αy : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θy : Fin d → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Iio 0)) (hb : ContDiffOn ℝ ∞ b (Ioi 0))
    (hau : ∀ t < 0, IsUnit (a t) ∧ Commute (a t) (FloerAnalysis.Gauge.mulI d))
    (hbu : ∀ t, 0 < t → IsUnit (b t) ∧ Commute (b t) (FloerAnalysis.Gauge.mulI d))
    (hby : EndLimit (fun q => b (cornerPoint (0, q.2)).2) (fun _ => αy) (-1))
    (hay : EndLimit (fun q => a (cornerPoint (1, q.2)).2)
      (fun _ => αy * FloerAnalysis.TR.endRotation θy 1) (-1))
    (hαy : IsUnit αy ∧ Commute αy (FloerAnalysis.Gauge.mulI d)) :
    ∃ (ã : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ ContDiff ℝ ∞ ã ∧
      (∀ t, IsUnit (ã t) ∧ Commute (ã t) (FloerAnalysis.Gauge.mulI d)) ∧
      (∀ t, |t| < ε → ã t = αy) ∧
      (∀ t, 1 / 4 ≤ |t| → (t < 0 → ã t = a t) ∧ (0 < t → ã t = b t)) ∧
      ContDiffOn ℝ ∞ M triangleStrip ∧
      (∀ p ∈ triangleStrip, IsUnit (M p) ∧ Commute (M p) (FloerAnalysis.Gauge.mulI d)) ∧
      (∀ p ∈ triangleStrip, 1 / 4 < p.1 ∨ 1 / 4 ≤ |p.2| → M p = 1) ∧
      (∀ t, (t < 0 → ã t * M (0, t) = a t) ∧ (0 < t → ã t * M (0, t) = b t)) ∧
      EndLimit (fun q => αy * M (cornerPoint q))
        (fun s => αy * FloerAnalysis.TR.endRotation θy s) (-1) ∧
      ∀ R, (∀ τ ≤ -R, b (cornerPoint (0, τ)).2 = αy ∧
          a (cornerPoint (1, τ)).2 = αy * FloerAnalysis.TR.endRotation θy 1) →
        ∃ R', ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ≤ -R' →
          αy * M (cornerPoint (s, t)) = αy * FloerAnalysis.TR.endRotation θy s := by
  have z0 : ∀ x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (0 : ℝ) • x = 0 :=
    fun x => zero_smul ℝ x
  set rot : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u =>
    FloerAnalysis.TR.endRotation (u • θy) 1 with hrot
  have hrots : ContDiff ℝ ∞ rot := contDiff_endRotation'
    (contDiff_id.smul contDiff_const) contDiff_const
  have hrotu : ∀ u, IsUnit (rot u) ∧ Commute (rot u) (FloerAnalysis.Gauge.mulI d) := fun u =>
    ⟨isUnit_endRotation _ _, commute_endRotation _ _⟩
  have hrot0 : rot 0 = 1 := by simp [hrot, endRotation_zero_left]
  have hrota : ∀ u u', rot u * rot u' = rot (u + u') := fun u u' => by
    simp [hrot, ← endRotation_add, add_smul]
  -- the paths at the middle corner, near `αy`
  set ν₀ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => b (cornerPoint (0, τ)).2 with hν₀
  set ν₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => a (cornerPoint (1, τ)).2 * rot (-1)
    with hν₁
  have hν₀l : EndLimit (fun q => ν₀ q.2) (fun _ => αy) (-1) := hby
  have hν₁l : EndLimit (fun q => ν₁ q.2) (fun _ => αy) (-1) :=
    (hay.mul (EndLimit.const (rot (-1)) (-1))).congr_limit fun s _ => by
      have e : FloerAnalysis.TR.endRotation θy 1 = rot 1 := by simp [hrot]
      rw [e, mul_assoc, hrota, show (1 : ℝ) + -1 = 0 by ring, hrot0, mul_one]
  obtain ⟨η, hη, hηu⟩ := exists_isUnit_of_near hαy.1
  obtain ⟨T₀, hT₀⟩ := hν₀l.exists_norm_sub_le hη
  obtain ⟨T₁, hT₁⟩ := hν₁l.exists_norm_sub_le hη
  obtain ⟨Rq, hRq⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt
    (show (0 : ℝ) < 1 / 4 by norm_num)
  set R₀ := max (max T₀ T₁) (max Rq 1) with hR₀
  have hR₀1 : 1 ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hnear : ∀ τ ≤ -R₀, ‖ν₀ τ - αy‖ ≤ η ∧ ‖ν₁ τ - αy‖ ≤ η ∧
      ∀ σ, ‖cornerPoint (σ, τ)‖ < 1 / 4 := fun τ hτ => by
    refine ⟨hT₀ (0, τ) ⟨by simp, mem_univ _⟩ ?_, hT₁ (0, τ) ⟨by simp, mem_univ _⟩ ?_,
      fun σ => hRq _ ?_⟩
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [le_max_left T₀ T₁, le_max_left (max T₀ T₁) (max Rq 1)]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [le_max_right T₀ T₁, le_max_left (max T₀ T₁) (max Rq 1)]
    · show τ ≤ -Rq
      linarith [le_max_left Rq 1, le_max_right (max T₀ T₁) (max Rq 1)]
  set μ : ℝ → ℝ := fun τ => Real.smoothTransition (-τ - (R₀ + 1)) with hμ
  have hμs : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)
  have hμ0 : ∀ τ, -(R₀ + 1) ≤ τ → μ τ = 0 := fun τ h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hμ1 : ∀ τ, τ ≤ -(R₀ + 2) → μ τ = 1 := fun τ h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    ν₀ q.2 + q.1 • (ν₁ q.2 - ν₀ q.2) with hN
  set Nt : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    αy + (1 - μ q.2) • (N q - αy) with hNt
  have hνs : ∀ (f : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (S : Set ℝ) (σ : ℝ),
      ContDiffOn ℝ ∞ f S → (∀ τ < 0, (cornerPoint (σ, τ)).2 ∈ S) →
      ContDiffOn ℝ ∞ (fun τ => f (cornerPoint (σ, τ)).2) (Iio 0) := fun f S σ hf hS =>
    hf.comp (contDiff_snd.comp_contDiffOn (contDiffOn_cornerPoint.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun τ hτ => hτ)) fun τ hτ => hS τ hτ
  have hν₀s : ContDiffOn ℝ ∞ ν₀ (Iio 0) := hνs b _ 0 hb fun τ hτ => (cornerPoint_edge hτ).1.2
  have hν₁s : ContDiffOn ℝ ∞ ν₁ (Iio 0) :=
    (hνs a _ 1 ha fun τ hτ => (cornerPoint_edge hτ).2.2).clm_comp contDiffOn_const
  have hν₀c : ∀ τ < 0, IsUnit (ν₀ τ) ∧ Commute (ν₀ τ) (FloerAnalysis.Gauge.mulI d) :=
    fun τ hτ => hbu _ (cornerPoint_edge hτ).1.2
  have hν₁c : ∀ τ < 0, IsUnit (ν₁ τ) ∧ Commute (ν₁ τ) (FloerAnalysis.Gauge.mulI d) :=
    fun τ hτ => ⟨(hau _ (cornerPoint_edge hτ).2.2).1.mul (hrotu _).1,
      (hau _ (cornerPoint_edge hτ).2.2).2.mul_left (hrotu _).2⟩
  set Q : Set (ℝ × ℝ) := strip ∩ {q | q.2 < -R₀} with hQ
  have hQ0 : ∀ q ∈ Q, q.2 < 0 := fun q hq => by
    have : q.2 < -R₀ := hq.2
    linarith
  have hNs : ContDiffOn ℝ ∞ N {q | q.2 < 0} := by
    have e0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ν₀ q.2) {q | q.2 < 0} :=
      hν₀s.comp contDiff_snd.contDiffOn fun q hq => hq
    exact e0.add (contDiff_fst.contDiffOn.smul
      ((hν₁s.comp contDiff_snd.contDiffOn fun q hq => hq).sub e0))
  have hNts : ContDiffOn ℝ ∞ Nt {q | q.2 < 0} := contDiffOn_const.add
    ((contDiff_const.sub (hμs.comp contDiff_snd)).contDiffOn.smul (hNs.sub contDiffOn_const))
  have hNn : ∀ q ∈ Q, ‖N q - αy‖ ≤ η ∧ ‖Nt q - αy‖ ≤ η := fun q hq => by
    obtain ⟨h0, h1, -⟩ := hnear q.2 hq.2.le
    have hq1 := hq.1.1
    have h : ‖N q - αy‖ ≤ η := by
      have e : N q - αy = (1 - q.1) • (ν₀ q.2 - αy) + q.1 • (ν₁ q.2 - αy) := by
        simp only [hN]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hq1.2),
        Real.norm_of_nonneg hq1.1]
      nlinarith [hq1.1, hq1.2, norm_nonneg (ν₀ q.2 - αy), norm_nonneg (ν₁ q.2 - αy)]
    refine ⟨h, ?_⟩
    have m0 : 0 ≤ μ q.2 := Real.smoothTransition.nonneg _
    have m1 : μ q.2 ≤ 1 := Real.smoothTransition.le_one _
    simp only [hNt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 m1)]
    nlinarith [norm_nonneg (N q - αy)]
  have hNc : ∀ q ∈ Q, Commute (N q) (FloerAnalysis.Gauge.mulI d) ∧
      Commute (Nt q) (FloerAnalysis.Gauge.mulI d) := fun q hq => by
    have h : Commute (N q) (FloerAnalysis.Gauge.mulI d) := (hν₀c _ (hQ0 q hq)).2.add_left
      (commute_smul ((hν₁c _ (hQ0 q hq)).2.sub_left (hν₀c _ (hQ0 q hq)).2) _)
    exact ⟨h, hαy.2.add_left (commute_smul (h.sub_left hαy.2) _)⟩
  -- the corrected path along the edge `s = 0`
  set τe : ℝ → ℝ := fun t => (cornerCoordinate (0, t)).2 with hτe
  have hτes : ContDiffOn ℝ ∞ τe {t | t ≠ 0} := contDiff_snd.comp_contDiffOn
    (contDiffOn_cornerCoordinate.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun t ht => edge_mem_triangleStrip ht)
  have hτeneg : ∀ t, t ≠ 0 → τe t < 0 := fun t ht =>
    (cornerCoordinate_mem (edge_mem_triangleStrip ht).1 (edge_mem_triangleStrip ht).2).2
  have hback : ∀ t, t ≠ 0 → cornerPoint (cornerCoordinate (0, t)) = (0, t) := fun t ht =>
    cornerPoint_cornerCoordinate (edge_mem_triangleStrip ht).1 (edge_mem_triangleStrip ht).2
  have hνb : ∀ t, 0 < t → ν₀ (τe t) = b t := fun t ht => by
    have e : ((0, τe t) : ℝ × ℝ) = cornerCoordinate (0, t) :=
      Prod.ext (cornerCoordinate_edge.1 ht).symm rfl
    show b (cornerPoint (0, τe t)).2 = b t
    rw [e, hback t ht.ne']
  have hνa : ∀ t, t < 0 → ν₁ (τe t) = a t * rot (-1) := fun t ht => by
    have e : ((1, τe t) : ℝ × ℝ) = cornerCoordinate (0, t) :=
      Prod.ext (cornerCoordinate_edge.2 ht).symm rfl
    show a (cornerPoint (1, τe t)).2 * rot (-1) = a t * rot (-1)
    rw [e, hback t ht.ne]
  set ã : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t =>
    if 0 < t then Nt (0, τe t)
    else if t < 0 then Nt (1, τe t) * rot (1 - μ (τe t)) else αy with hã
  obtain ⟨ε, hε, hε2, hετ⟩ := exists_cornerCoordinate_lt (R₀ + 2)
  have hτsmall : ∀ t, t ≠ 0 → |t| < ε → μ (τe t) = 1 := fun t ht h => hμ1 _ (le_of_lt (by
    refine hετ (0, t) (edge_mem_triangleStrip ht).1 ?_
    simpa [Prod.norm_def] using h))
  have hã0 : ∀ t, |t| < ε → ã t = αy := fun t ht => by
    rcases lt_trichotomy t 0 with h | h | h
    · simp [hã, hNt, h, not_lt.2 h.le, hτsmall t h.ne ht, hrot0, z0]
    · simp [hã, h]
    · simp [hã, hNt, h, hτsmall t h.ne' ht, z0]
  have hãedge : ∀ t, t ≠ 0 → -(R₀ + 1) ≤ τe t →
      (t < 0 → ã t = a t) ∧ (0 < t → ã t = b t) := fun t _ h => by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simp only [hã, if_neg (not_lt.2 h'.le), if_pos h', hNt, hN, hμ0 _ h, sub_zero, one_smul,
        add_sub_cancel, hνa t h']
      rw [mul_assoc, hrota, neg_add_cancel, hrot0, mul_one]
    · simp [hã, h', hNt, hN, hμ0 _ h, hνb t h', z0]
  have hãbig : ∀ t, 1 / 4 ≤ |t| → (t < 0 → ã t = a t) ∧ (0 < t → ã t = b t) := fun t ht => by
    have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    refine hãedge t ht0 ?_
    by_contra hc
    have := (hnear (τe t) (by linarith [not_le.1 hc])).2.2 (cornerCoordinate (0, t)).1
    rw [show ((cornerCoordinate (0, t)).1, τe t) = cornerCoordinate (0, t) from rfl,
      hback t ht0] at this
    linarith [norm_snd_le ((0 : ℝ), t), show |t| = ‖((0 : ℝ), t).2‖ from rfl]
  have hãs : ContDiff ℝ ∞ ã := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_trichotomy t 0 with h | h | h
    · have hm : MapsTo (fun t => ((1 : ℝ), τe t)) (Iio 0) {q : ℝ × ℝ | q.2 < 0} :=
        fun u hu => hτeneg u (ne_of_lt hu)
      have hτ' : ContDiffOn ℝ ∞ τe (Iio 0) := hτes.mono fun u hu => ne_of_lt hu
      have e : ContDiffOn ℝ ∞ (fun u => Nt (1, τe u) * rot (1 - μ (τe u))) (Iio 0) :=
        (hNts.comp (contDiffOn_const.prodMk hτ') hm).clm_comp
          (hrots.comp_contDiffOn (contDiffOn_const.sub (hμs.comp_contDiffOn hτ')))
      refine (e.contDiffAt (Iio_mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      have hu0 : u < 0 := hu
      simp only [hã, if_neg (not_lt.2 hu0.le), if_pos hu0]
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => αy) ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |t| < ε by rw [h, abs_zero]; exact hε)] with u hu
      exact hã0 u hu
    · have hm : MapsTo (fun t => ((0 : ℝ), τe t)) (Ioi 0) {q : ℝ × ℝ | q.2 < 0} :=
        fun u hu => hτeneg u (ne_of_gt hu)
      have e : ContDiffOn ℝ ∞ (fun u => Nt (0, τe u)) (Ioi 0) :=
        hNts.comp (contDiffOn_const.prodMk (hτes.mono fun u hu => ne_of_gt hu)) hm
      refine (e.contDiffAt (Ioi_mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp only [hã, if_pos (show 0 < u from hu)]
  have hãu : ∀ t, IsUnit (ã t) ∧ Commute (ã t) (FloerAnalysis.Gauge.mulI d) := fun t => by
    rcases eq_or_ne t 0 with h | h
    · simpa [hã, h] using hαy
    by_cases hτ : τe t < -R₀
    · rcases h.lt_or_gt with h' | h'
      · have hq : ((1 : ℝ), τe t) ∈ Q := ⟨⟨by simp, mem_univ _⟩, hτ⟩
        simp only [hã, if_neg (not_lt.2 h'.le), if_pos h']
        exact ⟨(hηu _ (hNn _ hq).2).mul (hrotu _).1, (hNc _ hq).2.mul_left (hrotu _).2⟩
      · have hq : ((0 : ℝ), τe t) ∈ Q := ⟨⟨by simp, mem_univ _⟩, hτ⟩
        simp only [hã, if_pos h']
        exact ⟨hηu _ (hNn _ hq).2, (hNc _ hq).2⟩
    · obtain ⟨e1, e2⟩ := hãedge t h (by linarith [not_lt.1 hτ])
      rcases h.lt_or_gt with h' | h'
      · rw [e1 h']; exact hau t h'
      · rw [e2 h']; exact hbu t h'
  -- the patch at the corner
  set P : Set (ℝ × ℝ) := {p | p.1 < 1 / 2 ∧ (cornerCoordinate p).2 < -R₀} with hP
  set F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    rot (-((1 - μ q.2) * q.1)) * (Ring.inverse (Nt q) * N q) * rot q.1 with hF
  set M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    open Classical in if p ∈ P then F (cornerCoordinate p) else 1 with hM
  have hPQ : ∀ p ∈ triangleStrip, p ∈ P → cornerCoordinate p ∈ Q := fun p hp hpP =>
    ⟨(cornerCoordinate_mem hp hpP.1).1, hpP.2⟩
  have hMone : ∀ p ∈ triangleStrip,
      (1 / 4 < p.1 ∨ 1 / 4 ≤ |p.2| ∨ -(R₀ + 1) < (cornerCoordinate p).2) → M p = 1 :=
    fun p hp h => by
    by_cases hpP : p ∈ P
    · have hq := hPQ p hp hpP
      have hμz : μ (cornerCoordinate p).2 = 0 := hμ0 _ (by
        rcases h with h | h | h
        · exfalso
          have := (hnear _ hpP.2.le).2.2 (cornerCoordinate p).1
          rw [Prod.mk.eta, cornerPoint_cornerCoordinate hp hpP.1] at this
          linarith [norm_fst_le p, le_abs_self p.1, show |p.1| = ‖p.1‖ from rfl]
        · exfalso
          have := (hnear _ hpP.2.le).2.2 (cornerCoordinate p).1
          rw [Prod.mk.eta, cornerPoint_cornerCoordinate hp hpP.1] at this
          linarith [norm_snd_le p, show |p.2| = ‖p.2‖ from rfl]
        · exact h.le)
      have e : Nt (cornerCoordinate p) = N (cornerCoordinate p) := by simp [hNt, hμz]
      simp only [hM, if_pos hpP, hF, hμz, e, sub_zero, one_mul]
      rw [Ring.inverse_mul_cancel _ (hηu _ (hNn _ hq).1), mul_one, hrota, neg_add_cancel, hrot0]
    · simp only [hM, if_neg hpP]
  have hFs : ContDiffOn ℝ ∞ F Q := by
    have hμq : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => μ q.2) Q := (hμs.comp contDiff_snd).contDiffOn
    have hsub : Q ⊆ {q | q.2 < 0} := hQ0
    exact ((hrots.comp_contDiffOn ((contDiffOn_const.sub hμq).mul
      contDiff_fst.contDiffOn).neg).clm_comp
      ((contDiffOn_inverse (hNts.mono hsub) fun q hq => hηu _ (hNn q hq).2).clm_comp
        (hNs.mono hsub))).clm_comp (hrots.comp contDiff_fst).contDiffOn
  have hopen : ∀ p ∈ triangleStrip, p.1 < 1 / 2 →
      ContinuousWithinAt (fun u => (cornerCoordinate u).2) triangleStrip p := fun p hp hs => by
    refine ((continuous_snd.comp_continuousOn contDiffOn_cornerCoordinate.continuousOn)
      p ⟨hp, hs⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hs)))
  have hMs : ContDiffOn ℝ ∞ M triangleStrip := fun p hp => by
    by_cases hpP : p ∈ P
    · have hs : {u : ℝ × ℝ | u.1 < 1 / 2} ∈ 𝓝[triangleStrip] p :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hpP.1)
      have hnh : triangleStrip ∩ P ∈ 𝓝[triangleStrip] p := by
        filter_upwards [self_mem_nhdsWithin, hs,
          (hopen p hp hpP.1).preimage_mem_nhdsWithin (Iio_mem_nhds hpP.2)] with u hu hu1 hu2
        exact ⟨hu, hu1, hu2⟩
      have hPs : ContDiffOn ℝ ∞ (fun u => F (cornerCoordinate u)) (triangleStrip ∩ P) :=
        hFs.comp (contDiffOn_cornerCoordinate.mono fun u hu => ⟨hu.1, hu.2.1⟩)
          fun u hu => hPQ u hu.1 hu.2
      refine ((hPs p ⟨hp, hpP⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq ?_
        (by simp only [hM, if_pos hpP])
      filter_upwards [hnh] with u hu
      simp only [hM, if_pos hu.2]
    · refine contDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => (1 : _ →L[ℝ] _)) ?_
        (by simp only [hM, if_neg hpP])
      by_cases hs : p.1 < 1 / 2
      · have hτ : -(R₀ + 1) < (cornerCoordinate p).2 := by
          have : ¬ (cornerCoordinate p).2 < -R₀ := fun h => hpP ⟨hs, h⟩
          linarith [not_lt.1 this]
        filter_upwards [self_mem_nhdsWithin,
          (hopen p hp hs).preimage_mem_nhdsWithin (Ioi_mem_nhds hτ)] with u hu hu'
        exact hMone u hu (Or.inr (Or.inr hu'))
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show 1 / 4 < p.1 by linarith [not_lt.1 hs]))] with u hu hu'
        exact hMone u hu (Or.inl hu')
  have hMu : ∀ p ∈ triangleStrip,
      IsUnit (M p) ∧ Commute (M p) (FloerAnalysis.Gauge.mulI d) := fun p hp => by
    by_cases hpP : p ∈ P
    · have hq := hPQ p hp hpP
      have hu := hηu _ (hNn _ hq).2
      simp only [hM, if_pos hpP, hF]
      exact ⟨((hrotu _).1.mul (hu.ringInverse.mul (hηu _ (hNn _ hq).1))).mul (hrotu _).1,
        ((hrotu _).2.mul_left ((commute_inverse (hNc _ hq).2 hu).mul_left (hNc _ hq).1)).mul_left
          (hrotu _).2⟩
    · simp only [hM, if_neg hpP]
      exact ⟨isUnit_one, Commute.one_left _⟩
  have hMc : ∀ q ∈ strip, q.2 ≤ -(R₀ + 2) →
      αy * M (cornerPoint q) = N q * rot q.1 := fun q hq hτ => by
    have hτ0 : q.2 < 0 := by linarith
    obtain ⟨hp, hs⟩ := cornerPoint_mem hq hτ0
    have e := ContactIndependence.cornerCoordinate_cornerPoint hτ0 hq.1
    have hpP : cornerPoint q ∈ P := ⟨hs, by rw [e]; linarith⟩
    have hμq : μ q.2 = 1 := hμ1 _ hτ
    have hNtq : Nt q = αy := by simp [hNt, hμq, z0]
    simp only [hM, if_pos hpP, hF, e, hμq, hNtq, sub_self, zero_mul, neg_zero, hrot0, one_mul]
    rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hαy.1, one_mul]
  have hNl : EndLimit N (fun _ => αy) (-1) :=
    (((EndLimit.of_fst (l := fun s : ℝ => s) contDiffOn_id (-1)).prodMk
      (hν₀l.prodMk hν₁l)).comp_contDiff
      (Φ := fun u : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        u.2.1 + u.1 • (u.2.2 - u.2.1))
      (contDiff_snd.fst.add (contDiff_fst.smul (contDiff_snd.snd.sub contDiff_snd.fst)))
        ).congr_limit fun s _ => by simp
  refine ⟨ã, M, ε, hε, hε2.le, hãs, hãu, hã0, hãbig, hMs, hMu, fun p hp h => hMone p hp
    (h.imp_right Or.inl), fun t => ⟨fun ht => ?_, fun ht => ?_⟩, ?_, fun R hRy => ?_⟩
  · obtain ⟨hp, hs⟩ := edge_mem_triangleStrip ht.ne
    by_cases hpP : ((0, t) : ℝ × ℝ) ∈ P
    · have e : cornerCoordinate (0, t) = ((1 : ℝ), τe t) :=
        Prod.ext (cornerCoordinate_edge.2 ht) rfl
      have hq := e ▸ hPQ _ hp hpP
      simp only [hM, if_pos hpP, hF, e, mul_one, hã, if_neg (not_lt.2 ht.le), if_pos ht]
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (rot (-(1 - μ (τe t)))), hrota, add_neg_cancel,
        hrot0, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ (hηu _ (hNn _ hq).2), one_mul]
      simp only [hN, one_smul ℝ, add_sub_cancel, hνa t ht]
      rw [mul_assoc, hrota, neg_add_cancel, hrot0, mul_one]
    · have hτ : -(R₀ + 1) ≤ τe t := by
        have : ¬ (cornerCoordinate (0, t)).2 < -R₀ := fun h => hpP ⟨hs, h⟩
        linarith [not_lt.1 this]
      simp only [hM, if_neg hpP, mul_one]
      exact (hãedge t ht.ne hτ).1 ht
  · obtain ⟨hp, hs⟩ := edge_mem_triangleStrip ht.ne'
    by_cases hpP : ((0, t) : ℝ × ℝ) ∈ P
    · have e : cornerCoordinate (0, t) = ((0 : ℝ), τe t) :=
        Prod.ext (cornerCoordinate_edge.1 ht) rfl
      have hq := e ▸ hPQ _ hp hpP
      simp only [hM, if_pos hpP, hF, e, mul_zero, neg_zero, hrot0, one_mul, mul_one, hã, if_pos ht]
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (hηu _ (hNn _ hq).2), one_mul]
      simp [hN, hνb t ht, z0]
    · have hτ : -(R₀ + 1) ≤ τe t := by
        have : ¬ (cornerCoordinate (0, t)).2 < -R₀ := fun h => hpP ⟨hs, h⟩
        linarith [not_lt.1 this]
      simp only [hM, if_neg hpP, mul_one]
      exact (hãedge t ht.ne' hτ).2 ht
  · refine ((hNl.mul (EndLimit.of_fst hrots.contDiffOn (-1))).congr_limit fun s _ => ?_).congr
      (T₀ := R₀ + 2) fun q hq hT => ?_
    · rw [← endRotation_smul_speed]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      exact hMc q hq (by linarith)
  · refine ⟨max R (R₀ + 2), fun s t hs ht => ?_⟩
    obtain ⟨y0, y1⟩ := hRy t (ht.trans (neg_le_neg (le_max_left _ _)))
    rw [hMc (s, t) ⟨hs, mem_univ _⟩ (ht.trans (neg_le_neg (le_max_right _ _)))]
    have e0 : ν₀ t = αy := y0
    have e1 : ν₁ t = αy := by
      show a (cornerPoint (1, t)).2 * rot (-1) = αy
      rw [y1, show FloerAnalysis.TR.endRotation θy 1 = rot 1 by simp [hrot], mul_assoc, hrota,
        add_neg_cancel, hrot0, mul_one]
    simp only [hN, e0, e1, sub_self, smul_zero, add_zero, hrot, endRotation_smul_speed]

/-- **Filling the triangle.** Paths `a` and `b` along the edge `s = 0` before and after the origin
and `c` along `s = 1`, with limits at the three corners that differ by rotations, are the edges of
a field with these limits rotated, the speed at the right end shifted; it is constant in the time
of each end if the paths are. -/
theorem exists_triangle_fill {a b c : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {am cm bp cp αy : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θy θp : Fin d → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Iio 0)) (hb : ContDiffOn ℝ ∞ b (Ioi 0)) (hc : ContDiff ℝ ∞ c)
    (hau : ∀ t < 0, IsUnit (a t) ∧ Commute (a t) (FloerAnalysis.Gauge.mulI d))
    (hbu : ∀ t, 0 < t → IsUnit (b t) ∧ Commute (b t) (FloerAnalysis.Gauge.mulI d))
    (hcu : ∀ t, IsUnit (c t) ∧ Commute (c t) (FloerAnalysis.Gauge.mulI d))
    (ham : EndLimit (fun p => a p.2) (fun _ => am) (-1))
    (hcm : EndLimit (fun p => c p.2) (fun _ => cm) (-1))
    (hbp : EndLimit (fun p => b p.2) (fun _ => bp) 1)
    (hcp : EndLimit (fun p => c p.2) (fun _ => cp) 1)
    (hby : EndLimit (fun q => b (cornerPoint (0, q.2)).2) (fun _ => αy) (-1))
    (hay : EndLimit (fun q => a (cornerPoint (1, q.2)).2)
      (fun _ => αy * FloerAnalysis.TR.endRotation θy 1) (-1))
    (hamu : IsUnit am) (hbpu : IsUnit bp)
    (hαy : IsUnit αy ∧ Commute αy (FloerAnalysis.Gauge.mulI d))
    (hm : cm = am * FloerAnalysis.TR.endRotation θm 1)
    (hp : cp = bp * FloerAnalysis.TR.endRotation θp 1) :
    ∃ (k : ℤ) (W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ W triangleStrip ∧
      (∀ p ∈ triangleStrip, IsUnit (W p) ∧ Commute (W p) (FloerAnalysis.Gauge.mulI d)) ∧
      (∀ t, W (1, t) = c t ∧ (t < 0 → W (0, t) = a t) ∧ (0 < t → W (0, t) = b t)) ∧
      EndLimit W (fun s => am * FloerAnalysis.TR.endRotation θm s) (-1) ∧
      EndLimit W (fun s => bp * FloerAnalysis.TR.endRotation (shiftEnd k θp) s) 1 ∧
      EndLimit (fun q => W (cornerPoint q))
        (fun s => αy * FloerAnalysis.TR.endRotation θy s) (-1) ∧
      ∀ R, (∀ t, (t ≤ -R → a t = am ∧ c t = cm) ∧ (R ≤ t → b t = bp ∧ c t = cp)) →
        (∀ τ ≤ -R, b (cornerPoint (0, τ)).2 = αy ∧
          a (cornerPoint (1, τ)).2 = αy * FloerAnalysis.TR.endRotation θy 1) →
        ∃ R', ∀ s t, s ∈ Icc (0 : ℝ) 1 →
          (t ≤ -R' → W (s, t) = am * FloerAnalysis.TR.endRotation θm s ∧
            W (cornerPoint (s, t)) = αy * FloerAnalysis.TR.endRotation θy s) ∧
          (R' ≤ t → W (s, t) = bp * FloerAnalysis.TR.endRotation (shiftEnd k θp) s) := by
  obtain ⟨ã, M, ε, hε, hε2, hãs, hãu, hã0, hãbig, hMs, hMu, hMone, hedge, hMl, hMst⟩ :=
    exists_corner_patch ha hb hau hbu hby hay hαy
  -- the field on the strip
  have hãm : EndLimit (fun p => ã p.2) (fun _ => am) (-1) := ham.congr (T₀ := 1) fun p _ hpT => by
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hpT
    exact (hãbig p.2 (by rw [abs_of_nonpos (by linarith)]; exact le_trans (by norm_num) hpT)).1
        (by linarith)
  have hãp : EndLimit (fun p => ã p.2) (fun _ => bp) 1 := hbp.congr (T₀ := 1) fun p _ hpT => by
    simp only [Units.val_one, Int.cast_one, one_mul] at hpT
    exact (hãbig p.2 (by rw [abs_of_nonneg (by linarith)]; linarith)).2 (zero_lt_one.trans_le hpT)
  obtain ⟨k, W₀, hW₀s, hW₀u, hW₀e, hW₀l, hW₀r, hW₀st⟩ := exists_fill
    (a := fun p => ã p.2) (b := fun p => c p.2) (hãs.comp contDiff_snd) (hc.comp contDiff_snd)
    (fun _ => rfl) (fun _ => rfl) (fun p => hãu p.2) (fun p => hcu p.2) hãm hcm hãp hcp hamu
    hbpu hm hp
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  -- constant near the origin
  set lam : ℝ × ℝ → ℝ := fun p =>
    Real.smoothTransition ((4 * r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) / (3 * r ^ 2)) with hlam
  have hlams : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const _)
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (1 - lam p) • p with hg
  have hgs : ContDiff ℝ ∞ g := (contDiff_const.sub hlams).smul contDiff_id
  have hgid : ∀ p : ℝ × ℝ, 2 * r ≤ ‖p‖ → g p = p := fun p h => by
    have : lam p = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by
        rw [Prod.norm_def, le_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
        rcases h with h | h <;> nlinarith [sq_abs p.1, sq_abs p.2]) (by positivity))
    simp [hg, this]
  have hg0 : ∀ p : ℝ × ℝ, ‖p‖ ≤ r / 2 → g p = 0 := fun p h => by
    have : lam p = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by
        rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
        nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]))
    simp [hg, this]
  have hgm : ∀ p ∈ strip, g p ∈ strip := fun p hp => by
    have l0 : 0 ≤ lam p := Real.smoothTransition.nonneg _
    have l1 : lam p ≤ 1 := Real.smoothTransition.le_one _
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only [hg, Prod.smul_fst, smul_eq_mul] <;>
      nlinarith [hp.1.1, hp.1.2]
  have hW₁edge : ∀ t, W₀ (g (0, t)) = ã t := fun t => by
    have e : g (0, t) = (0, (1 - lam (0, t)) * t) := by simp [hg]
    rw [e, (hW₀e _).1]
    by_cases h : 2 * r ≤ |t|
    · have h2 := hgid (0, t) (by simpa [Prod.norm_def] using h)
      rw [e] at h2
      exact congrArg ã (congrArg Prod.snd h2 :)
    · show ã ((1 - lam (0, t)) * t) = ã t
      have l0 : 0 ≤ lam (0, t) := Real.smoothTransition.nonneg _
      have l1 : lam (0, t) ≤ 1 := Real.smoothTransition.le_one _
      rw [hã0 t (by linarith [not_le.1 h]), hã0 _ ?_]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 l1)]
      nlinarith [abs_nonneg t, not_le.1 h]
  set W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => W₀ (g p) * M p with hW
  have hWfar : ∀ p ∈ strip, 1 / 4 ≤ |p.2| → W p = W₀ p := fun p hp h => by
    have hne : p ∈ triangleStrip := ⟨hp, fun e => by
      rw [mem_singleton_iff.1 e, Prod.snd_zero, abs_zero] at h; exact h.not_gt (by norm_num)⟩
    have hn : 1 / 4 ≤ ‖p‖ := h.trans (norm_snd_le p)
    simp only [hW, hgid p (by simp only [hr]; linarith), hMone p hne (Or.inr h), mul_one]
  have hW0 : W₀ 0 = αy := ((hW₀e 0).1).trans (hã0 0 (by simpa using hε))
  obtain ⟨R₃, hR₃⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt
    (show (0 : ℝ) < r / 2 by positivity)
  have hWc : ∀ q : ℝ × ℝ, q.2 ≤ -R₃ → W (cornerPoint q) = αy * M (cornerPoint q) :=
    fun q hq => by simp only [hW, hg0 _ (hR₃ q hq).le, hW0]
  refine ⟨k, W, ?_, fun p hp => ?_, fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩, ?_, ?_, ?_,
    fun R hR hRy => ?_⟩
  · exact ((hW₀s.comp hgs.contDiffOn hgm).mono sdiff_subset).clm_comp hMs
  · exact ⟨(hW₀u _ (hgm p hp.1)).1.mul (hMu p hp).1,
      (hW₀u _ (hgm p hp.1)).2.mul_left (hMu p hp).2⟩
  · have h1 : ((1, t) : ℝ × ℝ) ∈ triangleStrip := ⟨⟨by simp, mem_univ _⟩, fun h => by
      simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩
    simp only [hW]
    rw [hMone _ h1 (Or.inl (by norm_num)), mul_one,
      hgid _ ((show 2 * r ≤ |(1 : ℝ)| by rw [abs_one]; linarith).trans (norm_fst_le ((1 : ℝ), t))),
      (hW₀e t).2]
  · simp only [hW, hW₁edge]
    exact (hedge t).1 ht
  · simp only [hW, hW₁edge]
    exact (hedge t).2 ht
  · refine hW₀l.congr (T₀ := 1) fun p hps hT => hWfar p hps ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    exact (le_trans (by norm_num) hT).trans (neg_le_abs p.2)
  · refine hW₀r.congr (T₀ := 1) fun p hps hT => hWfar p hps ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hT
    exact (le_trans (by norm_num) hT).trans (le_abs_self p.2)
  · refine hMl.congr (T₀ := R₃) fun q _ hT => hWc q ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    exact le_neg.2 hT
  · obtain ⟨R₁, hR₁⟩ := hMst R hRy
    have hst : ∀ t, (t ≤ -(max R 1) → ã t = am ∧ c t = cm) ∧
        (max R 1 ≤ t → ã t = bp ∧ c t = cp) := fun t => by
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · have h1 : t ≤ -1 := ht.trans (neg_le_neg (le_max_right _ _))
        have hR1 := (hR t).1 (ht.trans (neg_le_neg (le_max_left _ _)))
        exact ⟨((hãbig t ((le_neg.2 (h1.trans (by norm_num))).trans (neg_le_abs t))).1
            (h1.trans_lt (by norm_num))).trans hR1.1,
            hR1.2⟩
      · have h1 : 1 ≤ t := (le_max_right _ _).trans ht
        have hR1 := (hR t).2 ((le_max_left _ _).trans ht)
        exact ⟨((hãbig t ((le_trans (by norm_num) h1).trans (le_abs_self t))).2
            (zero_lt_one.trans_le h1)).trans hR1.1,
            hR1.2⟩
    obtain ⟨R', hR'⟩ := hW₀st (max R 1) hst
    refine ⟨max (max R' 1) (max R₁ R₃), fun s t hs => ⟨fun ht => ⟨?_, ?_⟩, fun ht => ?_⟩⟩
    · have h1 : t ≤ -1 :=
        ht.trans (neg_le_neg ((le_max_right _ _).trans (le_max_left _ _)))
      rw [hWfar (s, t) ⟨hs, mem_univ _⟩ (by show 1 / 4 ≤ |t|; exact
          (le_neg.2 (h1.trans (by norm_num))).trans (neg_le_abs t))]
      exact (hR' s t).1 (ht.trans (neg_le_neg ((le_max_left _ _).trans (le_max_left _ _))))
    · rw [hWc (s, t) (ht.trans (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))))]
      exact hR₁ s t hs (ht.trans (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))
    · have h1 : 1 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
      rw [hWfar (s, t) ⟨hs, mem_univ _⟩ (by show 1 / 4 ≤ |t|; linarith [le_abs_self t])]
      exact (hR' s t).2 (((le_max_left _ _).trans (le_max_left _ _)).trans ht)

end FarFloer.Signs
