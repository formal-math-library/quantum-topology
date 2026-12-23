/-
The two segments of fingers at a kink consist of regular arcs.
-/
import Canon.Lemmas.Diagram.KinkModel

/-!
# The segments of fingers at a kink

For the data of a kink (`Diagram.IsKinkData`) the finger `(X, Yc)` with a kink and the model
kink `(X, kinkSnd)` have the same first coordinate, and so do the model finger `(X, fingerSnd)`
and the capped finger `(X, Y₅)`.  This file proves that the two segments between them consist
of regular arcs, by the criterion `Diagram.isRegularArc_segment_of_finger_coord`: the second
coordinates of the two ends of a segment differ in the same direction at two parameters with the
same first coordinate, so the two ends have their double points at the same parameters.

## Main results

* `Diagram.IsKinkZone.isRegularArc_kinkSnd`: the segment from the finger with a kink to the
  model kink.
* `Diagram.IsKinkZone.isRegularArc_fingerSnd`: the segment from the model finger to the capped
  finger.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

variable {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ d : ℝ}

/-- The segment between two plane curves with the same first coordinate, in coordinates. -/
theorem kinkFinger_segment_eq (X Y₀ Y₁ : ℝ → ℝ) (t : ℝ) :
    (fun s => (!₂[X s, (1 - t) * Y₀ s + t * Y₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s => (1 - t) • (!₂[X s, Y₀ s] : EuclideanSpace ℝ (Fin 2)) +
        t • (!₂[X s, Y₁ s] : EuclideanSpace ℝ (Fin 2)) := by
  funext s
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- The gap function is negative between `-4` and `6`. -/
theorem kinkFinger_bigonGap_neg {x : ℝ} (h4 : -4 ≤ x) (h6 : x < 6) : bigonGap x < 0 := by
  rcases le_or_gt x (-2) with h | h
  · rw [bigonGap_of_le h]
    linarith
  · rcases le_or_gt x 2 with h' | h'
    · have h2 := bigonGap_le_of_abs_le (x := x) (abs_le.2 ⟨h.le, h'⟩)
      linarith
    · rw [bigonGap_of_ge h'.le]
      linarith

/-- Two numbers whose products with a sign `τ = ± 1` are positive have the same sign. -/
theorem kinkFinger_sign_eq_of_pos {τ u v : ℝ} (hτ : τ = 1 ∨ τ = -1) (hu : 0 < τ * u)
    (hv : 0 < τ * v) : SignType.sign u = SignType.sign v := by
  rcases hτ with rfl | rfl
  · rw [one_mul] at hu hv
    rw [sign_pos hu, sign_pos hv]
  · rw [neg_one_mul, neg_pos] at hu hv
    rw [sign_neg hu, sign_neg hv]

/-- Two numbers whose products with a sign `τ = ± 1` are negative have the same sign. -/
theorem kinkFinger_sign_eq_of_neg {τ u v : ℝ} (hτ : τ = 1 ∨ τ = -1) (hu : τ * u < 0)
    (hv : τ * v < 0) : SignType.sign u = SignType.sign v := by
  rcases hτ with rfl | rfl
  · rw [one_mul] at hu hv
    rw [sign_neg hu, sign_neg hv]
  · rw [neg_one_mul, neg_neg_iff_pos] at hu hv
    rw [sign_pos hu, sign_pos hv]

/-- The difference of the second coordinates of the model kink at two parameters with the same
first coordinate. -/
theorem kinkFinger_kinkSnd_sub {s s' : ℝ} (hX : X s = X s') :
    kinkSnd X Yc σ d τ s' - kinkSnd X Yc σ d τ s =
      (1 - kinkCutoff (X s)) * (-τ * bigonGap (X s)) * (kinkTurn σ d s' - kinkTurn σ d s) +
        kinkCutoff (X s) * (Yc s' - Yc s) := by
  unfold kinkSnd
  rw [← hX]
  ring

/-- The difference of the second coordinates of the model finger at two parameters with the
same first coordinate. -/
theorem kinkFinger_fingerSnd_sub {s s' : ℝ} (hX : X s = X s') :
    fingerSnd X Yc σ d τ s' - fingerSnd X Yc σ d τ s =
      (1 - kinkCutoff (X s)) * (-τ * roundedAbs (bigonGap (X s))) *
          (kinkTurn σ d s' - kinkTurn σ d s) +
        kinkCutoff (X s) * (Yc s' - Yc s) := by
  unfold fingerSnd
  rw [← hX]
  ring

/-- At two parameters with the same first coordinate, the second coordinates of the finger with
a kink and of the model kink differ in the same direction. -/
theorem IsKinkZone.kinkFinger_sign_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s s' : ℝ} (hs : s ∈ Set.Ioo α β)
    (hs' : s' ∈ Set.Ioo α β) (hss' : s < s') (hX : X s = X s') :
    SignType.sign (Yc s' - Yc s) =
      SignType.sign (kinkSnd X Yc σ d τ s' - kinkSnd X Yc σ d τ s) := by
  obtain ⟨h1, h2⟩ := h.lt_tip_of_eq hs hs' hss' hX
  have hθ : 0 < kinkTurn σ d s' - kinkTurn σ d s := by
    linarith [kinkTurn_neg hz.pos h1, kinkTurn_pos hz.pos h2]
  have hττ : τ * τ = 1 := by
    rcases h.sign with rfl | rfl <;> norm_num
  have h4 := h.le_fst hs
  have hsub := kinkFinger_kinkSnd_sub (Yc := Yc) (σ := σ) (d := d) (τ := τ) hX
  have hmul : τ * (kinkSnd X Yc σ d τ s' - kinkSnd X Yc σ d τ s) =
      -((1 - kinkCutoff (X s)) * bigonGap (X s) * (kinkTurn σ d s' - kinkTurn σ d s)) +
        kinkCutoff (X s) * (τ * (Yc s' - Yc s)) := by
    rw [hsub]
    linear_combination
      (-((1 - kinkCutoff (X s)) * bigonGap (X s) * (kinkTurn σ d s' - kinkTurn σ d s))) * hττ
  rcases lt_trichotomy (X s) 6 with hlt | heq | hgt
  · have hχ : kinkCutoff (X s) = 0 := kinkCutoff_of_le (by linarith)
    have hG := kinkFinger_bigonGap_neg h4 hlt
    have hc := h.inside s ⟨hs.1, h1⟩ s' ⟨h2, hs'.2⟩ hX hlt
    refine kinkFinger_sign_eq_of_pos h.sign hc ?_
    rw [hmul, hχ]
    nlinarith [mul_pos (neg_pos.2 hG) hθ]
  · have ha : s = a := h.eq_fst ⟨hs.1, h1⟩ heq
    have hb : s' = b := h.eq_snd ⟨h2, hs'.2⟩ (hX ▸ heq)
    have hχ : kinkCutoff (X s) = 0 := kinkCutoff_of_le (by linarith)
    have hG : bigonGap (X s) = 0 := by
      rw [heq, bigonGap_of_ge (by norm_num)]
      norm_num
    have hc : Yc s' - Yc s = 0 := by
      rw [ha, hb, h.crossing.2.2.1, h.crossing.2.2.2, sub_self]
    rw [hsub, hχ, hG, hc]
    simp
  · have hG : 0 < bigonGap (X s) := by
      rw [bigonGap_of_ge (by linarith)]
      linarith
    have hc := h.outside s ⟨hs.1, h1⟩ s' ⟨h2, hs'.2⟩ hX hgt
    refine kinkFinger_sign_eq_of_neg h.sign hc ?_
    rw [hmul]
    have hχ0 := kinkCutoff_nonneg (X s)
    have hχ1 := kinkCutoff_le_one (X s)
    rcases hχ0.eq_or_lt with h0 | h0
    · rw [← h0]
      nlinarith [mul_pos hG hθ]
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hχ1) hG.le) hθ.le,
        mul_neg_of_pos_of_neg h0 hc]

/-- At a double point of the finger with a kink, the determinants of the velocities of the
finger and of the model kink have the same sign. -/
theorem IsKinkZone.kinkFinger_det_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s s' : ℝ} (hs : s ∈ Set.Ioo α β)
    (hs' : s' ∈ Set.Ioo α β) (hss' : s < s') (hX : X s = X s') (hY : Yc s = Yc s') :
    0 < (deriv X s * deriv Yc s' - deriv Yc s * deriv X s') *
      (deriv X s * deriv (kinkSnd X Yc σ d τ) s' -
        deriv (kinkSnd X Yc σ d τ) s * deriv X s') := by
  obtain ⟨h1, h2⟩ := h.lt_tip_of_eq hs hs' hss' hX
  -- the double point is the crossing
  have heq : X s = 6 := by
    rcases lt_trichotomy (X s) 6 with hlt | heq | hgt
    · have hc := h.inside s ⟨hs.1, h1⟩ s' ⟨h2, hs'.2⟩ hX hlt
      rw [hY, sub_self, mul_zero] at hc
      exact absurd hc (lt_irrefl _)
    · exact heq
    · have hc := h.outside s ⟨hs.1, h1⟩ s' ⟨h2, hs'.2⟩ hX hgt
      rw [hY, sub_self, mul_zero] at hc
      exact absurd hc (lt_irrefl _)
  have ha : s = a := h.eq_fst ⟨hs.1, h1⟩ heq
  have hb : s' = b := h.eq_snd ⟨h2, hs'.2⟩ (hX ▸ heq)
  rw [ha, hb]
  have hXd : DifferentiableOn ℝ X (Set.Ioo α β) := h.contDiffOn_fst.differentiableOn (by simp)
  have hXa : HasDerivAt X (deriv X a) a :=
    ((hXd a (ha ▸ hs)).differentiableAt (isOpen_Ioo.mem_nhds (ha ▸ hs))).hasDerivAt
  have hXb : HasDerivAt X (deriv X b) b :=
    ((hXd b (hb ▸ hs')).differentiableAt (isOpen_Ioo.mem_nhds (hb ▸ hs'))).hasDerivAt
  have hda : deriv (kinkSnd X Yc σ d τ) a = τ * deriv X a := by
    rw [Filter.EventuallyEq.deriv_eq (hz.eventually_kinkSnd_fst h)]
    exact ((hXa.sub_const 6).const_mul τ).deriv
  have hdb : deriv (kinkSnd X Yc σ d τ) b = -τ * deriv X b := by
    rw [Filter.EventuallyEq.deriv_eq (hz.eventually_kinkSnd_snd h)]
    exact ((hXb.sub_const 6).const_mul (-τ)).deriv
  rw [hda, hdb]
  have hna := h.deriv_neg a h.mem_fst
  have hpb := h.deriv_pos b h.mem_snd
  have hrw : (deriv X a * deriv Yc b - deriv Yc a * deriv X b) *
      (deriv X a * (-τ * deriv X b) - τ * deriv X a * deriv X b) =
      (τ * (deriv X a * deriv Yc b - deriv X b * deriv Yc a)) *
        (2 * (-deriv X a * deriv X b)) := by
    ring
  rw [hrw]
  exact mul_pos h.det_pos (mul_pos two_pos (mul_pos (neg_pos.2 hna) hpb))

/-- The finger with a kink and the model kink run through the tip in the same direction. -/
theorem IsKinkZone.kinkFinger_tip_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    0 < deriv Yc σ * deriv (kinkSnd X Yc σ d τ) σ := by
  have hd := h.deriv_kinkSnd (d := d) h.tip_mem (by rw [h.tip]; norm_num)
  rw [hd, kinkTurn_self, h.tip, zero_mul, add_zero]
  have hrw : deriv Yc σ * (τ * (deriv (kinkTurn σ d) σ * (-4 + 6))) =
      (τ * deriv Yc σ) * (deriv (kinkTurn σ d) σ * 2) := by
    ring
  rw [hrw]
  exact mul_pos h.tip_pos (mul_pos (deriv_kinkTurn_self_pos σ hz.pos) two_pos)

/-- At two parameters with the same first coordinate, the second coordinate of the model finger
changes in the direction `-τ`. -/
theorem IsKinkZone.kinkFinger_fingerSnd_sub_neg (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) {s s' : ℝ} (hs : s ∈ Set.Ioo α β)
    (hs' : s' ∈ Set.Ioo α β) (hss' : s < s') (hX : X s = X s') :
    τ * (fingerSnd X Yc σ d τ s' - fingerSnd X Yc σ d τ s) < 0 := by
  obtain ⟨h1, h2⟩ := h.lt_tip_of_eq hs hs' hss' hX
  have hθ : 0 < kinkTurn σ d s' - kinkTurn σ d s := by
    linarith [kinkTurn_neg hz.pos h1, kinkTurn_pos hz.pos h2]
  have hττ : τ * τ = 1 := by
    rcases h.sign with rfl | rfl <;> norm_num
  have hR := roundedAbs_pos (bigonGap (X s))
  have hmul : τ * (fingerSnd X Yc σ d τ s' - fingerSnd X Yc σ d τ s) =
      -((1 - kinkCutoff (X s)) * roundedAbs (bigonGap (X s)) *
          (kinkTurn σ d s' - kinkTurn σ d s)) +
        kinkCutoff (X s) * (τ * (Yc s' - Yc s)) := by
    rw [kinkFinger_fingerSnd_sub hX]
    linear_combination
      (-((1 - kinkCutoff (X s)) * roundedAbs (bigonGap (X s)) *
        (kinkTurn σ d s' - kinkTurn σ d s))) * hττ
  rw [hmul]
  have hχ0 := kinkCutoff_nonneg (X s)
  have hχ1 := kinkCutoff_le_one (X s)
  rcases hχ0.eq_or_lt with h0 | h0
  · rw [← h0]
    nlinarith [mul_pos hR hθ]
  · have hX24 : 24 < X s := by
      by_contra hle
      rw [kinkCutoff_of_le (not_lt.1 hle)] at h0
      exact lt_irrefl _ h0
    have hc := h.outside s ⟨hs.1, h1⟩ s' ⟨h2, hs'.2⟩ hX (by linarith)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hχ1) hR.le) hθ.le,
      mul_neg_of_pos_of_neg h0 hc]

/-- The second coordinate of the capped finger changes in the direction `-τ`. -/
theorem IsKinkData.kinkFinger_cap_sub_neg (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ)
    {s s' : ℝ} (hs : s ∈ Set.Ioo α β) (hs' : s' ∈ Set.Ioo α β) (hss' : s < s') :
    τ * (Y₅ s' - Y₅ s) < 0 := by
  have hanti : StrictAntiOn (fun u => τ * Y₅ u) (Set.Ioo α β) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo α β)
      (continuousOn_const.mul h.contDiffOn_cap.continuousOn) fun u hu => ?_
    rw [interior_Ioo] at hu
    have hd : HasDerivAt Y₅ (deriv Y₅ u) u :=
      ((h.contDiffOn_cap.differentiableOn (by simp) u hu).differentiableAt
        (isOpen_Ioo.mem_nhds hu)).hasDerivAt
    rw [(hd.const_mul τ).deriv]
    exact h.cap_neg u hu
  have hlt : τ * Y₅ s' < τ * Y₅ s := hanti hs hs' hss'
  rw [mul_sub]
  linarith

/-- The model finger and the capped finger run through the tip in the same direction. -/
theorem IsKinkZone.kinkFinger_tip_fingerSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    0 < deriv (fingerSnd X Yc σ d τ) σ * deriv Y₅ σ := by
  have hd := h.deriv_fingerSnd (d := d) h.tip_mem (by rw [h.tip]; norm_num)
  rw [hd, kinkTurn_self, h.tip, zero_mul, add_zero]
  have hrw : -(τ * (deriv (kinkTurn σ d) σ * (-4 + 6))) * deriv Y₅ σ =
      (deriv (kinkTurn σ d) σ * 2) * (-(τ * deriv Y₅ σ)) := by
    ring
  rw [hrw]
  exact mul_pos (mul_pos (deriv_kinkTurn_self_pos σ hz.pos) two_pos)
    (neg_pos.2 (h.cap_neg σ h.tip_mem))

/-- The segment from the finger with a kink to the model kink over the same first
coordinate consists of regular arcs. -/
theorem IsKinkZone.isRegularArc_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRegularArc (fun s => !₂[X s, (1 - t) * Yc s + t * kinkSnd X Yc σ d τ s])
        (Set.Ioo α β) := by
  intro t ht
  have hXd : DifferentiableOn ℝ X (Set.Ioo α β) := h.contDiffOn_fst.differentiableOn (by simp)
  have hYd : DifferentiableOn ℝ Yc (Set.Ioo α β) := h.contDiffOn_snd.differentiableOn (by simp)
  have hY₁d : DifferentiableOn ℝ (kinkSnd X Yc σ d τ) (Set.Ioo α β) :=
    (contDiffOn_kinkSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ).differentiableOn (by simp)
  have hreg := isRegularArc_segment_of_finger_coord isOpen_Ioo Set.ordConnected_Ioo (τ := σ)
    hXd hYd hY₁d (fun s hs hsσ => h.deriv_neg s ⟨hs.1, hsσ⟩)
    (fun s hs hsσ => h.deriv_pos s ⟨hsσ, hs.2⟩) (fun _ => hz.kinkFinger_tip_kinkSnd h)
    (fun s hs s' hs' hss' hX => hz.kinkFinger_sign_kinkSnd h hs hs' hss' hX)
    (fun s hs s' hs' hss' hX hY => hz.kinkFinger_det_kinkSnd h hs hs' hss' hX hY) ht
  rw [kinkFinger_segment_eq]
  exact hreg

/-- The segment from the model finger to the capped finger over the same first
coordinate consists of regular arcs. -/
theorem IsKinkZone.isRegularArc_fingerSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRegularArc (fun s => !₂[X s, (1 - t) * fingerSnd X Yc σ d τ s + t * Y₅ s])
        (Set.Ioo α β) := by
  intro t ht
  have hXd : DifferentiableOn ℝ X (Set.Ioo α β) := h.contDiffOn_fst.differentiableOn (by simp)
  have hY₃d : DifferentiableOn ℝ (fingerSnd X Yc σ d τ) (Set.Ioo α β) :=
    (contDiffOn_fingerSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ).differentiableOn (by simp)
  have hY₅d : DifferentiableOn ℝ Y₅ (Set.Ioo α β) := h.contDiffOn_cap.differentiableOn (by simp)
  have hreg := isRegularArc_segment_of_finger_coord isOpen_Ioo Set.ordConnected_Ioo (τ := σ)
    hXd hY₃d hY₅d (fun s hs hsσ => h.deriv_neg s ⟨hs.1, hsσ⟩)
    (fun s hs hsσ => h.deriv_pos s ⟨hsσ, hs.2⟩) (fun _ => hz.kinkFinger_tip_fingerSnd h)
    (fun s hs s' hs' hss' hX => kinkFinger_sign_eq_of_neg h.sign
      (hz.kinkFinger_fingerSnd_sub_neg h hs hs' hss' hX) (h.kinkFinger_cap_sub_neg hs hs' hss'))
    (fun s hs s' hs' hss' hX hY => by
      have hneg := hz.kinkFinger_fingerSnd_sub_neg h hs hs' hss' hX
      rw [hY, sub_self, mul_zero] at hneg
      exact absurd hneg (lt_irrefl _)) ht
  rw [kinkFinger_segment_eq]
  exact hreg

end Diagram
