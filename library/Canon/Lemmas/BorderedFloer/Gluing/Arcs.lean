/-
The arcs of two bordered diagrams joined across the neck.
-/
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.BorderedFloer.Gluing.Neck
import Canon.Lemmas.BorderedFloer.Gluing.PeriodicCircle

/-!
# The glued arcs

For diagrams with boundaries `-W` and `W` the end `q` of the first and the end `q.rev` of the
second are joined in the neck by a curve that is radial at both sides and turns in between.  The
arcs of a pair then make one smoothly embedded circle.

## Main definitions

* `BorderedFloer.Gluing.neckPoint`: the curves in the neck.
* `BorderedFloer.Gluing.gluedArc`: the glued arc.

## Main results

* `BorderedFloer.Gluing.exists_gluedArc_circle`: it is a smoothly embedded circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric MonotoneInterpolation HeegaardFloer

noncomputable section

namespace BorderedFloer.Gluing

/-- Two angles in `(-2π, 0)` of one direction are equal. -/
theorem eq_of_exp_eq {a b : ℝ} (ha : a ∈ Ioo (-(2 * π)) 0) (hb : b ∈ Ioo (-(2 * π)) 0)
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) : a = b := by
  have h' : Circle.exp (a + 2 * π) = Circle.exp (b + 2 * π) := by
    rw [Circle.exp_add, Circle.exp_add, Circle.exp_two_pi, mul_one, mul_one]
    exact Subtype.ext h
  have := congrArg circleAngle h'
  rw [circleAngle_exp ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    circleAngle_exp ⟨by linarith [hb.1], by linarith [hb.2]⟩] at this
  linarith

/-- A regular curve run from a shifted time is regular. -/
theorem regular_comp_sub {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : ℝ → S} {t c : ℝ}
    (h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f (t - c)) (h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f (t - c) ≠ 0) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => f (u - c)) t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => f (u - c)) t ≠ 0 := by
  have hshift : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u : ℝ => u - c) t :=
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  refine ⟨h1.comp (f := fun u : ℝ => u - c) t hshift, fun h => h2 ?_⟩
  rw [show (fun u => f (u - c)) = f ∘ fun u : ℝ => u - c from rfl,
    mfderiv_comp t (h1.mdifferentiableAt (by simp)) (hshift.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id] at h
  exact h

/-- The chart at the puncture reaches every coordinate in the unit disc. -/
theorem mem_endChart_target {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
    {z : ℂ} (hz : ‖z‖ < 1) : z ∈ H.endChart.target :=
  H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 hz

/-- The switch from the directions of the first diagram to those of the second. -/
def bend (r : ℝ) : ℝ := 1 - switch (3 / 16) (3 / 8) r

theorem bend_of_ge {r : ℝ} (hr : 3 / 8 ≤ r) : bend r = 0 := by
  rw [bend, switch_of_ge (by norm_num) hr, sub_self]

theorem bend_of_le {r : ℝ} (hr : r ≤ 3 / 16) : bend r = 1 := by
  rw [bend, switch_of_le (by norm_num) hr, sub_zero]

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- The direction in the neck of the end `q`, at the radius `r` of the first chart. -/
def neckAngle (q : Fin (4 * k)) (r : ℝ) : ℝ :=
  (1 - bend r) * H₁.angle q + bend r * (-(H₂.angle q.rev) - 2 * π)

/-- The point of the curve of `q` in the neck at the radius `r` of the first chart. -/
def neckPoint (q : Fin (4 * k)) (r : ℝ) : GluedSurface H₁ H₂ :=
  left H₁ H₂ (H₁.endChart.symm ((r : ℂ) * Complex.exp ((neckAngle H₁ H₂ q r : ℂ) * Complex.I)))

/-- The arcs of pair `i` of both diagrams outside the discs of radius `1/2`, joined in the
neck. -/
def gluedArc (i : Fin (2 * k)) : Set (GluedSurface H₁ H₂) :=
  left H₁ H₂ '' (range (H₁.arc i) \ H₁.endChart.symm '' ball 0 (1 / 2)) ∪
    right H₁ H₂ '' (range (H₂.arc i) \ H₂.endChart.symm '' ball 0 (1 / 2)) ∪
    {p | ∃ q, W.reverse.matching q = i ∧ ∃ r ∈ Icc (1 / 8 : ℝ) (1 / 2),
      neckPoint H₁ H₂ q r = p}

theorem bend_mem (r : ℝ) : bend r ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (switch_le_one _ _ _), sub_le_self _ (switch_nonneg _ _ _)⟩

/-- The directions in the neck stay off the basepoint. -/
theorem neckAngle_mem (q : Fin (4 * k)) (r : ℝ) :
    neckAngle H₁ H₂ q r ∈ Ioo (-(2 * π)) 0 := by
  obtain ⟨h0, h1⟩ := bend_mem r
  obtain ⟨a1, a2⟩ := H₁.angle_spec.2 q
  obtain ⟨b1, b2⟩ := H₂.angle_spec.2 q.rev
  constructor <;> simp only [neckAngle] <;> rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith
  · rw [← h]; linarith
  · nlinarith

/-- At every radius the curves in the neck keep their order. -/
theorem neckAngle_strictAnti (r : ℝ) : StrictAnti fun q => neckAngle H₁ H₂ q r := by
  intro q q' h
  obtain ⟨h0, h1⟩ := bend_mem r
  have ha := H₁.angle_spec.1 h
  have hb := H₂.angle_spec.1 (Fin.rev_lt_rev.2 h)
  simp only [neckAngle]
  rcases h0.eq_or_lt with h' | h'
  · rw [← h']; linarith
  · nlinarith

theorem norm_neck (q : Fin (4 * k)) {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) * Complex.exp ((neckAngle H₁ H₂ q r : ℂ) * Complex.I)‖ = r := by
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

/-- A point of the neck, in both charts. -/
theorem neckPoint_spec (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    H₁.endChart.symm ((r : ℂ) * Complex.exp ((neckAngle H₁ H₂ q r : ℂ) * Complex.I)) ∈
        (left H₁ H₂).source ∧
      neckPoint H₁ H₂ q r = right H₁ H₂ (H₂.endChart.symm
        (((1 / (16 * r) : ℝ) : ℂ) *
          Complex.exp (((-neckAngle H₁ H₂ q r : ℝ) : ℂ) * Complex.I))) := by
  have hn := norm_neck H₁ H₂ q (show 0 < r by linarith [hr.1])
  refine ⟨?_, ?_⟩
  · rw [left_source, symm_notMem_disc_iff H₁ (by rw [mem_ball_zero_iff, hn]; exact hr.2), hn]
    exact hr.1
  · rw [neckPoint, left_symm_eq_right H₁ H₂ (hn.symm ▸ hr.1) (hn.symm ▸ hr.2)]
    congr 2
    push_cast
    rw [neg_mul, Complex.exp_neg]
    field_simp

/-- Near the first diagram the neck follows its rays. -/
theorem neckPoint_eq_left (q : Fin (4 * k)) {r : ℝ} (hr : 3 / 8 ≤ r) :
    neckPoint H₁ H₂ q r = left H₁ H₂ (rayPoint H₁ q r) := by
  rw [neckPoint, neckAngle, bend_of_ge hr, rayPoint]
  simp

/-- Near the second diagram the neck follows its rays. -/
theorem neckPoint_eq_right (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioc (1 / 16 : ℝ) (3 / 16)) :
    neckPoint H₁ H₂ q r = right H₁ H₂ (rayPoint H₂ q.rev (1 / (16 * r))) := by
  rw [(neckPoint_spec H₁ H₂ q ⟨hr.1, by linarith [hr.2]⟩).2, neckAngle, bend_of_le hr.2, rayPoint]
  congr 3
  push_cast
  rw [show (-((1 - 1) * (H₁.angle q : ℂ) + 1 * (-(H₂.angle q.rev : ℂ) - 2 * (π : ℂ)))) *
      Complex.I = (H₂.angle q.rev : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The curves in the neck are injective and disjoint. -/
theorem neckPoint_injective {q q' : Fin (4 * k)} {r r' : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1)
    (hr' : r' ∈ Ioo (1 / 16 : ℝ) 1) (h : neckPoint H₁ H₂ q r = neckPoint H₁ H₂ q' r') :
    q = q' ∧ r = r' := by
  have hn := norm_neck H₁ H₂ q (show 0 < r by linarith [hr.1])
  have hn' := norm_neck H₁ H₂ q' (show 0 < r' by linarith [hr'.1])
  have h1 := (left H₁ H₂).injOn (neckPoint_spec H₁ H₂ q hr).1 (neckPoint_spec H₁ H₂ q' hr').1 h
  have h2 := H₁.endChart.symm.injOn (x₁ := (r : ℂ) * _) (x₂ := (r' : ℂ) * _)
    (mem_endChart_target H₁ (hn.trans_lt hr.2)) (mem_endChart_target H₁ (hn'.trans_lt hr'.2)) h1
  have hrr : r = r' := by rw [← hn, ← hn', h2]
  subst hrr
  refine ⟨(neckAngle_strictAnti H₁ H₂ r).injective (eq_of_exp_eq (neckAngle_mem H₁ H₂ q r)
    (neckAngle_mem H₁ H₂ q' r) ?_), rfl⟩
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [hr.1] : r ≠ 0)) h2

/-- In polar form a curve with a regular radius is regular. -/
theorem polar_regular {φ η : ℝ → ℝ} {t : ℝ} (hφ : ContDiffAt ℝ ∞ φ t) (hη : ContDiffAt ℝ ∞ η t)
    (hd : deriv η t ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => (η u : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => (η u : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) t ≠ 0 := by
  have hη' := (hη.differentiableAt (by simp)).hasDerivAt
  have hφ' := (hφ.differentiableAt (by simp)).hasDerivAt
  refine ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp t hη).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp t hφ).mul contDiffAt_const).cexp,
    Surface.CircleImmersion.mfderiv_ne_zero_of_hasDerivAt
      (hη'.ofReal_comp.mul ((hφ'.ofReal_comp.mul_const Complex.I).cexp)) fun h => hd ?_⟩
  have h2 : (((deriv η t : ℝ) : ℂ) + ((η t * deriv φ t : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((φ t : ℂ) * Complex.I) = 0 := by
    push_cast
    linear_combination h
  simpa using congrArg Complex.re ((mul_eq_zero.1 h2).resolve_right (Complex.exp_ne_zero _))

/-- A regular curve in the coordinate of the first diagram gives one in the glued surface. -/
theorem left_symm_regular {γ : ℝ → ℂ} {t : ℝ} (hγ : ContDiffAt ℝ ∞ γ t)
    (hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ≠ 0) (hlo : 1 / 16 < ‖γ t‖) (hhi : ‖γ t‖ < 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => left H₁ H₂ (H₁.endChart.symm (γ u))) t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => left H₁ H₂ (H₁.endChart.symm (γ u))) t ≠ 0 := by
  have hmem := mem_endChart_target H₁ hhi
  obtain ⟨he, he'⟩ := contMDiffOn_endChart H₁
  have hsrc : H₁.endChart.symm (γ t) ∈ (left H₁ H₂).source := by
    rw [left_source, symm_notMem_disc_iff H₁ (mem_ball_zero_iff.2 hhi)]
    exact hlo
  have hsym := he'.contMDiffAt (H₁.endChart.open_target.mem_nhds hmem)
  have hb : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (H₁.endChart.symm ∘ γ) t := hsym.comp t hγ.contMDiffAt
  have hbd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (H₁.endChart.symm ∘ γ) t ≠ 0 :=
    SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (hsym.mdifferentiableAt (by simp))
      (hγ.contMDiffAt.mdifferentiableAt (by simp))
      ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        (e := H₁.endChart.symm)
        ⟨he'.mdifferentiableOn (by simp), he.mdifferentiableOn (by simp)⟩) hmem).1 hd
  obtain ⟨hl, hli⟩ := (piece_regular H₁ H₂).1
  have hls := hl.contMDiffAt ((left H₁ H₂).open_source.mem_nhds hsrc)
  exact ⟨hls.comp t hb, SmoothEmbedding.mfderiv_comp_ne_zero_of_injective
    (hls.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (hli _ hsrc) hbd⟩

/-- The direction in the neck is smooth in the radius. -/
theorem contDiff_neckAngle (q : Fin (4 * k)) : ContDiff ℝ ∞ (neckAngle H₁ H₂ q) := by
  have hb : ContDiff ℝ ∞ bend := contDiff_const.sub (contDiff_switch _ _)
  exact ((contDiff_const.sub hb).mul contDiff_const).add (hb.mul contDiff_const)

/-- A neck curve run at a regular radius is regular. -/
theorem neck_regular (q : Fin (4 * k)) {η : ℝ → ℝ} {t : ℝ} (hη : ContDiffAt ℝ ∞ η t)
    (hd : deriv η t ≠ 0) (ht : η t ∈ Ioo (1 / 16 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => neckPoint H₁ H₂ q (η u)) t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => neckPoint H₁ H₂ q (η u)) t ≠ 0 := by
  obtain ⟨h1, h2⟩ := polar_regular (φ := neckAngle H₁ H₂ q ∘ η)
    ((contDiff_neckAngle H₁ H₂ q).contDiffAt.comp t hη) hη hd
  have hn := norm_neck H₁ H₂ q (show 0 < η t by linarith [ht.1])
  exact left_symm_regular H₁ H₂ h1 h2 (hn.symm ▸ ht.1) (hn.symm ▸ ht.2)

/-- A point outside the disc of radius `1/2` is in the piece. -/
theorem mem_piece {x : H₁.Surface} (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2)) :
    x ∈ (left H₁ H₂).source := by
  rw [left_source]
  exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h)

/-- A point outside the disc of radius `1/2` is in the piece. -/
theorem mem_piece' {x : H₂.Surface} (hx : x ∉ H₂.endChart.symm '' ball 0 (1 / 2)) :
    x ∈ (right H₁ H₂).source := by
  rw [right_source]
  exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h)

/-- The outsides of the two discs and the open neck are disjoint in the glued surface. -/
theorem disjoint_parts {x : H₁.Surface} (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2))
    {y : H₂.Surface} (hy : y ∉ H₂.endChart.symm '' ball 0 (1 / 2)) (q : Fin (4 * k)) {r : ℝ}
    (hr : r ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    left H₁ H₂ x ≠ right H₁ H₂ y ∧ left H₁ H₂ x ≠ neckPoint H₁ H₂ q r ∧
      right H₁ H₂ y ≠ neckPoint H₁ H₂ q r := by
  have hr' : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hn := norm_neck H₁ H₂ q (show 0 < r by linarith [hr.1])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, h1, h2, rfl, rfl⟩ :=
      (left_eq_right_iff H₁ H₂ (mem_piece H₁ H₂ hx) (mem_piece' H₁ H₂ hy)).1 h
    rcases lt_or_ge ‖z‖ (1 / 2) with hz | hz
    · exact hx ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
    · refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
      linarith
  · have := (left H₁ H₂).injOn (mem_piece H₁ H₂ hx) (neckPoint_spec H₁ H₂ q hr').1 h
    exact hx ⟨_, mem_ball_zero_iff.2 (hn.trans_lt hr.2), this.symm⟩
  · obtain ⟨z, h1, h2, he, rfl⟩ := (left_eq_right_iff H₁ H₂ (neckPoint_spec H₁ H₂ q hr').1
      (mem_piece' H₁ H₂ hy)).1 h.symm
    have := H₁.endChart.symm.injOn (x₁ := (r : ℂ) * _) (x₂ := z)
      (mem_endChart_target H₁ (hn.trans_lt hr'.2)) (mem_endChart_target H₁ h2) he
    refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, ← this, hn,
      div_lt_iff₀ (by linarith [hr.1])]
    linarith [hr.1]

theorem neg_inv_radius_deriv {r : ℝ → ℝ} {t : ℝ} (hr : ContDiffAt ℝ ∞ r (t - 2))
    (hne : r (t - 2) ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => -(1 / (16 * r (u - 2)))) t ∧
      deriv (fun u => -(1 / (16 * r (u - 2)))) t = deriv r (t - 2) / (16 * r (t - 2) ^ 2) := by
  have hsub : ContDiffAt ℝ ∞ (fun u : ℝ => u - 2) t := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (fun u => r (u - 2)) t := hr.comp (f := fun u : ℝ => u - 2) t hsub
  refine ⟨(contDiffAt_const.div (contDiffAt_const.mul hc) (by simpa using hne)).neg, ?_⟩
  have hd : HasDerivAt (fun u => r (u - 2)) (deriv r (t - 2)) t :=
    ((hr.differentiableAt (by simp)).hasDerivAt).comp_sub_const t 2
  have := ((hasDerivAt_const t (1 : ℝ)).fun_div (hd.const_mul 16) (by simpa using hne)).fun_neg
  rw [this.deriv]
  field_simp
  ring

/-- **A glued arc is an embedded circle.** -/
theorem exists_gluedArc_circle (i : Fin (2 * k)) :
    ∃ c : Circle → GluedSurface H₁ H₂,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ range c = gluedArc H₁ H₂ i := by
  have := SmoothEmbedding.isManifold_real (GluedSurface H₁ H₂)
  obtain ⟨q, hq⟩ : ∃ q, W.reverse.matching q = i := by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (W.reverse.card_fiber i ▸ (by norm_num : 0 < 2))
    exact ⟨q, (Finset.mem_filter.1 hq).2⟩
  set q' := W.reverse.partner q with hq'def
  have hq' : W.reverse.matching q' = i := (W.reverse.matching_partner q).trans hq
  have hp : W.matching q'.rev = i := hq'
  have hp' : W.partner q'.rev = q.rev := by
    have h := W.partner_reverse q'.rev
    rw [Fin.rev_rev, hq'def, W.reverse.partner_partner] at h
    exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev h.symm)
  obtain ⟨δ, b, r₀, r₁, hb⟩ := exists_arcBody H₁ q (ρ := 1 / 2) (by norm_num)
  obtain ⟨ε, b', s₀, s₁, hb'⟩ := exists_arcBody H₂ q'.rev (ρ := 1 / 2) (by norm_num)
  have hne : ∀ᶠ t in 𝓝 (2 : ℝ), s₀ (t - 2) ∈ Ioo (0 : ℝ) 1 ∧
      b' (t - 2) = rayPoint H₂ q'.rev (s₀ (t - 2)) ∧ ContDiffAt ℝ ∞ s₀ (t - 2) ∧
      0 < deriv s₀ (t - 2) :=
    ((continuous_sub_right (2 : ℝ)).tendsto' (2 : ℝ) 0 (by norm_num)).eventually hb'.start
  have hne' : ∀ᶠ t in 𝓝 (3 : ℝ), s₁ (t - 2) ∈ Ioo (0 : ℝ) 1 ∧
      b' (t - 2) = rayPoint H₂ q.rev (s₁ (t - 2)) ∧ ContDiffAt ℝ ∞ s₁ (t - 2) ∧
      deriv s₁ (t - 2) < 0 := by
    filter_upwards [((continuous_sub_right (2 : ℝ)).tendsto' (3 : ℝ) 1
      (by norm_num)).eventually hb'.finish] with t ht
    rw [hp'] at ht
    exact ht
  -- the two radii in the neck
  obtain ⟨κ, hκs, hκd, hκ1, hκ2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => -r₁ t) (κ₂ := fun t => -(1 / (16 * s₀ (t - 2)))) (one_lt_two : (1 : ℝ) < 2)
    (by filter_upwards [hb.finish] with t ⟨_, _, hc, hd⟩
        exact ⟨hc.neg, by rw [deriv.fun_neg]; linarith⟩)
    (by filter_upwards [hne] with t ⟨h1, _, hc, hd⟩
        obtain ⟨e1, e2⟩ := neg_inv_radius_deriv hc h1.1.ne'
        exact ⟨e1, e2 ▸ by have := h1.1; positivity⟩)
    (by simp only [show (2 : ℝ) - 2 = 0 by norm_num, hb.finish_eq, hb'.start_eq]; norm_num)
  obtain ⟨η, hηs, hηd, hη1, hη2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => 1 / (16 * s₁ (t - 2))) (κ₂ := fun t => r₀ (t - 4))
    (by norm_num : (3 : ℝ) < 4)
    (by filter_upwards [hne'] with t ⟨h1, _, hc, hd⟩
        obtain ⟨e1, e2⟩ := neg_inv_radius_deriv hc h1.1.ne'
        have he : (fun u => 1 / (16 * s₁ (u - 2))) = fun u => -(-(1 / (16 * s₁ (u - 2)))) := by
          funext u; ring
        rw [he]
        refine ⟨e1.neg, ?_⟩
        rw [deriv.fun_neg, e2, ← neg_div]
        exact div_pos (neg_pos.2 hd) (by have := h1.1; positivity))
    (by filter_upwards [((continuous_sub_right (4 : ℝ)).tendsto' (4 : ℝ) 0
          (by norm_num)).eventually hb.start] with t ⟨_, _, hc, hd⟩
        refine ⟨hc.comp (f := fun u : ℝ => u - 4) t (contDiffAt_id.sub contDiffAt_const), ?_⟩
        rw [((hc.differentiableAt (by simp)).hasDerivAt.comp_sub_const t 4).deriv]
        exact hd)
    (by simp only [show (3 : ℝ) - 2 = 1 by norm_num, show (4 : ℝ) - 4 = 0 by norm_num,
          hb.start_eq, hb'.finish_eq]; norm_num)
  have hκv : κ 1 = -(1 / 2) ∧ κ 2 = -(1 / 8) := by
    refine ⟨?_, ?_⟩
    · rw [hκ1.self_of_nhds]; simp only [hb.finish_eq]
    · rw [hκ2.self_of_nhds]; simp only [show (2 : ℝ) - 2 = 0 by norm_num, hb'.start_eq]; norm_num
  have hηv : η 3 = 1 / 8 ∧ η 4 = 1 / 2 := by
    refine ⟨?_, ?_⟩
    · rw [hη1.self_of_nhds]; simp only [show (3 : ℝ) - 2 = 1 by norm_num, hb'.finish_eq]; norm_num
    · rw [hη2.self_of_nhds]; simp only [show (4 : ℝ) - 4 = 0 by norm_num, hb.start_eq]
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hηm : StrictMono η := strictMono_of_deriv_pos hηd
  -- outside the discs
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, b t ∉ H₁.endChart.symm '' ball 0 (1 / 2) := fun t ht =>
    (hb.image_eq.subset ⟨t, ht, rfl⟩).2
  have hout' : ∀ t ∈ Icc (0 : ℝ) 1, b' t ∉ H₂.endChart.symm '' ball 0 (1 / 2) := fun t ht =>
    (hb'.image_eq.subset ⟨t, ht, rfl⟩).2
  set N := neckPoint H₁ H₂ with hN
  set g : ℝ → GluedSurface H₁ H₂ := fun t =>
    if t ≤ 1 then left H₁ H₂ (b t) else if t < 2 then N q' (-κ t)
    else if t ≤ 3 then right H₁ H₂ (b' (t - 2)) else N q (η t) with hg
  -- the germs at the junctions
  have j1 : ∀ᶠ t in 𝓝 (1 : ℝ), N q' (-κ t) = left H₁ H₂ (b t) := by
    filter_upwards [hκ1, hb.finish, (hκs.continuous.fun_neg.tendsto' (1 : ℝ) (1 / 2)
      (by rw [hκv.1]; norm_num)).eventually (Ioi_mem_nhds (show (3 / 8 : ℝ) < 1 / 2 by norm_num))]
      with t hκt ⟨_, hbt, _, _⟩ hlt
    rw [hκt, neg_neg] at hlt ⊢
    rw [hN, neckPoint_eq_left H₁ H₂ _ hlt.le, hbt]
  have j2 : ∀ᶠ t in 𝓝 (2 : ℝ), N q' (-κ t) = right H₁ H₂ (b' (t - 2)) := by
    filter_upwards [hκ2, hne, (hκs.continuous.fun_neg.tendsto' (2 : ℝ) (1 / 8)
      (by rw [hκv.2]; norm_num)).eventually (Ioo_mem_nhds (show (1 / 16 : ℝ) < 1 / 8 by norm_num)
        (show (1 / 8 : ℝ) < 3 / 16 by norm_num))] with t hκt ⟨hs, hbt, _, _⟩ hlt
    rw [hκt, neg_neg] at hlt ⊢
    rw [hN, neckPoint_eq_right H₁ H₂ _ ⟨hlt.1, hlt.2.le⟩, hbt]
    congr 2
    field_simp [hs.1.ne']
  have j3 : ∀ᶠ t in 𝓝 (3 : ℝ), N q (η t) = right H₁ H₂ (b' (t - 2)) := by
    filter_upwards [hη1, hne', (hηs.continuous.tendsto' (3 : ℝ) (1 / 8) hηv.1).eventually
      (Ioo_mem_nhds (show (1 / 16 : ℝ) < 1 / 8 by norm_num)
        (show (1 / 8 : ℝ) < 3 / 16 by norm_num))] with t hηt ⟨hs, hbt, _, _⟩ hlt
    rw [hηt] at hlt ⊢
    rw [hN, neckPoint_eq_right H₁ H₂ _ ⟨hlt.1, hlt.2.le⟩, hbt]
    congr 2
    field_simp [hs.1.ne']
  have j4 : ∀ᶠ t in 𝓝 (4 : ℝ), N q (η t) = left H₁ H₂ (b (t - 4)) := by
    filter_upwards [hη2, ((continuous_sub_right (4 : ℝ)).tendsto' (4 : ℝ) 0
        (by norm_num)).eventually hb.start, (hηs.continuous.tendsto' (4 : ℝ) (1 / 2)
      hηv.2).eventually (Ioi_mem_nhds (show (3 / 8 : ℝ) < 1 / 2 by norm_num))]
      with t hηt ⟨_, hbt, _, _⟩ hlt
    rw [hηt] at hlt ⊢
    rw [hN, neckPoint_eq_left H₁ H₂ _ hlt.le]
    exact congrArg _ hbt.symm
  -- the values of the radii
  have hκI : ∀ t ∈ Ioo (1 : ℝ) 2, -κ t ∈ Ioo (1 / 8 : ℝ) (1 / 2) := fun t ht =>
    ⟨by linarith [hκm ht.2, hκv.2], by linarith [hκm ht.1, hκv.1]⟩
  have hηI : ∀ t ∈ Ioo (3 : ℝ) 4, η t ∈ Ioo (1 / 8 : ℝ) (1 / 2) := fun t ht =>
    ⟨by linarith [hηm ht.1, hηv.1], by linarith [hηm ht.2, hηv.2]⟩
  obtain ⟨⟨hls, hli⟩, hrs, hri⟩ := piece_regular H₁ H₂
  refine (exists_circle_of_period (E := ℂ) (g := g) (by norm_num : (0 : ℝ) < 4) ?regular ?periodic
    ?injective).elim fun c hc => ⟨c, hc.1, hc.2.trans (subset_antisymm ?sub ?sup)⟩
  case sub =>
    rintro _ ⟨t, ht, rfl⟩
    simp only [hg]
    split_ifs with h1 h2 h3
    · exact .inl (.inl ⟨_, hb.image_eq.subset ⟨t, ⟨ht.1, h1⟩, rfl⟩ |>.imp_left (hq ▸ ·), rfl⟩)
    · exact .inr ⟨q', hq', _, Ioo_subset_Icc_self (hκI t ⟨not_le.1 h1, h2⟩), rfl⟩
    · refine .inl (.inr ⟨_, hb'.image_eq.subset ⟨t - 2, ⟨by linarith [not_lt.1 h2],
        by linarith⟩, rfl⟩ |>.imp_left (hp ▸ ·), rfl⟩)
    · exact .inr ⟨q, hq, _, Ioo_subset_Icc_self (hηI t ⟨not_le.1 h3, ht.2⟩), rfl⟩
  case sup =>
    rintro p ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨q₀, hq₀, r, hr, rfl⟩)
    · rw [← hq, ← hb.image_eq] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by simp only [hg, if_pos ht.2]⟩
    · rw [← hp, ← hb'.image_eq] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      refine ⟨t + 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [hg, if_neg (show ¬ t + 2 ≤ 1 by linarith [ht.1]),
        if_neg (show ¬ t + 2 < 2 by linarith [ht.1]), if_pos (show t + 2 ≤ 3 by linarith [ht.2]),
        add_sub_cancel_right]
    · rcases W.reverse.eq_or_eq_partner (hq₀.trans hq.symm) with rfl | rfl
      · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4)
          hηs.continuous.continuousOn (show r ∈ Icc (η 3) (η 4) by rwa [hηv.1, hηv.2])
        rcases ht.2.eq_or_lt with rfl | h4
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
          simp only [hg, if_pos zero_le_one]
          rw [← hte]
          simpa using j4.self_of_nhds.symm
        rcases ht.1.eq_or_lt with rfl | h3
        · refine ⟨3, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp only [hg, show ¬ (3 : ℝ) ≤ 1 by norm_num, show ¬ (3 : ℝ) < 2 by norm_num,
            if_false, le_refl, if_true]
          rw [← hte]
          exact j3.self_of_nhds.symm
        refine ⟨t, ⟨by linarith, h4⟩, ?_⟩
        simp only [hg, if_neg (show ¬ t ≤ 1 by linarith), if_neg (show ¬ t < 2 by linarith),
          if_neg (not_le.2 h3), hte]
        rfl
      · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' one_le_two
          hκs.continuous.neg.continuousOn
          (show r ∈ Icc (-κ 2) (-κ 1) by rwa [hκv.1, hκv.2, neg_neg, neg_neg])
        rcases ht.1.eq_or_lt with rfl | h1
        · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp only [hg, le_refl, if_true]
          rw [← hte]
          exact j1.self_of_nhds.symm
        rcases ht.2.eq_or_lt with rfl | h2
        · refine ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp only [hg, show ¬ (2 : ℝ) ≤ 1 by norm_num, lt_irrefl, if_false,
            show (2 : ℝ) ≤ 3 by norm_num, if_true]
          rw [← hte]
          exact j2.self_of_nhds.symm
        refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [hg, if_neg (not_le.2 h1), if_pos h2]
        rw [← hte]
        rfl
  case regular =>
    have hleft : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (left H₁ H₂ ∘ b) t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (left H₁ H₂ ∘ b) t ≠ 0 := fun t ht => by
      have hI : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1, hb.pos], by linarith [ht.2, hb.pos]⟩
      have h1 := hb.contMDiffOn.contMDiffAt (Ioo_mem_nhds hI.1 hI.2)
      have hs := mem_piece H₁ H₂ (hout t ht)
      have h2 := hls.contMDiffAt ((left H₁ H₂).open_source.mem_nhds hs)
      exact ⟨h2.comp t h1, SmoothEmbedding.mfderiv_comp_ne_zero_of_injective
        (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)) (hli _ hs)
        (hb.mfderiv_ne_zero t hI)⟩
    have hright : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (right H₁ H₂ ∘ b') t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (right H₁ H₂ ∘ b') t ≠ 0 := fun t ht => by
      have hI : t ∈ Ioo (-ε) (1 + ε) :=
        ⟨by linarith [ht.1, hb'.pos], by linarith [ht.2, hb'.pos]⟩
      have h1 := hb'.contMDiffOn.contMDiffAt (Ioo_mem_nhds hI.1 hI.2)
      have hs := mem_piece' H₁ H₂ (hout' t ht)
      have h2 := hrs.contMDiffAt ((right H₁ H₂).open_source.mem_nhds hs)
      exact ⟨h2.comp t h1, SmoothEmbedding.mfderiv_comp_ne_zero_of_injective
        (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)) (hri _ hs)
        (hb'.mfderiv_ne_zero t hI)⟩
    intro t ht
    suffices ∃ f : ℝ → GluedSurface H₁ H₂, g =ᶠ[𝓝 t] f ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f t ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ≠ 0 by
      obtain ⟨f, he, h1, h2⟩ := this
      refine ⟨h1.congr_of_eventuallyEq he, ?_⟩
      rw [he.mfderiv_eq]
      exact h2
    rcases lt_or_ge t 1 with h | h
    · refine ⟨_, ?_, hleft t ⟨ht.1, h.le⟩⟩
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [hg, le_of_lt (show u < 1 from hu)]
    rcases h.eq_or_lt with rfl | h
    · refine ⟨_, ?_, hleft 1 (by norm_num)⟩
      filter_upwards [j1, Iio_mem_nhds one_lt_two] with u hu hu2
      simp only [hg, Function.comp_apply, if_pos (mem_Iio.1 hu2)]
      split_ifs with h1
      exacts [rfl, hu]
    rcases lt_or_ge t 2 with h' | h'
    · refine ⟨_, ?_, neck_regular H₁ H₂ q' hκs.contDiffAt.neg
        (by rw [deriv.fun_neg]; exact neg_ne_zero.2 (hκd t).ne')
        ⟨by linarith [(hκI t ⟨h, h'⟩).1], by linarith [(hκI t ⟨h, h'⟩).2]⟩⟩
      filter_upwards [Ioo_mem_nhds h h'] with u hu
      simp only [hg, if_neg (not_le.2 hu.1), if_pos hu.2]
      rfl
    rcases lt_or_ge t 3 with h3 | h3
    · refine ⟨_, ?_, regular_comp_sub (hright (t - 2) ⟨by linarith, by linarith⟩).1
        (hright (t - 2) ⟨by linarith, by linarith⟩).2⟩
      rcases h'.eq_or_lt with rfl | h2
      · filter_upwards [j2, Ioo_mem_nhds one_lt_two (show (2 : ℝ) < 3 by norm_num)] with u hu hu2
        simp only [hg, if_neg (not_le.2 hu2.1), Function.comp_apply, if_pos hu2.2.le]
        split_ifs with h1
        exacts [hu, rfl]
      · filter_upwards [Ioo_mem_nhds h2 h3] with u hu
        simp only [hg, if_neg (show ¬ u ≤ 1 by linarith [hu.1]), if_neg (not_lt.2 hu.1.le),
          if_pos hu.2.le, Function.comp_apply]
    rcases h3.eq_or_lt with rfl | h3
    · refine ⟨_, ?_, regular_comp_sub (c := 2) (hright (3 - 2) (by norm_num)).1
        (hright (3 - 2) (by norm_num)).2⟩
      filter_upwards [j3, Ioi_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with u hu hu2
      simp only [hg, if_neg (show ¬ u ≤ 1 by linarith [mem_Ioi.1 hu2]),
        if_neg (not_lt.2 (le_of_lt (mem_Ioi.1 hu2))), Function.comp_apply]
      split_ifs with h1
      exacts [rfl, hu]
    · refine ⟨_, ?_, neck_regular H₁ H₂ q hηs.contDiffAt (hηd t).ne'
        ⟨by linarith [(hηI t ⟨h3, ht.2⟩).1], by linarith [(hηI t ⟨h3, ht.2⟩).2]⟩⟩
      filter_upwards [Ioi_mem_nhds h3] with u hu
      simp only [hg, if_neg (show ¬ u ≤ 1 by linarith [mem_Ioi.1 hu]),
        if_neg (show ¬ u < 2 by linarith [mem_Ioi.1 hu]), if_neg (not_le.2 (mem_Ioi.1 hu))]
      rfl
  case periodic =>
    filter_upwards [((continuous_add_const (4 : ℝ)).tendsto' (0 : ℝ) 4
      (by norm_num)).eventually j4, Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos]
      with t ht ht1
    simp only [add_sub_cancel_right] at ht
    simp only [hg, if_pos ht1.2.le, if_neg (show ¬ t + 4 ≤ 1 by linarith [ht1.1]),
      if_neg (show ¬ t + 4 < 2 by linarith [ht1.1]),
      if_neg (show ¬ t + 4 ≤ 3 by linarith [ht1.1]), ← ht]
  case injective =>
    intro s hs t ht he
    by_contra hst
    wlog hlt : s < t generalizing s t
    · exact this ht hs he.symm (Ne.symm hst) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hst))
    have hI : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Ioo (-δ) (1 + δ) := fun u hu =>
      ⟨by linarith [hu.1, hb.pos], by linarith [hu.2, hb.pos]⟩
    have hI' : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Ioo (-ε) (1 + ε) := fun u hu =>
      ⟨by linarith [hu.1, hb'.pos], by linarith [hu.2, hb'.pos]⟩
    have hr16 : ∀ {r : ℝ}, r ∈ Ioo (1 / 8 : ℝ) (1 / 2) → r ∈ Ioo (1 / 16 : ℝ) 1 := fun hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hqne : q' ≠ q := W.reverse.partner_ne q
    simp only [hg] at he
    split_ifs at he with a1 c1 d1 e1 a2 c2 d2 e2 a3 c3 d3 e3 a4 c4 d4 <;>
      first
        | exact absurd hlt (by linarith)
        | skip
    all_goals
      first
        | exact hst (hb.injOn (hI _ ⟨hs.1, by assumption⟩) (hI _ ⟨ht.1, by assumption⟩)
            ((left H₁ H₂).injOn (mem_piece H₁ H₂ (hout _ ⟨hs.1, by assumption⟩))
              (mem_piece H₁ H₂ (hout _ ⟨ht.1, by assumption⟩)) he))
        | exact (disjoint_parts H₁ H₂ (hout s ⟨hs.1, by assumption⟩) (hout' 0 (by norm_num)) q'
            (hκI t ⟨by linarith, by linarith⟩)).2.1 he
        | exact (disjoint_parts H₁ H₂ (hout s ⟨hs.1, by assumption⟩)
            (hout' (t - 2) ⟨by linarith, by linarith⟩) q'
            (hκI (3 / 2) ⟨by norm_num, by norm_num⟩)).1 he
        | exact (disjoint_parts H₁ H₂ (hout s ⟨hs.1, by assumption⟩) (hout' 0 (by norm_num)) q
            (hηI t ⟨by linarith, ht.2⟩)).2.1 he
        | exact hst (hκm.injective (neg_injective (neckPoint_injective H₁ H₂
            (hr16 (hκI s ⟨by linarith, by linarith⟩))
            (hr16 (hκI t ⟨by linarith, by linarith⟩)) he).2))
        | exact (disjoint_parts H₁ H₂ (hout 0 (by norm_num))
            (hout' (t - 2) ⟨by linarith, by linarith⟩) q'
            (hκI s ⟨by linarith, by linarith⟩)).2.2 he.symm
        | exact hqne (neckPoint_injective H₁ H₂ (hr16 (hκI s ⟨by linarith, by linarith⟩))
            (hr16 (hηI t ⟨by linarith, ht.2⟩)) he).1
        | exact hst (sub_left_injective (hb'.injOn (hI' _ ⟨by linarith, by linarith⟩)
            (hI' _ ⟨by linarith, by linarith⟩) ((right H₁ H₂).injOn
              (mem_piece' H₁ H₂ (hout' _ ⟨by linarith, by linarith⟩))
              (mem_piece' H₁ H₂ (hout' _ ⟨by linarith, by linarith⟩)) he)))
        | exact (disjoint_parts H₁ H₂ (hout 0 (by norm_num))
            (hout' (s - 2) ⟨by linarith, by linarith⟩) q
            (hηI t ⟨by linarith, ht.2⟩)).2.2 he
        | exact hst (hηm.injective (neckPoint_injective H₁ H₂
            (hr16 (hηI s ⟨by linarith, hs.2⟩))
            (hr16 (hηI t ⟨by linarith, ht.2⟩)) he).2)

end BorderedFloer.Gluing
