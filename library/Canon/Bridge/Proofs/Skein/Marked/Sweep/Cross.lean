/-
The arc swept across the disc.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.ArcField
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Coords
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Stages
import Canon.Bridge.Proofs.Skein.Marked.Sweep.NullKnot
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall

/-!
# The sweep

The arc which rises over the two marks and follows the left half of the circle is swept along the
horizontal lines of the disc to the right half, which lies in the collar.

## Main results

* `Skein.MarkedBridge.exists_cross`
-/

noncomputable section

open Set Filter Function Metric Canon Canon.Skein Canon.Smoothing
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs} {δ : ℝ} {x : α.End → ℝ × ℝ}
  {a b : ℝ} {P : ℝ → ℝ × ℝ} {ρ : ℝ → ℝ} {g : ℝ → S.carrier × ℝ} {G : ℂ → S.carrier × ℝ}

/-- The knot is the rim of its disc. -/
theorem IsNullKnot.rim_eq (hk : IsNullKnot π α i δ x a b P ρ g G) (hδ : δ < 1) (u : ℝ) :
    ∃ z ∈ closedBall (0 : ℂ) 1, G z = g u :=
  ⟨turnPoint ((u - δ / 2) / (1 - δ / 2)), mem_closedBall_zero_iff.2 (norm_turnPoint _).le, by
    rw [hk.rim, mul_div_cancel₀ _ (show (1 - δ / 2 : ℝ) ≠ 0 by linarith)]; congr 1; ring⟩

/-- A point at depth `r` below a point of the wall curve is off the other components. -/
theorem IsStraightened.wallMap_notMem_otherSet (hs : IsStraightened π α δ x)
    (hk : IsNullKnot π α i δ x a b P ρ g G) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    wallMap π r (P u) ∉ otherSet α i := fun h => by
  obtain ⟨p, hp, hpi, k, hk'⟩ := hs.eq_end_of_wallMap_mem_otherSet hr (hk.wall_height u) h
  exact hk.wall_avoid u p hp hpi k hk'

theorem turnPoint_quarter : turnPoint (1 / 4) = Complex.I := by
  rw [turnPoint, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem turnPoint_neg_quarter : turnPoint (-1 / 4) = -Complex.I := by
  rw [turnPoint, show 2 * Real.pi * (-1 / 4) = -(Real.pi / 2) by ring]
  push_cast
  rw [← neg_div]
  exact Complex.exp_neg_pi_div_two_mul_I

/-- Over the disc the slid arc follows the left half of the circle. -/
theorem IsCorner.slideCurve_eq (hs : IsStraightened π α δ x)
    (hk : IsNullKnot π α i δ x a b P ρ g G) (hend : ∀ s, (i, s) ∈ collarEnds π α) {sA sB : ℝ}
    (hm : IsMarks π α i a b P ρ sA sB) {χ : ℝ → ℝ} {κ d : ℝ} {e : ℂ × ℝ → S.carrier × ℝ}
    (hχp : ∀ t, χ (t + 1) = χ t + (1 - δ / 2)) (herim : ∀ t, e (turnPoint t, 0) = g (χ t))
    (heform : ∀ t, |t - 1 / 4| < d ∨ |t + 1 / 4| < d → ∀ r ∈ Ico (2 / 3 : ℝ) (4 / 3),
      χ t ∈ Ioo a b ∧ ρ (χ t) + κ * (1 - r) ∈ Ioo 0 δ ∧
        e (r • turnPoint t, 0) = wallMap π ((ρ (χ t) + κ * (1 - r)) / δ) (P (χ t)))
    {y w R tL tR ψ : ℝ → ℝ} (hc : IsCorner δ χ ρ a b sA sB κ d y w R tL tR ψ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hRτ : R τ < 4 / 3) :
    e (R τ • turnPoint (tL τ), 0) = slideCurve π α i δ P χ tL ψ τ := by
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  have hlta := hk.lt_a
  have hltb := hk.b_lt
  have ha := hm.a_lt
  have hAB := hm.lt
  have hb := hm.lt_b
  have hper : ∀ u, g (u + (1 - δ / 2)) = g u := hk.periodic
  obtain ⟨kb, hkb⟩ := hk.wall_of_ge
  by_cases hR : R τ = 1
  · rw [hR, one_smul, herim, slideCurve]
    by_cases hF : ψ τ < δ
    · obtain ⟨hv, hψv, -⟩ := hc.first τ hτ hF
      rw [hR, sub_self, mul_zero, add_zero] at hψv
      rw [if_pos hF]
      by_cases hv1 : χ (tL τ) + (1 - δ / 2) ≤ 1
      · rw [hψv, ← hper (χ (tL τ)), hk.eq_wall _ ⟨by linarith, hv1⟩]
      · have hvb : b ≤ χ (tL τ) + (1 - δ / 2) := by linarith
        rw [hk.depth_of_ge _ hvb, add_sub_cancel_right] at hψv
        rw [hψv, hk.eq_arc _ ⟨by linarith, by linarith⟩, hkb _ hvb]
        have hst := hs.straight (i, false) (hend false) (χ (tL τ)) ⟨by linarith, by linarith⟩
        rw [cond_false] at hst
        rw [hst]
        refine (hs.wallMap_eq_iff ⟨div_nonneg (by linarith) hδ.le, ?_⟩
          ⟨div_nonneg (by linarith) hδ.le, ?_⟩ _ _).2 ⟨rfl, kb, rfl⟩
        all_goals rw [div_lt_iff₀ hδ]; linarith
    · rw [if_neg hF]
      by_cases hT : 1 - δ < ψ τ
      · obtain ⟨hv, hψv, -⟩ := hc.last τ hτ hT
        rw [hR, sub_self, mul_zero, add_zero] at hψv
        rw [if_pos hT]
        by_cases hv1 : 1 - δ / 2 ≤ χ (tL τ)
        · rw [hψv, hk.eq_wall _ ⟨hv1, by linarith⟩]
        · have hva : χ (tL τ) ≤ a := by linarith
          rw [hk.depth_of_le _ hva] at hψv
          have hψ : ψ τ = χ (tL τ) := by linarith
          rw [hψ, hk.eq_arc _ ⟨by linarith, by linarith⟩, hk.wall_of_le _ hva]
          have hst := hs.straight (i, true) (hend true) (1 - χ (tL τ))
            ⟨by linarith, by linarith⟩
          rwa [cond_true, sub_sub_cancel] at hst
      · obtain ⟨-, hψ⟩ := hc.middle τ hτ ⟨not_lt.1 hF, not_lt.1 hT⟩
        rw [if_neg hT, hψ, hk.eq_arc _ ⟨by linarith, by linarith⟩]
  · obtain ⟨hR23, h⟩ := hc.mark τ hτ hR
    rw [slideCurve]
    rcases h with ⟨-, hL', hF⟩ | ⟨-, hL', hT⟩
    · obtain ⟨-, hψv, -⟩ := hc.first τ hτ hF
      obtain ⟨-, -, he⟩ := heform (tL τ + 1)
        (.inl (by rwa [show tL τ + 1 - 1 / 4 = tL τ + 3 / 4 by ring])) (R τ)
        ⟨hR23, hRτ⟩
      rw [(turnPoint_eq_iff (t' := tL τ)).2 ⟨1, by push_cast; ring⟩] at he
      rw [if_pos hF, he, hχp, hψv]
    · obtain ⟨-, hψv, -⟩ := hc.last τ hτ hT
      obtain ⟨-, -, he⟩ := heform (tL τ) (.inr hL') (R τ) ⟨hR23, hRτ⟩
      rw [if_neg (by linarith), if_pos hT, he, hψv]

/-- Outside the circle the slid arc runs down the two segments below the marks. -/
theorem IsCorner.slideCurve_outside (hs : IsStraightened π α δ x)
    (hk : IsNullKnot π α i δ x a b P ρ g G) {sA sB : ℝ} (hm : IsMarks π α i a b P ρ sA sB)
    {χ : ℝ → ℝ} {κ d : ℝ} (hχp : ∀ t, χ (t + 1) = χ t + (1 - δ / 2)) (hχA : χ (-1 / 4) = sA)
    (hχB : χ (1 / 4) = sB) (hκ : 0 < κ) (hd8 : d ≤ 1 / 8)
    {y w R tL tR ψ : ℝ → ℝ} (hc : IsCorner δ χ ρ a b sA sB κ d y w R tL tR ψ) :
    ∀ τ ∈ Icc (0 : ℝ) 1, 1 < |y τ| → ∃ u, (u = sA ∨ u = sB) ∧ ∃ r ∈ Ico 0 (ρ u),
      (τ ∈ Ioo (0 : ℝ) 1 → 0 < r) ∧
      slideCurve π α i δ P χ tL ψ τ = wallMap π (r / δ) (P u) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, 1 < |y σ| →
        slideCurve π α i δ P χ tL ψ σ = wallMap π (r / δ) (P u) → σ = τ := by
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  have hlta := hk.lt_a
  have hltb := hk.b_lt
  have ha := hm.a_lt
  have hAB := hm.lt
  have hb := hm.lt_b
  have hρA := hk.depth_mem sA ⟨by linarith, by linarith⟩
  have hρB := hk.depth_mem sB ⟨by linarith, by linarith⟩
  have h00 : ((0 : ℝ) ∈ Icc (0 : ℝ) 1) := left_mem_Icc.2 zero_le_one
  have h11 : ((1 : ℝ) ∈ Icc (0 : ℝ) 1) := right_mem_Icc.2 zero_le_one
  have hψmono : StrictMonoOn ψ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.contDiff_param.continuous.continuousOn
      fun t ht => hc.deriv_param t (interior_subset ht)
  have hone : ∀ τ ∈ Icc (0 : ℝ) 1, 1 < |y τ| →
      (1 < y τ ∧ ψ τ < δ ∧ ψ τ ∈ Ico 0 (ρ sB) ∧
        slideCurve π α i δ P χ tL ψ τ = wallMap π (ψ τ / δ) (P sB)) ∨
      (y τ < -1 ∧ 1 - δ < ψ τ ∧ 1 - ψ τ ∈ Ico 0 (ρ sA) ∧
        slideCurve π α i δ P χ tL ψ τ = wallMap π ((1 - ψ τ) / δ) (P sA)) := by
    intro τ hτ h
    have hpl := congrArg Complex.im (hc.polar_right τ)
    rcases lt_abs.1 h with h | h
    · obtain ⟨hR', hL'⟩ := hc.top τ h.le
      rw [hR', turnPoint_quarter, Complex.smul_im] at hpl
      simp only [Complex.I_im, smul_eq_mul, mul_one] at hpl
      obtain ⟨-, hm'⟩ := hc.mark τ hτ (by linarith)
      have hF : ψ τ < δ := by
        rcases hm' with ⟨-, -, hF⟩ | ⟨h2, -, -⟩
        · exact hF
        · rw [hR', abs_lt] at h2; linarith
      obtain ⟨-, hψv, -⟩ := hc.first τ hτ hF
      rw [hL', show χ (-3 / 4) + (1 - δ / 2) = sB by
        rw [← hχp, show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, hχB]] at hψv
      refine .inl ⟨h, hF, ⟨?_, by nlinarith⟩, ?_⟩
      · rw [← hc.param_zero]; exact hψmono.monotoneOn h00 hτ hτ.1
      · rw [slideCurve, if_pos hF, hL', show χ (-3 / 4) + (1 - δ / 2) = sB by
          rw [← hχp, show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, hχB]]
    · obtain ⟨hR', hL'⟩ := hc.bottom τ (by linarith)
      rw [hR', turnPoint_neg_quarter, Complex.smul_im] at hpl
      simp only [Complex.neg_im, Complex.I_im, smul_eq_mul, mul_neg, mul_one] at hpl
      obtain ⟨-, hm'⟩ := hc.mark τ hτ (by linarith)
      have hT : 1 - δ < ψ τ := by
        rcases hm' with ⟨h2, -, -⟩ | ⟨-, -, hT⟩
        · rw [hR', abs_lt] at h2; linarith
        · exact hT
      obtain ⟨-, hψv, -⟩ := hc.last τ hτ hT
      rw [hL', hχA] at hψv
      refine .inr ⟨by linarith, hT, ⟨?_, by nlinarith⟩, ?_⟩
      · have := hψmono.monotoneOn hτ h11 hτ.2; rw [hc.param_one] at this; linarith
      · rw [slideCurve, if_neg (by linarith), if_pos hT, hL', hχA]
  have hne : ∀ r r' : ℝ, r ∈ Ico 0 (ρ sA) → r' ∈ Ico 0 (ρ sB) →
      wallMap π (r / δ) (P sA) ≠ wallMap π (r' / δ) (P sB) := fun r r' hr hr' h => by
    obtain ⟨-, k, hk'⟩ := (hs.wallMap_eq_iff
      ⟨div_nonneg hr.1 hδ.le, by rw [div_lt_iff₀ hδ]; linarith [hr.2, hρA.2]⟩
      ⟨div_nonneg hr'.1 hδ.le, by rw [div_lt_iff₀ hδ]; linarith [hr'.2, hρB.2]⟩ _ _).1 h
    exact hAB.ne' (hk.wall_injective sB ⟨by linarith, by linarith⟩ sA
      ⟨by linarith, by linarith⟩ k hk')
  have hinj : ∀ r r' u, r ∈ Ico 0 (ρ u) → r' ∈ Ico 0 (ρ u) → ρ u ≤ δ / 2 →
      wallMap π (r / δ) (P u) = wallMap π (r' / δ) (P u) → r = r' :=
    fun r r' u hr hr' hu h => (div_left_inj' hδ.ne').1 ((hs.wallMap_eq_iff
      ⟨div_nonneg hr.1 hδ.le, by rw [div_lt_iff₀ hδ]; linarith [hr.2]⟩
      ⟨div_nonneg hr'.1 hδ.le, by rw [div_lt_iff₀ hδ]; linarith [hr'.2]⟩ _ _).1 h).1
  intro τ hτ h
  rcases hone τ hτ h with ⟨-, -, hr, he⟩ | ⟨-, -, hr, he⟩
  · refine ⟨sB, .inr rfl, ψ τ, hr, fun h' => ?_, he, fun σ hσ hσy hσe => ?_⟩
    · rw [← hc.param_zero]; exact hψmono h00 hτ h'.1
    · rcases hone σ hσ hσy with ⟨-, -, hr', he'⟩ | ⟨-, -, hr', he'⟩
      · exact hψmono.injOn hσ hτ (hinj _ _ _ hr' hr hρB.2 (he'.symm.trans hσe))
      · exact absurd (he'.symm.trans hσe) (hne _ _ hr' hr)
  · refine ⟨sA, .inl rfl, 1 - ψ τ, hr, fun h' => ?_, he, fun σ hσ hσy hσe => ?_⟩
    · have := hψmono hτ h11 h'.2; rw [hc.param_one] at this; linarith
    · rcases hone σ hσ hσy with ⟨-, -, hr', he'⟩ | ⟨-, -, hr', he'⟩
      · exact absurd (he'.symm.trans hσe).symm (hne _ _ hr hr')
      · exact hψmono.injOn hσ hτ
          (by linarith [hinj _ _ _ hr' hr hρA.2 (he'.symm.trans hσe)])

/-- **The sweep.**  A path of admissible arcs carries the slid arc into the collar. -/
theorem exists_cross (hs : IsStraightened π α δ x) (hk : IsNullKnot π α i δ x a b P ρ g G)
    (hend : ∀ s, (i, s) ∈ collarEnds π α) {sA sB : ℝ} (hm : IsMarks π α i a b P ρ sA sB)
    {χ : ℝ → ℝ} {κ d τ₀ : ℝ} {e : ℂ × ℝ → S.carrier × ℝ}
    (hχp : ∀ t, χ (t + 1) = χ t + (1 - δ / 2)) (hχmono : Monotone χ) (hχA : χ (-1 / 4) = sA)
    (hχB : χ (1 / 4) = sB) (hκ : 0 < κ) (hd : 0 < d) (hd8 : d ≤ 1 / 8) (hτ₀ : 0 < τ₀)
    (hed : ∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ₀) τ₀,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) thickeningModel ∞ e p)
    (hei : InjOn e (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ₀) τ₀))
    (heint : ∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ₀) τ₀, (𝓡∂ 2).IsInteriorPoint (e p).1)
    (herim : ∀ t, e (turnPoint t, 0) = g (χ t))
    (hein : ∀ z ∈ ball (0 : ℂ) 1, e (z, 0) ∉ otherSet α i ∧ e (z, 0) ∉ range g ∧
      ∀ u, u = sA ∨ u = sB → ∀ r ∈ Ico 0 (ρ u), e (z, 0) ≠ wallMap π (r / δ) (P u))
    (heform : ∀ t, |t - 1 / 4| < d ∨ |t + 1 / 4| < d → ∀ r ∈ Ico (2 / 3 : ℝ) (4 / 3),
      χ t ∈ Ioo a b ∧ ρ (χ t) + κ * (1 - r) ∈ Ioo 0 δ ∧
        e (r • turnPoint t, 0) = wallMap π ((ρ (χ t) + κ * (1 - r)) / δ) (P (χ t)))
    {y w R tL tR ψ : ℝ → ℝ} (hc : IsCorner δ χ ρ a b sA sB κ d y w R tL tR ψ)
    {G₁ : ℝ → FramedPoint S.carrier}
    (h₁ : IsFieldPath α i (fun t => inclPoint (α.arc i t)) G₁)
    (hG₁ : ∀ t ∈ Icc (0 : ℝ) 1, (G₁ t).proj = slideCurve π α i δ P χ tL ψ t) :
    ∃ G₂ : ℝ → FramedPoint S.carrier,
      IsFieldPath α i (fun t => inclPoint (α.arc i t)) G₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (G₂ t).proj.1 ∈ π '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  classical
  have hδ := hs.pos
  have hδ4 := hs.lt_quarter
  have hlta := hk.lt_a
  have hltb := hk.b_lt
  have ha := hm.a_lt
  have hAB := hm.lt
  have hb := hm.lt_b
  have hρA := hk.depth_mem sA ⟨by linarith, by linarith⟩
  have hρB := hk.depth_mem sB ⟨by linarith, by linarith⟩
  -- below the marks there is room for the whole disc
  have hyA : 5 / 4 < 1 + ρ sA / κ := by
    have h := (heform (-1 / 4) (.inr (by rw [abs_lt]; constructor <;> linarith)) (31 / 24)
      ⟨by norm_num, by norm_num⟩).2.1.1
    rw [hχA] at h
    have : 1 / 4 < ρ sA / κ := by rw [lt_div_iff₀ hκ]; linarith
    linarith
  have hyB : 5 / 4 < 1 + ρ sB / κ := by
    have h := (heform (1 / 4) (.inl (by rw [abs_lt]; constructor <;> linarith)) (31 / 24)
      ⟨by norm_num, by norm_num⟩).2.1.1
    rw [hχB] at h
    have : 1 / 4 < ρ sB / κ := by rw [lt_div_iff₀ hκ]; linarith
    linarith
  set L : ℝ := 2 + (ρ sA + ρ sB) / κ with hLdef
  have hLsum : L = (1 + ρ sA / κ) + (1 + ρ sB / κ) := by rw [hLdef, add_div]; ring
  have hL : 0 < L := by linarith
  have hy : ∀ τ, y τ = 1 + ρ sB / κ - L * τ := hc.height_eq
  have hy0 : y 0 = 1 + ρ sB / κ := by rw [hy]; ring
  have hy1 : y 1 = -(1 + ρ sA / κ) := by rw [hy]; linarith
  have hys : ContDiff ℝ ∞ y := by
    rw [show y = fun τ => 1 + ρ sB / κ - L * τ from funext hy]; fun_prop
  have hyder : ∀ τ, HasDerivAt y (-L) τ := fun τ => by
    rw [show y = fun τ => 1 + ρ sB / κ - L * τ from funext hy]
    simpa using ((hasDerivAt_id τ).const_mul L).const_sub (1 + ρ sB / κ)
  -- points of the disc
  set z : ℝ → ℝ → ℂ := fun u τ => ⟨(2 * u - 1) * w τ, y τ⟩
  have hz0 : ∀ τ, z 0 τ = R τ • turnPoint (tL τ) := fun τ => by
    rw [hc.polar_left τ]; exact Complex.ext (by simp [z]) (by simp [z])
  have hz1 : ∀ τ, z 1 τ = R τ • turnPoint (tR τ) := fun τ => by
    rw [hc.polar_right τ]; exact Complex.ext (by norm_num [z]) (by simp [z])
  have hzle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, |y τ| ≤ 1 → ‖z u τ‖ ≤ 1 := fun u hu τ h => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (2 * u - 1) * (2 * u - 1) ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [hc.width_le τ h, mul_le_of_le_one_left (mul_self_nonneg (w τ)) h1]
  have hzaxis : ∀ u τ, 1 ≤ |y τ| → z u τ = z 0 τ := fun u τ h => by
    simp [z, hc.width_eq_zero τ h]
  have hzball : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, |y τ| < 5 / 4 → z u τ ∈ ball (0 : ℂ) (4 / 3) := by
    intro u hu τ h
    rw [mem_ball_zero_iff]
    rcases le_or_gt |y τ| 1 with h1 | h1
    · linarith [hzle u hu τ h1]
    · have : z u τ = (y τ : ℂ) * Complex.I :=
        Complex.ext (by simp [z, hc.width_eq_zero τ h1.le]) (by simp [z])
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
  have h00 : ((0 : ℝ) ∈ Icc (0 : ℝ) 1) := left_mem_Icc.2 zero_le_one
  have h11 : ((1 : ℝ) ∈ Icc (0 : ℝ) 1) := right_mem_Icc.2 zero_le_one
  have hzmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, |y τ| < 5 / 4 →
      ((z u τ, 0) : ℂ × ℝ) ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ₀) τ₀ :=
    fun u hu τ h => ⟨hzball u hu τ h, by linarith, hτ₀⟩
  have hRlt : ∀ τ, |y τ| < 5 / 4 → R τ < 4 / 3 := fun τ h => by
    have h1 := hzball 1 h11 τ h
    rw [hz1, mem_ball_zero_iff, norm_smul, norm_turnPoint, mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans_lt h1
  have hleft : ∀ τ ∈ Icc (0 : ℝ) 1, |y τ| < 5 / 4 →
      e (z 0 τ, 0) = slideCurve π α i δ P χ tL ψ τ := fun τ hτ h => by
    rw [hz0]
    exact hc.slideCurve_eq hs hk hend hm hχp herim heform hτ (hRlt τ h)
  have hout := hc.slideCurve_outside hs hk hm hχp hχA hχB hκ hd8
  -- the curves of the sweep
  set Γ : ℝ × ℝ → S.carrier × ℝ := fun p =>
    if |y p.2| < 5 / 4 then e (z p.1 p.2, 0) else slideCurve π α i δ P χ tL ψ p.2
  have hΓ0 : ∀ τ ∈ Icc (0 : ℝ) 1, Γ (0, τ) = (G₁ τ).proj := fun τ hτ => by
    rw [hG₁ τ hτ]
    by_cases h : |y τ| < 5 / 4
    · simp only [Γ, if_pos h, hleft τ hτ h]
    · simp only [Γ, if_neg h]
  have hΓout : ∀ u, ∀ τ ∈ Icc (0 : ℝ) 1, 1 ≤ |y τ| →
      Γ (u, τ) = slideCurve π α i δ P χ tL ψ τ := fun u τ hτ h => by
    by_cases h' : |y τ| < 5 / 4
    · simp only [Γ, if_pos h', hzaxis u τ h, hleft τ hτ h']
    · simp only [Γ, if_neg h']
  have hΓin : ∀ u τ, |y τ| ≤ 1 → Γ (u, τ) = e (z u τ, 0) := fun u τ h => by
    simp only [Γ, if_pos (show |y τ| < 5 / 4 by linarith)]
  have hdisc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, |y τ| ≤ 1 → e (z u τ, 0) ∉ otherSet α i ∧
      ∀ v, v = sA ∨ v = sB → ∀ r ∈ Ico 0 (ρ v), e (z u τ, 0) ≠ wallMap π (r / δ) (P v) := by
    intro u hu τ h
    rcases (hzle u hu τ h).lt_or_eq with h' | h'
    · obtain ⟨h1, -, h3⟩ := hein _ (mem_ball_zero_iff.2 h')
      exact ⟨h1, h3⟩
    · obtain ⟨t, ht⟩ : ∃ t, turnPoint t = z u τ := ⟨turnAngle (z u τ), by
        conv_rhs => rw [← norm_smul_turnPoint_turnAngle (z u τ), h', one_smul]⟩
      obtain ⟨z', hz', hzg⟩ := hk.rim_eq (by linarith) (χ t)
      rw [← ht, herim, ← hzg]
      refine ⟨hk.off z' hz', fun v hv r hr => hk.off_segment z' hz' v ?_ r hr⟩
      rcases hv with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  -- the engine
  set j₀ : ℝ := (1 + ρ sB / κ - 5 / 4) / L with hj₀
  set k₀ : ℝ := (1 + ρ sB / κ - 9 / 8) / L with hk₀
  set k₁ : ℝ := (1 + ρ sB / κ + 9 / 8) / L with hk₁
  set j₁ : ℝ := (1 + ρ sB / κ + 5 / 4) / L with hj₁
  have hJ : ∀ τ, τ ∈ Ioo j₀ j₁ ↔ |y τ| < 5 / 4 := fun τ => by
    rw [abs_lt, hy, mem_Ioo, hj₀, hj₁, div_lt_iff₀ hL, lt_div_iff₀ hL]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hK : ∀ τ, τ ∈ Icc k₀ k₁ ↔ |y τ| ≤ 9 / 8 := fun τ => by
    rw [abs_le, hy, mem_Icc, hk₀, hk₁, div_le_iff₀ hL, le_div_iff₀ hL]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hUo : IsOpen (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ₀) τ₀) := isOpen_ball.prod isOpen_Ioo
  have hG₁s := h₁.contMDiffOn_right
  have hF₁ := h₁.isArcField_right
  have hli : ∀ τ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![mfderivWithin 𝓘(ℝ) thickeningModel (fun s => Γ (0, s)) (Icc 0 1) τ (1 : ℝ),
        (G₁ τ).2] := fun τ hτ => by
    rw [mfderivWithin_congr (fun s hs => hΓ0 s hs) (hΓ0 τ hτ)]
    exact hF₁.independent τ hτ
  obtain ⟨σ, Φ, -, hσm, hσ0, hσ1, hΦ, hΦ0, hΦp, hΦi, hΦrest, -⟩ :=
    exists_framing_move (I := thickeningModel) (K := e)
      (fun p hp => (hed p hp).contMDiffAt.contMDiffWithinAt) hUo.uniqueDiffOn
      (fun p hp => by
        rw [mfderivWithin_of_mem_nhds (hUo.mem_nhds hp)]
        exact ((hed p hp).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (ℓ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (Γ := Γ) hG₁s
      (fun τ hτ => (hΓ0 τ hτ).symm) hli
      (show j₀ < k₀ from (div_lt_div_iff_of_pos_right hL).2 (by linarith))
      (show k₁ < j₁ from (div_lt_div_iff_of_pos_right hL).2 (by linarith))
      (c := fun p => ((z p.1 p.2, 0) : ℂ × ℝ))
      ((Complex.equivRealProdCLM.symm.contDiff.comp
        ((((contDiff_const.mul contDiff_fst).sub contDiff_const).mul
          (hc.contDiff_width.comp contDiff_snd)).prodMk (hys.comp contDiff_snd))).prodMk
            contDiff_const).contDiffOn
      (fun p hp => hzmem _ hp.1 _ ((hJ _).1 hp.2.2))
      (fun u _ τ hτ => if_pos ((hJ τ).1 hτ.2))
      (fun u _ τ hτ h => by
        have h1 : 1 ≤ |y τ| := by have := mt (hK τ).2 h; linarith [not_le.1 this]
        rw [hΓout u τ hτ h1, hΓout 0 τ hτ h1])
      (fun u _ τ _ h => by
        have h1 : 1 ≤ |y τ| := by have := mt (hK τ).2 h; linarith [not_le.1 this]
        simp only [hzaxis u τ h1])
      (fun u _ τ hτ => by
        have hw := (hc.contDiff_width.differentiable (by simp) τ).hasDerivAt
        have h1 : HasDerivAt (fun s => ((z u s, 0) : ℂ × ℝ))
            (Complex.equivRealProdCLM.symm ((2 * u - 1) * deriv w τ, -L), 0) τ :=
          (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt τ
            ((hw.const_mul (2 * u - 1)).prodMk (hyder τ))).prodMk (hasDerivAt_const τ 0)
        rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ.1)]
        simp [hL.ne'])
  refine ⟨fun t => Φ (1, t), h₁.trans ⟨Φ, hΦ, fun t ht => hΦ0 t ht, fun t _ => rfl, ?_⟩,
    fun τ hτ => ?_⟩
  · intro u hu
    have hu' := hσm u
    have hproj : ∀ τ ∈ Icc (0 : ℝ) 1, (Φ (u, τ)).proj = Γ (σ u, τ) := fun τ hτ => hΦp u hu τ hτ
    have hfar : ∀ b', endTime b' ∉ Ioo j₀ j₁ := fun b' h => by
      have := abs_lt.1 ((hJ _).1 h)
      cases b'
      · rw [show endTime false = (0 : ℝ) from rfl, hy0] at this; linarith
      · rw [show endTime true = (1 : ℝ) from rfl, hy1] at this; linarith
    have hΦend : ∀ b', Φ (u, endTime b') = G₁ (endTime b') := fun b' =>
      hΦrest u hu _ (endTime_mem_Icc b') (hfar b')
    have hh : ∀ q, fieldHeight α i (fun t => Φ (u, t)) q = fieldHeight α i G₁ q := fun q => by
      simp only [fieldHeight, hΦend]
    refine ⟨fun s hsI t htI he => ?_, fun τ hτ => ?_, fun τ hτ => ?_,
      fun b' => by simp only [hΦend]; exact hF₁.end_mem b',
      fun b' q hq hq' => by simp only [hΦend, hh]; exact hF₁.end_height b' q hq hq',
      fun b' => ?_, fun τ hτ => ?_, fun b' => by simp only [hΦend]; exact hF₁.vertical b'⟩
    · simp only [hproj s hsI, hproj t htI] at he
      have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ (σ u, s) = Γ (σ u, t) →
          |y s| ≤ 1 → s = t := by
        intro s hsI t htI he hs1
        rcases le_or_gt |y t| 1 with ht1 | ht1
        · rw [hΓin _ _ hs1, hΓin _ _ ht1] at he
          have := congrArg (fun p : ℂ × ℝ => p.1.im)
            (hei (hzmem _ hu' s (by linarith)) (hzmem _ hu' t (by linarith)) he)
          simp only [z] at this
          rw [hy, hy] at this
          exact mul_left_cancel₀ hL.ne' (by linarith)
        · obtain ⟨v, hv, r, hr, -, he', -⟩ := hout t htI ht1
          rw [hΓin _ _ hs1, hΓout _ _ htI ht1.le, he'] at he
          exact absurd he ((hdisc _ hu' s hs1).2 v hv r hr)
      rcases le_or_gt |y s| 1 with hs1 | hs1
      · exact key s hsI t htI he hs1
      rcases le_or_gt |y t| 1 with ht1 | ht1
      · exact (key t htI s hsI he.symm ht1).symm
      obtain ⟨v, hv, r, hr, -, he', huniq⟩ := hout t htI ht1
      rw [hΓout _ _ hsI hs1.le, hΓout _ _ htI ht1.le, he'] at he
      exact huniq s hsI hs1 he
    · show (Φ (u, τ)).proj ∉ _
      rw [hproj τ hτ]
      rcases le_or_gt |y τ| 1 with h | h
      · rw [hΓin _ _ h]; exact (hdisc _ hu' τ h).1
      · obtain ⟨v, hv, r, hr, -, he', -⟩ := hout τ hτ h
        rw [hΓout _ _ hτ h.le, he']
        refine hs.wallMap_notMem_otherSet hk ⟨div_nonneg hr.1 hδ.le, ?_⟩ v
        rw [div_le_one hδ]
        rcases hv with rfl | rfl <;> linarith [hr.2, hρA.2, hρB.2]
    · show (𝓡∂ 2).IsInteriorPoint (Φ (u, τ)).proj.1
      rw [hproj τ (Ioo_subset_Icc_self hτ)]
      rcases le_or_gt |y τ| 1 with h | h
      · rw [hΓin _ _ h]; exact heint _ (hzmem _ hu' τ (by linarith))
      · obtain ⟨v, hv, r, hr, hr0, he', -⟩ := hout τ (Ioo_subset_Icc_self hτ) h
        rw [hΓout _ _ (Ioo_subset_Icc_self hτ) h.le, he']
        refine hs.isInteriorPoint_wallMap ⟨div_pos (hr0 hτ) hδ, ?_⟩ _
        rw [div_lt_iff₀ hδ]
        rcases hv with rfl | rfl <;> linarith [hr.2, hρA.2, hρB.2]
    · show (arcVelocity (fun t => (Φ (u, t)).proj) (endTime b')).1 0 ≠ 0
      have hev : (fun t => (Φ (u, t)).proj) =ᶠ[𝓝[Icc 0 1] endTime b'] fun t => (G₁ t).proj := by
        have hopen : IsOpen {t : ℝ | 1 < |y t|} := isOpen_lt continuous_const hys.continuous.abs
        have hmem : 1 < |y (endTime b')| := by
          have := mt (hJ _).2 (hfar b'); linarith [not_lt.1 this]
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem)]
          with t ht ht'
        rw [hproj t ht, hΓout _ _ ht (le_of_lt ht'), hG₁ t ht]
      rw [arcVelocity, hev.mfderivWithin_eq (congrArg Bundle.TotalSpace.proj (hΦend b'))]
      exact hF₁.transverse b'
    · show LinearIndependent ℝ ![arcVelocity (fun t => (Φ (u, t)).proj) τ, (Φ (u, τ)).2]
      rw [arcVelocity, mfderivWithin_congr (fun s hsI => hproj s hsI) (hproj τ hτ)]
      exact hΦi u hu τ hτ
  · show (Φ (1, τ)).proj.1 ∈ _
    rw [hΦp 1 h11 τ hτ, hσ1]
    rcases le_or_gt |y τ| 1 with h | h
    · rw [hΓin _ _ h, hz1]
      by_cases hR : R τ = 1
      · rw [hR, one_smul, herim]
        have h1 : sA ≤ χ (tR τ) := hχA ▸ hχmono (hc.right_mem τ).1
        have h2 : χ (tR τ) ≤ sB := hχB ▸ hχmono (hc.right_mem τ).2
        have hu' : χ (tR τ) ∈ Icc (1 - δ / 2) 1 := ⟨by linarith, by linarith⟩
        rw [hk.eq_wall _ hu']
        refine ⟨(_, _), ⟨trivial, div_nonneg (hk.depth_mem _ hu').1.le hδ.le, ?_⟩, rfl⟩
        rw [div_lt_one hδ]; linarith [(hk.depth_mem _ hu').2]
      · obtain ⟨hR23, hm'⟩ := hc.mark τ hτ hR
        obtain ⟨-, hdep, he⟩ := heform (tR τ) (hm'.imp (fun h => h.1) fun h => h.1) (R τ)
          ⟨hR23, hRlt τ (by linarith)⟩
        rw [he]
        exact ⟨(_, _), ⟨trivial, div_nonneg hdep.1.le hδ.le, (div_lt_one hδ).2 hdep.2⟩, rfl⟩
    · obtain ⟨v, hv, r, hr, -, he', -⟩ := hout τ hτ h
      rw [hΓout _ _ hτ h.le, he']
      refine ⟨(_, _), ⟨trivial, div_nonneg hr.1 hδ.le, ?_⟩, rfl⟩
      rw [div_lt_one hδ]
      rcases hv with rfl | rfl <;> linarith [hr.2, hρA.2, hρB.2]

end Skein.MarkedBridge
