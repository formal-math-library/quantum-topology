import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.GLUB.ChartCoefficients
import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart

/-!
# Pieces from joined chart families are joined

The coefficients of a chart family are read at the nearest point of a compact part of the strip
and cut outside a ball, so that they are functions of the point that see only the end charts
beyond a time.  For two joined chart families they then agree at the common end, and two pieces
with these coefficients and jets small at the ends are joined.

## Main definitions

* `FloerAnalysis.GLUB.IsClampedChart c Φ J R r`: `c` are the coefficients of the chart family.

## Main results

* `FloerAnalysis.GLUB.exists_coefficients_congr`: coefficients from equal functions.
* `FloerAnalysis.GLUB.exists_isClampedChart`: they exist.
* `FloerAnalysis.GLUB.IsClampedChart.eq_chart`: they are those of the chart on the ball.
* `FloerAnalysis.GLUB.isJoined_of_isJoinedChart`: joined pieces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory

noncomputable section

namespace FloerAnalysis.GLUB

/-- The nearest point of the strip with time at most `R` in absolute value. -/
def clampStrip (R : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  clampTime R (max 0 (min 1 q.1), q.2)

/-- A function of the point and the value read at the clamped point, and zero outside the ball of
values. -/
def clampedCut {E G : Type*} [NormedAddCommGroup E] [Zero G] (R r : ℝ) (f : (ℝ × ℝ) × E → G)
    (q : ℝ × ℝ) (v : E) : G :=
  (closedBall (0 : E) r).indicator (fun v => f (clampStrip R q, v)) v

theorem clampStrip_of_mem {R : ℝ} {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    clampStrip R q = clampTime R q := by
  simp only [clampStrip]
  rw [min_eq_right hq.2, max_eq_right hq.1]

theorem clampStrip_of_le {R : ℝ} (hR : 0 ≤ R) {q : ℝ × ℝ} (h : R ≤ q.2) :
    clampStrip R q = (max 0 (min 1 q.1), R) := by
  simp only [clampStrip, clampTime]
  rw [min_eq_left h, max_eq_right (show -R ≤ R by linarith)]

theorem clampStrip_of_le_neg {R : ℝ} (hR : 0 ≤ R) {q : ℝ × ℝ} (h : q.2 ≤ -R) :
    clampStrip R q = (max 0 (min 1 q.1), -R) := by
  simp only [clampStrip, clampTime]
  rw [min_eq_right (show q.2 ≤ R by linarith), max_eq_left h]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞}

/-- `c` are the coefficients of the chart family `Φ` for `J` with time `R` on the ball of radius
`r`, clamped beyond `R + 1` and cut outside the ball, with their derivatives in the value. -/
structure IsClampedChart
    (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z)
    (R r : ℝ) : Prop where
  radius_eq : c.radius = r
  a_eq : c.a = clampedCut (R + 1) r (chartA Φ J)
  b_eq : c.b = clampedCut (R + 1) r (chartB Φ J)
  Da_eq : c.Da = fun q v => fderivWithin ℝ (c.a q) (closedBall 0 r) v
  Db_eq : c.Db = fun q v => fderivWithin ℝ (c.b q) (closedBall 0 r) v

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the strip and the ball the clamped functions of the chart are those of the chart. -/
theorem clampedCut_eq_chart (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ) {q : ℝ × ℝ}
    (hq : q.1 ∈ Icc (0 : ℝ) 1) {v : Fin d → ℂ} (hv : v ∈ closedBall (0 : Fin d → ℂ) r) :
    clampedCut (R + 1) r (chartA Φ J) q v = chartA Φ J (q, v) ∧
      clampedCut (R + 1) r (chartB Φ J) q v = chartB Φ J (q, v) := by
  have h := chart_coefficients_eq_clamp_of_ends (J := J) hD.time_nonneg hD.isOpen_source
    hD.contMDiffOn hD.static_pos hD.static_neg
    (hD.subset_source ⟨⟨hq, mem_univ _⟩, (closedBall_subset_ball hr) hv⟩)
  simp only [clampedCut, indicator_of_mem hv, clampStrip_of_mem hq]
  exact ⟨h.1.symm, h.2.symm⟩

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Functions equal on the strip and the ball to given coefficients are themselves coefficients,
with their derivatives in the value. -/
theorem exists_coefficients_congr
    (c₀ : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (a' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ))
    (heq : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → EqOn (a' q) (c₀.a q) (closedBall 0 c₀.radius) ∧
      EqOn (b' q) (c₀.b q) (closedBall 0 c₀.radius)) :
    ∃ c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ),
      c.radius = c₀.radius ∧ c.a = a' ∧ c.b = b' ∧
        (c.Da = fun q v => fderivWithin ℝ (c.a q) (closedBall 0 c₀.radius) v) ∧
          c.Db = fun q v => fderivWithin ℝ (c.b q) (closedBall 0 c₀.radius) v := by
  set B := closedBall (0 : Fin d → ℂ) c₀.radius
  have hS : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), q.1 ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun q hq => hq.1
  have hu : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self c₀.radius_pos)⟩
  have hDa : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∀ v ∈ B,
      HasFDerivWithinAt (a' q) (fderivWithin ℝ (a' q) B v) B v ∧
        fderivWithin ℝ (a' q) B v = c₀.Da q v := by
    filter_upwards [hS, c₀.ae_hasFDeriv_a] with q hq h v hv
    have h' := (h v hv).congr (heq q hq).1 ((heq q hq).1 hv)
    exact ⟨h'.differentiableWithinAt.hasFDerivWithinAt, h'.fderivWithin (hu v hv)⟩
  have hDb : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∀ v ∈ B,
      HasFDerivWithinAt (b' q) (fderivWithin ℝ (b' q) B v) B v ∧
        fderivWithin ℝ (b' q) B v = c₀.Db q v := by
    filter_upwards [hS, c₀.ae_hasFDeriv_b] with q hq h v hv
    have h' := (h v hv).congr (heq q hq).2 ((heq q hq).2 hv)
    exact ⟨h'.differentiableWithinAt.hasFDerivWithinAt, h'.fderivWithin (hu v hv)⟩
  refine ⟨{
    a := a'
    b := b'
    Da := fun q v => fderivWithin ℝ (a' q) B v
    Db := fun q v => fderivWithin ℝ (b' q) B v
    radius := c₀.radius
    bound := c₀.bound
    radius_pos := c₀.radius_pos
    bound_nonneg := c₀.bound_nonneg
    ae_hasFDeriv_a := hDa.mono fun q h v hv => (h v hv).1
    ae_hasFDeriv_b := hDb.mono fun q h v hv => (h v hv).1
    ae_bound := ?_
    ae_lipschitz := ?_
    aestronglyMeasurable_comp := ?_
    memLp_b_zero := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · filter_upwards [hS, hDa, hDb, c₀.ae_bound] with q hq h₁ h₂ h v hv
    rw [(heq q hq).1 hv, (h₁ v hv).2, (h₂ v hv).2]
    exact h v hv
  · filter_upwards [hDa, hDb, c₀.ae_lipschitz] with q h₁ h₂ h v hv w hw
    rw [(h₁ v hv).2, (h₂ v hv).2, (h₁ w hw).2, (h₂ w hw).2]
    exact h v hv w hw
  · intro f hf hmem
    obtain ⟨m₁, m₂, m₃, m₄⟩ := c₀.aestronglyMeasurable_comp f hf hmem
    refine ⟨m₁.congr ?_, m₂.congr ?_, m₃.congr ?_, m₄.congr ?_⟩
    · filter_upwards [hS, hmem] with q hq hv using ((heq q hq).1 hv).symm
    · filter_upwards [hS, hmem] with q hq hv using ((heq q hq).2 hv).symm
    · filter_upwards [hDa, hmem] with q h hv using ((h _ hv).2).symm
    · filter_upwards [hDb, hmem] with q h hv using ((h _ hv).2).symm
  · refine c₀.memLp_b_zero.ae_eq ?_
    filter_upwards [hS] with q hq using ((heq q hq).2 (mem_closedBall_self c₀.radius_pos.le)).symm

/-- The clamped coefficients of the chart family exist. -/
theorem exists_isClampedChart (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (p : ℝ≥0∞) (hr0 : 0 < r)
    (hr : r < ρ) :
    ∃ c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ),
      IsClampedChart c Φ J R r := by
  obtain ⟨c₀, hc, ha, hb, -, -⟩ := exists_coefficients_of_chart p hJ hD.isOpen_source
    hD.contMDiffOn hD.isInvertible hr0 hD.time_nonneg
    (fun q hq => hD.subset_source ⟨hq.1, closedBall_subset_ball hr hq.2⟩) hD.static_pos
    hD.static_neg hD.zero_pos hD.zero_neg
  subst hc
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := exists_coefficients_congr c₀
    (clampedCut (R + 1) c₀.radius (chartA Φ J)) (clampedCut (R + 1) c₀.radius (chartB Φ J))
    fun q hq => ⟨fun v hv => (clampedCut_eq_chart hD hr hq hv).1.trans (ha q v).symm,
      fun v hv => (clampedCut_eq_chart hD hr hq hv).2.trans (hb q v).symm⟩
  exact ⟨c, h₁, h₂, h₃, h₄, h₅⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Beyond the time the zero section is the end point, so the term of order zero vanishes. -/
theorem clampedCut_chartB_zero (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : 0 ≤ r)
    {q : ℝ × ℝ} (hq : R + 1 ≤ q.2) : clampedCut (R + 1) r (chartB Φ J) q 0 = 0 := by
  have hR := hD.time_nonneg
  rw [clampedCut, indicator_of_mem (mem_closedBall_self hr),
    clampStrip_of_le (by linarith) hq]
  set q₀ : ℝ × ℝ := (max 0 (min 1 q.1), R + 1)
  have hq₀ : (q₀, (0 : Fin d → ℂ)) ∈ V :=
    hD.subset_source ⟨⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩,
      mem_ball_self hD.radius_pos⟩
  refine chartB_eq_zero ((hD.contMDiffOn.contMDiffAt
    (hD.isOpen_source.mem_nhds hq₀)).mdifferentiableAt (by simp)) (y := y) ?_
  exact mem_of_superset (((isOpen_lt continuous_const continuous_snd).inter
    (hD.isOpen_source.preimage (by fun_prop :
      Continuous fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ))))).mem_nhds
        ⟨show R < q₀.2 by simp [q₀], hq₀⟩) fun a ha => hD.zero_pos a ha.2 ha.1

variable {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The clamped coefficients of joined chart families agree at the common end. -/
theorem clampedCut_agree (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hr : r < ρ) {q q' : ℝ × ℝ} (hqq : q.1 = q'.1) (hq : R + 1 ≤ q.2) (hq' : q'.2 ≤ -(R + 1)) :
    clampedCut (R + 1) r (chartA Φ₁ J) q = clampedCut (R + 1) r (chartA Φ₂ J) q' ∧
      clampedCut (R + 1) r (chartB Φ₁ J) q = clampedCut (R + 1) r (chartB Φ₂ J) q' := by
  have hR := h.fst.time_nonneg
  set s := max 0 (min 1 q.1)
  have key : ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      chartA Φ₁ J ((s, R + 1), v) = chartA Φ₂ J ((s, -(R + 1)), v) ∧
        chartB Φ₁ J ((s, R + 1), v) = chartB Φ₂ J ((s, -(R + 1)), v) := by
    intro v hv
    have he : (((s, -(R + 1)) : ℝ × ℝ) + (0, (R + 1) + (R + 1)), v) = ((s, R + 1), v) :=
      Prod.ext (Prod.ext (by simp) (by simp only [Prod.snd_add]; ring)) rfl
    have hm : ((s, R + 1), v) ∈ V₁ := h.fst.subset_source
      ⟨⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩,
        closedBall_subset_ball hr hv⟩
    have hev : Φ₂ =ᶠ[𝓝 ((s, -(R + 1)), v)]
        fun a => Φ₁ (a.1 + (0, (R + 1) + (R + 1)), a.2) := by
      filter_upwards [(((isOpen_lt (continuous_snd.comp continuous_fst)
          (continuous_const : Continuous fun _ : (ℝ × ℝ) × (Fin d → ℂ) => -R)).inter
        (isOpen_lt (continuous_const : Continuous fun _ : (ℝ × ℝ) × (Fin d → ℂ) => R - 2 * (R + 1))
          (continuous_snd.comp continuous_fst))).inter (h.fst.isOpen_source.preimage (by fun_prop :
          Continuous fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
            (a.1 + (0, (R + 1) + (R + 1)), a.2)))).mem_nhds
        ⟨⟨show -(R + 1) < -R by linarith, show R - 2 * (R + 1) < -(R + 1) by linarith⟩,
          mem_preimage.2 (he.symm ▸ hm)⟩] with a ⟨⟨ha₁, ha₂⟩, ha⟩
      obtain ⟨⟨s', t'⟩, v'⟩ := a
      replace ha₁ : t' < -R := ha₁
      replace ha₂ : R - 2 * (R + 1) < t' := ha₂
      have hagr := (h.agree s' (t' + ((R + 1) + (R + 1))) t' v' (by linarith) ha₁).2
      have ha' : ((s', t' + ((R + 1) + (R + 1))), v') ∈ V₁ := by simpa using ha
      simpa using (hagr ha').symm
    have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₁
        (((s, -(R + 1)) : ℝ × ℝ) + (0, (R + 1) + (R + 1)), v) := by
      rw [he]
      exact (h.fst.contMDiffOn.contMDiffAt (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt
        (by simp)
    rw [chartA_congr_translate (q := ((s, -(R + 1)), v)) hd hev,
      chartB_congr_translate (q := ((s, -(R + 1)), v)) hd hev]
    simp only [he, and_self]
  have e₁ := clampStrip_of_le (R := R + 1) (by linarith) hq
  have e₂ : clampStrip (R + 1) q' = (s, -(R + 1)) := by
    rw [clampStrip_of_le_neg (by linarith) hq', ← hqq]
  constructor <;> funext v <;> by_cases hv : v ∈ closedBall (0 : Fin d → ℂ) r <;>
    simp only [clampedCut, indicator_of_mem, indicator_of_notMem, hv, not_false_iff, e₁, e₂]
  exacts [(key v hv).1, (key v hv).2]

namespace IsClampedChart

variable {c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the strip and the ball they are the coefficients of the chart. -/
theorem eq_chart (hc : IsClampedChart c Φ J R r) (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hr : r < ρ) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.a q v = chartA Φ J (q, v) ∧ c.b q v = chartB Φ J (q, v) := fun q hq v hv => by
  rw [hc.a_eq, hc.b_eq]
  exact clampedCut_eq_chart hD hr hq.1 (hc.radius_eq ▸ hv)

end IsClampedChart

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Two pieces with the coefficients of joined chart families and jets small at the ends are
joined. -/
theorem isJoined_of_isJoinedChart [Fact (1 ≤ p)] {K : ℝ}
    {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K}
    (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    {P₁ P₂ : GLUA.Piece hW} (hc₁ : IsClampedChart P₁.coeff Φ₁ J R r)
    (hc₂ : IsClampedChart P₂.coeff Φ₂ J R r)
    (hs₁ : ∀ ε > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      R' ≤ |q.2| → ‖CR.jet P₁.sol q‖ ≤ ε)
    (hs₂ : ∀ ε > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      R' ≤ |q.2| → ‖CR.jet P₂.sol q‖ ≤ ε) :
    GLUA.IsJoined P₁ P₂ (R + 1) where
  radius_eq := hc₁.radius_eq.trans hc₂.radius_eq.symm
  agree q q' hqq hq hq' := by
    obtain ⟨ea, eb⟩ := clampedCut_agree (J := J) h hr hqq hq hq'
    have ha : P₁.coeff.a q = P₂.coeff.a q' := by rw [hc₁.a_eq, hc₂.a_eq]; exact ea
    have hb : P₁.coeff.b q = P₂.coeff.b q' := by rw [hc₁.b_eq, hc₂.b_eq]; exact eb
    exact ⟨ha, hb, by rw [hc₁.Da_eq, hc₂.Da_eq]; funext v; simp only [ha],
      by rw [hc₁.Db_eq, hc₂.Db_eq]; funext v; simp only [hb]⟩
  zero_end q hq := by
    rw [hc₁.b_eq]
    exact clampedCut_chartB_zero h.fst (hc₁.radius_eq ▸ P₁.coeff.radius_pos.le) hq
  small₁ ε hε := (hs₁ ε hε).imp fun R' hR' =>
    hR'.mono fun q hq h => hq (h.trans (le_abs_self _))
  small₂ ε hε := (hs₂ ε hε).imp fun R' hR' =>
    hR'.mono fun q hq h => hq (by linarith [neg_le_abs q.2])

end FloerAnalysis.GLUB
