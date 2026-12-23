/-
The field of a moving equation along a family of paths of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FamilyLifts
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap

/-!
# The field along a family of paths of frames

Along a family of paths of frames smooth in the parameter, the time and the point, constant on
both rays, and for one path of gradients, the multipliers of the field of the moving equation on
an order are close for close parameters uniformly in the time, so the fields, their derivatives and
the brackets of the gauge fixing are close uniformly in the time and on balls, with one Lipschitz
constant.

## Main results

* `FarTopology.InstantonClosed.contMDiff_familyMultipliers`: the multipliers of the family.
* `FarTopology.InstantonClosed.exists_norm_lowerOrderField_sub_le`: the field depends on its
  multipliers continuously on balls.
* `FarTopology.InstantonClosed.exists_familyFieldMap`: the maps on the scale.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The field depends on its multipliers continuously on balls**, with its derivative. -/
theorem exists_norm_lowerOrderField_sub_le (Q : X →L[ℝ] X →L[ℝ] X) {Ψ : ℝ → X → X}
    (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖)
    (hΨ0 : ∃ B, ∀ t, ‖Ψ t 0‖ ≤ B) (C r : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ δ ≥ 0, ∀ L R K K' L' R' K₁ K₁' : ℝ → X →L[ℝ] X,
      (∀ t, ‖L t - L' t‖ ≤ δ ∧ ‖R t - R' t‖ ≤ δ ∧ ‖K t - K₁ t‖ ≤ δ ∧ ‖K' t - K₁' t‖ ≤ δ) →
      (∀ t, ‖K t‖ ≤ C ∧ ‖K₁ t‖ ≤ C ∧ ‖K' t‖ ≤ C ∧ ‖K₁' t‖ ≤ C) → ∀ t x, ‖x‖ ≤ r →
        ‖lowerOrderField L R K K' Q Ψ t x - lowerOrderField L' R' K₁ K₁' Q Ψ t x‖ ≤ c * δ ∧
          ‖fderiv ℝ (lowerOrderField L R K K' Q Ψ t) x -
            fderiv ℝ (lowerOrderField L' R' K₁ K₁' Q Ψ t) x‖ ≤ c * δ := by
  obtain ⟨k, hk⟩ := hΨb (|C| * |r| + 1)
  obtain ⟨B, hB⟩ := hΨ0
  set ρ := |C| * |r| + 1 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hval : ∀ t z, ‖z‖ ≤ ρ → ‖Ψ t z‖ ≤ |B| + |k| * ρ := fun t z hz => by
    have h1 := (hk t z 0 hz (by simpa using hρ0)).1
    rw [sub_zero] at h1
    refine (norm_le_norm_add_norm_sub' _ (Ψ t 0)).trans
      (add_le_add ((hB t).trans (le_abs_self _)) ((h1.trans ?_)))
    exact mul_le_mul (le_abs_self k) hz (norm_nonneg _) (abs_nonneg _)
  have hder : ∀ t z, ‖z‖ ≤ |C| * |r| → ‖fderiv ℝ (Ψ t) z‖ ≤ |k| := fun t z hz =>
    norm_fderiv_le_of_lipschitzOn ℝ (s := Metric.closedBall (0 : X) ρ)
      (Filter.mem_of_superset (Metric.ball_mem_nhds z one_pos) fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hw
        linarith [norm_le_norm_add_norm_sub' w z])
      (LipschitzOnWith.of_dist_le_mul (K := ⟨|k|, abs_nonneg k⟩) fun a ha b hb => by
        rw [Metric.mem_closedBall, dist_zero_right] at ha hb
        rw [dist_eq_norm, dist_eq_norm]
        exact (hk t a b ha hb).1.trans
          (mul_le_mul_of_nonneg_right (le_abs_self k) (norm_nonneg _)))
  refine ⟨(|r| + ‖Q‖ * |r| * |r| + ((|B| + |k| * ρ) + |C| * (|k| * |r|))) +
    (1 + 2 * ‖Q‖ * |r| + (|k| * |C| + |C| * (|k| * |r| * |C| + |k|))), by positivity,
    fun δ hδ L R K K' L' R' K₁ K₁' hclose hC t x hx => ?_⟩
  obtain ⟨hL, hR, hK, hK'⟩ := hclose t
  obtain ⟨hCK, hCK₁, hCK', hCK₁'⟩ := hC t
  have hCa := le_abs_self C
  have hx' : ‖x‖ ≤ |r| := hx.trans (le_abs_self r)
  have hin : ∀ {T : X →L[ℝ] X}, ‖T‖ ≤ C → ‖T x‖ ≤ |C| * |r| := fun hT =>
    (ContinuousLinearMap.le_of_opNorm_le _ (hT.trans hCa) x).trans
        (mul_le_mul_of_nonneg_left hx' (abs_nonneg C))
  have hz := hin hCK'
  have hz₁ := hin hCK₁'
  have hzd : ‖K' t x - K₁' t x‖ ≤ δ * |r| :=
    (ContinuousLinearMap.le_of_opNorm_le _ hK' x).trans (mul_le_mul_of_nonneg_left hx' hδ)
  obtain ⟨hΨ1, hΨ2⟩ := hk t (K' t x) (K₁' t x) (by linarith) (by linarith)
  have hk0 : ∀ {a : ℝ}, a ≤ k * ‖K' t x - K₁' t x‖ → a ≤ |k| * (δ * |r|) := fun ha =>
    ha.trans (mul_le_mul (le_abs_self k) hzd (norm_nonneg _) (abs_nonneg k))
  constructor
  · have hQ : ‖Q x x‖ ≤ ‖Q‖ * |r| * |r| := (Q.le_opNorm₂ x x).trans
      (by gcongr)
    rw [show lowerOrderField L R K K' Q Ψ t x - lowerOrderField L' R' K₁ K₁' Q Ψ t x =
      (L t - L' t) x + (R t - R' t) (Q x x) + ((K t - K₁ t) (Ψ t (K' t x)) +
        K₁ t (Ψ t (K' t x) - Ψ t (K₁' t x))) by
          simp only [lowerOrderField, sub_apply, map_sub]; abel]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ hL hx')
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ hR hQ)) ((norm_add_le _ _).trans (add_le_add
        (ContinuousLinearMap.le_of_opNorm_le_of_le _ hK (hval t _ (by linarith)))
        (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hCK₁.trans hCa) (hk0 hΨ1))))).trans ?_)
    nlinarith [mul_nonneg hδ (add_nonneg (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg zero_le_two Q.opNorm_nonneg) (abs_nonneg r)))
      (add_nonneg (mul_nonneg (abs_nonneg k) (abs_nonneg C)) (mul_nonneg (abs_nonneg C)
        (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg k) (abs_nonneg r)) (abs_nonneg C))
          (abs_nonneg k)))))]
  · rw [(hasFDerivAt_lowerOrderField L R K K' Q (hΨd t) x).fderiv,
      (hasFDerivAt_lowerOrderField L' R' K₁ K₁' Q (hΨd t) x).fderiv]
    set D := fderiv ℝ (Ψ t) (K' t x)
    set D₁ := fderiv ℝ (Ψ t) (K₁' t x)
    rw [show L t + (R t).comp (Q x + Q.flip x) + (K t).comp (D.comp (K' t)) -
        (L' t + (R' t).comp (Q x + Q.flip x) + (K₁ t).comp (D₁.comp (K₁' t))) =
      (L t - L' t) + (R t - R' t).comp (Q x + Q.flip x) + ((K t - K₁ t).comp (D.comp (K' t)) +
        (K₁ t).comp ((D - D₁).comp (K' t) + D₁.comp (K' t - K₁' t))) by
      simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.sub_comp]
      abel]
    have hQ : ‖Q x + Q.flip x‖ ≤ 2 * ‖Q‖ * |r| := by
      refine (norm_add_le _ _).trans ((add_le_add (Q.le_opNorm x) (Q.flip.le_opNorm x)).trans ?_)
      rw [Q.opNorm_flip]
      nlinarith [mul_le_mul_of_nonneg_left hx' Q.opNorm_nonneg]
    refine norm_add₃_le.trans ((add_le_add (add_le_add hL
      (((R t - R' t).opNorm_comp_le _).trans (mul_le_mul hR hQ (norm_nonneg _) hδ)))
      ((norm_add_le _ _).trans (add_le_add
        (((K t - K₁ t).opNorm_comp_le _).trans (mul_le_mul hK ((D.opNorm_comp_le _).trans
          (mul_le_mul (hder t _ hz) (hCK'.trans hCa) (norm_nonneg _) (abs_nonneg k)))
          (norm_nonneg _) hδ))
        (((K₁ t).opNorm_comp_le _).trans (mul_le_mul (hCK₁.trans hCa) ((norm_add_le _ _).trans
          (add_le_add (((D - D₁).opNorm_comp_le _).trans (mul_le_mul (hk0 hΨ2) (hCK'.trans hCa)
            (norm_nonneg _) (by positivity)))
            ((D₁.opNorm_comp_le _).trans (mul_le_mul (hder t _ hz₁) hK' (norm_nonneg _)
              (abs_nonneg k))))) (norm_nonneg _) (abs_nonneg C)))))).trans ?_)
    nlinarith [mul_nonneg hδ (add_nonneg (add_nonneg (abs_nonneg r)
      (mul_nonneg (mul_nonneg Q.opNorm_nonneg (abs_nonneg r)) (abs_nonneg r)))
      (add_nonneg (add_nonneg (abs_nonneg B) (mul_nonneg (abs_nonneg k) hρ0))
        (mul_nonneg (abs_nonneg C) (mul_nonneg (abs_nonneg k) (abs_nonneg r)))))]

/-- The fields of lifted multipliers of a family: continuity, one Lipschitz constant near the
parameter, convergence uniform in the time and on balls, and values. -/
theorem exists_familyField_of_lifts {S : Type*} [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X)
    {B : X →L[ℝ] X →L[ℝ] X} {f : X →L[ℝ] X} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {p : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (E u) (E v) = E (q u v)) (hf : ∀ u, f (E u) = E (p u))
    {L P K K' : ℝ → ℝ → X →L[ℝ] X} {C : ℝ} (hC0 : 0 ≤ C)
    (hc : ∀ s, Continuous (L s) ∧ Continuous (P s) ∧ Continuous (K s) ∧ Continuous (K' s))
    {s₀ : ℝ}
    (hC : ∀ᶠ s in 𝓝 s₀, ∀ t, ‖L s t‖ ≤ C ∧ ‖P s t‖ ≤ C ∧ ‖K s t‖ ≤ C ∧ ‖K' s t‖ ≤ C)
    (hnear : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t, ‖L s t - L s₀ t‖ ≤ ε ∧ ‖P s t - P s₀ t‖ ≤ ε ∧
      ‖K s t - K s₀ t‖ ≤ ε ∧ ‖K' s t - K' s₀ t‖ ≤ ε)
    {l ρ k k' : ℝ → ℝ → S →ₗ[ℝ] S}
    (hv : ∀ s t u, L s t (E u) = E (l s t u) ∧ P s t (E u) = E (ρ s t u) ∧
      K s t (E u) = E (k s t u) ∧ K' s t (E u) = E (k' s t u))
    {Ψ : ℝ → X → X} (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    (hΨc : Continuous (Function.uncurry Ψ))
    (hΨD : Continuous (Function.uncurry fun t => fderiv ℝ (Ψ t)))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖)
    (hΨ0 : ∃ B, ∀ t, ‖Ψ t 0‖ ≤ B) :
    ∃ (Φ : ℝ → ℝ → X → X) (Λ : ℝ → ℝ → X →L[ℝ] X →L[ℝ] X),
      (∀ s t, Differentiable ℝ (Φ s t)) ∧ (∀ s, Continuous (Function.uncurry (Φ s))) ∧
      (∀ s, Continuous (Function.uncurry fun t => fderiv ℝ (Φ s t))) ∧ (∀ s, Continuous (Λ s)) ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ᶠ s in 𝓝 s₀, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖ ∧
          ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ s t x - Λ s t y‖ ≤ k * ‖x - y‖) ∧
      (∀ r, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t x, ‖x‖ ≤ r →
        ‖Φ s t x - Φ s₀ t x‖ ≤ ε ∧ ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s₀ t) x‖ ≤ ε ∧
          ‖Λ s t x - Λ s₀ t x‖ ≤ ε) ∧
      (∀ s t u w, Ψ t (E (k' s t u)) = E w → Φ s t (E u) =
        E (l s t u + ρ s t (q (p u) (u - (1 / 2 : ℝ) • p u)) + k s t w)) ∧
      (∀ s t u v, Λ s t (E u) (E v) = E (ρ s t (q u v - p (q u v)))) ∧
      ∀ s t u v w, fderiv ℝ (Ψ t) (E (k' s t u)) (E (k' s t v)) = E w →
        fderiv ℝ (Φ s t) (E u) (E v) + Λ s t (E u) (E v) =
          E (l s t v + ρ s t (q (p u) (v - (1 / 2 : ℝ) • p v) + q (p v) (u - (1 / 2 : ℝ) • p u) +
            (q u v - p (q u v))) + k s t w) := by
  have hval := fun s t => lowerOrderField_values (L := L s) (R := P s) (K := K s) (K' := K' s)
    (Ψ := Ψ) E hB hf (fun u => (hv s t u).1) (fun u => (hv s t u).2.1) (fun u => (hv s t u).2.2.1)
    (fun u => (hv s t u).2.2.2) (hΨd t)
  have hcont := fun s => continuous_lowerOrderField (Q := secondBracket B f)
    (hc s).1 (hc s).2.1 (hc s).2.2.1 (hc s).2.2.2 hΨd hΨc hΨD
  have hg : ∀ u v, gaugeBracket B f (E u) (E v) = E (q u v - p (q u v)) := fun u v => by
    show B (E u) (E v) - f (B (E u) (E v)) = _
    rw [hB, hf, map_sub]
  refine ⟨fun s => lowerOrderField (L s) (P s) (K s) (K' s) (secondBracket B f) Ψ,
    fun s t => (ContinuousLinearMap.compL ℝ X X X (P s t)).comp (gaugeBracket B f),
    fun s t x => (hasFDerivAt_lowerOrderField _ _ _ _ _ (hΨd t) x).differentiableAt,
    fun s => (hcont s).1, fun s => (hcont s).2,
    fun s => ((ContinuousLinearMap.compL ℝ X X X).continuous.comp
      (hc s).2.1).clm_comp continuous_const, fun r => ?_, fun r ε hε => ?_,
    fun s t u => (hval s t).1 u,
    fun s t u v => (congrArg (P s t) (hg u v)).trans (hv s t _).2.1,
    fun s t u v w hw => (hval s t).2 u v w hw⟩
  · obtain ⟨k, hk0, hk⟩ := exists_lipschitz_lowerOrderField_of_bound (Q := secondBracket B f)
      hC0 hΨd hΨb r
    refine ⟨k + C * ‖gaugeBracket B f‖, by positivity, hC.mono fun s hs t x y hx hy => ?_⟩
    have hmono := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (a := k) (mul_nonneg hC0 (gaugeBracket B f).opNorm_nonneg))
      (norm_nonneg (x - y))
    obtain ⟨h1, h2⟩ := hk _ _ _ _ hs t x y hx hy
    refine ⟨h1.trans hmono, h2.trans hmono, ?_⟩
    show ‖(P s t).comp (gaugeBracket B f x) - (P s t).comp (gaugeBracket B f y)‖ ≤ _
    rw [← ContinuousLinearMap.comp_sub, ← map_sub, add_mul, mul_assoc]
    exact (((P s t).opNorm_comp_le _).trans (mul_le_mul (hs t).2.1
      ((gaugeBracket B f).le_opNorm _) (norm_nonneg _) hC0)).trans
        (le_add_of_nonneg_left (by positivity))
  · obtain ⟨c, hc0, hc'⟩ := exists_norm_lowerOrderField_sub_le (secondBracket B f) hΨd hΨb hΨ0 C r
    set δ := ε / (c + ‖gaugeBracket B f‖ * |r| + 1)
    have hδ : 0 < δ := by positivity
    have hsmall : δ * (c + ‖gaugeBracket B f‖ * |r| + 1) = ε := div_mul_cancel₀ _ (by positivity)
    have hcδ : c * δ ≤ ε := by
      nlinarith [mul_nonneg hδ.le (mul_nonneg (gaugeBracket B f).opNorm_nonneg (abs_nonneg r))]
    filter_upwards [hC, hnear δ hδ] with s hs hd t x hx
    obtain ⟨h1, h2⟩ := hc' δ hδ.le _ _ _ _ (L s₀) (P s₀) (K s₀) (K' s₀) hd
      (fun t => ⟨(hs t).2.2.1, ((hC.self_of_nhds) t).2.2.1, (hs t).2.2.2,
        ((hC.self_of_nhds) t).2.2.2⟩) t x hx
    refine ⟨h1.trans hcδ, h2.trans hcδ, ?_⟩
    show ‖(P s t).comp (gaugeBracket B f x) - (P s₀ t).comp (gaugeBracket B f x)‖ ≤ ε
    rw [← ContinuousLinearMap.sub_comp]
    refine (((P s t - P s₀ t).opNorm_comp_le _).trans (mul_le_mul (hd t).2.1
      (((gaugeBracket B f).le_opNorm x).trans (mul_le_mul_of_nonneg_left
        (hx.trans (le_abs_self r)) (gaugeBracket B f).opNorm_nonneg))
      (norm_nonneg _) hδ.le)).trans ?_
    nlinarith [mul_nonneg hδ.le hc0]

end Calculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)

include hF

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Each path of a family is smooth. -/
theorem isSmoothFamily_transition_family (s : ℝ) (a b : Fin 3) :
    IsSmoothFamily fun t x => e.transition (F s t) x a b := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => ((s, p.1), p.2) :=
    ContMDiff.prodMk (f := fun p : ℝ × M => ((s, p.1) : ℝ × ℝ)) (g := Prod.snd)
      ((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst) contMDiff_snd
  have hc := (hF a b).comp h
  simp only [Function.comp_def] at hc
  exact hc

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- **The multipliers of a family are smooth** in the parameter, the time and the point. -/
theorem contMDiff_familyMultipliers :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        (fun p : (ℝ × ℝ) × M => driftTerm e (F p.1.1) p.1.2 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        (fun p : (ℝ × ℝ) × M => inverseRoot e (F p.1.1) p.1.2 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        (fun p : (ℝ × ℝ) × M => intoGradient e (F p.1.1) p.1.2 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        (fun p : (ℝ × ℝ) × M => fromGradient e (F p.1.1) p.1.2 p.2) := by
  have hd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => (e.transition (F p.1.1 p.1.2) p.2).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
      (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))).add
        (((hF 0 2).mul (hF 1 0)).mul (hF 2 1)) |>.sub (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))
  have hne : ∀ p : (ℝ × ℝ) × M, (e.transition (F p.1.1 p.1.2) p.2).det ≠ 0 := fun p =>
    (det_transition_pos e (F p.1.1 p.1.2) p.2).ne'
  have hroot := contMDiff_rootDensity_family (fun z : ℝ × ℝ => F z.1 z.2) hF
  have hri : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => (rootDensity e (F p.1.1 p.1.2) p.2)⁻¹ :=
    hroot.inv₀ fun p => (rootDensity_pos e (F p.1.1 p.1.2) p.2).ne'
  have hcof : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => cofactorField e (F p.1.1 p.1.2) p.2 a b := fun a b => by
    simp only [cofactorField_apply]
    exact ((hF _ _).mul (hF _ _)).sub ((hF _ _).mul (hF _ _))
  have hinv : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => (F p.1.1 p.1.2).transition e p.2 a b := fun a b => by
    refine ((hd.inv₀ hne).mul (hcof b a)).congr fun p => ?_
    dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [← congrFun (inv_transition e (F p.1.1 p.1.2)) p.2]
    show _ = ((e.transition (F p.1.1 p.1.2) p.2).det)⁻¹ *
      ((e.transition (F p.1.1 p.1.2) p.2).det • (e.transition (F p.1.1 p.1.2) p.2)ᵀ⁻¹) b a
    rw [← Matrix.transpose_nonsing_inv, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    exact (inv_mul_cancel_left₀ (hne p) _).symm
  have hV : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => pathVelocity e (F p.1.1) p.1.2 p.2 a b := fun a b => by
    refine ContMDiff.congr (contMDiff_finsetSum (t := Finset.univ)
      (f := fun c (p : (ℝ × ℝ) × M) => deriv (fun t => e.transition (F p.1.1 t) p.2 a c) p.1.2 *
        (F p.1.1 p.1.2).transition e p.2 c b) fun c _ => (contMDiff_timeDeriv_parameter
      (Z := fun s t x => e.transition (F s t) x a c) (hF a c)).mul (hinv c b)) fun p => ?_
    simp only [pathVelocity, congrFun (inv_transition e (F p.1.1 p.1.2)) p.2]
    exact Matrix.mul_apply.trans rfl
  have htr : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => (pathVelocity e (F p.1.1) p.1.2 p.2).trace :=
    (((hV 0 0).add (hV 1 1)).add (hV 2 2)).congr fun p => Matrix.trace_fin_three _
  have hpm : ∀ {c : (ℝ × ℝ) × M → ℝ} {T : (ℝ × ℝ) × M → Fin 3 → Fin 3 → ℝ},
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ c →
      (∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p => T p a b) →
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        fun p => pairMultiplier (c p, T p) := fun hc hT =>
    pairMultiplier.contMDiff.comp (hc.prodMk_space
      (contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b => hT a b))
  refine ⟨ContMDiff.add (((contMDiff_timeDeriv_parameter
      (Z := fun s t x => rootDensity e (F s t) x) hroot).div₀ hroot
      fun p => (rootDensity_pos e (F p.1.1 p.1.2) p.2).ne').smul contMDiff_const) (hpm htr hV),
    hri.smul contMDiff_const,
    hpm contMDiff_const fun a b => hri.mul (hinv a b),
    hpm contMDiff_const fun a b => hroot.mul (hcof a b)⟩

variable [T2Space M] [ConnectedSpace M]

-- the lifts of the four multipliers on the completion unfold slowly
set_option maxHeartbeats 400000 in
/-- **The multiplications of a family on an order**: continuous in the time, bounded near a
parameter, and tending to those there uniformly in the time. -/
theorem exists_familyLifts {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → F s t = F s (-R)) (hr : ∀ s t, R ≤ t → F s t = F s R) (s₀ : ℝ) :
    ∃ (L P K K' : ℝ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
      0 ≤ C ∧ (∀ s, Continuous (L s) ∧ Continuous (P s) ∧ Continuous (K s) ∧ Continuous (K' s)) ∧
      (∀ᶠ s in 𝓝 s₀, ∀ t, ‖L s t‖ ≤ C ∧ ‖P s t‖ ≤ C ∧ ‖K s t‖ ≤ C ∧ ‖K' s t‖ ≤ C) ∧
      (∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t, ‖L s t - L s₀ t‖ ≤ ε ∧ ‖P s t - P s₀ t‖ ≤ ε ∧
        ‖K s t - K s₀ t‖ ≤ ε ∧ ‖K' s t - K' s₀ t‖ ≤ ε) ∧
      ∀ s t (u : PairFields e),
        L s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
              fun a b => isSmoothFamily_transition_family F hF s a b).1 t) u) ∧
        P s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
              fun a b => isSmoothFamily_transition_family F hF s a b).2.1 t) u) ∧
        K s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
              fun a b => isSmoothFamily_transition_family F hF s a b).2.2.2 t) u) ∧
        K' s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
              fun a b => isSmoothFamily_transition_family F hF s a b).2.2.1 t) u) := by
  have hFs : ∀ s a b, IsSmoothFamily fun t x => e.transition (F s t) x a b :=
    fun s a b => isSmoothFamily_transition_family F hF s a b
  have hm := fun s => isSmoothFamily_multipliers (F s) (hFs s)
  obtain ⟨jL, jR, jK', jK⟩ := contMDiff_familyMultipliers F hF
  have hdl : ∀ s t, t ≤ -R → driftTerm e (F s) t = driftTerm e (F s) (-R) := fun s t ht =>
    ((driftTerm_eq_zero_of_ray (F s) (hFs s)).2 (hl s) t ht).trans
      ((driftTerm_eq_zero_of_ray (F s) (hFs s)).2 (hl s) _ le_rfl).symm
  have hdr : ∀ s t, R ≤ t → driftTerm e (F s) t = driftTerm e (F s) R := fun s t ht =>
    ((driftTerm_eq_zero_of_ray (F s) (hFs s)).1 (hr s) t ht).trans
      ((driftTerm_eq_zero_of_ray (F s) (hFs s)).1 (hr s) _ le_rfl).symm
  have hml := fun s t (ht : t ≤ -R) => frameMultipliers_congr (e := e) (F s) (hl s t ht)
  have hmr := fun s t (ht : R ≤ t) => frameMultipliers_congr (e := e) (F s) (hr s t ht)
  have hA := isConnection_trivial (M := M)
  obtain ⟨L, CL, hL0, hLc, hLb, hLn, hLv⟩ := exists_familyLift (e := e) hA
    (Z := fun s => driftTerm e (F s)) (fun s => (hm s).1) jL hdl hdr hn s₀
  obtain ⟨P, CP, hP0, hPc, hPb, hPn, hPv⟩ := exists_familyLift (e := e) hA
    (Z := fun s => inverseRoot e (F s)) (fun s => (hm s).2.1) jR
    (fun s t ht => (hml s t ht).1) (fun s t ht => (hmr s t ht).1) hn s₀
  obtain ⟨K', CK', hK'0, hK'c, hK'b, hK'n, hK'v⟩ := exists_familyLift (e := e) hA
    (Z := fun s => intoGradient e (F s)) (fun s => (hm s).2.2.1) jK'
    (fun s t ht => (hml s t ht).2.1) (fun s t ht => (hmr s t ht).2.1) hn s₀
  obtain ⟨K, CK, hK0, hKc, hKb, hKn, hKv⟩ := exists_familyLift (e := e) hA
    (Z := fun s => fromGradient e (F s)) (fun s => (hm s).2.2.2) jK
    (fun s t ht => (hml s t ht).2.2) (fun s t ht => (hmr s t ht).2.2) hn s₀
  refine ⟨L, P, K, K', max (max CL CP) (max CK CK'),
    (hL0.trans (le_max_left _ _)).trans (le_max_left _ _),
    fun s => ⟨hLc s, hPc s, hKc s, hK'c s⟩, ?_, fun ε hε => ?_,
    fun s t u => ⟨hLv s t u, hPv s t u, hKv s t u, hK'v s t u⟩⟩
  · filter_upwards [hLb, hPb, hKb, hK'b] with s h1 h2 h3 h4 t
    exact ⟨(h1 t).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (h2 t).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (h3 t).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h4 t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [hLn ε hε, hPn ε hε, hKn ε hε, hK'n ε hε] with s h1 h2 h3 h4 t
    exact ⟨h1 t, h2 t, h3 t, h4 t⟩

variable {G : ℝ → Form M → Form M}
  (hG : ∀ t b, IsConnection b → IsConnection (G t b))

-- the linearised clause on the completion unfolds slowly
set_option maxHeartbeats 400000 in
/-- **The fields along a family of paths of frames on an order.**  For a family constant on both
rays and maps of one path of gradients, the fields and brackets of the parameters near `s₀` are
differentiable, have one Lipschitz constant on each ball, tend to those at `s₀` uniformly in
the time and on balls, and are linearised at the fields of a connection as those of one path. -/
theorem exists_familyFieldMap {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → F s t = F s (-R)) (hr : ∀ s t, R ≤ t → F s t = F s R)
    {Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΨd : ∀ t, Differentiable ℝ (Ψ t)) (hΨc : Continuous (Function.uncurry Ψ))
    (hΨD : Continuous (Function.uncurry fun t => fderiv ℝ (Ψ t)))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖)
    (hΨ0 : ∃ B, ∀ t, ‖Ψ t 0‖ ≤ B)
    (hΨ : ∀ t (u : PairFields e),
      Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formField e (G t (toPair u).2) (hG t _ (isSmoothPair_toPair u).2.2))) (s₀ : ℝ) :
    ∃ (Φ : ℝ → ℝ → Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℝ → ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ s t, Differentiable ℝ (Φ s t)) ∧ (∀ s, Continuous (Function.uncurry (Φ s))) ∧
      (∀ s, Continuous (Function.uncurry fun t => fderiv ℝ (Φ s t))) ∧ (∀ s, Continuous (Λ s)) ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ᶠ s in 𝓝 s₀, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖ ∧
          ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ s t x - Λ s t y‖ ≤ k * ‖x - y‖) ∧
      (∀ r, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t x, ‖x‖ ≤ r →
        ‖Φ s t x - Φ s₀ t x‖ ≤ ε ∧ ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s₀ t) x‖ ≤ ε ∧
          ‖Λ s t x - Λ s₀ t x‖ ≤ ε) ∧
      (∀ s t u, Φ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingTerm e (F s) (fun a b => isSmoothFamily_transition_family F hF s a b) hG t u)) ∧
      (∀ s t u v, Λ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
              fun a b => isSmoothFamily_transition_family F hF s a b).2.1 t)
            (bracketMap u v - formPart (bracketMap u v)))) ∧
      ∀ s t (b : Form M) (hb : IsConnection b) (v w : PairFields e),
        fderiv ℝ (Ψ t)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
                fun a b => isSmoothFamily_transition_family F hF s a b).2.2.1 t)
                (formField e b hb)))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
                fun a b => isSmoothFamily_transition_family F hF s a b).2.2.1 t) v)) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n w →
        fderiv ℝ (Φ s t)
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (formField e b hb))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) +
            Λ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (formField e b hb))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
                fun a b => isSmoothFamily_transition_family F hF s a b).1 t) v +
              mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
                fun a b => isSmoothFamily_transition_family F hF s a b).2.1 t)
                (bracketMap (formField e b hb) v) +
              mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
                fun a b => isSmoothFamily_transition_family F hF s a b).2.2.2 t) w) := by
  obtain ⟨L, P, K, K', C, hC0, hc, hC, hnear, hv⟩ := exists_familyLifts F hF hn hl hr s₀
  obtain ⟨Φ, Λ, h1, h2, h3, h4, h5, h6, hval, hΛ, hder⟩ := exists_familyField_of_lifts
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n)
    (B := SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap isConnection_trivial hn))
    (f := SolvableOperator.scaleMap (isJetBounded_formPart.isScaleBounded isConnection_trivial hn))
    (q := bracketMap) (p := formPart)
    (fun u v => SolvableOperator.scaleMap₂_embed _ u v)
    (fun u => SolvableOperator.scaleMap_embed _ u) hC0 hc hC hnear hv hΨd hΨc hΨD hΨb hΨ0
  refine ⟨Φ, Λ, h1, h2, h3, h4, h5, h6, fun s t u => hval s t u _ (hΨ t _), hΛ,
    fun s t b hb v w hw => (hder s t (formField e b hb) v w hw).trans ?_⟩
  rw [formPart_formField, bracketMap_gaugePart_add hb v]

end FarTopology.InstantonClosed

end
