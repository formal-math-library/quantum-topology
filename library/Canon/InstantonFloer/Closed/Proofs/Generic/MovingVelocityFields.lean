/-
The field of a moving equation with a parameter, and the weight of the times at which it moves.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldSmooth
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeMap

/-!
# The fields of a moving equation with a parameter

For a path of frames and gradients `G q t` depending on a parameter, both at rest on the two
rays outside `[-R, R]`, the gradients given on every order by time maps of `(q, u)`, the field of
the moving equation is a time map in every order, it does not move outside `[-R, R]`, and the
drift and the operators between the orders are constant there.  The cut weight is the weight where
anything moves.

## Main definitions

* `FarTopology.InstantonClosed.HasGradientMaps`: gradients given by time maps.
* `FarTopology.InstantonClosed.cutWeight`: the cut weight.
* `FarTopology.InstantonClosed.orderForms`: the projection to the forms in an order.

## Main results

* `FarTopology.InstantonClosed.exists_movingFields`: the field and the brackets.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The weight `(cosh t) ^ r` cut off outside `[-(R + 2), R + 2]`. -/
def cutWeight (r R t : ℝ) : ℝ :=
  Real.exp (weightLog r t) *
    (Real.smoothTransition (t + R + 2) * Real.smoothTransition (R + 2 - t))

/-- Where the time is at most `R + 1` in absolute value it is the weight. -/
theorem cutWeight_of_abs_le {r R t : ℝ} (ht : |t| ≤ R + 1) :
    cutWeight r R t = Real.exp (weightLog r t) := by
  rw [abs_le] at ht
  rw [cutWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

/-- A smooth path which vanishes far out is bounded smooth. -/
theorem isBddSmooth_of_eq_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}
    (j : ℕ) {g : ℝ → Y} (hg : ContDiff ℝ ∞ g) (ha : ∀ t < a, g t = 0)
    (hb : ∀ t, b < t → g t = 0) : IsBddSmooth j g := by
  induction j generalizing g with
  | zero => exact ⟨hg.continuous, exists_bound_of_constant_ends hg.continuous ha hb⟩
  | succ j ih =>
    refine ⟨exists_bound_of_constant_ends hg.continuous ha hb, deriv g,
      fun t => ((hg.differentiable (by simp)) t).hasDerivAt,
      ih (contDiff_infty_iff_deriv.1 hg).2 (fun t ht => ?_) fun t ht => ?_⟩
    · rw [(eventuallyEq_of_mem (Iio_mem_nhds ht) ha).deriv_eq, deriv_const]
    · rw [(eventuallyEq_of_mem (Ioi_mem_nhds ht) hb).deriv_eq, deriv_const]

/-- The cut weight is bounded smooth. -/
theorem isBddSmooth_cutWeight (r R : ℝ) (j : ℕ) : IsBddSmooth j (cutWeight r R) := by
  refine isBddSmooth_of_eq_zero j (a := -(R + 2)) (b := R + 2) ?_ (fun t ht => ?_) fun t ht => ?_
  · exact ((contDiff_const.mul (Real.contDiff_cosh.log fun t => (Real.cosh_pos t).ne')).exp).mul
      ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add
        contDiff_const)).mul (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub contDiff_id)))
  · rw [cutWeight, Real.smoothTransition.zero_of_nonpos (x := t + R + 2) (by linarith)]
    simp
  · rw [cutWeight, Real.smoothTransition.zero_of_nonpos (x := R + 2 - t) (by linarith)]
    simp

/-- The field of lifted multipliers and brackets with a parameter is a time map. -/
theorem exists_parameterField {E Y S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup S] [Module ℝ S] (J : S →ₗ[ℝ] Y)
    {B : Y →L[ℝ] Y →L[ℝ] Y} {f : Y →L[ℝ] Y} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {p : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (J u) (J v) = J (q u v)) (hf : ∀ u, f (J u) = J (p u))
    {L T K K' : ℝ → Y →L[ℝ] Y} (hL : ∀ j, IsBddSmooth j L) (hT : ∀ j, IsBddSmooth j T)
    (hK : ∀ j, IsBddSmooth j K) (hK' : ∀ j, IsBddSmooth j K') {l ρ k k' : ℝ → S →ₗ[ℝ] S}
    (hv : ∀ t u, L t (J u) = J (l t u) ∧ T t (J u) = J (ρ t u) ∧ K t (J u) = J (k t u) ∧
      K' t (J u) = J (k' t u))
    {Ψ : ℝ × (E × Y) → Y} (hΨ : IsTimeMap Ψ) :
    ∃ (Φ : ℝ × (E × Y) → Y) (Λ : ℝ → Y →L[ℝ] Y →L[ℝ] Y), IsTimeMap Φ ∧
      (∀ t a u w, Ψ (t, (a, J (k' t u))) = J w →
        Φ (t, (a, J u)) = J (l t u + ρ t (q (p u) (u - (1 / 2 : ℝ) • p u)) + k t w)) ∧
      (∀ j, IsBddSmooth j Λ) ∧
      ∀ t u v, Λ t (J u) (J v) = J (ρ t (q u v - p (q u v))) := by
  have hd : ∀ {A : ℝ → Y →L[ℝ] Y}, (∀ j, IsBddSmooth j A) →
      IsTimeMap fun z : ℝ × (E × Y) => A z.1 := fun hA => IsTimeMap.of_path hA
  have hu := IsTimeMap.linear (X := E × Y) (ContinuousLinearMap.snd ℝ E Y)
  refine ⟨fun z => lowerOrderField L T K K' (secondBracket B f)
      (fun t x => Ψ (t, (z.2.1, x))) z.1 z.2.2,
    fun t => (ContinuousLinearMap.compL ℝ Y Y Y (T t)).comp (gaugeBracket B f),
    (((hd hL).clmApply hu).add ((hd hT).clmApply
      (((IsTimeMap.const (secondBracket B f)).clmApply hu).clmApply hu))).add
      ((hd hK).clmApply (hΨ.comp ((IsTimeMap.linear (ContinuousLinearMap.fst ℝ E Y)).prod
        ((hd hK').clmApply hu)))),
    fun t a u w hw => (lowerOrderField_values (Ψ := fun t x => Ψ (t, (a, x))) J hB hf
      (fun u => (hv t u).1) (fun u => (hv t u).2.1) (fun u => (hv t u).2.2.1)
      (fun u => (hv t u).2.2.2) ((hΨ.contDiff.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id))).differentiable (by simp))).1 u w hw,
    fun j => (hT j).map (((ContinuousLinearMap.compL ℝ Y (Y →L[ℝ] Y) (Y →L[ℝ] Y)).flip
      (gaugeBracket B f)).comp (ContinuousLinearMap.compL ℝ Y Y Y)), fun t u v => ?_⟩
  show T t (B (J u) (J v) - f (B (J u) (J v))) = _
  rw [hB, hf, ← map_sub, (hv t _).2.1]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The projection to the forms in an order of the trivial connection. -/
def orderForms {n : ℕ} (hn : 2 ≤ n) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  SolvableOperator.scaleMap (isJetBounded_formPart.isScaleBounded isConnection_trivial hn)

/-- The projection on fields. -/
theorem orderForms_embed {n : ℕ} (hn : 2 ≤ n) (u : PairFields e) :
    orderForms e hn ((trivialScale e).embed n u) = (trivialScale e).embed n (formPart u) :=
  SolvableOperator.scaleMap_embed _ u

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The projection to the forms is idempotent. -/
theorem formPart_formPart (u : PairFields e) : formPart (formPart u) = formPart u :=
  toPair_injective (by rw [toPair_formPart, toPair_formPart])

/-- The projection to the forms of an order is idempotent. -/
theorem orderForms_orderForms {n : ℕ} (hn : 2 ≤ n) (x : Completion (PairFields e)) :
    orderForms e hn (orderForms e hn x) = orderForms e hn x := by
  refine ((trivialScale e).denseRange_embed n).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [orderForms_embed, orderForms_embed, formPart_formPart]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (e) in
/-- In every order the gradients are values of a time map of the parameter and the field. -/
def HasGradientMaps (G : X → ℝ → Form M → Form M) : Prop :=
  ∀ n, 2 ≤ n → ∃ Ψ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e),
    IsTimeMap Ψ ∧ ∀ t q u (h : IsConnection (G q t (toPair u).2)),
      Ψ (t, (q, (trivialScale e).embed n u)) =
        (trivialScale e).embed n (formField e (G q t (toPair u).2) h)

variable {F : ℝ → OrientedFrame o} {R : ℝ} {G : X → ℝ → Form M → Form M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A path equal to `e` outside the interval is constant on both rays. -/
theorem constant_rays (hR : 0 ≤ R) (hFe : ∀ t, R ≤ |t| → F t = e) :
    (∀ t, t ≤ -R → F t = F (-R)) ∧ ∀ t, R ≤ t → F t = F R := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-R) (by simp [abs_of_nonneg hR])]
  · rw [hFe t (ht.trans (le_abs_self t)), hFe R (abs_of_nonneg hR).ge]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Near a time outside the interval a path at rest on both rays does not move. -/
theorem eventually_eq_outside (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {t : ℝ} (ht : R < |t|) : ∀ᶠ s in 𝓝 t, F s = F t := by
  rcases lt_abs.1 ht with h | h
  · filter_upwards [Ioi_mem_nhds h] with s hs
    rw [hr s (le_of_lt hs), hr t h.le]
  · have h' : t < -R := by linarith
    filter_upwards [Iio_mem_nhds h'] with s hs
    rw [hl s (le_of_lt hs), hl t h'.le]

variable [ConnectedSpace M] (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hG : ∀ q t b, IsConnection b → IsConnection (G q t b))

include hF hG in
/-- **The field of the moving equation with a parameter**: in an order from the second a time map
of the parameter and the field, with the brackets of the moving gauge fixing and the drift as
bounded smooth paths.  The field does not move where the data do not. -/
theorem exists_movingFields (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    (hGl : ∀ q s t, s < -R → t < -R → G q s = G q t)
    (hGr : ∀ q s t, R < s → R < t → G q s = G q t) (hΨ : HasGradientMaps e G) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e))
      (Λ : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (L : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsTimeMap Φ ∧
      (∀ t q u, Φ (t, (q, (trivialScale e).embed n u)) =
        (trivialScale e).embed n (movingTerm e F hF (hG q) t u)) ∧
      (∀ t p, R < |t| → fderiv ℝ Φ (t, p) (1, 0) = 0) ∧
      (∀ j, IsBddSmooth j Λ) ∧
      (∀ t u v, Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
        (trivialScale e).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap u v - formPart (bracketMap u v)))) ∧
      (∀ j, IsBddSmooth j L) ∧
      ∀ t u, L t ((trivialScale e).embed n u) = (trivialScale e).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u) := by
  obtain ⟨L, T, K, K', hL, hT, hK, hK', hv⟩ := exists_smooth_equationLifts F hF hn hl hr
  obtain ⟨Ψ, hΨt, hΨv⟩ := hΨ n hn
  obtain ⟨Φ, Λ, hΦ, hΦJ, hΛ, hΛv⟩ := exists_parameterField ((trivialScale e).embed n)
    (fun u v => SolvableOperator.scaleMap₂_embed
      (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hn) u v)
    (orderForms_embed hn) hL hT hK hK' hv hΨt
  have hΦv : ∀ t q u, Φ (t, (q, (trivialScale e).embed n u)) =
      (trivialScale e).embed n (movingTerm e F hF (hG q) t u) := fun t q u =>
    hΦJ t q u _ (hΨv t q _ (hG q t _ (isSmoothPair_toPair _).2.2))
  refine ⟨Φ, Λ, L, hΦ, hΦv, fun t p ht => ?_, hΛ, hΛv, hL, fun t u => (hv t u).1⟩
  -- near such a time the field does not move
  have hGt : ∀ᶠ s in 𝓝 t, ∀ q, G q s = G q t := by
    rcases lt_abs.1 ht with h | h
    · exact (eventually_gt_nhds h).mono fun s hs q => hGr q s t hs h
    · have h' : t < -R := by linarith
      exact (eventually_lt_nhds h').mono fun s hs q => hGl q s t hs h'
  have hev : ∀ᶠ s in 𝓝 t, Φ (s, p) = Φ (t, p) := by
    filter_upwards [eventually_eq_outside hl hr ht, hGt,
      (isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs hgs habs
    obtain ⟨q, x⟩ := p
    refine (trivialScale e).denseRange_embed n |>.induction_on x ?_ fun u => ?_
    · exact isClosed_eq (hΦ.contDiff.continuous.comp (by fun_prop))
        (hΦ.contDiff.continuous.comp (by fun_prop))
    · rw [hΦv, hΦv, movingTerm_congr hF hF (hG q) (hG q)
        ((driftTerm_eq_zero F (eventually_eq_outside hl hr habs)).trans
          (driftTerm_eq_zero F (eventually_eq_outside hl hr ht)).symm) hs (hgs q)]
  exact (((hΦ.contDiff.differentiable (by simp) (t, p)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).unique
      ((hasDerivAt_const t (Φ (t, p))).congr_of_eventuallyEq hev))

end FarTopology.InstantonClosed

end
