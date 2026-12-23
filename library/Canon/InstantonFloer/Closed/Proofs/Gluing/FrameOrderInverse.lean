/-
The moving equation of a family of paths of frames stays uniquely solvable in an order, with one
bound, near a uniquely solvable member.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameFamilyOrders
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPieceInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingInvariance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrderInverse

/-!
# The inverse in an order along a family of frames

Let frames `F s t` depend smoothly on the parameter and the time and be those of fixed ends for
large `|t|`, and let terms of order zero tend in the sup norm to one for which the equation at
`s₀` is uniquely solvable.  The moving Hessians are far apart on order zero, but in finitely many
windows of time their Green operators are close, so nearby equations are uniquely solvable in
order zero by operators with one bound, and with the uniform gain of orders their solutions in an
order are bounded by one constant.  The terms are only asked to tend to that of `s₀` along a
filter, so small multiples of the inclusion may be added to them.

## Main results

* `FarTopology.InstantonClosed.eventually_exists_correction_frameFamily`: nearby pairs.
* `FarTopology.InstantonClosed.exists_solutionOperators_frameFamily`: unique solvability in order
  zero with one bound.
* `FarTopology.InstantonClosed.exists_lift_frameFamily`: the uniform gain of orders.
* `FarTopology.InstantonClosed.exists_orderInverse_frameFamily`: the inverse nearby.
-/

open Set Filter Topology UniformSpace Module InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Near

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **A small change of the term** keeps unique solvability, at most doubling the bound. -/
theorem exists_solutionOperator_of_near {B₀ B : ℝ →ᵇ (H →L[ℝ] H)}
    {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hG : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B₀ f v ↔ v = G f)
    (h : ‖B - B₀‖ * ‖G‖ ≤ 1 / 2) : ∃ G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ‖G'‖ ≤ 2 * ‖G‖ ∧
      ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v ↔ v = G' f := by
  set E := G ∘L mulOp (B - B₀)
  have hE' : ‖E‖ ≤ 1 / 2 := by
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mulOp_le _) (norm_nonneg G))).trans ?_
    rwa [mul_comm]
  have hE : ‖-E‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    linarith
  set U := Units.oneSub (-E) hE
  have hU : ∀ v, (U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) v = v + E v := fun v => by simp [U]
  have hiff : ∀ f v : ℝ →ᵇ H,
      IsWeakPath i A B f v ↔ (U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) v = G f := fun f v => by
    rw [hU, show E v = G (mulOp (B - B₀) v) from rfl, ← eq_sub_iff_add_eq, ← map_sub, ← hG]
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have h' := hv.change ⇑B₀
      convert h' using 1
      funext t
      simp
      abel
    · have h' := hv.change ⇑B
      convert h' using 1
      funext t
      simp
  refine ⟨(↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) ∘L G,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_, fun f v => (hiff f v).trans
      ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · set w := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (G f)
    have hw : w + E w = G f := by
      rw [← hU, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
    have hEw : ‖E w‖ ≤ 1 / 2 * ‖w‖ :=
      (E.le_opNorm w).trans (mul_le_mul_of_nonneg_right hE' (norm_nonneg w))
    show ‖w‖ ≤ _
    linarith [norm_le_norm_add_norm_sub' w (G f), show ‖w - G f‖ = ‖E w‖ by
      rw [← hw, sub_add_cancel_left, norm_neg], G.le_opNorm f]
  · rw [ContinuousLinearMap.comp_apply, ← h', ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
  · rw [h', ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]

/-- **Unique solvability through a correction**: pairs identified up to a small correction and a
small change of the term keep unique solvability, with a bound. -/
theorem exists_solutionOperator_of_correction {A' : ℝ → S →ₗ[ℝ] H}
    (hA' : ∀ φ, Continuous fun t => A' t φ) {B₀ B : ℝ →ᵇ (H →L[ℝ] H)}
    {G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG₀ : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B₀ f v ↔ v = G₀ f)
    {N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H))} (hN : ‖N‖ * (‖G₀‖ + 1) ≤ 1 / 2)
    (hto : ∀ p ∈ weakGraph i A B₀, p + N p ∈ weakGraph i A' B₀)
    (hfrom : ∀ p ∈ weakGraph i A' B₀, p - N p ∈ weakGraph i A B₀)
    (hB : ‖B - B₀‖ * (2 * ‖G₀‖ + 1) ≤ 1 / 2) :
    ∃ G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ‖G‖ ≤ 2 * (2 * ‖G₀‖ + 1) ∧
      ∀ f v : ℝ →ᵇ H, IsWeakPath i A' B f v ↔ v = G f := by
  have hsol := exists_norm_le_of_correction hG₀ hN hto hfrom
  obtain ⟨G, hG⟩ := exists_movingSolutionOperator hA' B₀
    fun f => (hsol f).imp fun v hv => ⟨hv.1, hv.2.2⟩
  have hGn : ‖G‖ ≤ 2 * ‖G₀‖ + 1 := G.opNorm_le_bound (by positivity) fun f => by
    obtain ⟨v, hv, hb, -⟩ := hsol f
    rwa [← (hG f v).1 hv]
  obtain ⟨G', hG', hiff⟩ := exists_solutionOperator_of_near hG
    ((mul_le_mul_of_nonneg_left hGn (norm_nonneg (B - B₀))).trans hB)
  exact ⟨G', hG'.trans (mul_le_mul_of_nonneg_left hGn two_pos.le), hiff⟩

/-- **Corrections nearby in a family.**  Let operators over parameter and time be relatively
continuous and not depend on the parameter for large `|t|`.  Then the pairs of nearby parameters
are those of `s₀` up to corrections as small as wanted. -/
theorem eventually_exists_correction_family {A : ℝ × ℝ → S →ₗ[ℝ] H}
    (hsymm : ∀ z φ ψ, ⟪A z φ, i ψ⟫ = ⟪i φ, A z ψ⟫)
    (hrel : ∀ z ε, 0 < ε → ∀ᶠ y in 𝓝 z, ∀ φ, ‖A y φ - A z φ‖ ≤ ε * (‖A z φ‖ + ‖i φ‖))
    (heig : ∀ z, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A z (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    {s₀ R : ℝ} (hAR : ∀ s t, R ≤ |t| → A (s, t) = A (s₀, t)) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 s₀)) (B₀ : ℝ →ᵇ (H →L[ℝ] H)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, ∃ N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)), ‖N‖ < δ ∧
      (∀ p ∈ weakGraph i (fun t => A (s₀, t)) B₀, p + N p ∈
        weakGraph i (fun t => A (r x, t)) B₀) ∧
      ∀ p ∈ weakGraph i (fun t => A (r x, t)) B₀, p - N p ∈
        weakGraph i (fun t => A (s₀, t)) B₀ := by
  set χ : ℝ → ℝ := fun t => max 0 (min 1 (|R| + 1 - |t|))
  have hχ : Continuous χ := by fun_prop
  have hχ1 : ∀ t, χ t ≠ 1 → |R| ≤ |t| := fun t ht => le_of_not_gt fun hlt => ht (by
    simp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one])
  set θ : ι → ℝ → ℝ × ℝ := fun x t => (s₀ + χ t * (r x - s₀), t)
  have hrun : ∀ x, (fun t => A (θ x t)) = fun t => A (r x, t) := fun x => funext fun t => by
    rcases eq_or_ne (χ t) 1 with h | h
    · simp [θ, h]
    · have hRt : R ≤ |t| := (le_abs_self R).trans (hχ1 t h)
      simp only [θ]
      rw [hAR _ t hRt, ← hAR (r x) t hRt]
  have hfar : ∀ x t, |(|R| + 1)| ≤ |t| → θ x t = (s₀, t) := fun x t ht => by
    rw [abs_of_pos (by positivity)] at ht
    simp only [θ, χ]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul, add_zero]
  have hlim : ∀ ε > 0, ∀ᶠ x in l, ∀ t, dist (θ x t) (s₀, t) ≤ ε := fun ε hε => by
    filter_upwards [(tendsto_iff_dist_tendsto_zero.1 hr).eventually (eventually_le_nhds hε)]
      with x hx t
    have h1 : |χ t| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    simp only [θ, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul] at hx ⊢
    refine max_le (le_trans ?_ hx) hε.le
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  filter_upwards [eventually_exists_correction (A := A) (θ₀ := fun t => (s₀, t)) (θ := θ)
    (a := |R| + 1) hsymm hrel heig (by fun_prop) (fun x => by fun_prop) hfar hlim B₀ hδ] with x hx
  rwa [hrun x] at hx

/-- **Unique solvability nearby in a family.**  Let operators over parameter and time be relatively
continuous and not depend on the parameter for large `|t|`, the equation at `s₀` be uniquely
solvable and terms tend to its term.  Then nearby equations are uniquely solvable with one
bound. -/
theorem exists_solutionOperators_family {A : ℝ × ℝ → S →ₗ[ℝ] H}
    (hsymm : ∀ z φ ψ, ⟪A z φ, i ψ⟫ = ⟪i φ, A z ψ⟫)
    (hrel : ∀ z ε, 0 < ε → ∀ᶠ y in 𝓝 z, ∀ φ, ‖A y φ - A z φ‖ ≤ ε * (‖A z φ‖ + ‖i φ‖))
    (heig : ∀ z, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A z (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    {s₀ R : ℝ} (hAR : ∀ s t, R ≤ |t| → A (s, t) = A (s₀, t)) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 s₀)) {B₀ : ℝ →ᵇ (H →L[ℝ] H)}
    (h₀ : ∀ f : ℝ →ᵇ H, ∃! v : ℝ →ᵇ H, IsWeakPath i (fun t => A (s₀, t)) B₀ f v)
    {B : ι → ℝ →ᵇ (H →L[ℝ] H)} (hB : Tendsto B l (𝓝 B₀)) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ x in l, ∃ G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ‖G‖ ≤ K ∧
      ∀ f v : ℝ →ᵇ H, IsWeakPath i (fun t => A (r x, t)) (B x) f v ↔ v = G f := by
  obtain ⟨G₀, hG₀⟩ := exists_movingSolutionOperator
    (fun φ => (continuous_apply_of_relative hrel φ).comp (continuous_const.prodMk continuous_id))
    B₀ h₀
  refine ⟨2 * (2 * ‖G₀‖ + 1), by positivity, ?_⟩
  have hclose := (tendsto_iff_norm_sub_tendsto_zero.1 hB).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / (2 * (2 * ‖G₀‖ + 1)) by positivity))
  have hδ : (0 : ℝ) < 1 / (2 * (‖G₀‖ + 1)) := by positivity
  filter_upwards [eventually_exists_correction_family hsymm hrel heig hAR hr B₀ hδ, hclose]
    with x ⟨N, hN, hto, hfrom⟩ hBx
  have hN' : ‖N‖ * (‖G₀‖ + 1) ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hN
    linarith
  have hBx' : ‖B x - B₀‖ * (2 * ‖G₀‖ + 1) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hBx
    linarith
  exact exists_solutionOperator_of_correction (A := fun t => A (s₀, t))
    (fun φ => (continuous_apply_of_relative hrel φ).comp (continuous_const.prodMk continuous_id))
    hG₀ hN' hto hfrom hBx'

end Near

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Family

variable (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)

include hF

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A member of a smooth family is a smooth path of frames. -/
theorem isSmoothFamily_transition_member (s : ℝ) (a b : Fin 3) :
    IsSmoothFamily fun t x => e.transition (F s t) x a b := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => ((s, p.1), p.2) :=
    ContMDiff.prodMk (f := fun p : ℝ × M => ((s, p.1) : ℝ × ℝ)) (g := Prod.snd)
      ((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst) contMDiff_snd
  have hc := (hF a b).comp h
  simp only [Function.comp_def] at hc
  exact hc

variable {R : ℝ} (hFp : ∀ s t, R ≤ t → F s t = F s R) (hFm : ∀ s t, t ≤ -R → F s t = F s (-R))

include hFp hFm

/-- **The uniform gain of orders.**  Near a parameter bounded solutions of the equations of a family
lie in the order of their right hand sides and terms, with one bound. -/
theorem exists_lift_frameFamily (s₀ : ℝ) (q : ℕ) (β : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝 s₀,
      ∀ B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        ‖B‖ ≤ β → ‖B'‖ ≤ β →
        (∀ t y, ((trivialScale e).inclusion ^ q) (B' t y) =
          B t (((trivialScale e).inclusion ^ q) y)) →
        ∀ f v : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion (movingHessian e (F s)) B
            (fun t => ((trivialScale e).inclusion ^ q) (f t)) v →
          ∃ v' : ℝ →ᵇ Completion (PairFields e),
            (∀ t, ((trivialScale e).inclusion ^ q) (v' t) = v t) ∧
              ‖v'‖ ≤ C * (‖f‖ + ‖v‖) := by
  obtain ⟨W, hW, hall⟩ := exists_lift_movingHessian_bound F hF hFp hFm s₀ 0 q
  obtain ⟨C, hC⟩ := hall β
  refine ⟨max C 0, le_max_right _ _, Filter.mem_of_superset hW fun s hs B B' hB hB' hrel f v hv =>
    ?_⟩
  obtain ⟨v', hv', hb⟩ := hC s hs B B' hB hB' hrel f v fun φ t => by
    simp only [pow_zero, one_apply_eq_self, Pi.zero_apply, _root_.zero_apply, inner_zero_left,
      sub_zero, inner_sub_left]
    exact (hv φ t).congr_deriv (sub_right_comm _ _ _)
  exact ⟨v', hv', hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

omit hFp hFm

/-- The moving Hessians of a family are relatively continuous. -/
theorem eventually_norm_movingHessian_le (z : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ φ, ‖movingHessian e (F y.1) y.2 φ - movingHessian e (F z.1) z.2 φ‖ ≤
      ε * (‖movingHessian e (F z.1) z.2 φ‖ + ‖toCompletion φ‖) := by
  filter_upwards [eventually_norm_frameHessian_sub_le (fun z : ℝ × ℝ => F z.1 z.2) hF z hε]
    with y hy φ
  simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, neg_sub_neg, norm_neg,
    toCompletion_apply, ← Completion.coe_sub, Completion.norm_coe]
  rw [norm_sub_rev]
  exact hy φ

omit [T2Space M] hF in
/-- For large times the moving Hessians are those of the member at `s₀`. -/
theorem movingHessian_eq_of_ends {s₀ R : ℝ} (hFp : ∀ s t, R ≤ t → F s t = F s₀ R)
    (hFm : ∀ s t, t ≤ -R → F s t = F s₀ (-R)) (s : ℝ) {t : ℝ} (ht : R ≤ |t|) :
    movingHessian e (F s) t = movingHessian e (F s₀) t := by
  have h : F s t = F s₀ t := by
    rcases le_total 0 t with h' | h'
    · rw [abs_of_nonneg h'] at ht
      rw [hFp s t ht, hFp s₀ t ht]
    · rw [abs_of_nonpos h', le_neg] at ht
      rw [hFm s t ht, hFm s₀ t ht]
  simp only [movingHessian, h]

/-- **Corrections nearby.**  Let the frames of a smooth family agree with those of `s₀` for large
`|t|`.  Then the pairs of nearby members in order zero are those of `s₀` up to corrections as small
as wanted. -/
theorem eventually_exists_correction_frameFamily {s₀ R : ℝ}
    (hFp : ∀ s t, R ≤ t → F s t = F s₀ R) (hFm : ∀ s t, t ≤ -R → F s t = F s₀ (-R)) {ι : Type*}
    {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 s₀))
    (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, ∃ N : ((ℝ →ᵇ Completion (PairFields e)) × (ℝ →ᵇ Completion (PairFields e))) →L[ℝ]
        ((ℝ →ᵇ Completion (PairFields e)) × (ℝ →ᵇ Completion (PairFields e))), ‖N‖ < δ ∧
      (∀ p ∈ weakGraph toCompletion (movingHessian e (F s₀)) B₀, p + N p ∈
        weakGraph toCompletion (movingHessian e (F (r x))) B₀) ∧
      ∀ p ∈ weakGraph toCompletion (movingHessian e (F (r x))) B₀, p - N p ∈
        weakGraph toCompletion (movingHessian e (F s₀)) B₀ :=
  eventually_exists_correction_family (A := fun z : ℝ × ℝ => movingHessian e (F z.1) z.2)
    (fun z => inner_movingHessian (F z.1) z.2) (fun z _ε hε => eventually_norm_movingHessian_le F hF
      z hε)
    (fun z => exists_eigenBasis_movingHessian (F z.1) z.2)
    (fun s _t ht => movingHessian_eq_of_ends F hFp hFm s ht) hr B₀ hδ

/-- **Unique solvability nearby in order zero, with one bound.**  Let the frames of a smooth
family agree with those of `s₀` for large `|t|`, the equation at `s₀` be uniquely solvable and
terms tend to its term.  Then nearby equations are uniquely solvable by operators of bounded
norm. -/
theorem exists_solutionOperators_frameFamily {s₀ R : ℝ} (hFp : ∀ s t, R ≤ t → F s t = F s₀ R)
    (hFm : ∀ s t, t ≤ -R → F s t = F s₀ (-R)) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 s₀))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e (F s₀)) B₀ f v)
    {B : ι → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : Tendsto B l (𝓝 B₀)) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ x in l,
      ∃ G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)), ‖G‖ ≤ K ∧
        ∀ f v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (movingHessian e (F (r x))) (B x) f v ↔ v = G f := by
  exact exists_solutionOperators_family (A := fun z : ℝ × ℝ => movingHessian e (F z.1) z.2)
    (R := R) (fun z => inner_movingHessian (F z.1) z.2)
    (fun z _ε hε => eventually_norm_movingHessian_le F hF z hε)
    (fun z => exists_eigenBasis_movingHessian (F z.1) z.2)
    (fun s _t ht => movingHessian_eq_of_ends F hFp hFm s ht) hr h₀ hB

end Family

/-- **The operator in an order with a bound** on the solutions there. -/
theorem exists_solutionOperator_norm_le (G : ℝ → OrientedFrame o)
    (hG : ∀ a b, IsSmoothFamily fun t x => e.transition (G t) x a b) {m : ℕ}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t y, ((trivialScale e).inclusion ^ m) (B' t y) =
      B t (((trivialScale e).inclusion ^ m) y))
    (h₀ : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e G) B f v)
    (hlift : ∀ f' v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e G) B
        (fun t => ((trivialScale e).inclusion ^ m) (f' t)) v →
      ∃ v' : ℝ →ᵇ Completion (PairFields e), ∀ t, ((trivialScale e).inclusion ^ m) (v' t) = v t)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f' v' : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e G) B
        (fun t => ((trivialScale e).inclusion ^ m) (f' t))
        (fun t => ((trivialScale e).inclusion ^ m) (v' t)) → ‖v'‖ ≤ C * ‖f'‖) :
    ∃ S : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)), ‖S‖ ≤ C ∧
      ∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e G m) B' f v ↔ v = S f := by
  obtain ⟨S, hS⟩ := exists_solutionOperator_movingOrderHessian G hG hB h₀ hlift
  refine ⟨S, S.opNorm_le_bound hC fun f => hbound f (S f) ?_, hS⟩
  have hH : movingHessian e G = fun t => toCompletion ∘ₗ (-frameHessian e (G t)) :=
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]
  rw [hH]
  exact (isWeakPath_orderOperator_iff (trivialScale e) hB).1 ((hS f (S f)).2 rfl)

-- the two orders of the completion unfold slowly
set_option maxHeartbeats 400000 in
/-- **The inverse in an order nearby.**  Let the frames of a smooth family agree with those of
`s₀` for large `|t|`, the equation at `s₀` be uniquely solvable, and terms tend to its term, with
bounded lifts to the order `n + 1`.  Then nearby equations are uniquely solvable in that order by
operators of bounded norm. -/
theorem exists_orderInverse_frameFamily (F : ℝ → ℝ → OrientedFrame o)
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {s₀ R : ℝ} (hFp : ∀ s t, R ≤ t → F s t = F s₀ R) (hFm : ∀ s t, t ≤ -R → F s t = F s₀ (-R))
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 s₀))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e (F s₀)) B₀ f v)
    {B B' : ι → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : Tendsto B l (𝓝 B₀)) {n : ℕ}
    (hB' : ∀ x t y, ((trivialScale e).inclusion ^ (n + 1)) (B' x t y) =
      B x t (((trivialScale e).inclusion ^ (n + 1)) y))
    {β : ℝ} (hβ : ∀ᶠ x in l, ‖B' x‖ ≤ β) :
    ∃ C, ∀ᶠ x in l,
      ∃ G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)), ‖G‖ ≤ C ∧
        ∀ f v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (movingOrderHessian e (F (r x)) (n + 1)) (B' x) f v ↔
            v = G f := by
  have hs := isSmoothFamily_transition_member F hF
  have hp : ∀ s t, R ≤ t → F s t = F s R := fun s t ht =>
    (hFp s t ht).trans (hFp s R le_rfl).symm
  have hm : ∀ s t, t ≤ -R → F s t = F s (-R) := fun s t ht =>
    (hFm s t ht).trans (hFm s (-R) le_rfl).symm
  obtain ⟨K, hK0, hsolve⟩ := exists_solutionOperators_frameFamily F hF hFp hFm hr h₀ hB
  set β' := max β (‖B₀‖ + 1)
  obtain ⟨C, hC0, hC⟩ := exists_lift_frameFamily F hF hp hm s₀ (n + 1) β'
  have hball : ∀ᶠ x in l, ‖B x‖ ≤ β' :=
    ((hB.norm).eventually (Iic_mem_nhds (lt_add_one ‖B₀‖))).mono fun x hx => le_max_of_le_right hx
  have hlift : ∀ᶠ x in l, ∀ f' v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e (F (r x))) (B x)
        (fun t => ((trivialScale e).inclusion ^ (n + 1)) (f' t)) v →
      ∃ v' : ℝ →ᵇ Completion (PairFields e),
        (∀ t, ((trivialScale e).inclusion ^ (n + 1)) (v' t) = v t) ∧
          ‖v'‖ ≤ C * (‖f'‖ + ‖v‖) := by
    filter_upwards [hr.eventually hC, hball, hβ] with x hx hBx hβx
    exact hx (B x) (B' x) hBx (hβx.trans (le_max_left _ _)) (hB' x)
  set K' := K * ‖(trivialScale e).inclusion ^ (n + 1)‖
  have hlow : ∀ᶠ x in l, ∀ f' v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e (F (r x))) (B x)
        (fun t => ((trivialScale e).inclusion ^ (n + 1)) (f' t)) v → ‖v‖ ≤ K' * ‖f'‖ := by
    filter_upwards [hsolve] with x ⟨G, hG, hiff⟩ f' v hv
    rw [(hiff (mulOp (BoundedContinuousFunction.const ℝ ((trivialScale e).inclusion ^ (n + 1))) f')
      v).1 hv, mul_assoc]
    exact (G.le_opNorm _).trans (mul_le_mul hG (((mulOp (E := Completion (PairFields e))
      (F := Completion (PairFields e)) (BoundedContinuousFunction.const ℝ
        ((trivialScale e).inclusion ^ (n + 1)))).le_opNorm f').trans
      (mul_le_mul_of_nonneg_right ((norm_mulOp_le _).trans
        (BoundedContinuousFunction.norm_const_le _)) (norm_nonneg f')))
      (norm_nonneg _) hK0)
  have hinv := exists_orderInverse_of_lift (A := fun x => movingHessian e (F (r x))) (B := B)
    (R := (trivialScale e).inclusion) (K := K') (n := n) hC0
    ((trivialScale e).injective_inclusion_pow (n + 1)) hlow
    (hsolve.mono fun x ⟨G, _, hiff⟩ _ f => ⟨G f, (hiff f (G f)).2 rfl⟩) hlift
  refine ⟨C * (1 + K'), ?_⟩
  filter_upwards [hsolve, hlift, hinv] with x ⟨G, _, hiff⟩ hl hi
  exact exists_solutionOperator_norm_le (F (r x)) (hs (r x)) (hB' x)
    (fun f => ⟨G f, (hiff f (G f)).2 rfl, fun v hv => (hiff f v).1 hv⟩)
    (fun f' v hv => (hl f' v hv).imp fun _ h => h.1)
    (mul_nonneg hC0 (add_nonneg zero_le_one (mul_nonneg hK0 (norm_nonneg _)))) hi.2

end FarTopology.InstantonClosed

end
