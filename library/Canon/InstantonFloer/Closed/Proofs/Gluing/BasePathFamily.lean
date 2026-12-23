/-
One path as an approximate solution of the moving equations of a family of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameFamilyOrders
import Canon.InstantonFloer.Closed.Proofs.Gluing.FamilyFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedOrders

/-!
# One path along a family of frames

A solution at one parameter of a family of paths of frames, which rest at one frame outside an
interval of times, read in an order in the frames of each parameter, solves the moving equations
of the family up to errors supported in the interval.  The fields tend to those at the parameter
and the errors to zero, uniformly in the time.

* `FarTopology.InstantonClosed.exists_basePathFamily`: the fields and the errors.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] in
/-- A connection is read in each frame as the same field times the root of the density. -/
theorem frameFields_formField_eq_mulField (f : OrientedFrame o) {b : Form M} (hb : IsConnection b)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun x => rootDensity e f x • (1 : imaginaryValues →L[ℝ] imaginaryValues)) :
    frameFields e f (formField f b hb) = mulField _ hZ (formField e b hb) :=
  FrameFields.ext' <| funext fun x => by
    have h : formField f b hb x = formField e b hb x := Subtype.ext <| by
      rw [← pairVec_toPair, ← pairVec_toPair, toPair_formField, toPair_formField]
    rw [mulField_apply, frameFields_apply, h]
    rfl

section Orders

variable {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {n : ℕ}
  {u : ℝ → PairFields e} {p : ℝ → PairFields e}
  (hu : ∀ t, HasDerivAt
    (fun τ => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (u τ))
    ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n (p t)) t)

include hu in
omit [ConnectedSpace M] in
/-- **A differentiable path of fields solves its equation weakly** in the order. -/
theorem isWeakPath_orderHessian_of_hasDerivAt :
    IsWeakPath toCompletion (movingOrderHessian e F n) 0
      (fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (p t - frameHessian e (F t) (u t)))
      fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (u t) :=
    fun ψ t => by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hpair : ∀ v : PairFields e,
      ⟪hT.embed n v, toCompletion ψ⟫ = ⟪v, (hT.shiftEquiv ^ n) ψ⟫ := fun v => by
    rw [toCompletion_apply, SolvableOperator.embed_apply, Completion.inner_coe,
      hT.inner_shiftEquiv_pow]
  have hhess : ⟪hT.embed n (u t), movingOrderHessian e F n t ψ⟫ =
      -⟪frameHessian e (F t) (u t), (hT.shiftEquiv ^ n) ψ⟫ := by
    rw [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
      Completion.inner_coe, hT.inner_shiftEquiv_pow, LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply, inner_neg_right, inner_frameHessian]
  refine ((hu t).inner ℝ (hasDerivAt_const t (toCompletion ψ))).congr_deriv ?_
  simp only [inner_zero_right, zero_add, Pi.zero_apply, zero_apply, inner_zero_left, sub_zero,
    hhess, hpair, inner_sub_left]
  ring

end Orders

section Family

variable (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) {R : ℝ}
  (hFe : ∀ s t, R ≤ |t| → F s t = e)

include hF hFe

-- the lifts on the completion unfold slowly
set_option maxHeartbeats 800000 in
/-- **The fields of one path along a family of frames and their velocities.**  In an order they
are continuous and bounded in the time, and tend to those at a parameter uniformly in the time. -/
theorem exists_basePathFields {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) {n : ℕ} (hn : 2 ≤ n) (s₀ : ℝ) :
    ∃ (q : ℝ → ℝ → PairFields e) (P P' V : ℝ → ℝ →ᵇ Completion (PairFields e)),
      (∀ s t, P s t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (F s t) (formField (F s t) (A t) (h.1 t)))) ∧
      (∀ s t, P' s t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (q s t)) ∧
      (∀ s t, V s t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameHessian e (F s t) (frameFields e (F s t) (formField (F s t) (A t) (h.1 t))))) ∧
      (∀ s k t, HasDerivAt (fun τ => (solvableOperator_extendedHessianEnd
          isConnection_trivial).embed k
        (frameFields e (F s τ) (formField (F s τ) (A τ) (h.1 τ))))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k (q s t)) t) ∧
      Tendsto P (𝓝 s₀) (𝓝 (P s₀)) ∧ Tendsto P' (𝓝 s₀) (𝓝 (P' s₀)) ∧
      Tendsto V (𝓝 s₀) (𝓝 (V s₀)) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set Id : imaginaryValues →L[ℝ] imaginaryValues := 1
  have hFs : ∀ s a b, IsSmoothFamily fun t x => e.transition (F s t) x a b :=
    fun s a b => isSmoothFamily_transition_family F hF s a b
  have hl : ∀ s t, t ≤ -R → F s t = e := fun s t ht => hFe s t (le_abs.2 (Or.inr (by linarith)))
  have hr : ∀ s t, R ≤ t → F s t = e := fun s t ht => hFe s t (le_abs.2 (Or.inl ht))
  -- the multipliers
  have hroot := contMDiff_rootDensity_family (fun z : ℝ × ℝ => F z.1 z.2) hF
  set Z : ℝ → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues :=
    fun s t x => rootDensity e (F s t) x • Id
  set Z' : ℝ → ℝ → M → imaginaryValues →L[ℝ] imaginaryValues :=
    fun s t x => deriv (fun τ => rootDensity e (F s τ) x) t • Id
  have hZs : ∀ s, IsSmoothFamily (Z s) := fun s =>
    ContMDiff.smul (isSmoothFamily_rootDensity (F s) (hFs s)) contMDiff_const
  have hZ's : ∀ s, IsSmoothFamily (Z' s) := fun s =>
    ContMDiff.smul (contMDiff_timeDeriv (isSmoothFamily_rootDensity (F s) (hFs s))) contMDiff_const
  have hZc : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (ℝ × ℝ) × M => Z p.1.1 p.1.2 p.2 := hroot.smul contMDiff_const
  have hZ'c : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (ℝ × ℝ) × M => Z' p.1.1 p.1.2 p.2 :=
    (contMDiff_timeDeriv_parameter (Z := fun s t x => rootDensity e (F s t) x) hroot).smul
      contMDiff_const
  have hd0 : ∀ s t, R + 1 ≤ |t| → Z' s t = 0 := fun s t ht => funext fun x => by
    have hev : ∀ᶠ τ in 𝓝 t, F s τ = e := by
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt
        (show R < |t| by linarith)] with τ hτ
      exact hFe s τ hτ.le
    have hc : (fun τ => rootDensity e (F s τ) x) =ᶠ[𝓝 t] fun _ => rootDensity e e x :=
      hev.mono fun τ hτ => by simp only [hτ]
    simp only [Z', hc.deriv_eq, deriv_const, zero_smul, Pi.zero_apply]
  obtain ⟨L, CL, hCL, hLc, hLb, hLn, hLv⟩ := exists_familyLift (e := e) isConnection_trivial hZs
    hZc (R := R) (fun s t ht => by simp only [Z, hl s t ht, hl s (-R) le_rfl])
    (fun s t ht => by simp only [Z, hr s t ht, hr s R le_rfl]) (hn.trans n.le_succ) s₀
  obtain ⟨L₀, C₀, hC₀, hL₀c, hL₀b, hL₀n, hL₀v⟩ := exists_familyLift (e := e) isConnection_trivial
    hZs hZc (R := R) (fun s t ht => by simp only [Z, hl s t ht, hl s (-R) le_rfl])
    (fun s t ht => by simp only [Z, hr s t ht, hr s R le_rfl]) hn s₀
  obtain ⟨L', C', hC', hL'c, hL'b, hL'n, hL'v⟩ := exists_familyLift (e := e) isConnection_trivial
    hZ's hZ'c (R := |R| + 1)
    (fun s t ht => by
      rw [hd0 s t ((le_neg_of_le_neg ht).trans' (by linarith [le_abs_self R]) |>.trans
        (neg_le_abs t)), hd0 s (-(|R| + 1)) (by
          rw [abs_neg, abs_of_pos (by positivity)]; linarith [le_abs_self R])])
    (fun s t ht => by
      rw [hd0 s t ((le_trans (by linarith [le_abs_self R]) ht).trans (le_abs_self t)),
        hd0 s (|R| + 1) (by rw [abs_of_pos (by positivity)]; linarith [le_abs_self R])])
    hn s₀
  -- the path
  have hQ : IsBddFieldPath hT fun t => formField e (A t) (h.1 t) := by
    have h' := isBddFieldPath_endPath (F := fun _ : ℝ => e) (e := e) (e' := e)
      (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd) (r₀ := 0) (r₁ := 0)
      (fun _ _ => rfl) (fun _ _ => rfl) h hα hβ
    simpa only [frameFields_self] using h'
  obtain ⟨Q₁, hQ₁, hQ₁d, -⟩ := IsBddFieldPath.exists_deriv hT
    (fun m => exists_jetNorm_le_extendedHessian isConnection_trivial m) hQ
  have hu : ∀ s, IsBddFieldPath hT
      fun t => frameFields e (F s t) (formField (F s t) (A t) (h.1 t)) :=
    fun s => isBddFieldPath_endPath (hFs s) (hl s) (hr s) h hα hβ
  choose q hq hqd _ using fun s => IsBddFieldPath.exists_deriv hT
    (fun m => exists_jetNorm_le_extendedHessian isConnection_trivial m) (hu s)
  have huv : ∀ s t, frameFields e (F s t) (formField (F s t) (A t) (h.1 t)) =
      mulField _ (contMDiff_slice (hZs s) t) (formField e (A t) (h.1 t)) :=
    fun s t => frameFields_formField_eq_mulField (F s t) (h.1 t) _
  have hqv : ∀ s t, q s t = mulField _ (contMDiff_slice (hZs s) t) (Q₁ t) +
      mulField _ (contMDiff_slice (hZ's s) t) (formField e (A t) (h.1 t)) :=
    fun s t => FrameFields.ext' <| funext fun x => by
      have h1 := hasDerivAt_apply_of_orders (p := fun τ => frameFields e (F s τ)
        (formField (F s τ) (A τ) (h.1 τ))) (fun k => hqd s k t) x
      have h2 := ((contDiff_time (isSmoothFamily_rootDensity (F s) (hFs s)) x).differentiable
        (by simp) t).hasDerivAt.fun_smul (hasDerivAt_apply_of_orders
          (p := fun τ => formField e (A τ) (h.1 τ)) (fun k => hQ₁d k t) x)
      refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun τ => ?_))).trans ?_
      · beta_reduce
        rw [huv, mulField_apply]
        rfl
      · simp [Z, Z', Id, mulField_apply]
  -- the bounded paths
  obtain ⟨CQ, hCQ⟩ := (hQ n 0).exists_bound
  obtain ⟨CQ', hCQ'⟩ := (hQ (n + 1) 0).exists_bound
  obtain ⟨CQ₁, hCQ₁⟩ := (hQ₁ n 0).exists_bound
  have hval : ∀ s t, hT.embed (n + 1) (frameFields e (F s t) (formField (F s t) (A t) (h.1 t))) =
      L s t (hT.embed (n + 1) (formField e (A t) (h.1 t))) := fun s t => by rw [hLv, huv]
  have hval₀ : ∀ s t, hT.embed n (frameFields e (F s t) (formField (F s t) (A t) (h.1 t))) =
      L₀ s t (hT.embed n (formField e (A t) (h.1 t))) := fun s t => by rw [hL₀v, huv]
  obtain ⟨As, hAsv, hAsb, hAsn⟩ : ∃ As : ℝ → ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e),
      (∀ s t v, As s t (hT.embed (n + 1) v) = hT.embed n (frameHessian e (F s t) v)) ∧
      (∀ s, IsBddSmooth 0 (As s)) ∧
      ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t, ‖As s t - As s₀ t‖ ≤ ε :=
    ⟨fun s t => orderHessian e (F s t) n, fun s t v => orderHessian_embed e (F s t) n v,
      fun s => isBddSmooth_orderHessian (F s) (hFs s)
        (fun t ht => (hl s t ht).trans (hl s (-R) le_rfl).symm)
        (fun t ht => (hr s t ht).trans (hr s R le_rfl).symm) n 0,
      fun ε hε => eventually_norm_orderHessian_sub_le F hF
        (fun s t ht => (hr s t ht).trans (hr s R le_rfl).symm)
        (fun s t ht => (hl s t ht).trans (hl s (-R) le_rfl).symm) n s₀ hε⟩
  obtain ⟨CA, hCA⟩ := (hAsb s₀).exists_bound
  let mk : ∀ f : ℝ → Completion (PairFields e), IsBddSmooth 0 f →
      ℝ →ᵇ Completion (PairFields e) := fun f hf => BoundedContinuousFunction.ofNormedAddCommGroup f
    hf.continuous hf.exists_bound.choose hf.exists_bound.choose_spec
  let P : ℝ → ℝ →ᵇ Completion (PairFields e) := fun s => mk _ (hu s n 0)
  let P' : ℝ → ℝ →ᵇ Completion (PairFields e) := fun s => mk _ (hq s n 0)
  let V : ℝ → ℝ →ᵇ Completion (PairFields e) := fun s =>
    mk _ ((hAsb s).clmApply (hu s (n + 1) 0))
  have hsmall : ∀ {f : ℝ → ℝ →ᵇ Completion (PairFields e)} {K : ℝ}, 0 ≤ K →
      (∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t, ‖f s t - f s₀ t‖ ≤ K * ε) →
        Tendsto f (𝓝 s₀) (𝓝 (f s₀)) := fun {f K} hK hf =>
    Metric.tendsto_nhds.2 fun ε hε => (hf (ε / (2 * (K + 1))) (by positivity)).mono fun s hs => by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_)
        (half_lt_self hε)
      refine ((hs t).trans ?_)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
  refine ⟨q, P, P', V, fun s t => rfl, fun s t => rfl, fun s t => hAsv s t _, hqd,
    hsmall (K := |CQ|) (abs_nonneg CQ) fun ε hε => (hL₀n ε hε).mono fun s hs t => ?_,
    hsmall (K := |CQ₁| + |CQ|) (by positivity) fun ε hε => ((hL₀n ε hε).and (hL'n ε hε)).mono
      fun s ⟨hs, hs'⟩ t => ?_,
    hsmall (K := CL * |CQ'| + |CA| * |CQ'|) (by positivity) fun ε hε =>
      ((hLn ε hε).and ((hAsn ε hε).and hLb)).mono fun s ⟨hs, hs', hb⟩ t => ?_⟩
  · show ‖hT.embed n _ - hT.embed n _‖ ≤ _
    rw [hval₀, hval₀, ← sub_apply, mul_comm]
    exact ((L₀ s t - L₀ s₀ t).le_opNorm _).trans
      (mul_le_mul (hs t) ((hCQ t).trans (le_abs_self CQ)) (norm_nonneg _) hε.le)
  · show ‖hT.embed n (q s t) - hT.embed n (q s₀ t)‖ ≤ _
    rw [hqv, hqv, map_add, map_add, ← hL₀v, ← hL₀v, ← hL'v, ← hL'v, add_sub_add_comm,
      ← sub_apply, ← sub_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_comm]
      exact ((L₀ s t - L₀ s₀ t).le_opNorm _).trans
        (mul_le_mul (hs t) ((hCQ₁ t).trans (le_abs_self CQ₁)) (norm_nonneg _) hε.le)
    · rw [mul_comm]
      exact ((L' s t - L' s₀ t).le_opNorm _).trans
        (mul_le_mul (hs' t) ((hCQ t).trans (le_abs_self CQ)) (norm_nonneg _) hε.le)
  · show ‖As s t _ - As s₀ t _‖ ≤ _
    rw [hval, hval]
    set y := hT.embed (n + 1) (formField e (A t) (h.1 t))
    have hy : ‖y‖ ≤ |CQ'| := (hCQ' t).trans (le_abs_self CQ')
    rw [show As s t (L s t y) - As s₀ t (L s₀ t y) =
      (As s t - As s₀ t) (L s t y) + As s₀ t ((L s t - L s₀ t) y) by
        simp only [sub_apply, map_sub]; abel, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_comm]
      exact ((As s t - As s₀ t).le_opNorm _).trans (mul_le_mul (hs' t)
        (((L s t).le_opNorm y).trans (mul_le_mul (hb t) hy (norm_nonneg _) hCL)) (norm_nonneg _)
        hε.le)
    · refine ((As s₀ t).le_opNorm _).trans ((mul_le_mul ((hCA t).trans (le_abs_self CA))
        (((L s t - L s₀ t).le_opNorm y).trans (mul_le_mul (hs t) hy (norm_nonneg _) hε.le))
        (norm_nonneg _) (abs_nonneg CA)).trans_eq (by ring))

variable (G : ℝ → Form M → Form M) (hG : ∀ t b, IsConnection b → IsConnection (G t b))

-- the fields on the completion unfold slowly
set_option maxHeartbeats 800000 in
/-- **One solution along a family of frames**: in an order its fields solve the moving equations
with errors supported where the frames move, and the errors tend to zero. -/
theorem exists_basePathFamily {s₀ : ℝ} {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hsol : ∀ t a x, deriv (fun s => A s a x) t = pathField e (F s₀) G t (A t) a x)
    {n : ℕ} (hn : 2 ≤ n) {Φ : ℝ → ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΦc : ∀ s, Continuous (Function.uncurry (Φ s)))
    (hΦk : ∀ r, ∃ k, 0 ≤ k ∧ ∀ᶠ s in 𝓝 s₀, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖)
    (hΦn : ∀ r, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t x, ‖x‖ ≤ r → ‖Φ s t x - Φ s₀ t x‖ ≤ ε)
    (hΦv : ∀ s t u, Φ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingTerm e (F s) (fun a b => isSmoothFamily_transition_family F hF s a b) hG t u)) :
    ∃ P a : ℝ → ℝ →ᵇ Completion (PairFields e),
      (∀ s t, P s t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (F s t) (formField (F s t) (A t) (h.1 t)))) ∧
      Tendsto P (𝓝 s₀) (𝓝 (P s₀)) ∧ Tendsto a (𝓝 s₀) (𝓝 0) ∧
      (∀ s t, R < |t| → a s t = 0) ∧
      ∀ s, IsWeakPath toCompletion (movingOrderHessian e (F s) n) 0
        (fun t => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formPart (frameHessian e (F s t)
              (frameFields e (F s t) (formField (F s t) (A t) (h.1 t)))) -
            frameHessian e (F s t) (frameFields e (F s t) (formField (F s t) (A t) (h.1 t)))) +
          a s t - -Φ s t (P s t)) (P s) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨q, P, P', V, hP, hP', hV, hqd, hPt, hP't, hVt⟩ :=
    exists_basePathFields F hF hFe h hα hβ hn s₀
  set fP := SolvableOperator.scaleMap
    ((isJetBounded_formPart (e := e)).isScaleBounded (isConnection_trivial (M := M)) hn)
  set u : ℝ → ℝ → PairFields e := fun s t => frameFields e (F s t) (formField (F s t) (A t) (h.1 t))
  set res : ℝ → ℝ → PairFields e := fun s t =>
    q s t - formPart (frameHessian e (F s t) (u s t)) -
      movingTerm e (F s) (fun a b => isSmoothFamily_transition_family F hF s a b) hG t (u s t)
  set a₀ : ℝ → ℝ → Completion (PairFields e) := fun s t =>
    P' s t - fP (V s t) - Φ s t (P s t)
  have ha₀ : ∀ s t, a₀ s t = hT.embed n (res s t) := fun s t => by
    simp only [a₀, res, hP', hV, hP, hΦv, map_sub, SolvableOperator.scaleMap_embed, fP, u]
  have hac : ∀ s, Continuous (a₀ s) := fun s =>
    ((P' s).continuous.sub (fP.continuous.comp (V s).continuous)).sub
      ((hΦc s).comp (continuous_id.prodMk (P s).continuous))
  have hvanish : ∀ s t,
      (∀ a x, deriv (fun τ => A τ a x) t = pathField e (F s) G t (A t) a x) → a₀ s t = 0 := by
    intro s t hd
    rw [ha₀, show res s t = 0 from ?_, map_zero]
    refine sub_eq_zero.2 ?_
    rw [sub_eq_iff_eq_add, add_comm]
    exact FrameFields.ext' <| funext fun x => (hasDerivAt_apply_of_orders
      (p := u s) (fun k => hqd s k t) x).unique (hasDerivAt_movingPiece_at
        (fun a b => isSmoothFamily_transition_family F hF s a b) hG h.1 h.2.1 hd x)
  have hout : ∀ s t, R < |t| → a₀ s t = 0 := fun s t ht => hvanish s t fun a x => by
    rw [hsol t a x]
    refine congrFun (congrFun (pathField_congr ?_ rfl (A t)) a) x
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt ht] with τ hτ
    rw [hFe s₀ τ hτ.le, hFe s τ hτ.le]
  have hbd : ∀ s, ∃ C, ∀ t, ‖a₀ s t‖ ≤ C := fun s => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (hac s).continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    rcases le_or_gt |t| R with ht | ht
    · exact (hC t (abs_le.1 ht)).trans (le_max_left C 0)
    · simp [hout s t ht]
  choose C hC using hbd
  let a : ℝ → ℝ →ᵇ Completion (PairFields e) := fun s =>
    BoundedContinuousFunction.ofNormedAddCommGroup (a₀ s) (hac s) (C s) (hC s)
  refine ⟨P, a, hP, hPt, ?_, hout, fun s => ?_⟩
  · obtain ⟨k, hk0, hk⟩ := hΦk (‖P s₀‖ + 1)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set η := ε / (2 * (1 + ‖fP‖ + k + 1))
    have hη : 0 < η := by positivity
    have hnear : ∀ {f : ℝ → ℝ →ᵇ Completion (PairFields e)}, Tendsto f (𝓝 s₀) (𝓝 (f s₀)) →
        ∀ δ > 0, ∀ᶠ s in 𝓝 s₀, ‖f s - f s₀‖ ≤ δ := fun hf δ hδ =>
      (tendsto_iff_norm_sub_tendsto_zero.1 hf).eventually (eventually_le_nhds hδ)
    filter_upwards [hnear hP't η hη, hnear hVt η hη, hnear hPt η hη, hnear hPt 1 one_pos,
      hk, hΦn (‖P s₀‖ + 1) η hη] with s h1 h2 h3 h4 h5 h6
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_)
      (half_lt_self hε)
    show ‖a₀ s t‖ ≤ _
    have h0 := hvanish s₀ t fun a x => hsol t a x
    have hps : ‖P s t‖ ≤ ‖P s₀‖ + 1 := ((P s).norm_coe_le_norm t).trans
      (((norm_le_norm_add_norm_sub' (P s) (P s₀))).trans (by linarith))
    have hp0 : ‖P s₀ t‖ ≤ ‖P s₀‖ + 1 := ((P s₀).norm_coe_le_norm t).trans (by linarith)
    have e1 := ((P' s - P' s₀).norm_coe_le_norm t).trans h1
    have e2 : ‖fP (V s t - V s₀ t)‖ ≤ ‖fP‖ * η := (fP.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (((V s - V s₀).norm_coe_le_norm t).trans h2) (norm_nonneg fP))
    have e3 : ‖Φ s t (P s t) - Φ s₀ t (P s₀ t)‖ ≤ k * η + η :=
      (norm_sub_le_norm_sub_add_norm_sub _ (Φ s t (P s₀ t)) _).trans (add_le_add
        ((h5 t _ _ hps hp0).trans (mul_le_mul_of_nonneg_left
          (((P s - P s₀).norm_coe_le_norm t).trans h3) hk0)) (h6 t _ hp0))
    have hsum : (1 + ‖fP‖ + k + 1) * η = ε / 2 := by
      simp only [η]
      field_simp
    calc ‖a₀ s t‖ = ‖(P' s t - P' s₀ t) - fP (V s t - V s₀ t) -
          (Φ s t (P s t) - Φ s₀ t (P s₀ t))‖ := by
            rw [← sub_zero (a₀ s t), ← h0]
            simp only [a₀, map_sub]
            congr 1
            abel
      _ ≤ η + ‖fP‖ * η + (k * η + η) :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add e1 e2)) e3)
      _ = ε / 2 := by rw [← hsum]; ring
  · have hw := isWeakPath_orderHessian_of_hasDerivAt (F := F s) (n := n) (u := u s) (p := q s)
      fun t => hqd s n t
    rw [show (⇑(P s) : ℝ → Completion (PairFields e)) = fun t => hT.embed n (u s t) from
      funext (hP s)]
    refine Eq.mp (congrArg (IsWeakPath _ _ _ · _) (funext fun t => ?_)) hw
    show _ = _ + a₀ s t - -Φ s t (hT.embed n (u s t))
    rw [ha₀, hΦv, sub_neg_eq_add, ← map_add, ← map_add]
    congr 1
    simp only [res]
    abel

end Family

end FarTopology.InstantonClosed

end
