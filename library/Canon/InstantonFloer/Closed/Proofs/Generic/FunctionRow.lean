/-
The weighted gauge Laplacian along a trajectory is onto.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FlowLineRegular
import Canon.InstantonFloer.Closed.Proofs.Generic.FunctionRowIdentity

/-!
# The row of functions along a trajectory

For a small weight `r` and a family `h` decaying as `exp (-s |t|)`, `r ≤ s`, the equation
`ω'' + 2 φ' ω' - d_A^* d_A ω = h` has a solution with `exp φ • ω` bounded, `φ = r log cosh`.
With `m = φ'`, `J = m (P₀ - P₁)`, the equation `p' - L p + J p = q` has a bounded solution, as no
bounded solution of the adjoint equation has a function; up to a solution without right hand side
it is `s' + L s - J s` for a bounded `s`, and the function of `s` is `exp φ • ω`.

## Main results

* `FarTopology.InstantonClosed.exists_reflectionTerm`: the two equations and their ends.
* `FarTopology.InstantonClosed.exists_injective_shiftedHessianEnd`: the ends have no kernel.
* `FarTopology.InstantonClosed.exists_functionRow_solution`: the solution.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {ι ι' S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H}
  {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
  {b : HilbertBasis ι ℝ H} {e : ι → S} {lam : ι → ℝ}
  {b' : HilbertBasis ι' ℝ H} {e' : ι' → S} {lam' : ι' → ℝ}
  (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hB : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫)
  (hBp : ∀ x y, ⟪Bp x, y⟫ = ⟪x, Bp y⟫) (hBm : ∀ x y, ⟪Bm x, y⟫ = ⟪x, Bm y⟫)
  (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) + Bp (b k) = lam k • b k)
  (hne : ∀ k, lam k ≠ 0) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
  (hie' : ∀ k, i (e' k) = b' k) (hAe' : ∀ k, A (e' k) + Bm (b' k) = lam' k • b' k)
  (hne' : ∀ k, lam' k ≠ 0) (hfin' : ∀ N, ∃ F : Finset ι', ∀ k ∉ F, N ≤ |lam' k|)
  {C κ₀ : ℝ} (hκ₀ : 0 < κ₀)
  (hlimp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ₀ * |t|))
  (hlimm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (-κ₀ * |t|))

include hsymm hB hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm

/-- **The adjoint range and the kernel.**  Every bounded path is the reversal of a solution
without right hand side plus a right hand side of the reversed equation. -/
theorem exists_adjointRange_add_kernel (F : ℝ →ᵇ H) :
    ∃ f s w : ℝ →ᵇ H, IsWeak i A (fun t => B (-t)) f s ∧ IsWeak i A B 0 w ∧
      F = f + reverseTime H w := by
  set R : ℝ →ᵇ (H →L[ℝ] H) := B.compContinuous ⟨fun t => -t, continuous_neg⟩ with hR
  obtain ⟨κ, hκ, hrep⟩ := exists_adjoint_of_annihilates (B := R) hsymm (fun t => hB (-t)) hBm hBp
    hie' hAe' hne' hfin' hie hAe hne hfin hκ₀
    (fun t ht => by simpa [hR] using hlimm (-t) (neg_nonpos.2 ht))
    (fun t ht => by simpa [hR] using hlimp (-t) (neg_nonneg.2 ht))
  let Y : Submodule ℝ (ℝ →ᵇ H) :=
    { carrier := {y | ∃ f s w : ℝ →ᵇ H, IsWeak i A (fun t => B (-t)) f s ∧
        IsWeak i A B 0 w ∧ y = f + reverseTime H w}
      zero_mem' := ⟨0, 0, 0, fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ),
        fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ), by simp⟩
      add_mem' := fun ⟨f, s, w, h₁, h₂, hy⟩ ⟨f', s', w', h₁', h₂', hy'⟩ =>
        ⟨f + f', s + s', w + w', h₁.add h₁', by simpa using h₂.add h₂', by
          rw [hy, hy', map_add]; abel⟩
      smul_mem' := fun c y ⟨f, s, w, h₁, h₂, hy⟩ => ⟨c • f, c • s, c • w, h₁.smul c,
        fun ξ t => by simpa [inner_smul_left] using (h₂.smul c) ξ t,
        by rw [hy, map_smul, smul_add]⟩ }
  by_contra hne
  obtain ⟨φ, hφF, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := Y) (x := F) hne
    inferInstance
  have hker : ∀ y ∈ Y, φ y = 0 := fun y hy =>
    LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hφ hy)
  obtain ⟨g, hg, hgw, hgφ⟩ := hrep φ fun f v hv => hker f
    ⟨f, v, 0, hv, fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ), by simp⟩
  have hg0 : g = 0 := by
    refine eq_zero_of_pairing_self hκ hg ((hgφ g).symm.trans (hker g ⟨0, 0, reverseTime H g,
      fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ), ?_, ?_⟩))
    · simpa [hR] using hgw
    · ext t
      simp
  exact hφF ((hgφ F).trans (by simp [hg0]))

end Abstract

section Weight

/-- The exponential of a function bounded above whose derivative is bounded smooth is bounded
smooth. -/
theorem isBddSmooth_exp {ψ d : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (d t) t)
    (hd : ∀ j, IsBddSmooth j d) {C : ℝ} (hC : ∀ t, ψ t ≤ C) (j : ℕ) :
    IsBddSmooth j fun t => Real.exp (ψ t) := by
  have hb : ∃ C', ∀ t, ‖Real.exp (ψ t)‖ ≤ C' := ⟨Real.exp C, fun t => by
    rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.2 (hC t)⟩
  induction j with
  | zero =>
    exact ⟨(continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt).rexp, hb⟩
  | succ j ih =>
    exact ⟨hb, _, fun t => (hψ t).exp, ih.bilinear (hd j) (ContinuousLinearMap.mul ℝ ℝ)⟩

/-- The weight is at most the piecewise linear one of a larger rate. -/
theorem exists_weightLog_sub_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∃ C, ∀ t, weightLog r t - weightExponent (-s) s t ≤ C := by
  refine ⟨|s|, fun t => ?_⟩
  have hcosh : Real.log (Real.cosh t) ≤ |t| := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos t), Real.cosh_eq]
    nlinarith [Real.exp_le_exp.2 (le_abs_self t), Real.exp_le_exp.2 (neg_le_abs t)]
  have h1 : weightLog r t ≤ s * |t| :=
    (mul_le_mul_of_nonneg_left hcosh hr).trans (mul_le_mul_of_nonneg_right hrs (abs_nonneg t))
  rcases le_total t 0 with ht | ht
  · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -s) (b := s) ht)
    rw [abs_of_nonpos ht] at h1
    rw [abs_neg] at this
    linarith
  · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -s) (b := s) ht)
    rw [abs_of_nonneg ht] at h1
    linarith

end Weight

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

omit [ConnectedSpace M] in
/-- At a non-degenerate point the end `L + p P₀ + q P₁` has no kernel for small `p ≠ 0` and small
`q`, as for the ends `± (r, -r)`. -/
theorem exists_injective_shiftedHessianEnd {c : Form M} (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) : ∃ μ > 0, ∀ p q : ℝ, p ≠ 0 → |p| < μ → |q| < μ →
      Function.Injective (shiftedHessianEnd P π hc p q) := by
  obtain ⟨μ, hμ, h⟩ := exists_shiftedEndBasis P π hc hnd
  refine ⟨μ, hμ, fun p q hp0 hp hq => (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  obtain ⟨ι, b, ev, lam, hb, heig, hgap, -⟩ :=
    h p q (max |p| |q|) (le_max_left _ _) (le_max_right _ _)
  have hs : (shiftedHessianEnd P π hc p q).IsSymmetric :=
    (solvableOperator_hessianEnd P π hc).isSymmetric.add
      ((isSymmetric_functionEnd.smul (RCLike.conj_to_real)).add
        (isSymmetric_formPart.smul (RCLike.conj_to_real)))
  have hne : ∀ k, lam k ≠ 0 := fun k hk => (hgap k).elim (fun e => hp0 (e ▸ hk)) fun e => by
    rw [hk, abs_zero] at e
    linarith [max_lt hp hq]
  refine Completion.coe_eq_zero_iff.1 ((b.repr.map_eq_zero_iff).1 (lp.ext (funext fun k => ?_)))
  rw [HilbertBasis.repr_apply_apply, ← hb k, toCompletion_apply, Completion.inner_coe]
  refine (mul_eq_zero.1 ?_).resolve_left (hne k)
  rw [← real_inner_smul_left, ← heig, hs, hu, inner_zero_right]

/-- **The two equations.**  Along a trajectory `d/dt - L + m (P₀ - P₁)`, `m = r tanh`, is given by
a term of order zero which converges exponentially to ends without the eigenvalue zero. -/
theorem exists_reflectionTerm (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (r : ℝ) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath hα (velocityTerm P π hα h.1 (fun t => -(r * Real.tanh t))
        fun t => r * Real.tanh t) B ∧
      (∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫) ∧
      ∃ κ > 0, ∃ C,
        (∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
          (∀ u : PairFields e, Bc u =
            ((extendedHessianEnd hα u - shiftedHessianEnd P π hβ (-r) r u : PairFields e) :
              Completion (PairFields e))) →
          ∀ t, 0 ≤ t → ‖B t - Bc‖ ≤ C * Real.exp (-κ * |t|)) ∧
        ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
          (∀ u : PairFields e, Bc u =
            ((extendedHessianEnd hα u - shiftedHessianEnd P π hα r (-r) u : PairFields e) :
              Completion (PairFields e))) →
          ∀ t, t ≤ 0 → ‖B t - Bc‖ ≤ C * Real.exp (-κ * |t|) := by
  have hd : ∀ j, IsBddSmooth j fun t => r * Real.tanh t := fun j =>
    (isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)
  have hd' : ∀ j, IsBddSmooth j fun t => -(r * Real.tanh t) := fun j =>
    (hd j).map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα hβ hα) hd' hd
  refine ⟨B, hB, fun t => Cylinder.inner_extension (fun u => hB.apply_coe t u)
    (isSymmetric_velocityTerm P π hα h.1 _ _ t), ?_⟩
  obtain ⟨-, κ, hκ, C, hC, hp, hm⟩ := exists_hessianEnd_sub_le_of_isFlowLine hα h hα hβ
  obtain ⟨K₀, hK₀, hK⟩ : ∃ K ≥ (0 : ℝ), ∀ u : PairFields e,
      ‖(functionEnd - formPart : End ℝ (PairFields e)) u‖ ≤ K * ‖u‖ := by
    obtain ⟨K, hK⟩ := (isJetBounded_functionEnd.sub (isJetBounded_formPart (e := e))).exists_norm_le
    exact ⟨max K 0, le_max_right _ _, fun u => (hK u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))⟩
  have hexp : ∀ {a : ℝ}, min κ 2 ≤ a → ∀ t : ℝ, Real.exp (-(a * |t|)) ≤
      Real.exp (-(min κ 2) * |t|) := fun ha t => Real.exp_le_exp.2 (by
    nlinarith [abs_nonneg t])
  refine ⟨min κ 2, lt_min hκ two_pos, C + |r| * 2 * K₀, fun Bc hBc t ht => ?_,
    fun Bc hBc t ht => ?_⟩
  all_goals
    refine norm_le_of_forall_coe (by positivity) fun u => ?_
    rw [sub_apply, hB.apply_coe, hBc, ← Completion.coe_sub, Completion.norm_coe]
  · rw [show velocityTerm P π hα h.1 (fun t => -(r * Real.tanh t)) (fun t => r * Real.tanh t) t u -
        (extendedHessianEnd hα u - shiftedHessianEnd P π hβ (-r) r u) =
        (r * (Real.tanh t - 1)) • (functionEnd - formPart : End ℝ (PairFields e)) u -
          (hessianEnd P π (h.1 t) u - hessianEnd P π hβ u) by
      simp only [velocityTerm, shiftedHessianEnd, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply]
      module]
    refine ((norm_sub_le _ _).trans (add_le_add
      (b := |r| * (2 * Real.exp (-2 * t)) * (K₀ * ‖u‖)) ?_ (hp t ht u))).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left abs_tanh_sub_one_le (abs_nonneg r)) (hK u)
        (norm_nonneg _) (by positivity)
    · have h1 := hexp (min_le_left κ 2) t
      have h2 := hexp (min_le_right κ 2) t
      rw [abs_of_nonneg ht] at h1 h2 ⊢
      simp only [neg_mul] at *
      calc |r| * (2 * Real.exp (-(2 * t))) * (K₀ * ‖u‖) + C * Real.exp (-(κ * t)) * ‖u‖
          ≤ |r| * (2 * Real.exp (-(min κ 2 * t))) * (K₀ * ‖u‖) +
            C * Real.exp (-(min κ 2 * t)) * ‖u‖ := by gcongr
        _ = _ := by ring
  · rw [show velocityTerm P π hα h.1 (fun t => -(r * Real.tanh t)) (fun t => r * Real.tanh t) t u -
        (extendedHessianEnd hα u - shiftedHessianEnd P π hα r (-r) u) =
        (r * (Real.tanh t + 1)) • (functionEnd - formPart : End ℝ (PairFields e)) u -
          (hessianEnd P π (h.1 t) u - hessianEnd P π hα u) by
      simp only [velocityTerm, shiftedHessianEnd, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply]
      module]
    refine ((norm_sub_le _ _).trans (add_le_add
      (b := |r| * (2 * Real.exp (2 * t)) * (K₀ * ‖u‖)) ?_ (hm t ht u))).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left abs_tanh_add_one_le (abs_nonneg r)) (hK u)
        (norm_nonneg _) (by positivity)
    · have h1 := hexp (min_le_left κ 2) t
      have h2 := hexp (min_le_right κ 2) t
      rw [abs_of_nonpos ht] at h1 h2 ⊢
      simp only [neg_mul, mul_neg, neg_neg] at *
      calc |r| * (2 * Real.exp (2 * t)) * (K₀ * ‖u‖) + C * Real.exp (κ * t) * ‖u‖
          ≤ |r| * (2 * Real.exp (min κ 2 * t)) * (K₀ * ‖u‖) +
            C * Real.exp (min κ 2 * t) * ‖u‖ := by gcongr
        _ = _ := by ring

/-- A bounded solution of the equation with a bounded smooth right hand side is a bounded path of
pairs which solves it. -/
theorem exists_pairPath_solution {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hA₀ K B) {f : ℝ → PairFields e}
    (hf : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) f)
    {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B
      (fun t => (f t : Completion (PairFields e))) v) :
    ∃ p : ℝ → PairFields e, IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) p ∧
      IsBddPairPath e (fun t => toPair (p t)) ∧
      (∀ t, (p t : Completion (PairFields e)) = v t) ∧
      ∀ t, timeDeriv (fun r => toPair (p r)) t =
        toPair (f t + extendedHessianEnd hA₀ (p t) - K t (p t)) := by
  obtain ⟨Bs, hBs, hlift⟩ := hK.exists_lifts
  obtain ⟨p, hp, hpv, -⟩ := exists_isBddFieldPath_of_isWeak
    (solvableOperator_extendedHessianEnd hA₀)
    (fun m => exists_jetNorm_le_extendedHessian hA₀ m) hBs hlift hf hv
  refine ⟨p, hp, isBddPairPath_toPair hA₀ hp, hpv,
    (isWeak_iff_timeDeriv_eq (solvableOperator_extendedHessianEnd hA₀)
      (fun m => exists_jetNorm_le_extendedHessian hA₀ m) hK.apply_coe hp).1 ?_⟩
  simpa only [hpv] using hv

omit [T2Space M] [ConnectedSpace M] in
/-- The right hand side of the equation with the reflection, as pairs. -/
theorem toPair_reflection (hα : IsConnection α) (hA : ∀ t, IsConnection (A t)) (m : ℝ → ℝ)
    (t : ℝ) (f u : PairFields e) :
    toPair (f + extendedHessianEnd hα u -
        velocityTerm P π hα hA (fun s => -m s) m t u) =
      toPair f + hessian P π (A t) (toPair u) - m t • ((toPair u).1, -(toPair u).2) := by
  rw [← toPair_functionEnd_sub_formPart u, ← toPair_hessianEnd P π (hA t), ← map_smul, ← map_add,
    ← map_sub]
  congr 1
  simp only [velocityTerm, LinearMap.sub_apply, LinearMap.smul_apply]
  module

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The time derivative of a reversed path. -/
theorem timeDeriv_reverse (u : PairPath M) (t : ℝ) :
    timeDeriv (fun r => u (-r)) t = -timeDeriv u (-t) := by
  have h := congrFun (iterate_timeDeriv_neg u 1) t
  simpa using h

/-- A bounded solution of the reversed equation is, in reversed time, a bounded path of pairs which
solves the adjoint equation. -/
theorem exists_adjointPairPath (hα : IsConnection α) (hA : ∀ t, IsConnection (A t)) {m : ℝ → ℝ}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath hα (velocityTerm P π hα hA (fun t => -m t) m) B) {f : ℝ → PairFields e}
    (hf : IsBddFieldPath (solvableOperator_extendedHessianEnd hα) f)
    {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) (fun t => B (-t))
      (fun t => (f t : Completion (PairFields e))) v) :
    ∃ u : PairPath M, IsBddPairPath e u ∧
      (∀ t, timeDeriv u t = -toPair (f (-t)) - hessian P π (A t) (u t) +
        m t • ((u t).1, -(u t).2)) ∧
      ∀ t, ∃ w : PairFields e, toPair w = u t ∧ (w : Completion (PairFields e)) = v (-t) := by
  obtain ⟨g, -, hg, hgv, hgd⟩ := exists_pairPath_solution hB.reverse hf hv
  refine ⟨fun t => toPair (g (-t)), hg.reverse, fun t => ?_, fun t => ⟨g (-t), rfl, hgv (-t)⟩⟩
  rw [timeDeriv_reverse (fun r => toPair (g r)), hgd]
  simp only [neg_neg]
  rw [toPair_reflection hα hA m t]
  abel

omit [T2Space M] [ConnectedSpace M] in
/-- The Laplacian of functions commutes with scalars. -/
theorem covAdjoint_covDeriv_smul {B : Form M} (hB : IsConnection B) (P : PerturbationFamily e)
    (π : P.Element) {u : Pair M} (hu : IsSmoothPair u) (c : ℝ) :
    covAdjoint e B (covDeriv e B (c • u.1)) = c • covAdjoint e B (covDeriv e B u.1) := by
  set X : PairFields e := functionEnd (ofPair e u hu)
  have hX : ∀ a : ℝ, toPair (a • X) = (a • u.1, 0) := fun a => by
    simp [X, Prod.smul_mk]
  have key : ∀ a : ℝ,
      (toPair (hessianEnd P π hB (hessianEnd P π hB (a • X)))).1 =
        covAdjoint e B (covDeriv e B (a • u.1)) := fun a => by
    obtain ⟨hξ, hre, -⟩ := isSmoothPair_toPair (a • X)
    rw [hX] at hξ hre
    rw [toPair_hessianEnd, toPair_hessianEnd, hX, hessian_function hB,
      hessian_covDeriv hB hξ hre]
  rw [← key c, map_smul, map_smul, map_smul, Prod.smul_fst]
  have h1 := key 1
  rw [one_smul, one_smul] at h1
  rw [h1]

/-- A decaying family times `exp φ` is a bounded path of fields. -/
theorem exists_weightedFieldPath (hα : IsConnection α) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    {η : ℝ → M → ℍ[ℝ]}
    (hη : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((η t, 0) : Pair M)) :
    ∃ q : ℝ → PairFields e, IsBddFieldPath (solvableOperator_extendedHessianEnd hα) q ∧
      IsBddPairPath e (fun t => toPair (q t)) ∧
      ∀ t, toPair (q t) = Real.exp (weightLog r t) • ((η t, 0) : Pair M) := by
  set φ := weightLog r
  set m : ℝ → ℝ := fun t => r * Real.tanh t
  have hφ : ∀ t, HasDerivAt φ (m t) t := hasDerivAt_weightLog r
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have hd : ∀ j, IsBddSmooth j fun t => m t - deriv (weightExponent (-s) s) t := fun j =>
    ((isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)).sub
      (isBddSmooth_deriv_weightExponent (-s) s j)
  obtain ⟨C, hC⟩ := exists_weightLog_sub_le hr hrs
  have he := isBddSmooth_exp (ψ := fun t => φ t - weightExponent (-s) s t)
    (fun t => (hφ t).fun_sub
      ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt) hd hC
  set q := fun t => Real.exp (φ t - weightExponent (-s) s t) • hη.fieldPath t
  have hq : IsBddFieldPath hT q := fun n j => by
    simpa [q] using (he j).bilinear (hη.isBddFieldPath_fieldPath hα n j)
      (ContinuousLinearMap.lsmul ℝ ℝ)
  exact ⟨q, hq, isBddPairPath_toPair hα hq, fun t => by
    rw [map_smul, IsBddPairPath.toPair_fieldPath, smul_smul, ← Real.exp_add, sub_add_cancel]⟩

omit [T2Space M] [ConnectedSpace M] in
/-- Without the weight `S'' - Δ S - (m ^ 2 + m') S = exp φ • η` is the equation of
`exp (-φ) • S`. -/
theorem exists_of_functionRow (P : PerturbationFamily e) (π : P.Element)
    (hA : ∀ t, IsConnection (A t)) {φ m m' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (m t) t) (hmd : ∀ t, HasDerivAt m (m' t) t) {σ : PairPath M}
    (hσ : IsBddPairPath e σ) {η : ℝ → M → ℍ[ℝ]}
    (hrow : ∀ t, (timeDeriv (timeDeriv σ) t).1 - covAdjoint e (A t) (covDeriv e (A t) (σ t).1) -
      (m t ^ 2 + m' t) • (σ t).1 = Real.exp (φ t) • η t) :
    ∃ sol : ℝ → M → ℍ[ℝ],
      IsBddPairPath e (fun t => Real.exp (φ t) • ((sol t, 0) : Pair M)) ∧
      ∀ t, (timeDeriv (timeDeriv fun q => ((sol q, 0) : Pair M)) t).1 +
          (2 * m t) • (timeDeriv (fun q => ((sol q, 0) : Pair M)) t).1 -
          covAdjoint e (A t) (covDeriv e (A t) (sol t)) = η t := by
  refine ⟨fun t => Real.exp (-φ t) • (σ t).1, ?_, fun t => funext fun x => ?_⟩
  · convert isBddPairPath_fst hσ using 2 with t
    rw [Prod.smul_mk, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
      smul_zero]
  have hS : ∀ r, HasDerivAt (fun q => (σ q).1 x) ((timeDeriv σ r).1 x) r := fun r =>
    ((contDiff_time hσ.smooth_fst x).differentiable (by simp) r).hasDerivAt
  have hS₁ : ∀ r, HasDerivAt (fun q => (timeDeriv σ q).1 x)
      ((timeDeriv (timeDeriv σ) r).1 x) r := fun r =>
    ((contDiff_time hσ.timeDeriv.smooth_fst x).differentiable (by simp) r).hasDerivAt
  have hE : ∀ r, HasDerivAt (fun q => Real.exp (-φ q)) (Real.exp (-φ r) * -m r) r := fun r =>
    (hφ r).neg.exp
  have hd₁ := fun r => ((hE r).fun_smul (hS r)).deriv
  have hd₂ := (((hE t).fun_smul (hS₁ t)).fun_add
    (((hE t).fun_mul (hmd t).fun_neg).fun_smul (hS t))).deriv
  have hx := congrFun (hrow t) x
  simp only [Pi.sub_apply, Pi.smul_apply] at hx
  show deriv (fun r => deriv (fun q => Real.exp (-φ q) • (σ q).1 x) r) t +
      (2 * m t) • deriv (fun q => Real.exp (-φ q) • (σ q).1 x) t -
        covAdjoint e (A t) (covDeriv e (A t) (Real.exp (-φ t) • (σ t).1)) x = η t x
  rw [covAdjoint_covDeriv_smul (hA t) P π (hσ.isSmoothPair t), funext hd₁, hd₂, Pi.smul_apply,
    ← one_smul ℝ (η t x), show (1 : ℝ) = Real.exp (-φ t) * Real.exp (φ t) by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero],
    mul_smul (Real.exp (-φ t)) (Real.exp (φ t)), ← hx]
  module

/-- **The row of functions is onto.**  For a small weight `r` every smooth imaginary family which
decays at least as fast as `exp (-s |t|)`, `r ≤ s`, is `ω'' + 2 φ' ω' - d_A^* d_A ω` for a smooth
imaginary `ω` with `exp φ • ω` bounded with all derivatives, `φ = r log cosh`. -/
theorem exists_functionRow_solution (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s)
    (hm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P π hβ (-r) r)) {η : ℝ → M → ℍ[ℝ]}
    (hη : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((η t, 0) : Pair M)) :
    ∃ sol : ℝ → M → ℍ[ℝ],
      IsBddPairPath e (fun t => Real.exp (weightLog r t) • ((sol t, 0) : Pair M)) ∧
      ∀ t, (timeDeriv (timeDeriv fun q => ((sol q, 0) : Pair M)) t).1 +
          (2 * (r * Real.tanh t)) • (timeDeriv (fun q => ((sol q, 0) : Pair M)) t).1 -
          covAdjoint e (A t) (covDeriv e (A t) (sol t)) = η t := by
  set φ := weightLog r with hφdef
  set m : ℝ → ℝ := fun t => r * Real.tanh t with hmdef
  have hφ : ∀ t, HasDerivAt φ (m t) t := hasDerivAt_weightLog r
  have hmd : ∀ t, HasDerivAt m (r * (1 - Real.tanh t ^ 2)) t := fun t =>
    (hasDerivAt_tanh t).const_mul r
  have hpos : ∀ t, 0 < m t ^ 2 + r * (1 - Real.tanh t ^ 2) := fun t =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hr (sub_pos.2 (by
      nlinarith [Real.abs_tanh_lt_one t, sq_abs (Real.tanh t), abs_nonneg (Real.tanh t)])))
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨q, hq, hqb, hqval⟩ := exists_weightedFieldPath hα hr.le hrs hη
  obtain ⟨B, hB, hBs, κ, hκ, C, hlp, hlm⟩ := exists_reflectionTerm h hα hβ r
  obtain ⟨Bp, hBp, hBps, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_shiftedEnd P π hα hβ hndβ (-r) r hp
  obtain ⟨Bm, hBm, hBms, ι', b', ev', lam', hb', hAe', hne', hfin'⟩ :=
    exists_shiftedEnd P π hα hα hndα r (-r) hm
  have hsymm : ∀ u v : PairFields e,
      ⟪(-(toCompletion ∘ₗ extendedHessianEnd hα)) u, toCompletion v⟫ =
        ⟪toCompletion u, (-(toCompletion ∘ₗ extendedHessianEnd hα)) v⟫ := fun u v => by
    simp [Completion.inner_coe, isSymmetric_extendedHessianEnd hα u v]
  obtain ⟨qH, hqH⟩ : ∃ qH : ℝ →ᵇ Completion (PairFields e),
      ∀ t, qH t = (q t : Completion (PairFields e)) := by
    obtain ⟨D, hD⟩ := (hq 0 0).exists_bound
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hq 0 0).continuous D hD, fun t => ?_⟩
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact hT.embed_zero (q t)
  have hz : IsBddFieldPath hT fun _ : ℝ => (0 : PairFields e) := fun n j =>
    isBddSmooth_const _ j
  -- the adjoint equation has no functions
  obtain ⟨κ', -, horth⟩ := exists_isWeak_of_orthogonal hsymm hBs hBps hBms hb hAe hne hfin hb'
    hAe' hne' hfin' hκ (hlp Bp hBp) (hlm Bm hBm)
  obtain ⟨v₀, hv₀⟩ := horth qH fun g _ hg => by
    obtain ⟨u, hu, hud, huv⟩ := exists_adjointPairPath hα h.1 hB (m := m) hz (v := reverseTime _ g)
      (by simpa [Completion.coe_zero, Pi.zero_def] using hg)
    have h0 := fun t => functionRow_eq_zero h hmd hpos hα hu
      (fun r => by rw [hud, map_zero, neg_zero, zero_sub]) t
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    obtain ⟨w, hw, hwv⟩ := huv t
    rw [reverseTime_apply, neg_neg] at hwv
    show ⟪qH t, g t⟫ = 0
    rw [hqH, ← hwv, Completion.inner_coe, inner_eq_integral_pairInner, hqval, hw]
    simp [pairInner, h0 t]
  -- a solution which is the right hand side of a solution of the adjoint equation
  obtain ⟨f, v, w, hfv, hw, hF⟩ := exists_adjointRange_add_kernel hsymm hBs hBps hBms hb hAe hne
    hfin hb' hAe' hne' hfin' hκ (hlp Bp hBp) (hlm Bm hBm) (-reverseTime _ v₀)
  have hsum : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B
      (fun t => (q t : Completion (PairFields e))) (v₀ + w) := by
    have := hv₀.add hw
    simp only [add_zero] at this
    simpa [← hqH] using this
  obtain ⟨p, hpf, hpb, hpv, hpd⟩ := exists_pairPath_solution hB hq (v := v₀ + w) hsum
  have hp' : IsBddFieldPath hT fun t => -p (-t) := fun n j => by
    simpa using ((hpf n j).comp_neg).map (-ContinuousLinearMap.id ℝ _)
  have hfp : ∀ t, f t = ((-p (-t) : PairFields e) : Completion (PairFields e)) := fun t => by
    have h1 := DFunLike.congr_fun hF t
    simp only [BoundedContinuousFunction.neg_apply, BoundedContinuousFunction.add_apply,
      reverseTime_apply] at h1
    rw [Completion.coe_neg, hpv]
    show f t = -(v₀ (-t) + w (-t))
    rw [neg_add, h1]
    abel
  rw [show (f : ℝ → Completion (PairFields e)) = _ from funext hfp] at hfv
  obtain ⟨σ, hσ, hσd, -⟩ := exists_adjointPairPath hα h.1 hB (m := m) hp' hfv
  have hσd' : ∀ t, timeDeriv σ t = toPair (p t) - hessian P π (A t) (σ t) +
      m t • ((σ t).1, -(σ t).2) := fun t => by
    rw [hσd, neg_neg, map_neg, neg_neg]
  have hpe : ∀ t, timeDeriv (fun r => toPair (p r)) t = toPair (q t) +
      hessian P π (A t) (toPair (p t)) - m t • ((toPair (p t)).1, -(toPair (p t)).2) := fun t => by
    rw [hpd, toPair_reflection hα h.1 m t]
  have hrow := functionRow_eq h hmd hσ hpb hqb hσd' hpe
  exact exists_of_functionRow P π h.1 hφ hmd hσ fun t => (hrow t).trans (by
    rw [hqval, Prod.smul_fst])

end FarTopology.InstantonClosed
