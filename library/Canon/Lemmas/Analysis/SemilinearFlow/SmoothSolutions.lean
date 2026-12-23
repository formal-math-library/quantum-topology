/-
Bounded solutions of linear equations over a solvable operator are smooth and decay in every order.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.Analysis.SemilinearFlow.Convergence
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive

/-!
# Smooth solutions of the linearised equation

Let `v` be a bounded solution of `v' + D v + B(t) v = f`, where `f` decays exponentially with all
derivatives in every order of a scale, and `B(t)` is bounded in every order with all derivatives in
time.  If no eigenvalue of the limits of `D + B(t)` is imaginary, then `v` decays in the same sense.
This holds for the linearised equation along a flow line between hyperbolic points.

## Main results

* `SemilinearFlow.exists_mem_weightedBounded`: the decay of solutions at both ends.
* `SemilinearFlow.exists_mem_weightedPaths`: in every order.
* `SemilinearFlow.IsScaleField.exists_mem_weightedPaths`: for the linearised equation.
* `SemilinearFlow.IsScaleField.exists_hasDerivAt_embed`: for right hand sides of compact support.
-/

open Asymptotics Filter Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

section Decay

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- **Bounded solutions decay exponentially at both ends**, if the right hand side does and no
eigenvalue of the limits is imaginary. -/
theorem exists_mem_weightedBounded (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : ℝ → H →L[ℝ] H} {B₀ B₁ : H →L[ℝ] H} (hB : Continuous B) (h₀ : Tendsto B atBot (𝓝 B₀))
    (h₁ : Tendsto B atTop (𝓝 B₁)) (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ)
    (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) {a : ℝ} (ha : 0 < a) {f : ℝ → H}
    (hf : f ∈ weightedBounded (weightExponent (-a) a)) {v : ℝ →ᵇ H}
    (hs : IsSolution b lam (fun t => f t - B t (v t)) v) :
    ∃ r > 0, r ≤ a ∧ ⇑v ∈ weightedBounded (weightExponent (-r) r) := by
  have := countable_of_eigenvalues hfin
  have hclear {B₀ : H →L[ℝ] H} (h : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) : ∃ γ > 0, γ ≤ a ∧ ∃ c > 0,
      ∀ m ∈ Icc (-γ) γ, IsClear b lam (B₀ - m • ContinuousLinearMap.id ℝ H) c := by
    obtain ⟨γ, hγ, h1⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B₀
    obtain ⟨c, hc, h2⟩ := exists_isClear hfin (isCompact_Icc (a := -γ) (b := γ)) fun m hm τ => by
      obtain rfl | h3 := eq_or_ne m 0
      · exact h τ
      · exact h1 m τ h3 (abs_le.2 hm)
    exact ⟨min γ a, lt_min hγ ha, min_le_right _ _, c, hc, fun m hm => h2 m
      ⟨(neg_le_neg (min_le_left _ _)).trans hm.1, hm.2.trans (min_le_left _ _)⟩⟩
  obtain ⟨γ₀, hγ₀, h₀a, c₀, hc₀, h2⟩ := hclear hB₀
  obtain ⟨γ₁, hγ₁, h₁a, c₁, hc₁, h3⟩ := hclear hB₁
  obtain ⟨hfc, ⟨C, hC⟩, ⟨C', hC'⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  have hw : IsWeak (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => lam k • b k) B f v := isWeak_iff_isSolution.2 hs
  have hv (l : Filter ℝ) : ⇑v =O[l] fun t : ℝ => Real.exp (-0 * t) :=
    .of_bound ‖v‖ (.of_forall fun t => by simpa using v.norm_coe_le_norm t)
  have hle {x y : ℝ} (h : x ≤ y) : Real.exp x ≤ 1 * ‖Real.exp y‖ := by
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 h
  have h4 := isBigO_exp_atBot (e := fun k => Finsupp.single k 1) (by simp) (by simp) hc₀ h2 hw hfc
    v.continuous hB h₀ ((IsBigO.of_bound |C| ((eventually_le_atBot 0).mono fun t ht =>
      (hC t ht).trans (mul_le_mul (le_abs_self C) (Real.norm_of_nonneg (Real.exp_pos _).le).ge
        (Real.exp_pos _).le (abs_nonneg C)))).trans
          (.of_bound 1 ((eventually_le_atBot 0).mono fun t ht => ?_))) (hv _)
    hγ₀ (μ' := -(γ₀ / 2)) (by linarith)
  have h5 := isBigO_exp_atTop (e := fun k => Finsupp.single k 1) (by simp) (by simp) hc₁ h3 hw hfc
    v.continuous hB h₁ ((IsBigO.of_bound |C'| ((eventually_ge_atTop 0).mono fun t ht =>
      (hC' t ht).trans (mul_le_mul (le_abs_self C') (Real.norm_of_nonneg (Real.exp_pos _).le).ge
        (Real.exp_pos _).le (abs_nonneg C')))).trans
          (.of_bound 1 ((eventually_ge_atTop 0).mono fun t ht => ?_))) (hv _)
    (neg_lt_zero.2 hγ₁) (μ' := γ₁ / 2) (by linarith)
  · have h6 : (fun t => v (-t)) =O[atTop] fun t => Real.exp (-(γ₀ / 2) * t) :=
      (h4.comp_tendsto tendsto_neg_atTop_atBot).congr_right fun t => by simp
    obtain ⟨D, hD⟩ := exists_forall_norm_le (v.continuous.comp continuous_neg) h6
      (min_le_left _ (γ₁ / 2))
    obtain ⟨D', hD'⟩ := exists_forall_norm_le v.continuous h5 (min_le_right (γ₀ / 2) _)
    exact ⟨min (γ₀ / 2) (γ₁ / 2), lt_min (half_pos hγ₀) (half_pos hγ₁),
      (min_le_left _ _).trans (by linarith), mem_weightedBounded_weightExponent_iff.2
        ⟨v.continuous, ⟨D, fun t ht => by simpa using hD (-t) (neg_nonneg.2 ht)⟩, D', hD'⟩⟩
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle (by nlinarith)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle (by nlinarith)

end Decay

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}

/-- **Bounded solutions decay in every order**, if the right hand side does and no eigenvalue of the
limits is imaginary. -/
theorem exists_mem_weightedPaths (hc : HasSmoothCore hT)
    (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : ℝ → Completion S →L[ℝ] Completion S} {L : ℕ → ℝ → Completion S →L[ℝ] Completion S}
    (hL : ∀ n j, IsBddSmooth j (L n))
    (hLB : ∀ n t x, (hT.inclusion ^ n) (L n t x) = B t ((hT.inclusion ^ n) x))
    {B₀ B₁ : Completion S →L[ℝ] Completion S} (h₀ : Tendsto B atBot (𝓝 B₀))
    (h₁ : Tendsto B atTop (𝓝 B₁)) (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ)
    (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) {a : ℝ} (ha : 0 < a) {f : ℝ → S}
    (hf : f ∈ weightedPaths hT (-a) a) {v : ℝ →ᵇ Completion S}
    (hs : IsSolution b lam (fun t => f t - B t (v t)) v) :
    ∃ K : ℝ → End ℝ S, (∀ (t : ℝ) (u : S), B t u = (K t u : S)) ∧
      ∃ r > 0, ∃ p ∈ weightedPaths hT (-r) r, SolvesPath T K f p ∧
        ∀ t, (p t : Completion S) = v t := by
  -- the term on vectors
  have h1 (t : ℝ) (u : S) : ∃ s : S, (s : Completion S) = B t u := hc _ fun n =>
    ⟨L n t (hT.embed n u), by
      rw [ContinuousLinearMap.coe_coe, hLB, inclusion_pow_embed_self]⟩
  choose k hk using h1
  let K : ℝ → End ℝ S := fun t =>
    { toFun := k t
      map_add' := fun u w => Completion.coe_injective S (by
        rw [Completion.coe_add, hk, hk, hk, Completion.coe_add, map_add])
      map_smul' := fun r u => Completion.coe_injective S (by
        rw [RingHom.id_apply, Completion.coe_smul, hk, hk, Completion.coe_smul, map_smul]) }
  have hK (t : ℝ) (u : S) : B t (u : Completion S) = (K t u : S) := (hk t u).symm
  have hLB0 : L 0 = B := funext fun t => ContinuousLinearMap.ext fun x => hLB 0 t x
  obtain ⟨C, hC⟩ := (hL 0 0).exists_bound
  let B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    .ofNormedAddCommGroup (L 0) (hL 0 0).continuous C hC
  have hB' (t : ℝ) : B' t = B t := congrFun hLB0 t
  have hK' : IsOrderZero hT K B' := isOrderZero_of_isBddSmooth (k := 0)
    (fun t u => by rw [hB', hK]) (fun n _ => hL n) fun n _ t x => by rw [hB', hLB]
  obtain ⟨r, hr, hra, hv⟩ := exists_mem_weightedBounded hfin (hLB0 ▸ (hL 0 0).continuous) h₀ h₁ hB₀
    hB₁ ha (coe_mem_weightedBounded hf) hs
  refine ⟨K, hK, r, hr, hK'.exists_mem_weightedPaths hc
    (weightedPaths_mono (neg_le_neg hra) hra hf) hv ?_⟩
  choose w hw hw' using hb
  have hf0 : IsBddSmooth 0 fun t => (f t : Completion S) := by
    simpa [weightExponent, SolvableOperator.embed_zero] using
      weightedPaths_mono (neg_nonpos.2 ha.le) ha.le hf 0 0
  have hg : IsBddSmooth 0 fun t => f t - B t (v t) :=
    hf0.sub ((hLB0 ▸ hL 0 0).clmApply ⟨v.continuous, ‖v‖, v.norm_coe_le_norm⟩)
  obtain ⟨D, hD⟩ := hg.exists_bound
  have h2 := IsSolution.isWeak (i := toCompletion) (A := -(toCompletion ∘ₗ T)) (e := w)
    (f := .ofNormedAddCommGroup _ hg.continuous D hD) (fun k => (hw k).symm)
    (fun k => by simp [hw', hw, ← Completion.coe_neg, ← Completion.coe_smul])
    (fun x y => by simp [hT.isSymmetric x y]) hs
  convert h2.change B' using 1
  funext t
  simp [hB']

/-- Operators of rank one along bounded smooth paths. -/
private theorem isBddSmooth_smulRight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : ℕ} {u v : ℝ → H} (hu : IsBddSmooth j u) (hv : IsBddSmooth j v) (R : H →L[ℝ] H) :
    IsBddSmooth j fun t => (innerSL ℝ (u t) ∘L R).smulRight (v t) :=
  hu.bilinear hv (ContinuousLinearMap.smulRightL ℝ H H ∘L
    (ContinuousLinearMap.compL ℝ H H ℝ).flip R ∘L innerSL ℝ)

namespace IsScaleField

variable {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}
  (h : IsScaleField hT b lam U N) {m : ℕ} {p : ℝ → S} {x x' : Completion S}
  (hy : IsFlowLine b lam (N 0) x x' fun t => hT.embed m (p t)) (hyU : ∀ t, hT.embed m (p t) ∈ U)
  (hx : x ∈ U) (hx' : x' ∈ U) {J : Completion S →L[ℝ] Completion S}
  (hJ : ∀ x, J (hT.inclusion x) = hT.inclusion (J x))

include h hy hyU hx hx' hJ

/-- **The linearised equation in every order**, along a flow line. -/
theorem exists_linearTerm_lift (n : ℕ) :
    ∃ L : ℝ → Completion S →L[ℝ] Completion S, (∀ j, IsBddSmooth j L) ∧
      ∀ t x, (hT.inclusion ^ n) (L t x) =
        linearTerm J (N 0) (hT.embed m (p t)) ((hT.inclusion ^ n) x) := by
  have hp := h.isBddFieldPath hy hyU hx hx'
  obtain ⟨K, hKU, hK, hyK⟩ := h.exists_isCompact hy hyU hx hx' n
  set R := hT.inclusion
  have h1 (n : ℕ) (x : Completion S) : (R ^ n) x ∈ U ↔ x ∈ U := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, h.inclusion_mem_iff, ih]
  have h2 (n : ℕ) {x : Completion S} (hx : x ∈ U) : (R ^ n) (N n x) = N 0 ((R ^ n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, h.inclusion_apply n hx, ih ((h.inclusion_mem_iff x).2 hx),
        mul_apply_eq_comp]
  have h3 (n : ℕ) (x : Completion S) : J ((R ^ n) x) = (R ^ n) (J x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hJ, ih, mul_apply_eq_comp]
  have h4 (u : S) : (R ^ n) (hT.embed (m + n) u) = hT.embed m u := hT.inclusion_pow_embed m n u
  refine ⟨fun t => fderiv ℝ (N n) (hT.embed (m + n) (p t)) +
    (innerSL ℝ (J (hT.embed m (p t))) ∘L R ^ n).smulRight (J (hT.embed (m + n) (p t))), fun j =>
      (isBddSmooth_comp_of_isCompact h.isOpen hK hKU ((h.contDiffOn n).fderiv_of_isOpen h.isOpen
        (by simp)) hyK (hp (m + n) j)).add
          (isBddSmooth_smulRight ((hp m j).map J) ((hp (m + n) j).map J) _), fun t x => ?_⟩
  have h5 (n : ℕ) {x : Completion S} (hx : x ∈ U) : HasFDerivAt (N n) (fderiv ℝ (N n) x) x :=
    (((h.contDiffOn n).differentiableOn (by simp)).differentiableAt
      (h.isOpen.mem_nhds hx)).hasFDerivAt
  have h6 := (R ^ n).hasFDerivAt.comp (hT.embed (m + n) (p t)) (h5 n (hKU (hyK t)))
  have h7 : HasFDerivAt (N 0) _ ((R ^ n) (hT.embed (m + n) (p t))) := h5 0 (by
    rw [h4]
    exact hyU t)
  have h8 := h6.unique ((h7.comp _ (R ^ n).hasFDerivAt).congr_of_eventuallyEq
    (eventuallyEq_of_mem (h.isOpen.mem_nhds (hKU (hyK t))) fun z hz => h2 n hz))
  have h9 : (R ^ n) (fderiv ℝ (N n) (hT.embed (m + n) (p t)) x) =
      fderiv ℝ (N 0) (hT.embed m (p t)) ((R ^ n) x) := by
    rw [h4] at h8
    exact congrArg (· x) h8
  rw [add_apply, map_add, h9, ContinuousLinearMap.smulRight_apply, map_smul, ← h3, h4]
  rfl

/-- **Solutions of the linearised equation** along a flow line between hyperbolic points are smooth
and decay in every order, if the right hand side does. -/
theorem exists_mem_weightedPaths (hc : HasSmoothCore hT)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (h₀ : IsHyperbolicAt b lam J (N 0) x)
    (h₁ : IsHyperbolicAt b lam J (N 0) x') {a : ℝ} (ha : 0 < a) {f : ℝ → S}
    (hf : f ∈ weightedPaths hT (-a) a) {w : ℝ →ᵇ Completion S}
    (hw : IsLinearSolution b lam J (N 0) (fun t => hT.embed m (p t)) (fun t => f t) w) :
    ∃ K : ℝ → End ℝ S, (∀ (t : ℝ) (u : S),
        linearTerm J (N 0) (hT.embed m (p t)) u = (K t u : S)) ∧
      ∃ r > 0, ∃ q ∈ weightedPaths hT (-r) r, SolvesPath T K f q ∧
        ∀ t, (q t : Completion S) = w t := by
  choose L hL hLB using h.exists_linearTerm_lift hy hyU hx hx' hJ
  obtain ⟨B, hB, h2, h3⟩ := hy.exists_termPath (J := J) h.isOpen (h.contDiffOn 0) hyU hx hx'
  rw [show ⇑B = fun t => linearTerm J (N 0) (hT.embed m (p t)) from funext hB] at h2 h3
  exact SemilinearFlow.exists_mem_weightedPaths hc h.exists_eigenvector hfin hL hLB h2 h3 h₀.2.2
    h₁.2.2 ha hf hw

/-- **Solutions with a right hand side of compact support** as paths of smooth vectors. -/
theorem exists_hasDerivAt_embed (hc : HasSmoothCore hT)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (h₀ : IsHyperbolicAt b lam J (N 0) x)
    (h₁ : IsHyperbolicAt b lam J (N 0) x') {f : ℝ → S}
    (hf : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t)) {R : ℝ} (hR : ∀ t, R ≤ |t| → f t = 0)
    {w : ℝ →ᵇ Completion S} (hw : IsLinearSolution b lam J (N 0) (fun t => hT.embed m (p t))
      (fun t => hT.embed m (f t)) w) :
    ∃ r > 0, ∃ v ∈ weightedPaths hT (-r) r, (∀ t, hT.embed m (v t) = w t) ∧ ∀ t,
      HasDerivAt (fun s => hT.embed m (v s)) (hT.embed m (f t + T (v t)) -
        linearTerm J (N 0) (hT.embed m (p t)) (hT.embed m (v t))) t := by
  have h2 (n : ℕ) (u : S) : hT.embed n ((hT.shiftEquiv ^ m) u) = hT.embed (n + m) u := by
    rw [SolvableOperator.embed_apply, SolvableOperator.embed_apply, pow_add]
    rfl
  obtain ⟨K, hK, r, hr, g, hg, hs, hgw⟩ := h.exists_mem_weightedPaths hy hyU hx hx' hJ hc hfin h₀ h₁
    one_pos (f := fun t => (hT.shiftEquiv ^ m) (f t))
    (FurtherProofs.MonopoleKnot.mem_weightedPaths_of_eq_zero
      (fun n => by simpa only [h2] using hf (n + m)) (R := R)
        (fun t ht => by rw [hR t ht, map_zero]) _ _) hw
  have h3 (t : ℝ) : hT.embed m ((hT.shiftEquiv ^ m).symm (g t)) = g t := by
    rw [SolvableOperator.embed_apply, LinearEquiv.apply_symm_apply]
  refine ⟨r, hr, fun t => (hT.shiftEquiv ^ m).symm (g t), fun n j => ?_, fun t => (h3 t).trans
    (hgw t), fun t => ?_⟩
  · have h4 (u : S) : (hT.inclusion ^ m) (hT.embed n u) =
        hT.embed n ((hT.shiftEquiv ^ m).symm u) := by
      conv_lhs => rw [← LinearEquiv.apply_symm_apply (hT.shiftEquiv ^ m) u, h2]
      exact hT.inclusion_pow_embed n m _
    simpa only [h4, map_smul] using (hg n j).map (hT.inclusion ^ m)
  · have h4 : ((T (g t) : S) : Completion S) = hT.embed m (T ((hT.shiftEquiv ^ m).symm (g t))) := by
      rw [SolvableOperator.embed_apply, ← hT.apply_shiftEquiv_pow, LinearEquiv.apply_symm_apply]
    simp only [h3]
    refine (hs t).congr_deriv ?_
    rw [Completion.coe_sub, Completion.coe_add, h4, map_add, hK]
    rfl

end IsScaleField

end SemilinearFlow
