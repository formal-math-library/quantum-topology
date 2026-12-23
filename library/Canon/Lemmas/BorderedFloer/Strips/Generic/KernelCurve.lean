/-
Curves of zeros along a kernel and nearest zeros.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RegularIndex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Zeros at a regular zero

At a zero with derivative onto and finite-dimensional kernel every kernel vector is the velocity
of a curve of zeros.  If parameters are frozen and the rest of the derivative is still onto, every
zero nearby is near a zero with the parameters at the base value, at a distance of the order of
the parameters.  A derivative that finitely many values complete and whose kernel is no bigger
than its index is onto.

## Main results

* `BorderedFloer.Strips.exists_zeros_of_ker`: the curve.
* `BorderedFloer.Strips.exists_zero_near`: the zero with frozen parameters.
* `BorderedFloer.Strips.exists_tracked_zeros`: moving zeros followed in a second problem.
* `BorderedFloer.Strips.surjective_of_finrank_ker_le`: surjectivity from the kernel.
-/

open scoped Topology ContDiff
open Filter Asymptotics Set FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {E W L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Kernel vectors are velocities.**  At a zero at which the derivative is onto with
finite-dimensional kernel, a vector of the kernel is the velocity of a curve of zeros. -/
theorem exists_zeros_of_ker {F : W → L} {F' : W →L[ℝ] L} {z₀ : W}
    (hF : HasStrictFDerivAt F F' z₀) (hs : Function.Surjective F')
    [FiniteDimensional ℝ F'.ker] (h0 : F z₀ = 0) {v : W} (hv : F' v = 0) :
    ∃ z : ℝ → W, z 0 = z₀ ∧ HasDerivAt z v 0 ∧ ∀ᶠ s in 𝓝 0, F (z s) = 0 := by
  have hr : F'.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hk : F'.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional _
  set g := hF.implicitFunctionOfComplemented F F' hr hk (F z₀)
  have hline : HasDerivAt (fun s : ℝ => s • (⟨v, hv⟩ : F'.ker)) ⟨v, hv⟩ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨v, hv⟩ : F'.ker)
  refine ⟨fun s => g (s • ⟨v, hv⟩), by simp [g], ?_, ?_⟩
  · exact (hF.to_implicitFunctionOfComplemented hr hk).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  · have h1 : Tendsto (fun s : ℝ => (F z₀, s • (⟨v, hv⟩ : F'.ker))) (𝓝 0) (𝓝 (F z₀, 0)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using hline.continuousAt.tendsto)
    filter_upwards [h1.eventually (hF.map_implicitFunctionOfComplemented_eq hr hk)] with s hs'
    exact hs'.trans h0

/-- **Zeros with frozen parameters.**  Let the part of the derivative beside the parameters be
onto with finite-dimensional kernel.  A zero near the base one is near one with the parameters at
zero, no further than a multiple of the parameters. -/
theorem exists_zero_near {F : E × W → L} {F' : E × W →L[ℝ] L} {z₀ : W}
    (hF : HasStrictFDerivAt F F' (0, z₀))
    (hs : Function.Surjective (F'.comp (ContinuousLinearMap.inr ℝ E W)))
    [FiniteDimensional ℝ (F'.comp (ContinuousLinearMap.inr ℝ E W)).ker] (h0 : F (0, z₀) = 0) :
    ∃ R : E × W → W, Tendsto R (𝓝 (0, z₀)) (𝓝 z₀) ∧ (∀ᶠ a in 𝓝 (0, z₀), F (0, R a) = 0) ∧
      ∃ C : ℝ, ∀ᶠ a in 𝓝 (0, z₀), F a = 0 → ‖R a - a.2‖ ≤ C * ‖a.1‖ := by
  set F₀ : W → L := fun w => F (0, w)
  set L₀ := F'.comp (ContinuousLinearMap.inr ℝ E W)
  have hF₀ : HasStrictFDerivAt F₀ L₀ z₀ :=
    hF.comp z₀ ((hasStrictFDerivAt_const (0 : E) z₀).prodMk (hasStrictFDerivAt_id z₀))
  have hr : L₀.range = ⊤ := LinearMap.range_eq_top.2 hs
  have hk : L₀.ker.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional _
  set g := hF₀.implicitFunctionOfComplemented F₀ L₀ hr hk
  set φ := hF₀.implicitToOpenPartialHomeomorphOfComplemented F₀ L₀ hr hk
  have hsnd : Tendsto (fun a : E × W => (φ a.2).2) (𝓝 (0, z₀)) (𝓝 0) := by
    have h1 : ContinuousAt φ z₀ :=
      φ.continuousAt (hF₀.mem_implicitToOpenPartialHomeomorphOfComplemented_source hr hk)
    have h2 : Tendsto φ (𝓝 z₀) (𝓝 (F₀ z₀, 0)) := by
      simpa [φ] using h1.tendsto
    exact ((continuous_snd.tendsto _).comp h2).comp (continuous_snd.tendsto (0, z₀))
  have hpair : Tendsto (fun a : E × W => (F₀ z₀, (φ a.2).2)) (𝓝 (0, z₀)) (𝓝 (F₀ z₀, 0)) :=
    tendsto_const_nhds.prodMk_nhds hsnd
  refine ⟨fun a => g (F₀ z₀) (φ a.2).2, ?_, ?_, ?_⟩
  · have h1 := (hF₀.to_implicitFunctionOfComplemented hr hk).continuousAt.tendsto
    rw [hF₀.implicitFunctionOfComplemented_apply_image hr hk] at h1
    exact h1.comp hsnd
  · filter_upwards [hpair.eventually (hF₀.map_implicitFunctionOfComplemented_eq hr hk)] with a ha
    exact ha.trans h0
  -- the inverse is Lipschitz and the value at the frozen parameters is of their order
  obtain ⟨A, hinv⟩ : ∃ A : L × L₀.ker →L[ℝ] W,
      HasStrictFDerivAt (fun q : L × L₀.ker => g q.1 q.2) A (F₀ z₀, 0) := by
    let D := HasStrictFDerivAt.implicitFunctionDataOfComplemented F₀ L₀ hF₀ hr hk
    have h1 := D.hasStrictFDerivAt.to_localInverse
    rw [show D.prodFun D.pt = (F₀ z₀, 0) by simp [D]] at h1
    exact ⟨_, h1⟩
  obtain ⟨C₁, hC₁⟩ := hinv.isBigO_sub.bound
  obtain ⟨C₂, hC₂⟩ := hF.isBigO_sub.bound
  have hp2 : Tendsto (fun a : E × W => (((0 : E), a.2), a)) (𝓝 (0, z₀))
      (𝓝 ((0, z₀), (0, z₀))) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_id
    exact tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto _)
  have hval : Tendsto (fun a : E × W => (F₀ a.2, (φ a.2).2)) (𝓝 (0, z₀)) (𝓝 (F₀ z₀, 0)) :=
    ((hF₀.continuousAt.tendsto).comp (continuous_snd.tendsto (0, z₀))).prodMk_nhds hsnd
  refine ⟨|C₁| * |C₂|, ?_⟩
  filter_upwards [hp2.eventually hC₂, (hpair.prodMk_nhds hval).eventually hC₁,
    (continuous_snd.tendsto ((0 : E), z₀)).eventually (hF₀.eq_implicitFunctionOfComplemented hr hk)]
    with a h2 h1 heq ha
  rw [show g (F₀ a.2) (φ a.2).2 = a.2 from heq] at h1
  rw [ha, sub_zero] at h2
  have hnorm : ‖((F₀ z₀, (φ a.2).2) : L × L₀.ker) - (F₀ a.2, (φ a.2).2)‖ = ‖F₀ a.2‖ := by
    simp [show F₀ z₀ = 0 from h0, Prod.norm_def]
  rw [hnorm] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg _)
  have : ‖((0 : E), a.2) - a‖ = ‖a.1‖ := by simp [Prod.norm_def]
  rw [this]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

omit [CompleteSpace W] [CompleteSpace L] in
/-- **Surjectivity from the kernel.**  A map on finitely many parameters and a space, Fredholm in
the space, that finitely many values complete, is onto if its kernel is no bigger than the index
plus the number of parameters. -/
theorem surjective_of_finrank_ker_le {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] {m : ℕ} {A : Q × W →L[ℝ] L}
    (hA : (A.comp (ContinuousLinearMap.inr ℝ Q W)).IsFredholm) {B : Fin m → L}
    (hB : ∀ l, ∃ (c : Fin m → ℝ) (ξ : Q × W), A ξ + ∑ i, c i • B i = l)
    (hk : (Module.finrank ℝ A.ker : ℤ) ≤
      (A.comp (ContinuousLinearMap.inr ℝ Q W)).toLinearMap.index + Module.finrank ℝ Q) :
    Function.Surjective A := by
  have := hA.finite_ker
  have : FiniteDimensional ℝ A.ker := finiteDimensional_ker_of_comp_inr A
  let S : (Fin m → ℝ) →L[ℝ] L :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ B)
  have hS : ∀ c, S c = ∑ i, c i • B i := fun c => Fintype.linearCombination_apply ℝ B c
  let T : ((Fin m → ℝ) × Q) × W →L[ℝ] L :=
    (S.comp ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) Q).comp (ContinuousLinearMap.fst ℝ _ W))) +
      A.comp (((ContinuousLinearMap.snd ℝ (Fin m → ℝ) Q).comp
        (ContinuousLinearMap.fst ℝ _ W)).prod (ContinuousLinearMap.snd ℝ _ W))
  have hT : ∀ a, T a = S a.1.1 + A (a.1.2, a.2) := fun _ => rfl
  have hTs : Function.Surjective T := fun l => by
    obtain ⟨c, ξ, h⟩ := hB l
    exact ⟨((c, ξ.1), ξ.2), by rw [hT, hS, add_comm, Prod.mk.eta, h]⟩
  have hinr : T.comp (ContinuousLinearMap.inr ℝ ((Fin m → ℝ) × Q) W) =
      A.comp (ContinuousLinearMap.inr ℝ Q W) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp [hT]
  obtain ⟨hfin, hdim⟩ := FloerAnalysis.finrank_ker_of_surjective T hTs (by rw [hinr]; exact hA)
  rw [hinr, Module.finrank_prod, Module.finrank_fin_fun] at hdim
  let π : T.ker →ₗ[ℝ] (Fin m → ℝ) :=
    ((LinearMap.fst ℝ (Fin m → ℝ) Q).comp (LinearMap.fst ℝ _ W)).comp T.ker.subtype
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fin_fun]
    let j : π.ker →ₗ[ℝ] A.ker :=
      { toFun := fun a => ⟨(a.1.1.1.2, a.1.1.2), by
          have h1 : T a.1.1 = 0 := a.1.2
          have h2 : a.1.1.1.1 = 0 := a.2
          rw [hT, h2, map_zero, zero_add] at h1
          exact h1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hj : Function.Injective j := fun a a' h => by
      have h1 := congrArg Subtype.val h
      simp only [j, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h1
      exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext
        ((show a.1.1.1.1 = 0 from a.2).trans (show a'.1.1.1.1 = 0 from a'.2).symm) h1.1) h1.2))
    have h1 := LinearMap.finrank_le_finrank_of_injective hj
    have h2 := π.finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_le π.range
    rw [Module.finrank_fin_fun] at h3
    omega
  intro l
  obtain ⟨c, ξ, h⟩ := hB l
  obtain ⟨a, ha⟩ := hπ c
  have h1 : T a.1 = 0 := a.2
  rw [hT, show a.1.1.1 = c from ha, hS] at h1
  refine ⟨ξ - (a.1.1.2, a.1.2), ?_⟩
  rw [map_sub, ← h, sub_eq_iff_eq_add, add_assoc, h1, add_zero]

omit [CompleteSpace W] [CompleteSpace L] in
/-- The derivative beside the parameters. -/
theorem comp_inr_of_fderiv {F : E × W → L} {a : E × W} {D : W →L[ℝ] L} {B : E → L}
    (h : ∀ c ξ, fderiv ℝ F a (c, ξ) = D ξ + B c) (h0 : B 0 = 0) :
    (fderiv ℝ F a).comp (ContinuousLinearMap.inr ℝ E W) = D :=
  ContinuousLinearMap.ext fun ξ => (h 0 ξ).trans (by rw [h0, add_zero])

/-- Nearness at nearly all small times allows a choice tending to the base point. -/
theorem exists_choice_tendsto {M : Type*} [PseudoMetricSpace M] {z₀ : M} {P : ℝ → M → Prop}
    (h0 : P 0 z₀) (h : ∀ ε > 0, ∀ᶠ s in 𝓝 (0 : ℝ), ∃ z, dist z z₀ < ε ∧ P s z) :
    ∃ f : ℝ → M, f 0 = z₀ ∧ Tendsto f (𝓝 0) (𝓝 z₀) ∧ ∀ᶠ s in 𝓝 0, P s (f s) := by
  classical
  let good : ℝ → Set M := fun s => {z | P s z}
  have hpick : ∀ s : ℝ, ∃ z, (good s).Nonempty → s ≠ 0 →
      P s z ∧ dist z z₀ < Metric.infDist z₀ (good s) + |s| := fun s => by
    by_cases hne : (good s).Nonempty ∧ s ≠ 0
    · obtain ⟨z, hz, hd⟩ := (Metric.infDist_lt_iff hne.1).1
        (lt_add_of_pos_right (Metric.infDist z₀ (good s)) (abs_pos.2 hne.2))
      exact ⟨z, fun _ _ => ⟨hz, by rwa [dist_comm]⟩⟩
    · exact ⟨z₀, fun a b => absurd ⟨a, b⟩ hne⟩
  choose g hg using hpick
  refine ⟨fun s => if s = 0 then z₀ else g s, if_pos rfl, Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
  · filter_upwards [h (ε / 2) (half_pos hε), Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)]
      with s ⟨z, hz, hP⟩ hs
    by_cases hs0 : s = 0
    · simp only [if_pos hs0, dist_self, hε]
    · simp only [if_neg hs0]
      refine ((hg s ⟨z, hP⟩ hs0).2).trans_le ?_
      have h1 := Metric.infDist_le_dist_of_mem (x := z₀) (show z ∈ good s from hP)
      rw [dist_comm] at h1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      linarith
  · filter_upwards [h 1 one_pos] with s ⟨z, _, hP⟩
    by_cases hs0 : s = 0
    · simpa [hs0] using h0
    · simpa [hs0] using (hg s ⟨z, hP⟩ hs0).1

variable {W' L' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

/-- **Tracking.**  Let a kernel vector keep the parameters still, let a second problem have near
its zero the zeros that are the same as those of the first, and let its zeros at the parameters
zero move by little numbers.  Then zeros with the velocity of the vector are the same as zeros of
the second problem that are nearer than the time to zeros moved by numbers tending to zero. -/
theorem exists_tracked_zeros [CompleteSpace E] {F : E × W → L} {F₁ : E × W →L[ℝ] L} {z₀ : W}
    (hF : HasStrictFDerivAt F F₁ (0, z₀)) (hs : Function.Surjective F₁)
    [FiniteDimensional ℝ F₁.ker] (h0 : F (0, z₀) = 0) {v : W} (hv : F₁ (0, v) = 0)
    {G : E × W' → L'} {G₁ : E × W' →L[ℝ] L'} {y₀ : W'} (hG : HasStrictFDerivAt G G₁ (0, y₀))
    (hGs : Function.Surjective (G₁.comp (ContinuousLinearMap.inr ℝ E W')))
    [FiniteDimensional ℝ (G₁.comp (ContinuousLinearMap.inr ℝ E W')).ker] (hG0 : G (0, y₀) = 0)
    {Same : W → W' → Prop} (hsame : Same z₀ y₀)
    (hlift : ∀ ε > 0, ∀ᶠ a in 𝓝 ((0 : E), z₀), F a = 0 →
      ∃ y, dist y y₀ < ε ∧ G (a.1, y) = 0 ∧ Same a.2 y)
    {Moves : W' → ℝ → Prop} (hmoves : Moves y₀ 0)
    (horbit : ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, G (0, y) = 0 → ∃ t : ℝ, |t| < ε ∧ Moves y t) :
    ∃ (z : ℝ → W) (y y' : ℝ → W') (τ : ℝ → ℝ), z 0 = z₀ ∧ τ 0 = 0 ∧ HasDerivAt z v 0 ∧
      Tendsto y (𝓝 0) (𝓝 y₀) ∧ Tendsto y' (𝓝 0) (𝓝 y₀) ∧ Tendsto τ (𝓝 0) (𝓝 0) ∧
      (fun s => y s - y' s) =o[𝓝 0] (fun s : ℝ => s) ∧
      (∀ᶠ s in 𝓝 0, Same (z s) (y s)) ∧ ∀ᶠ s in 𝓝 0, Moves (y' s) (τ s) := by
  obtain ⟨z, hz0, hzd, hzF⟩ := exists_zeros_of_ker hF hs h0 hv
  have hz : Tendsto z (𝓝 0) (𝓝 (0, z₀)) := hz0 ▸ hzd.continuousAt.tendsto
  have hzc : (fun s => (z s).1) =o[𝓝 0] fun s : ℝ => s := by
    have h1 := hasDerivAt_iff_isLittleO.1
      ((ContinuousLinearMap.fst ℝ E W).hasFDerivAt.comp_hasDerivAt 0 hzd)
    simpa [hz0] using h1
  obtain ⟨y, hy0, hyt, hyP⟩ := exists_choice_tendsto
    (P := fun s y => G ((z s).1, y) = 0 ∧ Same (z s).2 y) (z₀ := y₀)
    (by simpa [hz0] using And.intro hG0 hsame) fun ε hε => by
      filter_upwards [hz.eventually (hlift ε hε), hzF] with s hs' hs0
      exact hs' hs0
  obtain ⟨R, hR, hRz, C, hC⟩ := exists_zero_near hG hGs hG0
  have hcy : Tendsto (fun s => ((z s).1, y s)) (𝓝 0) (𝓝 (0, y₀)) :=
    ((continuous_fst.tendsto _).comp hz).prodMk_nhds hyt
  let y' := fun s => R ((z s).1, y s)
  have hrate : (fun s => y' s - y s) =o[𝓝 0] fun s : ℝ => s := by
    refine (IsBigO.of_bound |C| ?_).trans_isLittleO hzc
    filter_upwards [hcy.eventually hC, hyP] with s hs' hP
    exact (hs' hP.1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have hy'0 : y' 0 = y₀ := by
    have h1 := (isLittleO_iff.1 hrate one_pos).self_of_nhds
    simpa [hy0, sub_eq_zero] using h1
  obtain ⟨τ, hτ0, hτt, hτP⟩ := exists_choice_tendsto (P := fun s t => Moves (y' s) t)
    (z₀ := (0 : ℝ)) (by rw [hy'0]; exact hmoves) fun ε hε => by
      filter_upwards [(hR.comp hcy).eventually (horbit ε hε), hcy.eventually hRz] with s hs' hs0
      obtain ⟨t, ht, hT⟩ := hs' hs0
      exact ⟨t, by simpa [Real.dist_eq] using ht, hT⟩
  refine ⟨fun s => (z s).2, y, y', τ, by simp [hz0], hτ0,
    (ContinuousLinearMap.snd ℝ E W).hasFDerivAt.comp_hasDerivAt 0 hzd, hyt, hR.comp hcy, hτt,
    by simpa using hrate.neg_left, hyP.mono fun s h => h.2, hτP⟩

omit [CompleteSpace W] [CompleteSpace L] in
/-- **Speeds span at most a line.**  Kernel vectors with speeds, affine in them, that vanish only
with the vector span at most a line. -/
theorem finrank_ker_le_one_of_speeds {A : W →L[ℝ] L} {g d : W →ₗ[ℝ] ℂ} {u : ℂ} (hu : u ≠ 0)
    (h : ∀ a, A a = 0 → ∃ θ : ℝ, (θ = 0 → a = 0) ∧ g a = d a + θ • u) :
    Module.finrank ℝ A.ker ≤ 1 := by
  choose θ hθ0 hθg using h
  have hlin : ∀ a a' (t : ℝ) (ha : A a = 0) (ha' : A a' = 0) (hb : A (a - t • a') = 0),
      θ _ hb = θ a ha - t * θ a' ha' := fun a a' t ha ha' hb => by
    have h1 := hθg _ hb
    rw [map_sub, map_sub, map_smul, map_smul, hθg a ha, hθg a' ha'] at h1
    refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (θ _ hb - (θ a ha - t * θ a' ha')) • u = 0)
      ).resolve_right hu)
    linear_combination (norm := module) -h1
  by_cases hz : ∀ a : A.ker, a = 0
  · have : Subsingleton A.ker := ⟨fun a b => (hz a).trans (hz b).symm⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  push Not at hz
  obtain ⟨a₁, ha₁⟩ := hz
  have hne : θ a₁.1 a₁.2 ≠ 0 := fun h => ha₁ (Subtype.ext (hθ0 _ a₁.2 h))
  refine finrank_le_one a₁ fun a => ⟨θ a.1 a.2 / θ a₁.1 a₁.2, ?_⟩
  have hmem : A (a.1 - (θ a.1 a.2 / θ a₁.1 a₁.2) • a₁.1) = 0 := by
    rw [map_sub, map_smul, show A a.1 = 0 from a.2, show A a₁.1 = 0 from a₁.2]
    simp
  exact Subtype.ext (sub_eq_zero.1 (hθ0 _ hmem
    (by rw [hlin a.1 a₁.1 _ a.2 a₁.2 hmem, div_mul_cancel₀ _ hne, sub_self]))).symm

/-- **Tracking in given directions.**  The same for two problems that depend on finitely many
directions, which complete the first derivative, while the second is onto. -/
theorem exists_tracked_zeros_of_directions {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → W → L}
    {z₀ : W} {D : W →L[ℝ] L} {B : Fin m → L}
    (hΦ : ∃ O : Set (EuclideanSpace ℝ (Fin m) × W), IsOpen O ∧ (0, z₀) ∈ O ∧
      ContDiffOn ℝ ∞ (fun a => Φ a.1 a.2) O ∧ ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : W),
        fderiv ℝ (fun a : EuclideanSpace ℝ (Fin m) × W => Φ a.1 a.2) (0, z₀) (c, ξ) =
          D ξ + ∑ i, c i • B i)
    (hB : ∀ l, ∃ (c : Fin m → ℝ) (ξ : W), D ξ + ∑ i, c i • B i = l)
    [FiniteDimensional ℝ D.ker] (h0 : Φ 0 z₀ = 0) {v : W} (hv : D v = 0)
    {Ψ : EuclideanSpace ℝ (Fin m) → W' → L'} {y₀ : W'} {D' : W' →L[ℝ] L'} {B' : Fin m → L'}
    (hΨ : ∃ O : Set (EuclideanSpace ℝ (Fin m) × W'), IsOpen O ∧ (0, y₀) ∈ O ∧
      ContDiffOn ℝ ∞ (fun a => Ψ a.1 a.2) O ∧ ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : W'),
        fderiv ℝ (fun a : EuclideanSpace ℝ (Fin m) × W' => Ψ a.1 a.2) (0, y₀) (c, ξ) =
          D' ξ + ∑ i, c i • B' i)
    (hD' : Function.Surjective D') [FiniteDimensional ℝ D'.ker] (hΨ0 : Ψ 0 y₀ = 0)
    {Same : W → W' → Prop} (hsame : Same z₀ y₀)
    (hlift : ∀ ε > 0, ∀ᶠ a in 𝓝 ((0 : EuclideanSpace ℝ (Fin m)), z₀), Φ a.1 a.2 = 0 →
      ∃ y, dist y y₀ < ε ∧ Ψ a.1 y = 0 ∧ Same a.2 y)
    {Moves : W' → ℝ → Prop} (hmoves : Moves y₀ 0)
    (horbit : ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, Ψ 0 y = 0 → ∃ t : ℝ, |t| < ε ∧ Moves y t) :
    ∃ (z : ℝ → W) (y y' : ℝ → W') (τ : ℝ → ℝ), z 0 = z₀ ∧ τ 0 = 0 ∧ HasDerivAt z v 0 ∧
      Tendsto y (𝓝 0) (𝓝 y₀) ∧ Tendsto y' (𝓝 0) (𝓝 y₀) ∧ Tendsto τ (𝓝 0) (𝓝 0) ∧
      (fun s => y s - y' s) =o[𝓝 0] (fun s : ℝ => s) ∧
      (∀ᶠ s in 𝓝 0, Same (z s) (y s)) ∧ ∀ᶠ s in 𝓝 0, Moves (y' s) (τ s) := by
  obtain ⟨O, hO, hO0, hsm, hder⟩ := hΦ
  obtain ⟨O', hO', hO0', hsm', hder'⟩ := hΨ
  have h1 := comp_inr_of_fderiv (F := fun a => Φ a.1 a.2) (D := D)
    (B := fun c : EuclideanSpace ℝ (Fin m) => ∑ i, c i • B i) hder (by simp)
  have h2 := comp_inr_of_fderiv (F := fun a => Ψ a.1 a.2) (D := D')
    (B := fun c : EuclideanSpace ℝ (Fin m) => ∑ i, c i • B' i) hder' (by simp)
  have hk : FiniteDimensional ℝ (fderiv ℝ (fun a => Φ a.1 a.2) (0, z₀)).ker := by
    have h3 : FiniteDimensional ℝ D.ker := ‹_›
    rw [← h1] at h3
    exact finiteDimensional_ker_of_comp_inr _
  have hk' : FiniteDimensional ℝ ((fderiv ℝ (fun a => Ψ a.1 a.2) (0, y₀)).comp
      (ContinuousLinearMap.inr ℝ _ _)).ker := by
    rw [h2]; infer_instance
  exact exists_tracked_zeros (E := EuclideanSpace ℝ (Fin m))
    ((hsm.contDiffAt (hO.mem_nhds hO0)).hasStrictFDerivAt (by simp))
    (fun l => by
      obtain ⟨c, ξ, h⟩ := hB l
      exact ⟨(WithLp.toLp 2 c, ξ), (hder _ _).trans h⟩)
    h0 ((hder 0 v).trans (by simp [hv]))
    ((hsm'.contDiffAt (hO'.mem_nhds hO0')).hasStrictFDerivAt (by simp))
    (by rw [h2]; exact hD') hΨ0 hsame hlift hmoves horbit

end BorderedFloer.Strips
