/-
Families of half-line solutions which come from a regular flow line.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.SemilinearFlow.ExponentialOrders
import Canon.Lemmas.Analysis.SemilinearFlow.ForcedCurves
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedBack

/-!
# Families of half-line solutions

The circle acts on a semilinear equation.  Let the linearised equation along a flow line between
hyperbolic points be onto, and let `v` be a bounded solution of the linearised equation whose right
side vanishes at negative times.  Then `v` is, up to the direction of the circle, the velocity of a
smooth family of paths which solve the equation at negative times.

## Main results

* `SemilinearFlow.IsFlowLine.exists_forcedLines`: the family in the Hilbert space.
* `SemilinearFlow.IsScaleField.exists_halfLines`: the family in every order.
-/

open Asymptotics Filter MeasureTheory Set UniformSpace
open FarTopology.InstantonClosed.Cylinder
  (IsBddSmooth IsSolution contDiff_of_forall_isBddSmooth isBddSmooth_of_hasCompactSupport)
open FurtherProofs.InstantonKnot (HasSmoothCore IsDiagonal)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

section Hilbert

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x x' : H}

omit [CompleteSpace H] in
/-- Rotations commute with the diagonal operator. -/
theorem IsCircleAction.isDiagonal_rotate (hJ : IsCircleAction b lam J) (h : IsDiagonal b lam x x')
    (φ : ℝ) : IsDiagonal b lam (rotate J φ x) (rotate J φ x') := fun k => by
  simp only [rotate_apply, inner_add_right, real_inner_smul_right, h k, hJ.isDiagonal h k,
    hJ.isDiagonal (hJ.isDiagonal h) k]
  ring

/-- **Families of solutions with a right side**, with a given velocity up to the direction of the
circle. -/
theorem IsFlowLine.exists_forcedLines (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) {U : Set H} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) {y : ℝ →ᵇ H}
    (hy : IsFlowLine b lam N x x' y) (hyj : ∀ j, IsBddSmooth j y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U)
    (hx' : x' ∈ U) (h : IsHyperbolicAt b lam J N x) (h' : IsHyperbolicAt b lam J N x')
    (hs : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J N y f v) {w v : ℝ →ᵇ H}
    (hw : ∀ j, IsBddSmooth j w) (hw₀ : ∀ᶠ t in atBot, w t = 0) (hw₁ : ∀ᶠ t in atTop, w t = 0)
    (hv : IsLinearSolution b lam J N y w v) :
    ∃ (σ : ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (Z : ℝ × ℝ → H), ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ θ ∧
      ContDiff ℝ ∞ Z ∧ (∀ t, Z (0, t) = y t) ∧
      (∀ s, (∀ t, Z (s, t) ∈ U) ∧
        IsSolution b lam (fun t => σ s • rotate J (θ (s, t)) (w t) - N (Z (s, t)))
          (fun t => Z (s, t)) ∧
        ∃ φ, ∃ μ > 0, (fun t => Z (s, t) - rotate J φ x) =O[atBot] fun t => Real.exp (μ * t)) ∧
      ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ (∃ C, ∀ t, |τ t| ≤ C) ∧ (∀ t, HasDerivAt τ ⟪J (y t), v t⟫ t) ∧
        ∀ t, HasDerivAt (fun s => Z (s, t)) (v t + τ t • J (y t)) 0 := by
  obtain ⟨δ, hδ, σ, Z, hσ, hZ, hZ0, hZ', hZs⟩ :=
    hy.exists_forcedCurve hfin hJ hU hN hyj hyU hx hx' h h' hs hw hw₀ hw₁ hv
  have hyc := contDiff_of_forall_isBddSmooth hyj
  -- the angles
  set f : ℝ × ℝ → ℝ := fun p => ⟪J (y p.2), Z p.1 p.2⟫
  have hf : ContDiff ℝ ∞ f := (J.contDiff.comp (hyc.comp contDiff_snd)).inner ℝ hZ
  set θ : ℝ × ℝ → ℝ := fun p => ∫ r in (0 : ℝ)..p.2, f (p.1, r)
  have hθ : ContDiff ℝ ∞ θ := by
    have h1 : θ = fun p => p.2 • ∫ r in (0 : ℝ)..1, f (p.1, p.2 * r) := funext fun p => by
      rw [intervalIntegral.smul_integral_comp_mul_left (fun r => f (p.1, r)), mul_zero, mul_one]
    rw [h1]
    exact contDiff_snd.smul (contDiff_intervalIntegral_of_contDiff
      (ψ := fun (p : ℝ × ℝ) r => f (p.1, p.2 * r)) (hf.comp (by fun_prop)))
  have hfc (s : ℝ) : Continuous fun t => f (s, t) := hf.continuous.comp (by fun_prop)
  have hθd (s t : ℝ) : HasDerivAt (fun t => θ (s, t)) (f (s, t)) t :=
    ((hfc s).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hyJ (t : ℝ) (u : H) : ‖⟪J (y t), u⟫‖ ≤ ‖J‖ * ‖y‖ * ‖u‖ := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm t) (norm_nonneg J))) (norm_nonneg _))
  have hJy (F : Filter ℝ) (u : ℝ → H) : (fun t => ⟪J (y t), u t⟫) =O[F] u :=
    .of_bound _ (.of_forall fun t => hyJ t (u t))
  have hf0 (t : ℝ) : f (0, t) = 0 := by simp [f, hZ0, hJ.inner_self]
  have hθ0 (t : ℝ) : θ (0, t) = 0 := by simp [θ, hf0]
  refine ⟨σ, θ, fun p => rotate J (θ p) (Z p.1 p.2), hσ, hθ, ?_, fun t => ?_, fun s => ?_, ?_⟩
  · simp only [rotate_apply]
    fun_prop
  · simp [hθ0, hZ0]
  · obtain ⟨hsU, hss, hs₁, hs₀⟩ := hZs s
    refine ⟨fun t => (hNJ _ _ (hsU t)).1, ?_, ?_⟩
    · convert hJ.isSolution_rotate hfin hss (hθd s) using 2 with t
      rw [turnTerm, (hNJ _ _ (hsU t)).2, map_sub, map_add, map_smul, map_smul, hJ.rotate_comm]
      module
    · have h1 (t : ℝ) : ⟪J (y t), Z s t - y t⟫ = f (s, t) := by
        rw [inner_sub_right, hJ.inner_self, sub_zero]
      obtain ⟨ϑ, hϑ0, hϑ, l, -, hl, -⟩ := exists_hasDerivAt_tendsto (hfc s) hδ
        (((hJy _ _).trans hs₁).congr_left h1) (((hJy _ _).trans hs₀).congr_left h1)
      have h2 (t : ℝ) : θ (s, t) = ϑ t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hϑ r)
          ((hfc s).intervalIntegrable _ _)).trans (by rw [hϑ0, sub_zero])
      have h3 : (fun t => ϑ t - l) =O[atBot] fun t => Real.exp (δ * t) := by
        have h4 := isBigO_exp_of_hasDerivAt hδ (θ := fun t => ϑ (-t) - l)
          (θ' := fun t => -f (s, -t))
          (fun t => (((hϑ (-t)).comp t (hasDerivAt_neg t)).sub_const l).congr_deriv (by ring))
          (by simpa [Function.comp_def] using
            (((hJy _ _).trans hs₀).congr_left h1).comp_tendsto tendsto_neg_atTop_atBot)
          (by simpa [Function.comp_def] using (hl.comp tendsto_neg_atTop_atBot).sub_const l)
        simpa [Function.comp_def] using h4.comp_tendsto tendsto_neg_atBot_atTop
      obtain ⟨C, ε, hε, hyx, -⟩ := hy.exists_norm_sub_le hfin hJ hU hN hNJ hyU hx hx' h h'
      have h4 {α : ℝ} (hα : min δ ε ≤ α) :
          (fun t => Real.exp (α * t)) =O[atBot] fun t => Real.exp (min δ ε * t) := by
        simpa [Function.comp_def] using (isBigO_exp_of_le hα).comp_tendsto tendsto_neg_atBot_atTop
      have h5 : (fun t => y t - x) =O[atBot] fun t => Real.exp (min δ ε * t) := by
        refine IsBigO.trans (.of_bound C ?_) (h4 (min_le_right δ ε))
        filter_upwards [eventually_le_atBot 0] with t ht
        have h6 := hyx t ht
        rwa [abs_of_nonpos ht, neg_mul_neg, ← Real.norm_of_nonneg (Real.exp_pos _).le] at h6
      have h6 := (hs₀.trans (h4 (min_le_left δ ε))).add h5
      have h7 : (fun t => rotate J (ϑ t) x - rotate J l x) =O[atBot]
          fun t => Real.exp (min δ ε * t) := by
        refine IsBigO.trans (.of_bound (‖J‖ * ‖x‖) (.of_forall fun t => ?_))
          (h3.trans (h4 (min_le_left δ ε)))
        have h8 := hJ.norm_rotate_sub_le (ϑ t - l) (rotate J l x)
        rwa [hJ.rotate_rotate, sub_add_cancel, hJ.norm_rotate] at h8
      refine ⟨l, min δ ε, lt_min hδ hε, (((isBigO_of_le _
        fun t => (hJ.norm_rotate (ϑ t) _).le).trans h6).add h7).congr_left fun t => ?_⟩
      beta_reduce
      rw [h2, sub_add_sub_cancel, map_sub, sub_add_sub_cancel]
  · have hL {z : H} (hz : z ∈ U) := hJ.continuousAt_linearTerm hU hN hz
    obtain ⟨ε, hε, hv₁, hv₀⟩ := exists_isBigO_exp_ends hfin
      (continuous_iff_continuousAt.2 fun t => (hL (hyU t)).comp y.continuous.continuousAt)
      ((hL hx).tendsto.comp hy.tendsto_atBot) ((hL hx').tendsto.comp hy.tendsto_atTop) h.2.2 h'.2.2
      w.continuous hw₀ hw₁ hv
    have h1 : Continuous fun t => ⟪J (y t), v t⟫ := by fun_prop
    obtain ⟨τ, hτ0, hτ, l, l', hl, hl'⟩ := exists_hasDerivAt_tendsto h1 hε ((hJy _ _).trans hv₁)
      ((hJy _ _).trans hv₀)
    obtain ⟨K, -, hK, hτK⟩ := exists_isCompact_subset_of_tendsto (U := univ)
      (continuous_iff_continuousAt.2 fun t => (hτ t).continuousAt) hl hl' (fun _ => mem_univ _)
      (mem_univ _) (mem_univ _)
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine ⟨τ, hτ0, ⟨C, fun t => hC _ (hτK t)⟩, hτ, fun t => ?_⟩
    have hi (z : ℝ →ᵇ H) : IntervalIntegrable (fun r => ⟪J (y r), z r⟫) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    let Λ : (ℝ →ᵇ H) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun z => ∫ r in (0 : ℝ)..t, ⟪J (y r), z r⟫
        map_add' := fun z z' => by
          simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_right]
          exact intervalIntegral.integral_add (hi z) (hi z')
        map_smul' := fun c z => by simp [real_inner_smul_right] }
      (‖J‖ * ‖y‖ * |t - 0|) fun z => by
        rw [mul_right_comm]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => (hyJ r (z r)).trans
          (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm r) (by positivity))
    have h2 : HasDerivAt (fun s => θ (s, t)) (τ t) 0 :=
      (Λ.hasFDerivAt.comp_hasDerivAt 0 hZ').congr_deriv
        ((intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hτ r) (hi v)).trans
          (by rw [hτ0, sub_zero]))
    have h3 : HasDerivAt (fun s => Z s t) (v t) 0 :=
      (BoundedContinuousFunction.evalCLM (β := H) ℝ t).hasFDerivAt.comp_hasDerivAt 0 hZ'
    have h4 := J.hasFDerivAt.comp_hasDerivAt 0 h3
    refine ((h3.add (h2.sin.smul h4)).add ((h2.cos.const_sub 1).smul
      (J.hasFDerivAt.comp_hasDerivAt 0 h4))).congr_deriv ?_
    simp [hθ0, hZ0]

end Hilbert

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {ι : Type*} {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}
  {J : Completion S →L[ℝ] Completion S}

/-- **Families of half-line solutions** through a regular flow line, with a given velocity up to the
direction of the circle. -/
theorem IsScaleField.exists_halfLines (h : IsScaleField hT b lam U N) (hc : HasSmoothCore hT)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJ : IsCircleAction b lam J)
    (hJR : ∀ x, J (hT.inclusion x) = hT.inclusion (J x))
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N 0 (rotate J θ x) = rotate J θ (N 0 x)) {m : ℕ}
    {γ : ℝ → S} {x x' : Completion S} (hγ : IsFlowLine b lam (N 0) x x' fun t => hT.embed m (γ t))
    (hγU : ∀ t, hT.embed m (γ t) ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    (hxh : IsHyperbolicAt b lam J (N 0) x) (hxh' : IsHyperbolicAt b lam J (N 0) x')
    (hs : ∀ f : ℝ →ᵇ Completion S, ∃ v : ℝ →ᵇ Completion S,
      IsLinearSolution b lam J (N 0) (fun t => hT.embed m (γ t)) f v)
    {w : ℝ → S} (hw : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t)) (hw₀ : ∀ t ≤ 0, w t = 0)
    (hw₁ : ∀ᶠ t in atTop, w t = 0) {v : ℝ →ᵇ Completion S}
    (hv : IsLinearSolution b lam J (N 0) (fun t => hT.embed m (γ t))
      (fun t => hT.embed m (w t)) v) :
    ∃ Z : ℝ → ℝ → S, Z 0 = γ ∧ (∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) ∧
      (∀ s t, hT.embed m (Z s t) ∈ U) ∧
      (∀ s k, ∀ t ≤ 0, HasDerivAt (fun t => ⟪b k, hT.embed m (Z s t)⟫)
        (⟪b k, -N 0 (hT.embed m (Z s t))⟫ - lam k * ⟪b k, hT.embed m (Z s t)⟫) t) ∧
      (∀ s, ∃ z : S, (∃ θ, hT.embed m z = rotate J θ x) ∧ ∀ n, ∃ C, ∃ μ > 0, ∀ t ≤ 0,
        ‖hT.embed n (Z s t) - hT.embed n z‖ ≤ C * Real.exp (μ * t)) ∧
      ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ (∃ C, ∀ t, |τ t| ≤ C) ∧
        (∀ t, HasDerivAt τ ⟪J (hT.embed m (γ t)), v t⟫ t) ∧
        ∀ t, HasDerivAt (fun s => hT.embed m (Z s t)) (v t + τ t • J (hT.embed m (γ t))) 0 := by
  have hγb := h.isBddFieldPath hγ hγU hx hx'
  obtain ⟨Cy, hCy⟩ := (hγb m 0).exists_bound
  have hwb (j : ℕ) : IsBddSmooth j fun t => hT.embed m (w t) := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 hw₁
    refine isBddSmooth_of_hasCompactSupport (hw m) (.intro (isCompact_Icc (a := 0) (b := R))
      fun t ht => ?_) j
    obtain ht' | ht' := le_total t 0
    · rw [hw₀ t ht', map_zero]
    · rw [hR t (le_of_not_ge fun h1 => ht ⟨ht', h1⟩), map_zero]
  obtain ⟨Cw, hCw⟩ := (hwb 0).exists_bound
  obtain ⟨σ, θ, Z, hσ, hθ, hZ, hZ0, hZs, τ, hτ0, hτb, hτd, hτ⟩ := IsFlowLine.exists_forcedLines
    hfin hJ h.isOpen (h.contDiffOn 0) hNJ
    (y := .ofNormedAddCommGroup _ (hγb m 0).continuous Cy hCy) hγ
    (hγb m) hγU hx hx' hxh hxh' hs (w := .ofNormedAddCommGroup _ (hwb 0).continuous Cw hCw) hwb
    ((eventually_le_atBot 0).mono fun t ht => by simp [hw₀ t ht])
    (hw₁.mono fun t ht => by simp [ht]) hv
  have hJR' (φ : ℝ) (x : Completion S) :
      hT.inclusion (rotate J φ x) = rotate J φ (hT.inclusion x) := by
    simp only [rotate_apply, map_add, map_smul, hJR]
  have hwσ (n : ℕ) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 • rotate J (θ p) (hT.embed n (w p.2)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (w p.2) := (hw n).comp contDiff_snd
    simp only [rotate_apply]
    fun_prop
  -- the family in every order
  obtain ⟨V, hV, hVs⟩ := exists_section_of_contDiffOn (hT := hT) (b := b) (lam := lam) (U := U)
    (N := fun n p x => N n x - σ p.1 • rotate J (θ p) (hT.embed (m + n) (w p.2)))
    (fun p => ⟨h.exists_eigenvector, h.isOpen, h.inclusion_mem_iff,
      fun n => (h.contDiffOn n).sub contDiffOn_const, fun n x hx => by
        rw [map_sub, h.inclusion_apply n hx, map_smul, hJR', ← add_assoc, hT.inclusion_embed]⟩)
    (fun n => ((h.contDiffOn n).comp contDiffOn_snd fun q hq => hq.2).sub
      ((hwσ (m + n)).comp contDiff_fst).contDiffOn) hc isOpen_univ hZ.contDiffOn (fun k p _ => by
        rw [neg_sub]
        exact (hZs p.1).2.1 k p.2) (fun p _ => (hZs p.1).1 p.2) m
  replace hV (s t : ℝ) : hT.embed m (V (s, t)) = Z (s, t) := hV _ (mem_univ _)
  replace hVs (n : ℕ) : ContDiff ℝ ∞ fun p => hT.embed n (V p) := contDiffOn_univ.1 (hVs n)
  have hVd (s : ℝ) (k : ι) (t : ℝ) (ht : t ≤ 0) : HasDerivAt (fun t => ⟪b k, hT.embed m (V (s, t))⟫)
      (⟪b k, -N 0 (hT.embed m (V (s, t)))⟫ - lam k * ⟪b k, hT.embed m (V (s, t))⟫) t := by
    simpa [hV, hw₀ t ht] using (hZs s).2.1 k t
  refine ⟨fun s t => V (s, t), funext fun t => hT.embed_injective m ((hV 0 t).trans (hZ0 t)), hVs,
    fun s t => (hV s t).symm ▸ (hZs s).1 t, hVd, fun s => ?_, τ, hτ0, hτb, hτd, fun t => ?_⟩
  · obtain ⟨φ, μ, hμ, hφ⟩ := (hZs s).2.2
    have hxd := hJ.isDiagonal_rotate hxh.1 φ
    rw [map_neg, ← (hNJ φ x hx).2] at hxd
    obtain ⟨z, hz, -⟩ := h.exists_section hc isOpen_univ (y := fun _ => rotate J φ x)
      continuousOn_const (fun k t _ => (hasDerivAt_const _ _).congr_deriv (by rw [hxd k, sub_self]))
      (fun _ _ => (hNJ φ x hx).1) m
    replace hz : hT.embed m (z 0) = rotate J φ x := hz 0 (mem_univ _)
    refine ⟨z 0, ⟨φ, hz⟩, h.exists_norm_embed_sub_le
      (fun n => (hVs n).comp (contDiff_const.prodMk contDiff_id))
      (fun t _ => (hV s t).symm ▸ (hZs s).1 t) (hVd s) (hz ▸ (hNJ φ x hx).1) (by rwa [hz]) hμ ?_⟩
    simpa only [id, hV, hz] using hφ
  · simp only [hV]
    exact hτ t

end SemilinearFlow
