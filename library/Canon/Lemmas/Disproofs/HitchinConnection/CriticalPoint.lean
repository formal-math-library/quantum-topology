/-
The factor of Hitchin's operator, read at a critical point of a holomorphic section.
-/
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# The factor of Hitchin's operator at a critical point

In a frame of a line bundle over an open set of a vector space a section of its `k`-th power is a
function and its covariant derivative is `df + √-1 k f θ` (`Disproofs.frameCov`).  Let `t` be a
holomorphic section of the `k`-th power that does not vanish at `x₀` and has derivative zero there,
and let `A` be the value of a bivector `G` at `∇t ⊗ ∇t`, a section of the `2k`-th power.  The
curvature fixes the part of the derivative of `A` of type `(0, 1)` to second order:

`∇_{JY} A - √-1 ∇_Y A = 8πk t ∇_{J'Y} t` to first order at `x₀`,

where `J' = G Ω` is the variation of the complex structure to which `G` belongs.  So if the same
expression is `-c t ∇_{J'Y} t` with `c ≠ -8πk`, then `J'` is zero at `x₀`
(`Disproofs.variation_eq_zero_of_critical`).
-/

open Filter Asymptotics QuantumRep.SUn
open scoped Topology Real

noncomputable section

namespace Disproofs

/-- If `g` vanishes at `x₀` and is differentiable there, and `h` is continuous there, then
`x ↦ g x (h x)` has the derivative `v ↦ g' v (h x₀)`. -/
theorem hasFDerivAt_clm_apply_of_eq_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F →L[ℝ] G} {g' : E →L[ℝ] F →L[ℝ] G} {h : E → F} {x₀ : E} (hg : HasFDerivAt g g' x₀)
    (h0 : g x₀ = 0) (hh : ContinuousAt h x₀) :
    HasFDerivAt (fun x => g x (h x)) (g'.flip (h x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO] at hg ⊢
  have hg0 : (fun x => g x) =O[𝓝 x₀] fun x => x - x₀ := by
    have h1 := (hasFDerivAt_iff_isLittleO.2 hg).isBigO_sub
    simpa [h0] using h1
  have h1 : (fun x => g x (h x - h x₀)) =o[𝓝 x₀] fun x => x - x₀ := by
    have h2 : (fun x => h x - h x₀) =o[𝓝 x₀] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using hh.tendsto.sub_const (h x₀)
    refine IsBigO.trans_isLittleO (g := fun x => ‖g x‖ * ‖h x - h x₀‖)
      (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)) ?_
    · rw [one_mul, norm_mul, norm_norm, norm_norm]
      exact (g x).le_opNorm _
    · simpa using hg0.norm_norm.mul_isLittleO h2.norm_norm
  have h3 : (fun x => (g x - g x₀ - g' (x - x₀)) (h x₀)) =o[𝓝 x₀] fun x => x - x₀ := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound ‖h x₀‖ (Eventually.of_forall fun x => ?_)) hg
    rw [mul_comm]
    exact (g x - g x₀ - g' (x - x₀)).le_opNorm _
  refine (h1.add h3).congr_left fun x => ?_
  simp only [h0, map_sub, sub_apply, zero_apply, sub_zero, ContinuousLinearMap.flip_apply]
  abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the number `T` vanishes at `x₀` and `v` is continuous there, the derivative of `T • v` at
`x₀` is that of `T` times `v x₀`. -/
theorem hasFDerivAt_smul_of_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] {T : E → ℂ} {T' : E →L[ℝ] ℂ} {v : E → F} {x₀ : E} (hT : HasFDerivAt T T' x₀)
    (h0 : T x₀ = 0) (hv : ContinuousAt v x₀) :
    HasFDerivAt (fun x => T x • v x) (T'.smulRight (v x₀)) x₀ := by
  have h := hasFDerivAt_clm_apply_of_eq_zero
    (g := fun x => (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F) (T x)) (h := v)
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).hasFDerivAt.comp x₀ hT)
    (by simp [h0]) hv
  refine h.congr_fderiv ?_
  ext w
  simp

/-- The covariant derivative `df + √-1 k f θ` of a section of the `k`-th power of a line bundle, in
a frame with the connection form `√-1 θ`. -/
def frameCov (θ : E → E →L[ℝ] ℝ) (k : ℕ) (f : E → ℂ) (x : E) : E →L[ℝ] ℂ :=
  fderiv ℝ f x + (f x * (k * Complex.I)) • Complex.ofRealCLM.comp (θ x)

section Critical

variable {k : ℕ} {θ : E → E →L[ℝ] ℝ} {t : E → ℂ} {x₀ : E}

/-- In a frame with a continuously differentiable connection form the covariant derivative of a
twice differentiable section is continuously differentiable. -/
theorem contDiffAt_frameCov (hθ : ContDiffAt ℝ 1 θ x₀) (ht : ContDiffAt ℝ 2 t x₀) :
    ContDiffAt ℝ 1 (frameCov θ k t) x₀ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ t) x₀ := ht.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun x => t x * (k * Complex.I)) x₀ :=
    (ht.of_le (by norm_num)).mul contDiffAt_const
  have h3 : ContDiffAt ℝ 1 (fun x => Complex.ofRealCLM.comp (θ x)) x₀ :=
    contDiffAt_const.clm_comp hθ
  exact h1.add (h2.smul h3)

/-- At a zero of the covariant derivative its derivative is symmetric up to the curvature. -/
theorem fderiv_frameCov_sub (hθ : ContDiffAt ℝ 1 θ x₀) (ht : ContDiffAt ℝ 2 t x₀)
    (hcrit : frameCov θ k t x₀ = 0) (v w : E) :
    fderiv ℝ (frameCov θ k t) x₀ v w - fderiv ℝ (frameCov θ k t) x₀ w v =
      t x₀ * (k * Complex.I) * (fderiv ℝ θ x₀ v w - fderiv ℝ θ x₀ w v : ℝ) := by
  have hθd := (hθ.differentiableAt (by norm_num)).hasFDerivAt
  have htd := (ht.differentiableAt (by norm_num)).hasFDerivAt
  have ht2 : HasFDerivAt (fderiv ℝ t) (fderiv ℝ (fderiv ℝ t) x₀) x₀ :=
    ((ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := htd.mul_const (k * Complex.I)
  have h2 : HasFDerivAt (fun x => Complex.ofRealCLM.comp (θ x))
      ((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp (fderiv ℝ θ x₀)) x₀ :=
    (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp x₀ hθd
  have h := ht2.add (h1.smul h2)
  have hsymm := (ht.isSymmSndFDerivAt (by simp)).eq v w
  have hv := congrArg (fun f : E →L[ℝ] ℂ => f v) hcrit
  have hw := congrArg (fun f : E →L[ℝ] ℂ => f w) hcrit
  simp only [frameCov, add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
    Complex.ofRealCLM_apply, smul_eq_mul] at hv hw
  have e : ∀ v w, fderiv ℝ (frameCov θ k t) x₀ v w = fderiv ℝ (fderiv ℝ t) x₀ v w +
      (t x₀ * (k * Complex.I) * (fderiv ℝ θ x₀ v w : ℝ) +
        fderiv ℝ t x₀ v * (k * Complex.I) * (θ x₀ w : ℝ)) := fun v w => by
    have h' : fderiv ℝ (frameCov θ k t) x₀ = _ := HasFDerivAt.fderiv h
    rw [h']
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  rw [e, e, hsymm, eq_neg_of_add_eq_zero_left hv, eq_neg_of_add_eq_zero_left hw]
  push_cast
  ring

end Critical

/-- At a common zero of the functions `T i` the quadratic expression `∑ a i j T i T j` has a second
derivative, which involves only the first derivatives of the `T i`. -/
theorem hasFDerivAt_fderiv_quadratic {x₀ : E} {N : ℕ} {a : Fin N → Fin N → E → ℂ}
    {T : Fin N → E → ℂ} (ha : ∀ i j, ContDiffAt ℝ 1 (a i j) x₀) (hT : ∀ i, ContDiffAt ℝ 1 (T i) x₀)
    (h0 : ∀ i, T i x₀ = 0) :
    HasFDerivAt (fderiv ℝ fun x => ∑ i, ∑ j, a i j x * T i x * T j x)
      (∑ i, ∑ j, ((fderiv ℝ (T j) x₀).smulRight (a i j x₀ • fderiv ℝ (T i) x₀) +
        (fderiv ℝ (T i) x₀).smulRight (a i j x₀ • fderiv ℝ (T j) x₀))) x₀ := by
  have hev : ∀ {f : E → ℂ}, ContDiffAt ℝ 1 f x₀ → ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    fun hf => (hf.eventually (by norm_num)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ fun x => ∑ i, ∑ j, a i j x * T i x * T j x) =ᶠ[𝓝 x₀] fun x =>
      ∑ i, ∑ j, (T j x • (T i x • fderiv ℝ (a i j) x + a i j x • fderiv ℝ (T i) x) +
        T i x • (a i j x • fderiv ℝ (T j) x)) := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hev (ha i j),
      eventually_all.2 fun i => hev (hT i)] with x hax hTx
    refine (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_).fderiv
    refine (((hax i j).hasFDerivAt.mul (hTx i).hasFDerivAt).mul
      (hTx j).hasFDerivAt).congr_fderiv ?_
    ext v
    simp
    ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ h1
  refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
  have hc : ∀ {f : E → ℂ}, ContDiffAt ℝ 1 f x₀ → ContinuousAt (fderiv ℝ f) x₀ := fun hf =>
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hd : ∀ i, HasFDerivAt (T i) (fderiv ℝ (T i) x₀) x₀ := fun i =>
    ((hT i).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := hasFDerivAt_smul_of_eq_zero (hd j) (h0 j) (v := fun x =>
    T i x • fderiv ℝ (a i j) x + a i j x • fderiv ℝ (T i) x)
    (((hT i).continuousAt.smul (hc (ha i j))).add ((ha i j).continuousAt.smul (hc (hT i))))
  have h3 := hasFDerivAt_smul_of_eq_zero (hd i) (h0 i) (v := fun x => a i j x • fderiv ℝ (T j) x)
    ((ha i j).continuousAt.smul (hc (hT j)))
  refine (h2.add h3).congr_fderiv ?_
  ext v w
  simp [h0 i]

/-- For a non-degenerate form every complex covector is `Ω(·, Z₁) + √-1 Ω(·, Z₂)`. -/
theorem exists_eq_complexCovector [FiniteDimensional ℝ E] {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hnd : ∀ w, (∀ v, Ω v w = 0) → w = 0) (γ : E →L[ℝ] ℂ) :
    ∃ Z₁ Z₂ : E, γ = complexCovector Ω Z₁ + Complex.I • complexCovector Ω Z₂ := by
  let L : E →ₗ[ℝ] Module.Dual ℝ E := ContinuousLinearMap.coeLM ℝ ∘ₗ Ω.flip.toLinearMap
  have hL : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 <| (injective_iff_map_eq_zero L).2 fun w hw =>
        hnd w fun v => ?_
    exact congrArg (fun f : Module.Dual ℝ E => f v) hw
  obtain ⟨Z₁, h₁⟩ := hL (Complex.reLm ∘ₗ γ.toLinearMap)
  obtain ⟨Z₂, h₂⟩ := hL (Complex.imLm ∘ₗ γ.toLinearMap)
  refine ⟨Z₁, Z₂, ContinuousLinearMap.ext fun v => ?_⟩
  have e₁ : Ω v Z₁ = (γ v).re := congrArg (fun f : Module.Dual ℝ E => f v) h₁
  have e₂ : Ω v Z₂ = (γ v).im := congrArg (fun f : Module.Dual ℝ E => f v) h₂
  simp only [complexCovector, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, e₁, e₂, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [mul_comm, Complex.re_add_im]

/-- The coefficients of a decomposition of a bivector give its value on any two covectors. -/
theorem sum_eq_of_isBivectorDecomposition [FiniteDimensional ℝ E] {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hnd : ∀ w, (∀ v, Ω v w = 0) → w = 0) {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)} {N : ℕ}
    {a : Fin N → Fin N → ℂ} {X : Fin N → E}
    (h : IsBivectorDecomposition G (complexCovector Ω) (fun v w => Ω v w) a X)
    (α γ : E →L[ℝ] ℂ) : ∑ i, ∑ j, a i j * α (X i) * γ (X j) = G α γ := by
  obtain ⟨Z₁, Z₂, rfl⟩ := exists_eq_complexCovector hnd γ
  rw [map_add, map_smul, h α Z₁, h α Z₂, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [complexCovector, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  ring

/-- **The factor of Hitchin's operator at a critical point.**  Let `t` be a holomorphic section of
the `k`-th power with `t ≠ 0` and `∇t = 0` at `x₀`, and `A = G(∇t, ∇t)` for the bivector `G` of a
variation `J'` of the complex structure.  If `∇_{JY} A - √-1 ∇_Y A = -c t ∇_{J'Y} t` near `x₀` and
`c` is not `-8πk`, then `J'` vanishes at `x₀`. -/
theorem variation_eq_zero_of_critical [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≠ 0)
    {θ : E → E →L[ℝ] ℝ} {t A : E → ℂ} {x₀ : E} (hθ : ContDiffAt ℝ 1 θ x₀)
    (ht : ContDiffAt ℝ 2 t x₀) (ht0 : t x₀ ≠ 0) (hcrit : frameCov θ k t x₀ = 0)
    {J J' : E → E → E} (hJ : ∀ Y, ContinuousAt (fun x => J x Y) x₀)
    (hJ' : ∀ Y, ContinuousAt (fun x => J' x Y) x₀)
    (hol : ∀ᶠ x in 𝓝 x₀, ∀ Y, frameCov θ k t x (J x Y) = Complex.I * frameCov θ k t x Y)
    {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hΩ : ∀ v w, fderiv ℝ θ x₀ v w - fderiv ℝ θ x₀ w v = -(2 * π) * Ω v w)
    (hnd : ∀ v, (∀ w, Ω v w = 0) → v = 0) (hJJ : ∀ v, J x₀ (J x₀ v) = -v)
    (hΩJ : ∀ v w, Ω (J x₀ v) (J x₀ w) = Ω v w) {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}
    (hG : IsContractedBivector (J x₀) (J' x₀) (complexCovector Ω) G) {N : ℕ}
    {a : Fin N → Fin N → E → ℂ} {X : Fin N → E → E} (ha : ∀ i j, ContDiffAt ℝ 1 (a i j) x₀)
    (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀)
    (hdec : IsBivectorDecomposition G (complexCovector Ω) (fun v w => Ω v w)
      (fun i j => a i j x₀) fun i => X i x₀)
    (hA : ∀ᶠ x in 𝓝 x₀, A x =
      ∑ i, ∑ j, a i j x * frameCov θ k t x (X i x) * frameCov θ k t x (X j x))
    {c : ℂ} (hc : c ≠ -(8 * π * k))
    (heq : ∀ᶠ x in 𝓝 x₀, ∀ Y, frameCov θ (2 * k) A x (J x Y) -
      Complex.I * frameCov θ (2 * k) A x Y = -(c * t x * frameCov θ k t x (J' x Y))) (Y : E) :
    J' x₀ Y = 0 := by
  have hβ := contDiffAt_frameCov (k := k) hθ ht
  have hB := (hβ.differentiableAt (by norm_num)).hasFDerivAt
  set β := frameCov θ k t with hβdef
  set B := fderiv ℝ β x₀ with hBdef
  have hskew : ∀ v w, Ω v w = -Ω w v := fun v w => by
    have h1 := hΩ v w
    have h2 := hΩ w v
    have h3 : (2 * π) * (Ω v w + Ω w v) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    linarith
  have hnd' : ∀ w, (∀ v, Ω v w = 0) → w = 0 := fun w hw => hnd w fun v => by
    rw [hskew, hw, neg_zero]
  -- the second derivative is complex linear and symmetric up to the curvature
  have hBJ : ∀ v Y, B v (J x₀ Y) = Complex.I * B v Y := fun v Y => by
    have h1 := hasFDerivAt_clm_apply_of_eq_zero hB hcrit (hJ Y)
    have h2 : HasFDerivAt (fun x => Complex.I * β x Y) (Complex.I • B.flip Y) x₀ :=
      (((ContinuousLinearMap.apply ℝ ℂ Y).hasFDerivAt.comp x₀ hB).const_mul
        Complex.I).congr_fderiv (by ext; simp)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hol.mono fun x hx => hx Y))
    simpa using congrArg (fun f : E →L[ℝ] ℂ => f v) h3
  have hBs : ∀ v w, B v w = B w v - t x₀ * (k * Complex.I) * (2 * π * Ω v w : ℝ) := fun v w => by
    have h1 := fderiv_frameCov_sub hθ ht hcrit v w
    rw [hΩ, ← hβdef, ← hBdef, sub_eq_iff_eq_add] at h1
    rw [h1]
    push_cast
    ring
  -- the derivative of the equation
  have hT : ∀ i, ContDiffAt ℝ 1 (fun x => β x (X i x)) x₀ := fun i => hβ.clm_apply (hX i)
  have hT0 : ∀ i, β x₀ (X i x₀) = 0 := fun i => by rw [hcrit]; rfl
  have hTd : ∀ i v, fderiv ℝ (fun x => β x (X i x)) x₀ v = B v (X i x₀) := fun i v => by
    rw [(hasFDerivAt_clm_apply_of_eq_zero hB hcrit (hX i).continuousAt).fderiv]
    rfl
  set S : E → ℂ := fun x => ∑ i, ∑ j, a i j x * β x (X i x) * β x (X j x) with hS
  have hAS : A =ᶠ[𝓝 x₀] S := hA
  have hH := (hasFDerivAt_fderiv_quadratic ha hT hT0).congr_of_eventuallyEq hAS.fderiv
  set H := ∑ i, ∑ j, ((fderiv ℝ (fun x => β x (X j x)) x₀).smulRight
      (a i j x₀ • fderiv ℝ (fun x => β x (X i x)) x₀) +
    (fderiv ℝ (fun x => β x (X i x)) x₀).smulRight
      (a i j x₀ • fderiv ℝ (fun x => β x (X j x)) x₀)) with hHdef
  have hHG : ∀ v w, H v w = 2 * G (B v) (B w) := fun v w => by
    have e1 := sum_eq_of_isBivectorDecomposition hnd' hdec (B v) (B w)
    have e2 := sum_eq_of_isBivectorDecomposition hnd' hdec (B w) (B v)
    rw [two_mul]
    nth_rewrite 2 [hG.symm]
    rw [← e1, ← e2, ← Finset.sum_add_distrib, hHdef]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hTd,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hA0 : A x₀ = 0 := by
    rw [hA.self_of_nhds]
    simp [hcrit]
  have hdA : HasFDerivAt A (0 : E →L[ℝ] ℂ) x₀ := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hAS
    have h1 : ∀ i, HasFDerivAt (fun x => β x (X i x)) (fderiv ℝ (fun x => β x (X i x)) x₀) x₀ :=
      fun i => ((hT i).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : ∀ i j, HasFDerivAt (a i j) (fderiv ℝ (a i j) x₀) x₀ :=
      fun i j => ((ha i j).differentiableAt (by norm_num)).hasFDerivAt
    refine (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      ((h2 i j).mul (h1 i)).mul (h1 j)).congr_fderiv ?_
    ext v
    simp [hT0]
  have hC0 : frameCov θ (2 * k) A x₀ = 0 := by
    rw [frameCov, hdA.fderiv, hA0]
    ext
    simp
  have hC : HasFDerivAt (frameCov θ (2 * k) A) H x₀ := by
    have h1 : HasFDerivAt (fun x => A x * ((2 * k : ℕ) * Complex.I)) (0 : E →L[ℝ] ℂ) x₀ :=
      (hdA.mul_const _).congr_fderiv (by ext; simp)
    have h2 := hasFDerivAt_smul_of_eq_zero h1 (by rw [hA0, zero_mul])
      (v := fun x => Complex.ofRealCLM.comp (θ x))
      (continuousAt_const.clm_comp hθ.continuousAt)
    exact (hH.add h2).congr_fderiv (by ext; simp)
  have key : ∀ v, H v (J x₀ Y) - Complex.I * H v Y = -(c * t x₀ * B v (J' x₀ Y)) := fun v => by
    have h1 := (hasFDerivAt_clm_apply_of_eq_zero hC hC0 (hJ Y)).sub
      (((ContinuousLinearMap.apply ℝ ℂ Y).hasFDerivAt.comp x₀ hC).const_mul Complex.I)
    have h2 := ((hasFDerivAt_clm_apply_of_eq_zero hB hcrit (hJ' Y)).mul
      ((ht.differentiableAt (by norm_num)).hasFDerivAt.const_mul c)).neg
    have h3 := h1.unique (h2.congr_of_eventuallyEq (heq.mono fun x hx => by
      have := hx Y
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Function.comp_apply,
        ContinuousLinearMap.apply_apply] at this ⊢
      rw [this]
      ring))
    have h4 := congrArg (fun f : E →L[ℝ] ℂ => f v) h3
    simp only [hcrit, zero_apply, zero_mul, zero_add, sub_apply, neg_apply, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul] at h4
    rw [h4]
  -- the curvature gives the part of type `(0, 1)`
  have hα : ∀ v, B v (J' x₀ Y) = 0 := fun v => by
    have hcY : G (B v) (complexCovector Ω Y) = B v (J' x₀ Y) := by
      rw [hG.contract, hBJ, ← mul_assoc, Complex.I_mul_I]
      ring
    have hcJY : G (B v) (complexCovector Ω (J x₀ Y)) = -Complex.I * B v (J' x₀ Y) := by
      have h1 := hG.vanish (complexCovector Ω Y - Complex.I • complexCovector Ω (J x₀ Y)) (B v)
        fun X => by
          have h2 : Ω (J x₀ X) Y = -Ω X (J x₀ Y) := by
            rw [← hΩJ (J x₀ X) Y, hJJ, map_neg, neg_apply]
          simp only [complexCovector, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.flip_apply, Complex.ofRealCLM_apply, smul_eq_mul, h2, hΩJ]
          push_cast
          linear_combination (-(Ω X (J x₀ Y) : ℂ)) * Complex.I_mul_I
      rw [hG.symm, map_sub, map_smul, hcY, smul_eq_mul, sub_eq_zero] at h1
      rw [h1, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hγ : B (J x₀ Y) - Complex.I • B Y = (t x₀ * (k * Complex.I) * (2 * π)) •
        (complexCovector Ω (J x₀ Y) - Complex.I • complexCovector Ω Y) := by
      ext w
      simp only [complexCovector, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      rw [hBs (J x₀ Y) w, hBs Y w, hBJ, hskew (J x₀ Y) w, hskew Y w]
      push_cast
      ring
    have h1 : H v (J x₀ Y) - Complex.I * H v Y = 2 * G (B v) (B (J x₀ Y) - Complex.I • B Y) := by
      rw [hHG, hHG, map_sub, map_smul, smul_eq_mul]
      ring
    have h2 := key v
    rw [h1, hγ, map_smul, map_sub, map_smul, hcY, hcJY, smul_eq_mul, smul_eq_mul] at h2
    have h3 : (c + 8 * π * k) * t x₀ * B v (J' x₀ Y) = 0 := by
      linear_combination h2 + 8 * π * k * t x₀ * B v (J' x₀ Y) * Complex.I_mul_I
    refine (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (fun h => hc ?_) ht0)
    exact eq_neg_of_add_eq_zero_left h
  refine hnd _ fun Z => ?_
  have hW : ∀ Z, B (J' x₀ Y) Z = -(t x₀ * (k * Complex.I) * (2 * π * Ω (J' x₀ Y) Z : ℝ)) :=
    fun Z => by rw [hBs, hα, zero_sub]
  have h1 := hBJ (J' x₀ Y) Z
  rw [hW, hW] at h1
  have h2 : (Ω (J' x₀ Y) (J x₀ Z) : ℂ) = Complex.I * Ω (J' x₀ Y) Z := by
    have h3 : t x₀ * (k * Complex.I) * (2 * π) ≠ 0 := by
      simp [ht0, hk, Real.pi_ne_zero]
    refine mul_left_cancel₀ h3 ?_
    push_cast at h1
    linear_combination -h1
  simpa using (congrArg Complex.im h2).symm


end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
