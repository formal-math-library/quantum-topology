import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Smooth paths in a set with a local equation, and the functions that vanish on it

For a local equation `F` of a set `M` at one of its points `x`, every vector killed by the
derivative of `F` at `x` is the velocity of a path through `x` that is smooth on an open interval
and stays in `M`, as for every local defining submersion
(`Canon.Lemmas.Bordism.Higher.DefiningSubmersion`).  Hence the tangent space of
`Canon.Bordism.Higher.TangentSpace` is the set of velocities of the smooth paths in `M`, and it
is the set of vectors on which the derivatives of all smooth functions that vanish on `M` near
`x` vanish.
-/

open scoped ContDiff Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every vector killed by the derivative at `x` of a local equation of `M` at the point `x` of
`M` is the velocity at time `0` of a path that is smooth on an open interval around `0`, stays
in `M` on this interval and passes through `x` at time `0`. -/
theorem IsLocalEquation.exists_smooth_curve [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) {v : E}
    (hv : fderiv ℝ F x v = 0) :
    ∃ ε > 0, ∃ γ : ℝ → E, ContDiffOn ℝ ∞ γ (Set.Ioo (-ε) ε) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧ γ 0 = x ∧ HasDerivAt γ v 0 :=
  hF.isLocalDefiningSubmersion.exists_smooth_curve hx hv

/-- The tangent vectors at a point `x` of `M` with a local equation are exactly the velocities at
time `0` of the paths that are smooth on an open interval around `0`, stay in `M` on it and pass
through `x` at time `0`. -/
theorem mem_tangentSpace_iff_exists_smooth_curve [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∃ ε > 0, ∃ p : ℝ → E, ContDiffOn ℝ ∞ p (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, p t ∈ M) ∧ p 0 = x ∧ deriv p 0 = v :=
  mem_tangentSpace_iff_exists_smooth_curve_of_isLocalDefiningSubmersion
    hF.isLocalDefiningSubmersion hx v

/-- The tangent vectors at a point `x` of `M` with a local equation are exactly the vectors on
which the derivative at `x` of every smooth function that vanishes on `M` near `x` vanishes. -/
theorem mem_tangentSpace_iff_forall_fderiv_eq_zero [CompleteSpace E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) (v : E) :
    v ∈ tangentSpace M x ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → (∀ᶠ y in 𝓝 x, y ∈ M → f y = 0) → fderiv ℝ f x v = 0 := by
  constructor
  · intro hv f hf hfM
    rw [tangentSpace_eq_ker hF hx] at hv
    obtain ⟨γ, hγ, h0, hγM⟩ := hF.exists_curve hx (by simpa using hv)
    have hcont : Filter.Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hγ.continuousAt.tendsto
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = 0 := by
      filter_upwards [hcont.eventually hfM, hγM] with t h1 h2 using h1 h2
    have hd : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by
      rw [h0]
      exact (hf.differentiable (by simp) x).hasFDerivAt
    have h1 : HasDerivAt (f ∘ γ) (fderiv ℝ f x v) 0 := hd.comp_hasDerivAt 0 hγ
    have h2 : HasDerivAt (f ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    exact h1.unique h2
  · intro h
    rw [tangentSpace_eq_ker hF hx, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    obtain ⟨hsm, -, U, hU, hxU, hMU⟩ := hF
    funext i
    have hi : fderiv ℝ (fun e => F e i) x v = 0 := by
      refine h (fun e => F e i) ((contDiff_pi.1 hsm) i) ?_
      filter_upwards [hU.mem_nhds hxU] with y hyU hyM
      have : y ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hyM, hyU⟩
      exact congrFun this.1 i
    rw [fderiv_apply (hsm.differentiable (by simp) x) i] at hi
    exact hi

end HigherBord
