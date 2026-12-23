/-
Tests for densities on a manifold.
-/
import Canon.Geometry.Manifold.ChernSimons.WKB.SmoothDensity
import Canon.Lemmas.ComplementaryLemmas.WKB.HalfDensity

noncomputable section

namespace SmoothDensitySanity

open Bundle Bundle.FrameBundle Set MulOpposite Manifold
open scoped Manifold ContDiff

section Frames

open PrincipalBundle

/-- The frame bundle of the trivial `ℝⁿ`-bundle over a point. -/
def pointFrames (n : ℕ) : PrincipalBundle (GL (Fin n) ℝ) Unit :=
  Bundle.frameBundle (Fin n → ℝ) (Bundle.Trivial Unit (Fin n → ℝ)) (by simp)

/-- Test (`r = 1`): the Lebesgue density `|det|`, read in a trivialization of the frame bundle
of `ℝⁿ`, is a 1-density: it scales by the Jacobian `|det g|`. -/
theorem lebesgue_mem_densities_one (n : ℕ) :
    ∃ (e : Trivialization (GL (Fin n) ℝ) (pointFrames n).proj) (f : C((pointFrames n).E, ℂ)),
      f ∈ (pointFrames n).densities 1 ∧
        ∀ p, f p = ((|((e p).2 : Matrix (Fin n) (Fin n) ℝ).det| : ℝ) : ℂ) := by
  obtain ⟨e, he, hsmul⟩ := (pointFrames n).exists_trivialization ()
  have hsrc : ∀ p, p ∈ e.source := fun p ↦ e.mem_source.2 he
  have hc : Continuous e := (continuousOn_univ (α := (pointFrames n).E)
    (β := Unit × GL (Fin n) ℝ)).1
      (e.toOpenPartialHomeomorph.continuousOn.mono fun p _ ↦ hsrc p)
  refine ⟨e, ⟨fun p ↦ ((|((e p).2 : Matrix (Fin n) (Fin n) ℝ).det| : ℝ) : ℂ), ?_⟩, ?_,
    fun p ↦ rfl⟩
  · exact Complex.continuous_ofReal.comp (continuous_abs.comp
      (Continuous.matrix_det (Units.continuous_val.comp (continuous_snd.comp hc))))
  · rw [mem_densities]
    intro g p
    simp only [ContinuousMap.coe_mk, hsmul p (hsrc p) g, Units.val_mul, Matrix.det_mul, abs_mul,
      Real.rpow_one, Complex.ofReal_mul]
    ring

/-- Non-instance: for `n ≥ 1` and `r > 0` the constant `1` on the frames of `ℝⁿ` is not an
`r`-density (it does not scale under `g = 2·1`). -/
theorem one_not_mem_densities (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (1 : C((pointFrames (m + 1)).E, ℂ)) ∉ (pointFrames (m + 1)).densities r := by
  intro h
  rw [mem_densities] at h
  obtain ⟨e, -, -⟩ := (pointFrames (m + 1)).exists_trivialization ()
  let g : GL (Fin (m + 1)) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun _ ↦ (2 : ℝ)) (by simp [Matrix.det_diagonal])
  have h1 := h g (e.toOpenPartialHomeomorph.symm ((), 1))
  simp only [ContinuousMap.one_apply, mul_one] at h1
  have hdet : |(g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det| = 2 ^ (m + 1) := by
    simp [g, Matrix.det_diagonal]
  have h2 : (1 : ℝ) < |(g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det| ^ r :=
    Real.one_lt_rpow (hdet ▸ one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)) hr
  exact h2.ne (by exact_mod_cast h1)

/-- Characterisation: the product of two half-densities is a density (`1/2 + 1/2 = 1`), which is
why half-densities are the amplitudes of wave functions. -/
theorem mul_mem_densities_one {B : Type*} [TopologicalSpace B] {n : ℕ}
    (P : PrincipalBundle (GL (Fin n) ℝ) B) {f f' : C(P.E, ℂ)} (hf : f ∈ P.halfDensities)
    (hf' : f' ∈ P.halfDensities) : f * f' ∈ P.densities 1 := by
  simp only [halfDensities, mem_densities] at hf hf'
  rw [mem_densities]
  intro g p
  have key : |(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) *
      |(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) =
      |(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 : ℝ) := by
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num)]; norm_num
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hf g p, hf' g p, ← key]
  push_cast; ring

end Frames

section General

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (h : Module.finrank ℝ E' = n)

open scoped Classical in
/-- The coordinate frame is the point `(x, 1)` of the local trivialization of the frame bundle of
`TM` over the chart at `x₀`: `coordFrame x₀ x = (triv (trivializationAt x₀)).symm (x, 1)`.
Catalogue: qt-def-density-bundle-half-density. -/
theorem coordFrame_eq_triv_symm (x₀ x : M)
    (hx : x ∈ (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet) :
    letI := totalSpaceTopology (modelEquiv E' h) (TangentSpace I : M → Type _)
    (triv (modelEquiv E' h) (TangentSpace I : M → Type _)
      (trivializationAt E' (TangentSpace I : M → Type _) x₀)).toOpenPartialHomeomorph.symm
        (x, 1) = ⟨x, coordFrame I h x₀ x⟩ := by
  change (⟨x, if hb : x ∈ _ then _ else _⟩ : TotalSpace (GL (Fin n) ℝ) _) = _
  rw [dif_pos hx, coordFrame, dif_pos hx, map_one]
  rfl

end General

section ModelSpace

open ComplementaryLemmas.HalfDensity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {n : ℕ} (h : Module.finrank ℝ E' = n)

/-- Example: `|du|^{1/2}` is a smooth half-density and not zero.
See more: gukov-a-polynomial, footnote 13, pdf p. 24 (printed p. 23).
Catalogue: qt-def-density-bundle-half-density. -/
theorem detHalf_isSmoothDensity :
    IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) (detHalf h) ∧ detHalf h ≠ 0 := by
  refine ⟨(isSmoothDensity_iff_coordFrame 𝓘(ℝ, E') h _ _ (detHalf_mem h)).mpr fun x₀ => ?_, ?_⟩
  · exact (contMDiffOn_const (c := (1 : ℂ))).congr fun x _ => detHalf_coordFrame h x₀ x
  · intro h0
    have := detHalf_coordFrame h 0 0
    rw [h0] at this
    exact zero_ne_one this

/-- Characterisation: the smooth half-densities on a vector space are the products `φ |du|^{1/2}`
with smooth functions `φ`. Sums and multiples correspond to each other
(`smoothHalfDensitiesEquiv_add`, `smoothHalfDensitiesEquiv_smul`).
See more: gukov-a-polynomial, footnote 13, pdf p. 24 (printed p. 23).
Catalogue: qt-def-density-bundle-half-density. -/
def smoothHalfDensitiesEquiv :
    {f : C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ) //
      IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) f} ≃ {φ : E' → ℂ // ContDiff ℝ ∞ φ} where
  toFun f := ⟨fun x => f.1 ⟨x, coordFrame 𝓘(ℝ, E') h 0 x⟩, by
    have h0 := (isSmoothDensity_iff_coordFrame 𝓘(ℝ, E') h _ _ f.2.1).mp f.2 0
    exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp h0)⟩
  invFun φ := ⟨liftHalf h φ.1 φ.2.continuous, liftHalf_isSmoothDensity h φ.1 φ.2⟩
  left_inv f := by
    refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    obtain ⟨x, ψ⟩ := p
    change f.1 ⟨x, coordFrame 𝓘(ℝ, E') h 0 x⟩ * detHalf h ⟨x, ψ⟩ = f.1 ⟨x, ψ⟩
    rw [apply_eq_abs_det_rpow_mul 𝓘(ℝ, E') h (1 / 2) f.2.1 0 x (mem_univ x) ψ, mul_comm]
    congr 1
    change ((|(((pretrivialization (modelEquiv E' h) _ ⟨x, ψ⟩).2 : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ) = _
    rw [pretriv_apply (modelEquiv E' h) _ _ (mem_univ x)]
  right_inv φ := by
    refine Subtype.ext (funext fun x => ?_)
    change φ.1 x * detHalf h _ = φ.1 x
    rw [detHalf_coordFrame, mul_one]

/-- The half-density of a sum of functions is the sum of the half-densities.
Catalogue: qt-def-density-bundle-half-density. -/
theorem smoothHalfDensitiesEquiv_add
    (f g : {f : C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ) //
      IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) f})
    (hfg : IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) (f.1 + g.1)) :
    (smoothHalfDensitiesEquiv h ⟨f.1 + g.1, hfg⟩).1 =
      (smoothHalfDensitiesEquiv h f).1 + (smoothHalfDensitiesEquiv h g).1 :=
  rfl

/-- The half-density of a multiple of a function is the multiple of the half-density.
Catalogue: qt-def-density-bundle-half-density. -/
theorem smoothHalfDensitiesEquiv_smul (c : ℂ)
    (f : {f : C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ) //
      IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) f}) (hcf : IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) (c • f.1)) :
    (smoothHalfDensitiesEquiv h ⟨c • f.1, hcf⟩).1 = c • (smoothHalfDensitiesEquiv h f).1 :=
  rfl

end ModelSpace

section Line

open ComplementaryLemmas.HalfDensity

/-- `finrank ℝ ℝ = 1`.
Catalogue: qt-def-density-bundle-half-density. -/
theorem finrank_real : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ

/-- The half-density `|x| |dx|^{1/2}` of the line.
Catalogue: qt-def-density-bundle-half-density. -/
def absHalf : C((Bundle.frameBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) finrank_real).E, ℂ) where
  toFun p := ((|p.proj| : ℝ) : ℂ) * detHalf finrank_real p
  continuous_toFun := by
    refine (Complex.continuous_ofReal.comp ?_).mul (detHalf finrank_real).continuous
    exact (continuous_fst.comp (continuous_pretriv₀ finrank_real)).abs

/-- `absHalf` is a continuous half-density: it lies in `PrincipalBundle.halfDensities`.
Catalogue: qt-def-density-bundle-half-density. -/
theorem absHalf_mem :
    absHalf ∈
      (Bundle.frameBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) finrank_real).halfDensities := by
  intro g p
  change ((|p.proj| : ℝ) : ℂ) * detHalf finrank_real (op g • p) = _ * (((|p.proj| : ℝ) : ℂ) * _)
  rw [detHalf_mem finrank_real g p, mul_left_comm]

/-- Along the coordinate frame, `absHalf` is `|x|`.
Catalogue: qt-def-density-bundle-half-density. -/
theorem absHalf_coordFrame (x : ℝ) :
    absHalf ⟨x, coordFrame 𝓘(ℝ, ℝ) finrank_real 0 x⟩ = ((|x| : ℝ) : ℂ) := by
  change ((|x| : ℝ) : ℂ) * detHalf finrank_real _ = _
  rw [detHalf_coordFrame, mul_one]

/-- Non-instance: the half-density `|x| |dx|^{1/2}` is continuous and not smooth.
See more: gukov-a-polynomial, footnote 13, pdf p. 24 (printed p. 23).
Catalogue: qt-def-density-bundle-half-density. -/
theorem absHalf_not_isSmoothDensity : ¬ IsSmoothDensity 𝓘(ℝ, ℝ) finrank_real (1 / 2) absHalf := by
  intro hs
  have h0 := ((isSmoothDensity_iff_coordFrame 𝓘(ℝ, ℝ) finrank_real _ _ absHalf_mem).mp hs 0)
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun x : ℝ => ((|x| : ℝ) : ℂ) := by
    rw [← contMDiffOn_univ]
    exact h0.congr fun x _ => (absHalf_coordFrame x).symm
  have h2 : DifferentiableAt ℝ (fun x : ℝ => ((|x| : ℝ) : ℂ)) 0 :=
    ((contMDiff_iff_contDiff.mp h1).differentiable (by simp)).differentiableAt
  have h3 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have := Complex.reCLM.differentiableAt.comp (0 : ℝ) h2
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero h3

/-- Example: `|dx|^{1/2}` is invariant under translations. -/
theorem isInvariantDensity_translation :
    IsInvariantDensity (detHalf finrank_real) fun _ : ℝ => (1 : ℝ) :=
  (isInvariantDensity_line_iff (φ := fun _ => 1) (differentiable_const 1)
    (fun _ => (one_mul _).symm) contDiff_const fun _ => one_ne_zero).2 fun x => by simp

/-- Non-instance: `|dx|^{1/2}` is not invariant under `e^x d/dx`, which stretches the line. The
half-density `e^{-x/2} |dx|^{1/2}` is. -/
theorem isInvariantDensity_exp :
    ¬ IsInvariantDensity (detHalf finrank_real) Real.exp ∧
      IsInvariantDensity (liftHalf finrank_real (fun x => (Real.exp (-(1 / 2) * x) : ℂ))
        (by fun_prop)) Real.exp := by
  constructor
  · intro h
    have h1 := (isInvariantDensity_line_iff (φ := fun _ => 1) (differentiable_const 1)
      (fun _ => (one_mul _).symm) Real.contDiff_exp Real.exp_ne_zero).1 h 0
    simp at h1
  · refine (isInvariantDensity_line_iff (φ := fun x => (Real.exp (-(1 / 2) * x) : ℂ)) ?_
      (fun _ => rfl) Real.contDiff_exp Real.exp_ne_zero).2 fun x => ?_
    · fun_prop
    · have h1 : HasDerivAt (fun x : ℝ => (Real.exp (-(1 / 2) * x) : ℂ)) _ x :=
        ((hasDerivAt_id x).const_mul (-(1 / 2))).exp.ofReal_comp
      rw [h1.deriv, Real.deriv_exp]
      push_cast
      simp
      ring

end Line

end SmoothDensitySanity
