import Canon.Geometry.Manifold.VectorBundle.SecondFundamentalForm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open Manifold Set Complex
open scoped ContDiff

namespace Manifold

private lemma differentiableAt_of_mdifferentiableAt_sff {σ : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z}
    {x : ℂ} (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun z => (⟨z, σ z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) x) :
    DifferentiableAt (F := ℂ) ℝ σ x := by
  have h' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => σ z) x :=
    ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := 1)).mdifferentiableAt
      (by norm_num)).comp x h
  exact mdifferentiableAt_iff_differentiableAt.mp h'

private lemma mvfderiv_eq_fderiv_sff (g : ℂ → ℝ) (x : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) g x = fderiv ℝ g x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

/-- The flat connection `∇_v Y = DY(v)` on `Tℂ`, the Levi-Civita connection of the standard
metric of `ℂ = ℝ²`. -/
noncomputable def sffFlatCov :
    CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) where
  toFun Y x := fderiv (F := ℂ) ℝ Y x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => fderiv_add (differentiableAt_of_mdifferentiableAt_sff hσ)
        (differentiableAt_of_mdifferentiableAt_sff hσ')
      leibniz := fun {σ g x} hσ hg _ => by
        rw [mvfderiv_eq_fderiv_sff]
        exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (differentiableAt_of_mdifferentiableAt_sff hσ) }

/-- The connection `∇_a σ = Dσ(a) + i·σ·a` on `Tℂ`: the flat one plus the constant
`End(Tℂ)`-valued one-form `σ ↦ (a ↦ i σ a)`. -/
noncomputable def sffTwistCov :
    CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) :=
  sffFlatCov.addOneForm fun _ => (ContinuousLinearMap.mul ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ I)

/-- The unit circle `t ↦ cos t + i sin t` in `ℂ = ℝ²`. -/
noncomputable def sffCircle (t : ℝ) : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * I

/-- The field constant in the chart of `ℂ` is constant. -/
private lemma extend_eq_const_sff (y b : ℂ) :
    (FiberBundle.extend ℂ (x := y) (b : TangentSpace 𝓘(ℝ, ℂ) y) :
      Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) = fun _ => b := by
  funext z
  have hz : z ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
  have key := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) y).symm_apply_apply_mk hz
    (b : TangentSpace 𝓘(ℝ, ℂ) z)
  rw [trivializationAt_model_space_apply] at key
  simp only [FiberBundle.extend, trivializationAt_model_space_apply]
  exact key

private lemma christoffel_apply_sff
    (cov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)) (y a b : ℂ) :
    cov.christoffel y a b = ∑ i, (Module.finBasis ℝ ℂ).coord i b •
      (cov (FiberBundle.extend ℂ (x := y) ((Module.finBasis ℝ ℂ) i : TangentSpace 𝓘(ℝ, ℂ) y))
        y a : ℂ) := by
  unfold CovariantDerivative.christoffel
  rw [_root_.sum_apply, _root_.sum_apply]
  rfl

private lemma flat_extend_sff (y b a : ℂ) :
    (sffFlatCov (FiberBundle.extend ℂ (x := y) (b : TangentSpace 𝓘(ℝ, ℂ) y)) y a : ℂ) = 0 := by
  rw [extend_eq_const_sff]
  change fderiv ℝ (fun _ : ℂ => b) y a = 0
  rw [fderiv_const_apply, zero_apply]

private lemma twist_extend_sff (y b a : ℂ) :
    (sffTwistCov (FiberBundle.extend ℂ (x := y) (b : TangentSpace 𝓘(ℝ, ℂ) y)) y a : ℂ) =
      I * b * a := by
  rw [extend_eq_const_sff]
  change fderiv ℝ (fun _ : ℂ => b) y a +
    ((ContinuousLinearMap.mul ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ I) b) a = _
  rw [fderiv_const_apply, zero_apply, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply']

private lemma christoffel_flat_sff (y : ℂ) : sffFlatCov.christoffel y = 0 := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  rw [christoffel_apply_sff]
  refine (Finset.sum_eq_zero fun i _ => ?_).trans rfl
  rw [flat_extend_sff, smul_zero]
  exact rfl

private lemma christoffel_twist_sff (y a b : ℂ) : sffTwistCov.christoffel y a b = I * b * a := by
  rw [christoffel_apply_sff]
  simp only [twist_extend_sff]
  calc ∑ i, (Module.finBasis ℝ ℂ).coord i b • (I * (Module.finBasis ℝ ℂ) i * a)
      = I * (∑ i, (Module.finBasis ℝ ℂ).repr b i • (Module.finBasis ℝ ℂ) i) * a := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Module.Basis.coord_apply, Complex.real_smul, Complex.real_smul]
        ring
    _ = I * b * a := by rw [(Module.finBasis ℝ ℂ).sum_repr b]

private lemma hess_curve_sff {g g' : ℝ → ℂ} {g'' : ℂ} {t : ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' g'' t) : fderiv ℝ (fderiv ℝ g) t 1 1 = g'' := by
  have h1 : fderiv ℝ g = ⇑(ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1) ∘ g' := by
    funext s
    rw [(hg s).hasFDerivAt.fderiv, Function.comp_apply]
    ext
    simp
  rw [h1, ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1).hasFDerivAt.comp t hg'.hasFDerivAt).fderiv]
  simp

open Bundle in
set_option backward.isDefEq.respectTransparency false in
private lemma inner_tangent_sff (z : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    inner ℝ v w = @inner ℝ ℂ _ v w := rfl

open Bundle in
/-- For a curve `g : ℝ → ℂ`, `II_t(u, v)` is the vector `D²g(u, v) + Γ(Dg u, Dg v)` whenever
that vector is normal. -/
private lemma sff_curve_of_mem (cov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ
    (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)) (g : ℝ → ℂ) (t u v : ℝ) (w : ℂ)
    (hw : w = fderiv ℝ (fderiv ℝ g) t u v +
      cov.christoffel (g t) (fderiv ℝ g t u) (fderiv ℝ g t v))
    (hmem : (w : TangentSpace 𝓘(ℝ, ℂ) (g t)) ∈ normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t) :
    ((submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) cov g t u v :
      TangentSpace 𝓘(ℝ, ℂ) (g t)) : ℂ) = w := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (g t)) :=
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  have : CompleteSpace (TangentSpace 𝓘(ℝ, ℂ) (g t)) := FiniteDimensional.complete ℝ _
  have : (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t).HasOrthogonalProjection := by
    unfold normalSpace Bundle.orthogonalComplement; infer_instance
  have key : submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) cov g t u v =
      (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t).orthogonalProjectionOnto
        ((⟨w, hmem⟩ : normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t) : TangentSpace 𝓘(ℝ, ℂ) (g t)) := by
    subst hw
    simp only [submanifoldSecondFundamentalForm, writtenInExtChartAt_model_space,
      modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, mfderiv_eq_fderiv]
    rfl
  rw [key, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private lemma hasDerivAt_sffCircle (s : ℝ) :
    HasDerivAt sffCircle (((-Real.sin s : ℝ) : ℂ) + (Real.cos s : ℂ) * I) s :=
  ((Real.hasDerivAt_cos s).ofReal_comp).add ((Real.hasDerivAt_sin s).ofReal_comp.mul_const I)

private lemma hasDerivAt_sffCircle' (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((-Real.sin s : ℝ) : ℂ) + (Real.cos s : ℂ) * I)
      (((-Real.cos s : ℝ) : ℂ) + ((-Real.sin s : ℝ) : ℂ) * I) s :=
  ((Real.hasDerivAt_sin s).neg.ofReal_comp).add ((Real.hasDerivAt_cos s).ofReal_comp.mul_const I)

open Bundle in
/-- The second fundamental form of the unit circle in `ℝ²` (flat Levi-Civita connection) is
`II_t(1, 1) = −(cos t, sin t)`, the inward unit normal: curvature `1`.
Catalogue: ht-def-second-fundamental-form. -/
theorem submanifoldSecondFundamentalForm_circle (t : ℝ) :
    ((submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffFlatCov sffCircle t (1 : ℝ) (1 : ℝ) :
      TangentSpace 𝓘(ℝ, ℂ) (sffCircle t)) : ℂ) = -sffCircle t := by
  refine sff_curve_of_mem _ _ _ _ _ _ ?_ ?_
  · rw [christoffel_flat_sff, hess_curve_sff hasDerivAt_sffCircle (hasDerivAt_sffCircle' t)]
    simp only [zero_apply, add_zero, sffCircle]
    push_cast
    ring
  · unfold normalSpace Bundle.orthogonalComplement
    refine (Submodule.mem_orthogonal (E := TangentSpace 𝓘(ℝ, ℂ) (sffCircle t)) _ _).2 ?_
    rintro u ⟨s, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, r = s := ⟨s, rfl⟩
    have hd0 : fderiv ℝ sffCircle t r =
        (r : ℂ) * (((-Real.sin t : ℝ) : ℂ) + (Real.cos t : ℂ) * I) := by
      rw [(hasDerivAt_sffCircle t).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        Complex.real_smul]
    have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffCircle t : ℝ → ℂ) r =
        Complex.ofReal r * (((-Real.sin t : ℝ) : ℂ) + (Real.cos t : ℂ) * I) := by
      rw [mfderiv_eq_fderiv]
      exact hd0
    refine (inner_tangent_sff _ _ _).trans ?_
    change @inner ℝ ℂ _ ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffCircle t : ℝ → ℂ) r) (-sffCircle t) = 0
    rw [hd, Complex.inner]
    simp only [sffCircle, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- In its classical scalar form: for the outward unit normal `n = (cos t, sin t)` of
the unit circle, `⟨II_t(1, 1), n⟩ = −1`.
Catalogue: ht-def-second-fundamental-form. -/
theorem inner_submanifoldSecondFundamentalForm_circle (t : ℝ) :
    @inner ℝ ℂ _ ((submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffFlatCov sffCircle t
      (1 : ℝ) (1 : ℝ) : TangentSpace 𝓘(ℝ, ℂ) (sffCircle t)) : ℂ) (sffCircle t) = -1 := by
  rw [submanifoldSecondFundamentalForm_circle, Complex.inner]
  simp [sffCircle, Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [Real.cos_sq_add_sin_sq t]

open Bundle in
/-- For the straight line `t ↦ t` in `ℂ` (so `D²f = 0`) and the connection
`∇_a σ = Dσ(a) + i·σ·a`, the second fundamental form is `II_t(1, 1) = i`, the normal part of
`Γ(1, 1) = i`.
Catalogue: ht-def-second-fundamental-form. -/
theorem submanifoldSecondFundamentalForm_line_twist (t : ℝ) :
    ((submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffTwistCov (fun s : ℝ => (s : ℂ)) t
      (1 : ℝ) (1 : ℝ) : TangentSpace 𝓘(ℝ, ℂ) (t : ℂ)) : ℂ) = I := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) ((fun _ : ℝ => (1 : ℂ)) s) s := fun s => by
    simpa using (hasDerivAt_id s).ofReal_comp
  have hd : ∀ s : ℝ, fderiv ℝ (fun s : ℝ => (s : ℂ)) t s = (s : ℂ) := fun s => by
    rw [(hg t).hasFDerivAt.fderiv]
    simp
  have hd' : ∀ s : ℝ,
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => (s : ℂ)) t : ℝ → ℂ) s = Complex.ofReal s :=
    fun s => by
      rw [mfderiv_eq_fderiv]
      exact hd s
  refine sff_curve_of_mem _ _ _ _ _ _ ?_ ?_
  · rw [christoffel_twist_sff, hess_curve_sff hg (hasDerivAt_const t (1 : ℂ)), hd]
    simp
  · unfold normalSpace Bundle.orthogonalComplement
    refine (Submodule.mem_orthogonal (E := TangentSpace 𝓘(ℝ, ℂ) (t : ℂ)) _ _).2 ?_
    rintro u ⟨s, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, r = s := ⟨s, rfl⟩
    refine (inner_tangent_sff _ _ _).trans ?_
    change @inner ℝ ℂ _ ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => (s : ℂ)) t : ℝ → ℂ) r) I = 0
    rw [hd', Complex.inner]
    simp

section degenerate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J 1 N] [Bundle.RiemannianBundle (fun y : N => TangentSpace J y)]

/-- Degenerate case: for `f = id : N → N` (`Df` onto, `M = N`) the normal space
`normalSpace J J id z` is `0`, so `II_z = 0` for every connection.
Catalogue: ht-def-second-fundamental-form. -/
theorem submanifoldSecondFundamentalForm_id
    (cov : CovariantDerivative J F (TangentSpace J : N → Type _)) (z : N)
    (u v : TangentSpace J z) :
    submanifoldSecondFundamentalForm J J cov (id : N → N) z u v = 0 := by
  have h : normalSpace J J (id : N → N) z = ⊥ := by
    simp [normalSpace, Bundle.orthogonalComplement, mfderiv_id]
  have : Subsingleton (normalSpace J J (id : N → N) z) := by
    rw [h]; infer_instance
  exact Subsingleton.elim _ _

end degenerate

open Bundle in
/-- For a curve `g : ℝ → ℂ`, `II_t(u, v) = 0` whenever the vector
`D²g(u, v) + Γ(Dg u, Dg v)` is orthogonal to the normal space (tangential). -/
private lemma sff_curve_eq_zero_of_mem_orthogonal (cov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ
    (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)) (g : ℝ → ℂ) (t u v : ℝ) (w : ℂ)
    (hw : w = fderiv ℝ (fderiv ℝ g) t u v +
      cov.christoffel (g t) (fderiv ℝ g t u) (fderiv ℝ g t v))
    (hmem : (w : TangentSpace 𝓘(ℝ, ℂ) (g t)) ∈ (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t)ᗮ) :
    submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) cov g t u v = 0 := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (g t)) :=
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  have : CompleteSpace (TangentSpace 𝓘(ℝ, ℂ) (g t)) := FiniteDimensional.complete ℝ _
  have : (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t).HasOrthogonalProjection := by
    unfold normalSpace Bundle.orthogonalComplement; infer_instance
  have key : submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) cov g t u v =
      (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t).orthogonalProjectionOnto
        (w : TangentSpace 𝓘(ℝ, ℂ) (g t)) := by
    subst hw
    simp only [submanifoldSecondFundamentalForm, writtenInExtChartAt_model_space,
      modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, mfderiv_eq_fderiv]
    rfl
  rw [key]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hmem

/-- The curve `s ↦ s + s²` in `ℂ = ℝ²`. -/
noncomputable def sffParabola (s : ℝ) : ℂ := ((s + s ^ 2 : ℝ) : ℂ)

private lemma hasDerivAt_sffParabola (s : ℝ) :
    HasDerivAt sffParabola (((1 + 2 * s : ℝ)) : ℂ) s := by
  have h : HasDerivAt (fun s : ℝ => s + s ^ 2) (1 + 2 * s) s := by
    simpa using (hasDerivAt_id' s).fun_add (hasDerivAt_pow 2 s)
  exact h.ofReal_comp

open Bundle in
/-- The normal projection is applied: for the curve `s ↦ s + s²` in `ℂ` and the flat connection,
the raw vector `D²g(1, 1) = 2` is tangent to the curve at `0` (`Dg_0(1) = 1`), and
`II_0(1, 1) = 0`.
Catalogue: ht-def-second-fundamental-form. -/
theorem submanifoldSecondFundamentalForm_parabola_zero :
    submanifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffFlatCov sffParabola 0 (1 : ℝ) (1 : ℝ) =
      0 := by
  have hg' : HasDerivAt (fun s : ℝ => (((1 + 2 * s : ℝ)) : ℂ)) (2 : ℂ) 0 := by
    have h : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 : ℝ)
    convert h.ofReal_comp using 1
    norm_num
  have hd : fderiv ℝ sffParabola 0 (2 : ℝ) = (2 : ℂ) := by
    rw [(hasDerivAt_sffParabola 0).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]
    push_cast; ring
  refine sff_curve_eq_zero_of_mem_orthogonal _ _ _ _ _ (2 : ℂ) ?_ ?_
  · rw [christoffel_flat_sff, hess_curve_sff hasDerivAt_sffParabola hg']
    simp
  · unfold normalSpace Bundle.orthogonalComplement
    refine Submodule.le_orthogonal_orthogonal (E := TangentSpace 𝓘(ℝ, ℂ) (sffParabola 0)) _
      ⟨(2 : ℝ), ?_⟩
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) sffParabola 0 : ℝ → ℂ) (2 : ℝ) = (2 : ℂ)
    rw [mfderiv_eq_fderiv]
    exact hd

end Manifold
