/-
Tests of the notion of a symplectomorphism: planes with area forms, and the plane squared.
-/
import Canon.FurtherTheory.Symplectomorphism
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Geometry.Manifold.Symplectic.Hamiltonian.Widening.FurtherChecks
import Canon.Lemmas.Manifold.FlatKahlerPlane
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Models.SymplecticPlane
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace FurtherTheory.SymplectomorphismSanity

open Canon.Models Manifold Set
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {Ω' : Π y : M', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ}

/-- The identity is a symplectomorphism exactly when the form is symplectic. -/
theorem isSymplectomorphism_id_iff : IsSymplectomorphism Ω Ω (id : M → M) ↔
    ∃ σ : SymplecticForm I M, ∀ x v w, σ.toFun x ![v, w] = Ω x v w :=
  ⟨fun h => h.1, fun h => ⟨h, ⟨Diffeomorph.refl I M ∞, rfl⟩, fun x v w => by
    simp only [mfderiv_id]
    rfl⟩⟩

/-- A composite of symplectomorphisms is one. -/
theorem isSymplectomorphism_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*}
    [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']
    {Ω'' : Π z : M'', TangentSpace I'' z →L[ℝ] TangentSpace I'' z →L[ℝ] ℝ} {f : M' → M''}
    {k : M → M'} (hf : IsSymplectomorphism Ω' Ω'' f) (hk : IsSymplectomorphism Ω Ω' k) :
    IsSymplectomorphism Ω Ω'' (f ∘ k) := by
  obtain ⟨F, rfl⟩ := hf.exists_diffeomorph
  obtain ⟨K, rfl⟩ := hk.exists_diffeomorph
  refine ⟨hk.1, ⟨K.trans F, rfl⟩, fun x v w => ?_⟩
  rw [mfderiv_comp x (F.mdifferentiable (by simp) _) (K.mdifferentiable (by simp) x)]
  exact (hf.apply_mfderiv (K x) _ _).trans (hk.apply_mfderiv x v w)

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- The differential of the inverse of a diffeomorphism. -/
theorem mfderiv_apply_symm (F : M ≃ₘ^∞⟮I, I'⟯ M') (y : M') (u : TangentSpace I' y) :
    mfderiv I I' F (F.symm y) (mfderiv I' I F.symm y u) = u := by
  have h1 := mfderiv_comp y (F.mdifferentiable (by simp) (F.symm y))
    (F.symm.mdifferentiable (by simp) y)
  have h2 : (F ∘ F.symm : M' → M') = id := funext F.apply_symm_apply
  rw [h2, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 u).symm

/-- A symplectic form is a smooth and closed form. -/
theorem isSmoothForm_and_extDeriv (σ : SymplecticForm I M) :
    IsSmoothForm I σ.toFun ∧ Manifold.extDeriv I σ.toFun = 0 := by
  have hev : ∀ x : M, formInChartB I x σ.toFun =ᶠ[𝓝[range I] (extChartAt I x x)]
      localTwoForm I M σ.toFun x := fun x => by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    have hzs := (extChartAt I x).map_target hz
    rw [extChartAt_source] at hzs
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hzs
    rw [(extChartAt I x).right_inv hz] at h
    show (σ.toFun _).compContinuousLinearMap _ = (σ.toFun _).compContinuousLinearMap _
    rw [h]
  refine ⟨isSmoothForm_of_forall_contDiffWithinAt fun x => (σ.contDiffWithinAt x)
    |>.congr_of_eventuallyEq (hev x) ((hev x).self_of_nhdsWithin (mem_range_self _)),
    funext fun x => ?_⟩
  exact ((hev x).extDerivWithin_eq_of_mem (mem_range_self _)).trans (σ.closed x)

/-- The second form of a symplectomorphism is symplectic as well. -/
theorem exists_symplecticForm_of_isSymplectomorphism {f : M → M'}
    (hf : IsSymplectomorphism Ω Ω' f) :
    ∃ σ : SymplecticForm I' M', ∀ y v w, σ.toFun y ![v, w] = Ω' y v w := by
  obtain ⟨σ, hσ⟩ := hf.exists_symplecticForm
  obtain ⟨F, rfl⟩ := hf.exists_diffeomorph
  have hv : ∀ (y : M') (v w : TangentSpace I' y),
      pullback I' I F.symm σ.toFun y ![v, w] = Ω' y v w := fun y v w => by
    have h1 : pullback I' I F.symm σ.toFun y ![v, w] =
        σ.toFun (F.symm y) ![mfderiv I' I F.symm y v, mfderiv I' I F.symm y w] :=
      congrArg (σ.toFun (F.symm y)) (by ext i; fin_cases i <;> rfl)
    have h2 := hf.apply_mfderiv (F.symm y) (mfderiv I' I F.symm y v) (mfderiv I' I F.symm y w)
    rw [mfderiv_apply_symm, mfderiv_apply_symm] at h2
    rw [h1, hσ, ← h2]
    exact congrArg (fun x => (show E' →L[ℝ] E' →L[ℝ] ℝ from Ω' x) v w) (F.apply_symm_apply y)
  obtain ⟨hs, hc⟩ := isSmoothForm_and_extDeriv σ
  obtain ⟨τ, hτ⟩ := exists_symplecticForm (hs.pullback F.symm.contMDiff)
    (by rw [extDeriv_pullback hs F.symm.contMDiff, hc]; rfl) fun y v h => by
      have h0 : mfderiv I' I F.symm y v = 0 := σ.nondegenerate (F.symm y) _ fun u => by
        have h1 := hf.apply_mfderiv (F.symm y) (mfderiv I' I F.symm y v) u
        rw [mfderiv_apply_symm] at h1
        rw [hσ, ← h1]
        refine Eq.trans ?_ ((hv y v (mfderiv I I' F (F.symm y) u)).symm.trans (h _))
        exact congrArg (fun x => (show E' →L[ℝ] E' →L[ℝ] ℝ from Ω' x) v _) (F.apply_symm_apply y)
      rw [← mfderiv_apply_symm F y v, h0]
      exact map_zero _
  exact ⟨τ, fun y v w => by rw [hτ, hv]⟩

/-- The inverse of a symplectomorphism is one. -/
theorem isSymplectomorphism_symm {F : M ≃ₘ^∞⟮I, I'⟯ M'} (hF : IsSymplectomorphism Ω Ω' F) :
    IsSymplectomorphism Ω' Ω F.symm := by
  refine ⟨exists_symplecticForm_of_isSymplectomorphism hF, ⟨F.symm, rfl⟩, fun y v w => ?_⟩
  have h := hF.apply_mfderiv (F.symm y) (mfderiv I' I F.symm y v) (mfderiv I' I F.symm y w)
  rw [mfderiv_apply_symm, mfderiv_apply_symm] at h
  exact h.symm.trans (congrArg (fun x => (show E' →L[ℝ] E' →L[ℝ] ℝ from Ω' x) v w)
    (F.apply_symm_apply y))

/-- A symplectomorphism of finite-dimensional manifolds preserves Poisson brackets:
`{ψ₁ ∘ f, ψ₂ ∘ f} = {ψ₁, ψ₂} ∘ f`. -/
theorem poissonBracket_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (σ : SymplecticForm I M) (hσ : ∀ x v w, σ.toFun x ![v, w] = Ω x v w)
    (σ' : SymplecticForm I' M') (hσ' : ∀ y v w, σ'.toFun y ![v, w] = Ω' y v w) {f : M → M'}
    (hf : IsSymplectomorphism Ω Ω' f) {ψ₁ ψ₂ : M' → ℝ} (h₁ : MDifferentiable I' 𝓘(ℝ) ψ₁)
    (h₂ : MDifferentiable I' 𝓘(ℝ) ψ₂) :
    σ.poissonBracket (ψ₁ ∘ f) (ψ₂ ∘ f) = σ'.poissonBracket ψ₁ ψ₂ ∘ f := by
  obtain ⟨F, rfl⟩ := hf.exists_diffeomorph
  have key : ∀ ψ : M' → ℝ, MDifferentiable I' 𝓘(ℝ) ψ → ∀ x,
      mfderiv I I' F x (σ.hamiltonianVectorField (ψ ∘ F) x) =
        σ'.hamiltonianVectorField ψ (F x) := fun ψ hψ x => by
    refine σ'.eq_hamiltonianVectorField_of_toFun_eq ψ (F x) _ fun w => ?_
    obtain ⟨v, rfl⟩ : ∃ v, mfderiv I I' F x v = w := by
      have h := mfderiv_apply_symm F (F x) w
      rw [F.symm_apply_apply] at h
      exact ⟨_, h⟩
    rw [hσ', hf.apply_mfderiv, ← hσ, σ.toFun_hamiltonianVectorField,
      mfderiv_comp x (hψ _) (F.mdifferentiable (by simp) x)]
    rfl
  funext x
  simp only [SymplecticForm.poissonBracket, Function.comp_apply]
  rw [← key ψ₁ h₁, ← key ψ₂ h₂, hσ', hσ, hf.apply_mfderiv]

end General

section Plane

/-- The form `ρ dx ∧ dy` on the plane with the density `ρ`. -/
def density (ρ : ℂ → ℝ) (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  ρ z • FlatKahlerPlane.areaPair

/-- The value of `ρ dx ∧ dy`. -/
theorem density_apply (ρ : ℂ → ℝ) (z v w : ℂ) :
    density ρ z v w = ρ z * (v.re * w.im - v.im * w.re) := by
  rw [← FlatKahlerPlane.areaPair_apply]
  rfl

/-- The form `ρ dx ∧ dy` is symplectic for a smooth density without zeros. -/
theorem exists_symplecticForm_density {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ z, ρ z ≠ 0) :
    ∃ σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ, ∀ z v w, σ.toFun z ![v, w] = density ρ z v w := by
  have hl : ∀ x : ℂ, Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun z => ρ z • FlatKahlerPlane.area) x =
      fun z => ρ z • FlatKahlerPlane.area := fun x => by
    funext y; ext v; simp [Manifold.localTwoForm, chartAt_self_eq]; rfl
  have h : ∀ z v w : ℂ, (ρ z • FlatKahlerPlane.area) ![v, w] = density ρ z v w := fun z v w => by
    rw [ContinuousAlternatingMap.smul_apply, FlatKahlerPlane.area_apply, density_apply, smul_eq_mul]
  refine ⟨{ toFun := fun z => ρ z • FlatKahlerPlane.area, contDiffWithinAt := fun x => ?_,
            closed := fun x => ?_, nondegenerate := fun x v hv => ?_ }, h⟩
  · rw [hl]
    exact (hρ.smul contDiff_const).contDiffAt.contDiffWithinAt
  · ext v
    refine (extDerivWithin _ _ _).toAlternatingMap.map_linearDependent v fun h => ?_
    have h3 := h.fintype_card_le_finrank
    rw [Complex.finrank_real_complex] at h3
    simp at h3
  · exact FlatKahlerPlane.symplectic.nondegenerate x v fun w => (mul_eq_zero.1
      ((ContinuousAlternatingMap.smul_apply _ _ _).symm.trans (hv w))).resolve_left (h0 x)

/-- The map of the plane with the real coordinates `a` and `b`. -/
def coordMap (a b : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨a z, b z⟩

/-- A map with smooth coordinates is smooth. -/
theorem contDiff_coordMap {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (coordMap a b) :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp (ha.prodMk hb)

/-- The form `ρ dx ∧ dy` pulled back along the map `(a, b)` of the plane is `ρ(a, b) da ∧ db`. -/
theorem density_mfderiv_coordMap (ρ : ℂ → ℝ) {a b : ℂ → ℝ} {A B : ℂ →L[ℝ] ℝ} {z : ℂ}
    (ha : HasFDerivAt a A z) (hb : HasFDerivAt b B z) (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    density ρ (coordMap a b z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coordMap a b) z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coordMap a b) z w) =
        ρ ⟨a z, b z⟩ * (A v * B w - B v * A w) := by
  have h : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coordMap a b) z : ℂ →L[ℝ] ℂ) v = ⟨A v, B v⟩ := by
    have h := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp z (ha.prodMk hb)
    have e : coordMap a b = Complex.equivRealProdCLM.symm ∘ fun w => (a w, b w) := rfl
    rw [mfderiv_eq_fderiv, e]
    exact DFunLike.congr_fun h.fderiv
  exact (congrArg₂ (fun v w => density ρ (coordMap a b z) v w) (h v) (h w)).trans
    (density_apply ρ _ _ _)

/-- Two smooth maps of the plane that are inverse to each other give a diffeomorphism. -/
def planeDiffeomorph (f k : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k)
    (hkf : ∀ z, k (f z) = z) (hfk : ∀ z, f (k z) = z) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun := f
  invFun := k
  left_inv := hkf
  right_inv := hfk
  contMDiff_toFun := hf.contMDiff
  contMDiff_invFun := hk.contMDiff

/-- In coordinates, a diffeomorphism `(a, b)` of the plane is a symplectomorphism from `ρ dx ∧ dy`
to `τ dx ∧ dy` when `τ(a, b) da ∧ db = ρ dx ∧ dy`. -/
theorem isSymplectomorphism_coordMap_iff {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ z, ρ z ≠ 0)
    (τ : ℂ → ℝ) {a b : ℂ → ℝ} {A B : ℂ → ℂ →L[ℝ] ℝ} (ha : ∀ z, HasFDerivAt a (A z) z)
    (hb : ∀ z, HasFDerivAt b (B z) z) :
    IsSymplectomorphism (density ρ) (density τ) (coordMap a b) ↔
      (∃ F : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ⇑F = coordMap a b) ∧
        ∀ z v w, τ ⟨a z, b z⟩ * (A z v * B z w - B z v * A z w) =
          ρ z * (v.re * w.im - v.im * w.re) :=
  have h := fun z => density_mfderiv_coordMap τ (ha z) (hb z)
  ⟨fun hf => ⟨hf.2, fun z v w => (h z v w).symm.trans ((hf.3 z v w).trans (density_apply ρ z v w))⟩,
    fun hf => ⟨exists_symplecticForm_density hρ h0, hf.1,
      fun z v w => (h z v w).trans ((hf.2 z v w).trans (density_apply ρ z v w).symm)⟩⟩

/-- A symplectomorphism of the plane is smooth. -/
theorem contDiff_of_isSymplectomorphism {f : ℂ → ℂ}
    (hf : IsSymplectomorphism (density 1) (density 1) f) : ContDiff ℝ ∞ f := by
  obtain ⟨F, rfl⟩ := hf.exists_diffeomorph
  exact F.contMDiff.contDiff

/-- Multiplication by `a` is a symplectomorphism of the plane exactly when `‖a‖ = 1`: rotations
are symplectomorphisms and other dilations are not. -/
theorem isSymplectomorphism_mul_iff (a : ℂ) :
    IsSymplectomorphism (density 1) (density 1) (fun z : ℂ => a * z) ↔ Complex.normSq a = 1 := by
  refine (isSymplectomorphism_coordMap_iff (ρ := 1) contDiff_const (fun _ => one_ne_zero) 1
    (a := fun z => (a * z).re) (b := fun z => (a * z).im)
    (fun z => (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ a)).hasFDerivAt)
    fun z => (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ a)).hasFDerivAt).trans
      ⟨fun h => ?_, fun h => ⟨⟨planeDiffeomorph (fun z => a * z) (fun z => a⁻¹ * z)
    (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id) (fun z => ?_) fun z => ?_,
      rfl⟩, fun z v w => ?_⟩⟩
  · have h1 := h.2 0 1 Complex.I
    simp at h1
    rw [Complex.normSq_apply]
    linarith
  · have ha : a ≠ 0 := fun h0 => by simp [h0] at h
    exact inv_mul_cancel_left₀ ha z
  · have ha : a ≠ 0 := fun h0 => by simp [h0] at h
    exact mul_inv_cancel_left₀ ha z
  · rw [Complex.normSq_apply] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Pi.one_apply, one_mul]
    linear_combination (v.re * w.im - v.im * w.re) * h

/-- The reflection in the real axis preserves areas, not the form `dx ∧ dy`. -/
theorem not_isSymplectomorphism_conj :
    ¬ IsSymplectomorphism (density 1) (density 1) (fun z : ℂ => (starRingEnd ℂ) z) := fun h => by
  have h1 := ((isSymplectomorphism_coordMap_iff (ρ := 1) contDiff_const (fun _ => one_ne_zero) 1
    (a := Complex.re) (b := fun z => -z.im) (fun _ => Complex.reCLM.hasFDerivAt)
    fun _ => (-Complex.imCLM).hasFDerivAt).1 h).2 0 1 Complex.I
  norm_num at h1

/-- The shear `(x, y) ↦ (x, y + x²)` is a symplectomorphism that is not linear. -/
theorem isSymplectomorphism_shear : IsSymplectomorphism (density 1) (density 1)
    (coordMap Complex.re fun z => z.im + z.re ^ 2) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine (isSymplectomorphism_coordMap_iff (ρ := 1) contDiff_const (fun _ => one_ne_zero) 1
    (fun _ => Complex.reCLM.hasFDerivAt)
    fun z => Complex.imCLM.hasFDerivAt.add (Complex.reCLM.hasFDerivAt.pow 2)).2
      ⟨⟨planeDiffeomorph _ (coordMap Complex.re fun z => z.im - z.re ^ 2)
        (contDiff_coordMap hre (him.add (hre.pow 2))) (contDiff_coordMap hre (him.sub (hre.pow 2)))
        (fun z => Complex.ext rfl (add_sub_cancel_right _ _))
        fun z => Complex.ext rfl (sub_add_cancel _ _), rfl⟩, fun z v w => ?_⟩
  simp
  ring

/-- The map `(x, y) ↦ (x, eˣ y)` is a symplectomorphism from `eˣ dx ∧ dy` to `dx ∧ dy`, and not from
`dx ∧ dy` to itself. -/
theorem isSymplectomorphism_exp {f : ℂ → ℂ}
    (hf : f = coordMap Complex.re fun z => Real.exp z.re * z.im) :
    IsSymplectomorphism (density fun z => Real.exp z.re) (density 1) f ∧
      ¬ IsSymplectomorphism (density 1) (density 1) f := by
  subst hf
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hb := fun z : ℂ => Complex.reCLM.hasFDerivAt.exp.mul (Complex.imCLM.hasFDerivAt (x := z))
  refine ⟨(isSymplectomorphism_coordMap_iff (ρ := fun z => Real.exp z.re)
    (Real.contDiff_exp.comp hre) (fun _ => Real.exp_ne_zero _) 1
    (fun _ => Complex.reCLM.hasFDerivAt) hb).2
    ⟨⟨planeDiffeomorph _ (coordMap Complex.re fun z => Real.exp (-z.re) * z.im)
      (contDiff_coordMap hre ((Real.contDiff_exp.comp hre).mul him))
      (contDiff_coordMap hre ((Real.contDiff_exp.comp hre.neg).mul him))
      (fun z => Complex.ext rfl ?_) fun z => Complex.ext rfl ?_, rfl⟩, fun z v w => ?_⟩,
    fun h => ?_⟩
  · change Real.exp (-z.re) * (Real.exp z.re * z.im) = z.im
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · change Real.exp z.re * (Real.exp (-z.re) * z.im) = z.im
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · simp
    ring
  · have h1 := ((isSymplectomorphism_coordMap_iff (ρ := 1) contDiff_const (fun _ => one_ne_zero) 1
      (fun _ => Complex.reCLM.hasFDerivAt) hb).1 h).2 1 1 Complex.I
    simp at h1

/-- A translation is a symplectomorphism of `dx ∧ dy`, not of `eˣ dx ∧ dy`. -/
theorem isSymplectomorphism_translation {f : ℂ → ℂ}
    (hf : f = coordMap (fun z => z.re + 1) Complex.im) :
    IsSymplectomorphism (density 1) (density 1) f ∧ ¬ IsSymplectomorphism
      (density fun z => Real.exp z.re) (density fun z => Real.exp z.re) f := by
  subst hf
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have ha := fun z : ℂ => (Complex.reCLM.hasFDerivAt (x := z)).add_const 1
  have hb := fun z : ℂ => Complex.imCLM.hasFDerivAt (x := z)
  refine ⟨(isSymplectomorphism_coordMap_iff (ρ := 1) contDiff_const (fun _ => one_ne_zero) 1 ha
    hb).2 ⟨⟨planeDiffeomorph _ (coordMap (fun z => z.re - 1) Complex.im)
      (contDiff_coordMap (hre.add contDiff_const) him)
      (contDiff_coordMap (hre.sub contDiff_const) him)
      (fun z => Complex.ext (add_sub_cancel_right _ _) rfl)
      fun z => Complex.ext (sub_add_cancel _ _) rfl, rfl⟩, fun _ _ _ => rfl⟩, fun h => ?_⟩
  have h1 := ((isSymplectomorphism_coordMap_iff (ρ := fun z => Real.exp z.re)
    (Real.contDiff_exp.comp hre) (fun _ => Real.exp_ne_zero _) _ ha hb).1 h).2 0 1 Complex.I
  simp at h1

/-- The map `(x, y) ↦ (eˣ, e⁻ˣ y)` preserves `dx ∧ dy`, but it is not onto, so that it is not a
symplectomorphism. -/
theorem not_isSymplectomorphism_halfPlane {f : ℂ → ℂ}
    (hf : f = coordMap (fun z => Real.exp z.re) fun z => Real.exp (-z.re) * z.im) :
    (∀ z v w, density 1 (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z w) =
      density 1 z v w) ∧ ¬ IsSymplectomorphism (density 1) (density 1) f := by
  subst hf
  refine ⟨fun z (v w : ℂ) => ?_, fun h => ?_⟩
  · have he : Real.exp z.re * Real.exp (-z.re) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine (density_mfderiv_coordMap 1 Complex.reCLM.hasFDerivAt.exp
      ((-Complex.reCLM).hasFDerivAt.exp.mul Complex.imCLM.hasFDerivAt) v w).trans
        (Eq.trans ?_ (density_apply 1 z v w).symm)
    simp
    linear_combination (v.re * w.im - v.im * w.re) * he
  · obtain ⟨F, hF⟩ := h.exists_diffeomorph
    obtain ⟨z, hz⟩ := F.surjective 0
    exact Real.exp_ne_zero z.re (congrArg Complex.re ((congrFun hF z).symm.trans hz))

/-- No map is a symplectomorphism for the zero form, which is not symplectic. -/
theorem not_isSymplectomorphism_zero (f : ℂ → ℂ) :
    ¬ IsSymplectomorphism (density 0) (density 0) f := by
  rintro ⟨⟨σ, hσ⟩, -⟩
  have h : (1 : ℂ) = 0 := σ.nondegenerate 0 (1 : ℂ) fun w =>
    (hσ 0 (1 : ℂ) w).trans ((density_apply 0 0 1 w).trans (zero_mul _))
  exact one_ne_zero h

/-- An exact symplectomorphism of the plane, as a subset of itself, is a symplectomorphism. -/
theorem isSymplectomorphism_of_isExactSymplectomorphism {f : ℂ → ℂ}
    (hf : EmbeddedKahler.IsExactSymplectomorphism Set.univ f) :
    IsSymplectomorphism (density 1) (density 1) f := by
  obtain ⟨-, hs, ⟨k, hk, hks⟩, h, -⟩ := hf
  have ht : ∀ y v : ℂ, v ∈ EmbeddedKahler.tangent Set.univ y := fun y v => by
    simp [EmbeddedKahler.tangent]
  have e : ∀ v w : ℂ, EmbeddedKahler.symplecticForm v w = v.re * w.im - v.im * w.re := by
    intro v w
    simp [EmbeddedKahler.symplecticForm]
    ring
  refine ⟨exists_symplecticForm_density contDiff_const fun _ => one_ne_zero,
    ⟨planeDiffeomorph f k (contDiffOn_univ.1 hs) (contDiffOn_univ.1 hks)
    (fun z => hk.1 (Set.mem_univ z)) fun z => hk.2 (Set.mem_univ z), rfl⟩, fun z (v w : ℂ) => ?_⟩
  have h1 := h z (Set.mem_univ z) v (ht z v) w (ht z w)
  rw [fderivWithin_univ, e, e] at h1
  rw [mfderiv_eq_fderiv]
  exact (density_apply 1 _ _ _).trans ((congrArg _ h1).trans (density_apply 1 z v w).symm)

end Plane

section Linear

/-- A linear automorphism `L` of a symplectic vector space is a symplectomorphism exactly when it
lies in the symplectic group: `α(L v, L w) = α(v, w)`. -/
theorem isSymplectomorphism_linear_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E →L[ℝ] E →L[ℝ] ℝ} {β : E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ∀ v w, β ![v, w] = α v w)
    (h0 : ∀ v, (∀ w, α v w = 0) → v = 0) (L : E ≃L[ℝ] E) :
    IsSymplectomorphism (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (fun _ : E => α) (fun _ : E => α) L ↔
      ∀ v w, α (L v) (L w) = α v w := by
  have e : ∀ x v w : E, α ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) L x : E →L[ℝ] E) v)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) L x : E →L[ℝ] E) w) = α (L v) (L w) := fun x v w => by
    rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    rfl
  exact ⟨fun hf v w => (e 0 v w).symm.trans (hf.3 0 v w), fun hf =>
    ⟨⟨SymplecticPlane.constForm β fun v hv => h0 v fun w => (hβ v w).symm.trans (hv w),
      fun _ => hβ⟩, ⟨L.toDiffeomorph, rfl⟩, fun x v w => (e x v w).trans (hf v w)⟩⟩

/-- The form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` of the product of two planes, on two vectors. -/
def areaTwo : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  FlatKahlerPlane.areaPair.bilinearComp (.fst ℝ ℂ ℂ) (.fst ℝ ℂ ℂ) +
    FlatKahlerPlane.areaPair.bilinearComp (.snd ℝ ℂ ℂ) (.snd ℝ ℂ ℂ)

/-- The value of `dx₁ ∧ dy₁ + dx₂ ∧ dy₂`. -/
theorem areaTwo_apply (v w : ℂ × ℂ) : areaTwo v w =
    (v.1.re * w.1.im - v.1.im * w.1.re) + (v.2.re * w.2.im - v.2.im * w.2.re) := by
  rw [← FlatKahlerPlane.areaPair_apply, ← FlatKahlerPlane.areaPair_apply]
  rfl

/-- A linear automorphism is a symplectomorphism of the product of two planes exactly when it
preserves the sum of the two area forms. -/
theorem isSymplectomorphism_two_iff (L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) :
    IsSymplectomorphism (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ)) (fun _ : ℂ × ℂ => areaTwo)
      (fun _ : ℂ × ℂ => areaTwo) L ↔ ∀ v w, areaTwo (L v) (L w) = areaTwo v w := by
  have h : ∀ v w, SymplecticPlane.areaFormTwo ![v, w] = areaTwo v w := fun v w => by
    rw [SymplecticPlane.areaFormTwo_apply, areaTwo_apply]
    ring
  exact isSymplectomorphism_linear_iff h
    (fun v hv => SymplecticPlane.areaFormTwo_nondegenerate v fun w => (h v w).trans (hv w)) L

/-- The exchange of the two planes is a symplectomorphism. -/
theorem isSymplectomorphism_swap : IsSymplectomorphism (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
    (fun _ : ℂ × ℂ => areaTwo) (fun _ : ℂ × ℂ => areaTwo) (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
  (isSymplectomorphism_two_iff (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)).2
    fun _ _ => add_comm _ _

/-- The map `(z₁, z₂) ↦ (2 z₁, z₂ / 2)` preserves volumes, but it is not a symplectomorphism. -/
theorem not_isSymplectomorphism_dilation {L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ}
    (hL : ∀ z, L z = ((2 : ℝ) • z.1, (2⁻¹ : ℝ) • z.2)) :
    LinearMap.det (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = 1 ∧
      ¬ IsSymplectomorphism (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ)) (fun _ : ℂ × ℂ => areaTwo)
        (fun _ : ℂ × ℂ => areaTwo) L := by
  refine ⟨?_, fun h => ?_⟩
  · have h : (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
        ((2 : ℝ) • LinearMap.id).prodMap ((2⁻¹ : ℝ) • LinearMap.id) := LinearMap.ext hL
    rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex]
    norm_num
  · have h1 := (isSymplectomorphism_two_iff L).1 h (1, 0) (Complex.I, 0)
    rw [hL, hL, areaTwo_apply, areaTwo_apply] at h1
    norm_num at h1

end Linear

end FurtherTheory.SymplectomorphismSanity

end
