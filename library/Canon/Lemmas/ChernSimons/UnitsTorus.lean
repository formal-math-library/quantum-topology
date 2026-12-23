/-
The product bundles of groups of units over the torus, and their connections.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Product bundles of units over the torus

For a complete normed algebra `R` the product `T² × Rˣ` is a principal bundle over the torus. For
a smooth map `A` from the torus to the linear maps `ℝ² → R` the form `g⁻¹ dg + g⁻¹ A g` is a
connection on it.

## Main results

* `ChernSimons.UnitsTorus.isSmooth_product`: the bundle is smooth.
* `ChernSimons.UnitsTorus.form_apply`, `ChernSimons.UnitsTorus.isConnection_form`: the connection
  of a potential.
* `ChernSimons.UnitsTorus.contMDiff_wave`, `ChernSimons.UnitsTorus.hasMFDerivAt_wave`: the function
  `sin 2π x` on the torus and its derivative.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace ChernSimons.UnitsTorus

/-- The plane on which the torus is modelled. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A tangent vector of the torus, read in the plane, depends smoothly on it. -/
theorem contMDiff_tangent_plane :
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, Plane) ∞ fun p : TangentBundle (𝓡 2) (FlatTorus 2) =>
      (p.2 : Plane) := by
  intro p₀
  let e := trivializationAt Plane (TangentSpace (𝓡 2)) p₀.1
  have hn := e.open_source.mem_nhds
    (e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' p₀.1))
  refine ((contMDiff_snd.contMDiffAt).comp p₀
    ((e.contMDiffOn (IB := 𝓡 2) (n := ∞)).contMDiffAt hn)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with p hp
  have hb : p.1 ∈ (extChartAt (𝓡 2) p₀.1).source := by simpa [e] using e.mem_source.mp hp
  exact (congrArg (fun L : Plane →L[ℝ] Plane => L p.2)
    (FlatTorus.tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (z := p.1)
      (mem_extChartAt_source p.1) hb)).symm

/-- A map on the torus is smooth when it is smooth on the plane. -/
theorem contMDiff_of_comp_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : FlatTorus 2 → V} (hf : ContDiff ℝ ∞ fun z => f (FlatTorus.proj z)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ f := by
  refine fun x => contMDiffAt_iff.2 ⟨?_, ?_⟩
  · exact ((FlatTorus.isQuotientMap_proj.continuous_iff).2 hf.continuous).continuousAt
  · have e : extChartAt 𝓘(ℝ, V) (f x) ∘ f ∘ (extChartAt (𝓡 2) x).symm =
        fun z => f (FlatTorus.proj z) := funext fun z =>
      congrArg f (FlatTorus.extChartAt_symm_apply x z)
    rw [e]
    exact hf.contDiffWithinAt

section Bundle

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] PrincipalBundle.rightMulAction

/-- The product bundle `T² × Rˣ`. -/
abbrev product : PrincipalBundle.{0} Rˣ (FlatTorus 2) :=
  { E := FlatTorus 2 × Rˣ
    mulAction := PrincipalBundle.rightMulAction (FlatTorus 2) Rˣ
    continuousSMul := @ContinuousSMul.mk _ _
      (PrincipalBundle.rightMulAction (FlatTorus 2) Rˣ).toSMul _ _
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst)))
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ =>
      ⟨{ toOpenPartialHomeomorph :=
          (Homeomorph.refl (FlatTorus 2 × Rˣ)).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- The product bundle is smooth. -/
theorem isSmooth_product :
    (product R).IsSmooth (𝓡 2) 𝓘(ℝ, R) ((𝓡 2).prod 𝓘(ℝ, R)) :=
  ⟨contMDiff_fst, fun _ =>
    ⟨{ toOpenPartialHomeomorph :=
        (Homeomorph.refl (FlatTorus 2 × Rˣ)).toOpenPartialHomeomorph
       baseSet := univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl,
      (show ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R)) ∞
        (fun q : FlatTorus 2 × Rˣ => q) from contMDiff_id).contMDiffOn,
      (show ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R)) ∞
        (fun q : FlatTorus 2 × Rˣ => q) from contMDiff_id).contMDiffOn⟩,
    show ContMDiff (((𝓡 2).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R)) ∞
      (fun x : (FlatTorus 2 × Rˣ) × Rˣ => (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

variable {R}

/-- Right multiplication by `g` has the derivative `(u, w) ↦ (u, w g)`. -/
theorem mfderiv_smul_product (g : Rˣ) (q : (product R).E) (v : Plane × R) :
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R))
      (fun p : (product R).E => op g • p) q v : Plane × R) = (v.1, v.2 * (g : R)) := by
  have h2 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, R)) q).prodMk
    ((Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) 1 g q.2).comp q
      (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, R)) q))
  rw [show (fun p : (product R).E => op g • p) = fun p : (product R).E => (p.1, 1 * p.2 * g) from
    funext fun p => Prod.ext rfl (congrArg (· * g) (one_mul p.2).symm)]
  erw [h2.mfderiv]
  exact Prod.ext rfl
    (show ((1 : Rˣ) : R) * (v.2 * (g : R)) = v.2 * (g : R) by rw [Units.val_one, one_mul])

/-- The orbit map of `(x, c)` has the derivative `ξ ↦ (0, c ξ)` at one. -/
theorem mfderiv_orbit_product (q : (product R).E) (ξ : R) :
    (mfderiv 𝓘(ℝ, R) ((𝓡 2).prod 𝓘(ℝ, R)) (fun a : Rˣ => op a • q) 1 ξ : Plane × R) =
      (0, (q.2 : R) * ξ) := by
  have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, R)) (I' := 𝓡 2) q.1 (1 : Rˣ)).prodMk
    (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) q.2 1 1)
  rw [show (fun a : Rˣ => op a • q) = fun a : Rˣ => (q.1, q.2 * a * 1) from
    funext fun a => Prod.ext rfl (mul_one _).symm]
  erw [h2.mfderiv]
  exact Prod.ext rfl
    (show (q.2 : R) * (ξ * ((1 : Rˣ) : R)) = (q.2 : R) * ξ by rw [Units.val_one, mul_one])

/-- The form `g⁻¹ dg + g⁻¹ A g` of a potential `A`. -/
def form (A : FlatTorus 2 → Plane →L[ℝ] R) (q : (product R).E) :
    TangentSpace ((𝓡 2).prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ :=
  PrincipalBundle.unitsFormAt (B := Plane) (fun _ => A q.1) (0, q.2)

/-- The value of the form. -/
theorem form_apply (A : FlatTorus 2 → Plane →L[ℝ] R) (q : (product R).E) (v : Plane × R) :
    @id R (form A q v) =
      ((q.2⁻¹ : Rˣ) : R) * v.2 + ((q.2⁻¹ : Rˣ) : R) * (A q.1 v.1 * (q.2 : R)) :=
  rfl

/-- The form of a smooth potential is a connection. -/
theorem isConnection_form {A : FlatTorus 2 → Plane →L[ℝ] R}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A) :
    (product R).IsConnection 𝓘(ℝ, R) ((𝓡 2).prod 𝓘(ℝ, R)) (isSmooth_product R) (form A) := by
  refine ⟨?_, fun g q v => ?_, fun q ξ => ?_⟩
  · have hΦ : ContDiff ℝ ∞ fun y : R × R × R × R => y.1 * y.2.1 + y.1 * (y.2.2.1 * y.2.2.2) :=
      (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.mul
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).mul
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)).tangent (𝓡 2).tangent ∞
        (tangentMap ((𝓡 2).prod 𝓘(ℝ, R)) (𝓡 2) (Prod.fst : FlatTorus 2 × Rˣ → FlatTorus 2)) :=
      contMDiff_fst.contMDiff_tangentMap le_rfl
    have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)).tangent (𝓘(ℝ, R).prod 𝓘(ℝ, R)) ∞
        fun t : TangentBundle ((𝓡 2).prod 𝓘(ℝ, R)) (FlatTorus 2 × Rˣ) =>
          ((t.1.2, (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) Prod.snd t.1 t.2 : R)) : Rˣ × R) :=
      (Manifold.contMDiff_tangentBundle_toProd (I := 𝓘(ℝ, R)) (M := Rˣ) (fun _ _ => rfl)
        (fun x => Units.chartAt_source)).comp (contMDiff_snd.contMDiff_tangentMap le_rfl)
    have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)).tangent 𝓘(ℝ, R) ∞
        fun t : TangentBundle ((𝓡 2).prod 𝓘(ℝ, R)) (FlatTorus 2 × Rˣ) => (t.1.2 : R) :=
      Units.contMDiff_val.comp (contMDiff_fst.comp h2)
    have hi : ContMDiff ((𝓡 2).prod 𝓘(ℝ, R)).tangent 𝓘(ℝ, R) ∞
        fun t : TangentBundle ((𝓡 2).prod 𝓘(ℝ, R)) (FlatTorus 2 × Rˣ) =>
          ((t.1.2⁻¹ : Rˣ) : R) :=
      Units.contMDiff_val.comp (contMDiff_fst.comp h2).inv
    have hAu := ((hA.comp contMDiff_fst).comp
      (Bundle.contMDiff_proj (TangentSpace ((𝓡 2).prod 𝓘(ℝ, R))))).clm_apply
      (contMDiff_tangent_plane.comp h1)
    refine ((contMDiff_iff_contDiff.2 hΦ).comp (hi.prodMk_space
      ((contMDiff_snd.comp h2).prodMk_space (hAu.prodMk_space hc)))).congr fun t => ?_
    show @id R (form A t.1 t.2) = ((t.1.2⁻¹ : Rˣ) : R) *
      @id R (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) Prod.snd t.1 t.2) + ((t.1.2⁻¹ : Rˣ) : R) *
      (A t.1.1 (@id Plane (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) (𝓡 2) Prod.fst t.1 t.2)) * (t.1.2 : R))
    erw [mfderiv_fst, mfderiv_snd]
    rfl
  · refine (congrArg (fun w : Plane × R => form A (op g • q) w)
      (mfderiv_smul_product g q v)).trans ?_
    exact (PrincipalBundle.unitsFormAt_mul_right (B := Plane) (fun _ => A q.1) g (0, q.2) v).trans
      (LieGroup.adjoint_units_apply g⁻¹ _).symm
  · exact (congrArg (fun w : Plane × R => form A q w) (mfderiv_orbit_product q ξ)).trans
      (PrincipalBundle.unitsFormAt_orbit (B := Plane) (fun _ => A q.1) (0, q.2) ξ)

/-- Two forms differ by the conjugate of the difference of their potentials. -/
theorem form_sub_apply (A B : FlatTorus 2 → Plane →L[ℝ] R) (q : (product R).E) (v : Plane × R) :
    @id R ((form A - form B) q v) =
      ((q.2⁻¹ : Rˣ) : R) * ((A q.1 v.1 - B q.1 v.1) * (q.2 : R)) := by
  show @id R (form A q v) - @id R (form B q v) = _
  rw [form_apply, form_apply]
  noncomm_ring

/-- The difference of two connections of potentials is a translation of the connections. -/
theorem form_sub_mem_direction {A B : FlatTorus 2 → Plane →L[ℝ] R}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A)
    (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ B) :
    form A - form B ∈
      ((product R).connections 𝓘(ℝ, R) ((𝓡 2).prod 𝓘(ℝ, R)) (isSmooth_product R)).direction := by
  have h := AffineSubspace.vsub_mem_direction
    (s := (product R).connections 𝓘(ℝ, R) ((𝓡 2).prod 𝓘(ℝ, R)) (isSmooth_product R))
    (isConnection_form hA) (isConnection_form hB)
  rwa [vsub_eq_sub] at h

end Bundle

/-- The function `sin 2π x` on the torus. -/
def wave (x : FlatTorus 2) : ℝ := ((AddCircle.toCircle (x 0) : Circle) : ℂ).im

/-- The wave on the plane. -/
theorem wave_proj (z : Plane) : wave (FlatTorus.proj z) = Real.sin (2 * Real.pi * z 0) := by
  show ((AddCircle.toCircle ((z 0 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).im = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The wave is smooth. -/
theorem contMDiff_wave : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ wave := by
  refine contMDiff_of_comp_proj ?_
  rw [funext wave_proj]
  exact Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff)

/-- The derivative of the wave. -/
def waveDeriv (x : FlatTorus 2) : Plane →L[ℝ] ℝ :=
  (2 * Real.pi * ((AddCircle.toCircle (x 0) : Circle) : ℂ).re) •
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)

/-- The derivative of the wave on the plane. -/
theorem waveDeriv_proj (z : Plane) :
    waveDeriv (FlatTorus.proj z) = (2 * Real.pi * Real.cos (2 * Real.pi * z 0)) •
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) := by
  show (2 * Real.pi * ((AddCircle.toCircle ((z 0 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ).re) • _ = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The derivative of the wave is smooth. -/
theorem contMDiff_waveDeriv : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ waveDeriv := by
  refine contMDiff_of_comp_proj ?_
  rw [funext waveDeriv_proj]
  exact (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff))).smul
    contDiff_const

/-- The derivative of the wave is `waveDeriv`. -/
theorem hasMFDerivAt_wave (x : FlatTorus 2) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) wave x (waveDeriv x) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  have hd : HasFDerivAt (fun w : Plane => wave (FlatTorus.proj w))
      (waveDeriv (FlatTorus.proj z)) z := by
    rw [funext wave_proj, waveDeriv_proj]
    have h := ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt (x := z)).const_mul
      (2 * Real.pi)
    refine h.sin.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [smul_apply, smul_eq_mul]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  have hw := (contMDiff_wave.mdifferentiableAt (by simp) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) wave (FlatTorus.proj z))
  have hc := mfderiv_comp z hw
    ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at hc
  have he : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) wave (FlatTorus.proj z) = waveDeriv (FlatTorus.proj z) :=
    ((ContinuousLinearMap.comp_id _).symm.trans hc.symm).trans hd.fderiv
  exact he ▸ hw.hasMFDerivAt

end ChernSimons.UnitsTorus
