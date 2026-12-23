/-
Circle connections on the three-torus with a rotating potential.
-/
import Canon.Lemmas.ChernSimons.CircleLevel.ConnectionPeriod
import Canon.Lemmas.Gauge.TrivialisedProduct
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Connections with a rotating potential

On the product of the three-torus with the circle the real one-form
`c (sin (2π x₀) dx₁ + cos (2π x₀) dx₂)` gives a connection. Its wedge with its differential is
`2π c²` times the volume form.

## Main definitions

* `ChernSimons.CircleAction.potential`: the one-form.
* `ChernSimons.CircleAction.potentialConnection`: the connection of a one-form.
* `ChernSimons.CircleAction.torusConnection`: the connection of the potential.

## Main results

* `ChernSimons.CircleAction.isConnection_torusConnection`
* `ChernSimons.CircleAction.potentialConnection_section`: the pullback by the section at one.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)
open ChernSimons.TrivialisedFields (product isSmooth_product)

noncomputable section

namespace ChernSimons.CircleAction

attribute [local instance] PrincipalBundle.rightMulAction

/-- The one-form `c (sin (2π x₀) dx₁ + cos (2π x₀) dx₂)` of the three-torus. -/
def potential (c : ℝ) (q : FlatTorus 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  c • (((AddCircle.toCircle (q 0) : Circle) : ℂ).im • EuclideanSpace.proj (1 : Fin 3) +
    ((AddCircle.toCircle (q 0) : Circle) : ℂ).re • EuclideanSpace.proj (2 : Fin 3))

/-- The values of the one-form over a point of space. -/
theorem potential_proj (c : ℝ) (z v : (EuclideanSpace ℝ (Fin 3))) :
    potential c (FlatTorus.proj z) v =
      c * (Real.sin (2 * π * z 0) * v 1 + Real.cos (2 * π * z 0) * v 2) := by
  have h : AddCircle.toCircle (FlatTorus.proj z 0) = Circle.exp (2 * π * z 0) := by
    show AddCircle.toCircle ((z 0 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.toCircle_apply_mk, div_one]
  simp only [potential, h, smul_apply, add_apply, smul_eq_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, EuclideanSpace.proj,
    PiLp.proj_apply]

/-- The one-form is smooth. -/
theorem contMDiff_potential (c : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) ∞ (potential c) := by
  refine ((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff
    FlatTorus.proj_surjective).1 ?_
  refine ContDiff.contMDiff ?_
  have h : potential c ∘ FlatTorus.proj = fun z : (EuclideanSpace ℝ (Fin 3)) =>
      c • (Real.sin (2 * π * z 0) • (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        Real.cos (2 * π * z 0) • EuclideanSpace.proj (2 : Fin 3)) :=
    funext fun z => ContinuousLinearMap.ext fun v => by
      rw [Function.comp_apply, potential_proj]
      rfl
  rw [h]
  have h0 : ContDiff ℝ ∞ fun z : (EuclideanSpace ℝ (Fin 3)) => 2 * π * z 0 :=
    contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((h0.sin.smul contDiff_const).add (h0.cos.smul contDiff_const)).const_smul c

/-- A tangent vector of the three-torus, read in space, depends smoothly on it. -/
theorem contMDiff_tangent_space :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) ∞
      fun p : TangentBundle (𝓡 3) (FlatTorus 3) => (p.2 : (EuclideanSpace ℝ (Fin 3))) := by
  intro p₀
  have hs : p₀ ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p₀.1).source :=
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p₀.1).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' p₀.1)
  have hn := (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3))
    p₀.1).open_source.mem_nhds hs
  have hc := (contMDiff_snd.contMDiffAt).comp p₀
    (((trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p₀.1).contMDiffOn
      (IB := 𝓡 3)
      (n := ∞)).contMDiffAt hn)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hn] with p hp
  have hb : p.1 ∈ (extChartAt (𝓡 3) p₀.1).source := by
    have := (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p₀.1).mem_source.mp hp
    simpa using this
  have h := FlatTorus.tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (z := p.1)
    (mem_extChartAt_source p.1) hb
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L p.2) h).symm

/-- The connection of the product connection and a one-form of the torus. -/
def potentialConnection (P : FlatTorus 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (p : (product Circle (FlatTorus 3)).E) :
    TangentSpace ((𝓡 3).prod (𝓡 1)) p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  TrivialisedFields.form (𝓡 1) (𝓡 3) (fun _ : FlatTorus 3 => (1 : Circle)) p +
    ((P p.1).smulRight CircleLevel.expVector :
        (EuclideanSpace ℝ (Fin 3)) →L[ℝ] GroupLieAlgebra (𝓡 1) Circle) ∘L
      mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 3) (product Circle (FlatTorus 3)).proj p

/-- Adding a smooth one-form gives a connection. -/
theorem isConnection_potentialConnection {P : FlatTorus 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hP : ContMDiff (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) ∞ P) :
    (product Circle (FlatTorus 3)).IsConnection (𝓡 1) ((𝓡 3).prod (𝓡 1))
      (isSmooth_product (𝓡 1) Circle (𝓡 3)) (potentialConnection P) := by
  have hF := TrivialisedFields.isConnection_form (𝓡 1) (𝓡 3)
    (contMDiff_const (c := (1 : Circle)) (I := 𝓡 3) (M := FlatTorus 3) (n := ∞))
  have hπ : ContMDiff ((𝓡 3).prod (𝓡 1)) (𝓡 3) ∞ (product Circle (FlatTorus 3)).proj :=
    contMDiff_fst
  refine ⟨hF.contMDiff.add ?_, fun g p v => ?_, fun p η => ?_⟩
  · have hb : ContMDiff (ModelWithCorners.tangent ((𝓡 3).prod (𝓡 1))) (𝓡 3) ∞
        fun v : TangentBundle ((𝓡 3).prod (𝓡 1)) (product Circle (FlatTorus 3)).E => v.1.1 :=
      hπ.comp (contMDiff_proj (TangentSpace ((𝓡 3).prod (𝓡 1))))
    have h1 := hP.comp hb
    have h2 := contMDiff_tangent_space.comp (hπ.contMDiff_tangentMap (m := ∞) le_rfl)
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (@id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector)).contMDiff.comp (h1.clm_apply h2)
  · show _ = LieGroup.adjoint (𝓡 1) Circle g⁻¹ _
    rw [CircleTorus.adjoint_circle, ContinuousLinearMap.id_apply]
    have h1 := hF.equivariant g p v
    rw [CircleTorus.adjoint_circle, ContinuousLinearMap.id_apply] at h1
    have hR : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
        (fun q : (product Circle (FlatTorus 3)).E => op g • q) p :=
      ((isSmooth_product (𝓡 1) Circle (𝓡 3)).contMDiff_smul.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply_of_eq (g := (product Circle (FlatTorus 3)).proj)
      (f := fun q : (product Circle (FlatTorus 3)).E => op g • q) p mdifferentiableAt_fst hR rfl v
    exact congrArg₂ (· + ·) h1
      (congrArg (fun w : (EuclideanSpace ℝ (Fin 3)) => P p.1 w • CircleLevel.expVector) h2.symm)
  · have h1 := hF.vertical p η
    have ho : MDifferentiableAt (𝓡 1) ((𝓡 3).prod (𝓡 1)) (fun a : Circle => op a • p) 1 :=
      ((isSmooth_product (𝓡 1) Circle (𝓡 3)).contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply_of_eq (g := (product Circle (FlatTorus 3)).proj)
      (f := fun a : Circle => op a • p) 1 mdifferentiableAt_fst ho (one_smul _ p) η
    rw [show ((product Circle (FlatTorus 3)).proj ∘ fun a : Circle => op a • p) =
      fun _ => p.1 from rfl, mfderiv_const] at h2
    refine (congrArg₂ (· + ·) h1 ?_).trans (add_zero η)
    refine Eq.trans (congrArg (fun w : (EuclideanSpace ℝ (Fin 3)) => P (op (1 : Circle) • p).1 w •
      CircleLevel.expVector) h2.symm) ?_
    show P (op (1 : Circle) • p).1 (0 : (EuclideanSpace ℝ (Fin 3))) • CircleLevel.expVector = 0
    rw [map_zero, zero_smul]

/-- The section at one. -/
def unitSection (m : FlatTorus 3) : (product Circle (FlatTorus 3)).E := (m, 1)

/-- The section at one is smooth. -/
theorem contMDiff_unitSection : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 1)) ∞ unitSection :=
  contMDiff_id.prodMk contMDiff_const

/-- The connection of a one-form pulls back to it along the section at one. -/
theorem potentialConnection_section (P : FlatTorus 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (m : FlatTorus 3)
    (v : (EuclideanSpace ℝ (Fin 3))) :
    potentialConnection P (unitSection m) (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1)) unitSection m v) =
      P m v • CircleLevel.expVector := by
  have h1 := PrincipalBundle.trivializationForm_mfderiv_eq_zero
    (TrivialisedFields.contMDiff_coord (𝓡 1) (𝓡 3)
      (contMDiff_const (c := (1 : Circle)) (I := 𝓡 3) (M := FlatTorus 3) (n := ∞)))
    (s := unitSection) (c := (1 : Circle)) (fun _ => mul_one 1)
    (contMDiff_unitSection.mdifferentiableAt (n := ∞) (x := m) (by simp)) v
  have h2 := mfderiv_comp_apply_of_eq (g := (product Circle (FlatTorus 3)).proj)
    (f := unitSection) m mdifferentiableAt_fst
    (contMDiff_unitSection.mdifferentiableAt (by simp)) rfl v
  rw [show (product Circle (FlatTorus 3)).proj ∘ unitSection = id from rfl, mfderiv_id] at h2
  refine (congrArg₂ (· + ·) h1 (congrArg
    (fun w : EuclideanSpace ℝ (Fin 3) => P m w • CircleLevel.expVector)
    h2.symm)).trans ?_
  exact zero_add _

/-- The connection of the product connection and the potential. -/
abbrev torusConnection (c : ℝ) :
    ∀ p : (product Circle (FlatTorus 3)).E,
      TangentSpace ((𝓡 3).prod (𝓡 1)) p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  potentialConnection (potential c)

/-- The connection of the potential is a connection. -/
theorem isConnection_torusConnection (c : ℝ) :
    (product Circle (FlatTorus 3)).IsConnection (𝓡 1) ((𝓡 3).prod (𝓡 1))
      (isSmooth_product (𝓡 1) Circle (𝓡 3)) (torusConnection c) :=
  isConnection_potentialConnection (contMDiff_potential c)

end ChernSimons.CircleAction

end
