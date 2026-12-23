import Canon.LinearAlgebra.ExteriorPower.DetLine
import Canon.AlgebraicTopology.TQFT.Spin
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup

open Bundle ContinuousLinearMap
open scoped Manifold ContDiff TensorProduct

noncomputable section

/-- The determinant line `det D = (det ker D)^* ⊗ det coker D` of a linear map (Quillen).
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
abbrev LinearMap.detLine {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (D : V →ₗ[K] W) : Type _ :=
  Module.Dual K (Module.detLine K (ker D)) ⊗[K] Module.detLine K (W ⧸ range D)

/-- The isomorphism `det V ≃ det V'` induced by `e : V ≃ V'`: `⋀^{rk} e`, the restriction of
`ExteriorAlgebra.map e` to the top degree.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def Module.detLineCongr {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (e : V ≃ₗ[K] V') : Module.detLine K V ≃ₗ[K] Module.detLine K V' :=
  have h₁ (x) (hx : x ∈ ⋀[K]^(Module.finrank K V) V) :
      ExteriorAlgebra.map e.toLinearMap x ∈ ⋀[K]^(Module.finrank K V') V' := by
    rw [← e.finrank_eq]
    refine (?_ : Submodule.map (ExteriorAlgebra.map e.toLinearMap).toLinearMap _ ≤ _) ⟨x, hx, rfl⟩
    rw [ExteriorAlgebra.exteriorPower, ExteriorAlgebra.exteriorPower, Submodule.map_pow]
    refine pow_le_pow_left' ?_ _
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨e m, (ExteriorAlgebra.map_apply_ι _ m).symm⟩
  have h₂ (x) (hx : x ∈ ⋀[K]^(Module.finrank K V') V') :
      ExteriorAlgebra.map e.symm.toLinearMap x ∈ ⋀[K]^(Module.finrank K V) V := by
    rw [e.finrank_eq]
    refine (?_ : Submodule.map (ExteriorAlgebra.map e.symm.toLinearMap).toLinearMap _ ≤ _)
      ⟨x, hx, rfl⟩
    rw [ExteriorAlgebra.exteriorPower, ExteriorAlgebra.exteriorPower, Submodule.map_pow]
    refine pow_le_pow_left' ?_ _
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨e.symm m, (ExteriorAlgebra.map_apply_ι _ m).symm⟩
  LinearEquiv.ofLinearMap
    ((ExteriorAlgebra.map e.toLinearMap).toLinearMap.restrict h₁)
    ((ExteriorAlgebra.map e.symm.toLinearMap).toLinearMap.restrict h₂)
    (LinearMap.ext fun (x : ⋀[K]^(Module.finrank K V') V') ↦ Subtype.ext <| by
      change (ExteriorAlgebra.map e.toLinearMap).comp (ExteriorAlgebra.map e.symm.toLinearMap)
        (x : ExteriorAlgebra K V') = x
      rw [ExteriorAlgebra.map_comp_map, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id, AlgHom.id_apply])
    (LinearMap.ext fun (x : ⋀[K]^(Module.finrank K V) V) ↦ Subtype.ext <| by
      change (ExteriorAlgebra.map e.symm.toLinearMap).comp (ExteriorAlgebra.map e.toLinearMap)
        (x : ExteriorAlgebra K V) = x
      rw [ExteriorAlgebra.map_comp_map, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id, AlgHom.id_apply])

/-- The isomorphism `det D ≃ det D'` induced by isomorphisms `e : V ≃ V'`, `f : W ≃ W'` with
`D' ∘ e = f ∘ D`: `e` restricts to `ker D ≃ ker D'` and `f` descends to `coker D ≃ coker D'`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def LinearMap.detLineCongr {K V W V' W' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {D : V →ₗ[K] W} {D' : V' →ₗ[K] W'} (e : V ≃ₗ[K] V') (f : W ≃ₗ[K] W')
    (h : D' ∘ₗ e.toLinearMap = f.toLinearMap ∘ₗ D) : D.detLine ≃ₗ[K] D'.detLine :=
  have hD (v : V') : D' v = f (D (e.symm v)) := by
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] using LinearMap.congr_fun h (e.symm v)
  have hker : (ker D).map e.toLinearMap = ker D' := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext v
    simp only [Submodule.mem_comap, LinearMap.mem_ker, hD, LinearEquiv.map_eq_zero_iff]
    rfl
  have hrange : (range D).map f.toLinearMap = range D' := by
    rw [← LinearMap.range_comp, ← h, LinearMap.range_comp_of_range_eq_top _ e.range]
  TensorProduct.congr (Module.detLineCongr (e.ofSubmodules _ _ hker).symm).dualMap
    (Module.detLineCongr (Submodule.Quotient.equiv _ _ f hrange))

namespace CauchyRiemann

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {𝔤 R : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- The `(0,1)`-part `L^{0,1} v = ½ (L v + i L (i v))` of a real-linear `L`, antilinear in `i`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def antilinearPart : (EM →L[ℝ] R) →ₗ[ℂ] (EM →L[ℝ] R) where
  toFun L := (2 : ℂ)⁻¹ • (L + Complex.I • L.comp (Complex.I • ContinuousLinearMap.id ℝ EM))
  map_add' L L' := by simp only [add_comp]; module
  map_smul' c L := by simp only [smul_comp, RingHom.id_apply]; module

/-- The coupled Cauchy–Riemann operator `∂̄_A s = (ds + ρ(A) s)^{0,1}` at `x`. The complex
structure is `i` on the model space `EM` through the chart at `x`, so `∂̄_A` is chart-independent
only on a holomorphic atlas (as for the Riemann surfaces `Y` below), not for a general `IM`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def delBarCoupled (ρ : 𝔤 →L[ℝ] R →L[ℂ] R) (A : M → EM →L[ℝ] 𝔤) (s : M → R) (x : M) :
    EM →L[ℝ] R :=
  antilinearPart ((show EM →L[ℝ] R from mfderiv IM 𝓘(ℝ, R) s x) +
    ((apply ℂ R (s x)).restrictScalars ℝ).comp (ρ.comp (A x)))

variable (M R) in
/-- The smooth sections of `M × R`: the fields `c` of spin 0.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def smoothSections : Submodule ℂ (M → R) where
  carrier := {s | ContMDiff IM 𝓘(ℝ, R) ∞ s}
  add_mem' hs ht := hs.add ht
  zero_mem' := contMDiff_const
  smul_mem' c _ hs := (contDiff_const_smul c).contMDiff.comp hs

variable (M R) in
/-- The smooth `(0,1)`-forms (own `(0,1)`-part, smooth on `TM`): the fields `b` of spin 1.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def zeroOneForms [IsManifold IM 1 M] : Submodule ℂ (M → EM →L[ℝ] R) where
  carrier := {b | (∀ x, antilinearPart (b x) = b x) ∧
    ContMDiff IM.tangent 𝓘(ℝ, R) ∞ fun v : TangentBundle IM M ↦ b v.1 v.2}
  add_mem' h h' := ⟨fun x ↦ by simp only [Pi.add_apply, map_add, h.1 x, h'.1 x], h.2.add h'.2⟩
  zero_mem' := ⟨fun x ↦ map_zero _, contMDiff_const⟩
  smul_mem' c _ h := ⟨fun x ↦ by simp only [Pi.smul_apply, map_smul, h.1 x],
    (contDiff_const_smul c).contMDiff.comp h.2⟩

variable (M 𝔤) in
/-- The gauge fields `𝒜`: the smooth `𝔤`-valued 1-forms on `M` (smooth on `TM`), i.e. the
connections `d + A` on the trivial bundle.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def gaugeFields [IsManifold IM 1 M] : Submodule ℝ (M → EM →L[ℝ] 𝔤) where
  carrier := {A | ContMDiff IM.tangent 𝓘(ℝ, 𝔤) ∞ fun v : TangentBundle IM M ↦ A v.1 v.2}
  add_mem' h h' := h.add h'
  zero_mem' := contMDiff_const
  smul_mem' c _ h := (contDiff_const_smul c).contMDiff.comp h

/-- `∂̄_A` as a `ℂ`-linear map on the smooth sections (for any 1-form `A`; the operator below
takes `A ∈ 𝒜` smooth).
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def delBarLinear (ρ : 𝔤 →L[ℝ] R →L[ℂ] R) (A : M → EM →L[ℝ] 𝔤) :
    smoothSections IM M R →ₗ[ℂ] (M → EM →L[ℝ] R) where
  toFun s := delBarCoupled IM ρ A s
  map_add' s t := funext fun x ↦ by
    have hs := (s.2 : ContMDiff IM 𝓘(ℝ, R) ∞ (s : M → R)).mdifferentiableAt (x := x)
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    have ht := (t.2 : ContMDiff IM 𝓘(ℝ, R) ∞ (t : M → R)).mdifferentiableAt (x := x)
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    simp only [delBarCoupled, Submodule.coe_add, Pi.add_apply, ← map_add]
    congr 1; rw [mfderiv_add hs ht]
    simp only [Pi.add_apply, map_add, restrictScalars_add, add_comp]; abel
  map_smul' c s := funext fun x ↦ by
    have hs := (s.2 : ContMDiff IM 𝓘(ℝ, R) ∞ (s : M → R)).mdifferentiableAt (x := x)
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    have hc := ((c • ContinuousLinearMap.id ℝ R).hasMFDerivAt (x := (s : M → R) x)).comp x
      hs.hasMFDerivAt
    simp only [delBarCoupled, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    rw [show c • (s : M → R) = (c • ContinuousLinearMap.id ℝ R) ∘ (s : M → R) from rfl, hc.mfderiv]
    simp only [map_smul, restrictScalars_smul, smul_comp]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change c • (show R from mfderiv IM 𝓘(ℝ, R) (s : M → R) x v) + c • ρ (A x v) ((s : M → R) x) =
      c • ((show R from mfderiv IM 𝓘(ℝ, R) (s : M → R) x v) + ρ (A x v) ((s : M → R) x))
    rw [smul_add]

/-- `∂̄_A : Ω⁰(R) → Ω^{0,1}(R)` for a smooth gauge field `A` on a compact `M`, on the smooth `s`
with `∂̄_A s` smooth (all `s`, for smooth `A`).
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def operator [IsManifold IM 1 M] [CompactSpace M] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R)
    (A : gaugeFields IM M 𝔤) :
    (zeroOneForms IM M R).comap (delBarLinear IM ρ A) →ₗ[ℂ] zeroOneForms IM M R :=
  ((delBarLinear IM ρ (A : M → EM →L[ℝ] 𝔤)).domRestrict _).codRestrict _ fun s ↦ s.2

/-- The determinant line bundle `A ↦ det ∂̄_A` of the `(b, c)` system in `ρ`, over the smooth
gauge fields on a compact `M`. The complex structure is `i` in the charts, so the line is
intrinsic only on a holomorphic atlas (the Riemann surfaces below), not for a general `IM`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
abbrev detLineBundle [IsManifold IM 1 M] [CompactSpace M] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R)
    (A : gaugeFields IM M 𝔤) : Type _ :=
  LinearMap.detLine (K := ℂ)
    (V := (zeroOneForms IM M R).comap (delBarLinear IM ρ (A : M → EM →L[ℝ] 𝔤)))
    (W := zeroOneForms IM M R) (operator IM ρ A)

/-- A gauge transformation `g` of `M × R` carrying the gauge field `A` to `A'`: a smooth
`g : M → GL(R)` (with smooth inverse) with `ρ(A') = g⁻¹ ρ(A) g + g⁻¹ dg`, so that
`∂̄_{A'} = g⁻¹ ∘ ∂̄_A ∘ g`; `A'` is the gauge transform `g · A`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
structure GaugeTransformation [IsManifold IM 1 M] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R)
    (A A' : gaugeFields IM M 𝔤) where
  /-- The map `g : M → GL(R)`. -/
  toFun : M → R →L[ℂ] R
  /-- The pointwise inverse `g⁻¹`. -/
  invFun : M → R →L[ℂ] R
  invFun_comp : ∀ x, (invFun x).comp (toFun x) = ContinuousLinearMap.id ℂ R
  comp_invFun : ∀ x, (toFun x).comp (invFun x) = ContinuousLinearMap.id ℂ R
  contMDiff_toFun : ContMDiff IM 𝓘(ℝ, R →L[ℂ] R) ∞ toFun
  contMDiff_invFun : ContMDiff IM 𝓘(ℝ, R →L[ℂ] R) ∞ invFun
  /-- The gauge law `ρ(A') = g⁻¹ ρ(A) g + g⁻¹ dg`. -/
  map_gaugeField : ∀ x v, ρ ((A' : M → EM →L[ℝ] 𝔤) x v) =
    (invFun x).comp ((ρ ((A : M → EM →L[ℝ] 𝔤) x v)).comp (toFun x)) +
      (invFun x).comp (show R →L[ℂ] R from mfderiv IM 𝓘(ℝ, R →L[ℂ] R) toFun x v)

namespace GaugeTransformation

variable {IM} [IsManifold IM 1 M] {ρ : 𝔤 →L[ℝ] R →L[ℂ] R} {A A' : gaugeFields IM M 𝔤}

/-- The action `s ↦ g⁻¹ s` of a gauge transformation on the smooth sections of `M × R`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def sectionsEquiv (g : GaugeTransformation IM ρ A A') :
    smoothSections IM M R ≃ₗ[ℂ] smoothSections IM M R where
  toFun s := ⟨fun x ↦ g.invFun x ((s : M → R) x),
    ((restrictScalarsL ℂ R R ℝ ℝ).contMDiff.comp g.contMDiff_invFun).clm_apply s.2⟩
  invFun s := ⟨fun x ↦ g.toFun x ((s : M → R) x),
    ((restrictScalarsL ℂ R R ℝ ℝ).contMDiff.comp g.contMDiff_toFun).clm_apply s.2⟩
  map_add' _ _ := Subtype.ext <| funext fun x ↦ map_add (g.invFun x) _ _
  map_smul' c _ := Subtype.ext <| funext fun x ↦ map_smul (g.invFun x) c _
  left_inv s := Subtype.ext <| funext fun x ↦ congr($(g.comp_invFun x) ((s : M → R) x))
  right_inv s := Subtype.ext <| funext fun x ↦ congr($(g.invFun_comp x) ((s : M → R) x))

/-- The action `b ↦ g⁻¹ b` of a gauge transformation on the `R`-valued `1`-forms on `M`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def formsEquiv (g : GaugeTransformation IM ρ A A') :
    (M → EM →L[ℝ] R) ≃ₗ[ℂ] (M → EM →L[ℝ] R) where
  toFun b x := ((g.invFun x).restrictScalars ℝ).comp (b x)
  invFun b x := ((g.toFun x).restrictScalars ℝ).comp (b x)
  map_add' _ _ := funext fun x ↦ ContinuousLinearMap.ext fun _ ↦ map_add (g.invFun x) _ _
  map_smul' c _ := funext fun x ↦ ContinuousLinearMap.ext fun _ ↦ map_smul (g.invFun x) c _
  left_inv b := funext fun x ↦ ContinuousLinearMap.ext fun v ↦ congr($(g.comp_invFun x) (b x v))
  right_inv b := funext fun x ↦ ContinuousLinearMap.ext fun v ↦ congr($(g.invFun_comp x) (b x v))

/-- The isomorphism `det ∂̄_A ≃ det ∂̄_{A'}` along a gauge transformation `g` from `A` to `A'`,
induced by `s ↦ g⁻¹ s` on sections and on `(0,1)`-forms, which intertwines `∂̄_A` and
`∂̄_{A'} = g⁻¹ ∘ ∂̄_A ∘ g`: the descent datum of `detLineBundle` along the gauge group.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def detLineBundleEquiv [CompactSpace M] (g : GaugeTransformation IM ρ A A') :
    detLineBundle IM ρ A ≃ₗ[ℂ] detLineBundle IM ρ A' :=
  have hcomm (T : R →L[ℂ] R) (L : EM →L[ℝ] R) : antilinearPart ((T.restrictScalars ℝ).comp L) =
      (T.restrictScalars ℝ).comp (antilinearPart L) := by
    ext v
    simp only [antilinearPart, LinearMap.coe_mk, AddHom.coe_mk, smul_apply, add_apply,
      comp_apply, coe_restrictScalars', map_smul, map_add]
  have hint (t : smoothSections IM M R) : delBarLinear IM ρ (A : M → EM →L[ℝ] 𝔤)
      (g.sectionsEquiv.symm t) = g.formsEquiv.symm (delBarLinear IM ρ A' t) := by
    funext x
    have hn : (∞ : ℕ∞ω) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    have ht := ((t.2 : ContMDiff IM 𝓘(ℝ, R) ∞ (t : M → R)).mdifferentiableAt (x := x) hn)
    have hg := (g.contMDiff_toFun.mdifferentiableAt (x := x) hn)
    have hB : HasFDerivAt (fun p : (R →L[ℂ] R) × R ↦ p.1 p.2)
        ((isBoundedBilinearMap_apply.deriv (g.toFun x, (t : M → R) x)).restrictScalars ℝ)
        (g.toFun x, (t : M → R) x) :=
      (isBoundedBilinearMap_apply.hasFDerivAt _).restrictScalars ℝ
    have hgt := (hasMFDerivAt_iff_hasFDerivAt.2 hB).comp x (hg.hasMFDerivAt.prodMk ht.hasMFDerivAt)
    have hlaw (v : EM) : g.toFun x (ρ ((A' : M → EM →L[ℝ] 𝔤) x v) ((t : M → R) x)) =
        ρ ((A : M → EM →L[ℝ] 𝔤) x v) (g.toFun x ((t : M → R) x)) +
          (show R →L[ℂ] R from mfderiv IM 𝓘(ℝ, R →L[ℂ] R) g.toFun x v) ((t : M → R) x) := by
      have hc (y : R) : g.toFun x (g.invFun x y) = y := congr($(g.comp_invFun x) y)
      rw [g.map_gaugeField x v]
      simp only [add_apply, comp_apply, map_add, hc]
      exact congrArg (_ + ·) (hc _)
    change antilinearPart _ = ((g.toFun x).restrictScalars ℝ).comp (antilinearPart _)
    rw [← hcomm]
    congr 1
    rw [show ((g.sectionsEquiv.symm t : smoothSections IM M R) : M → R) =
      (fun p : (R →L[ℂ] R) × R ↦ p.1 p.2) ∘ (fun y ↦ (g.toFun y, (t : M → R) y)) from rfl,
      hgt.mfderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only at hlaw
    change g.toFun x ((show R from mfderiv IM 𝓘(ℝ, R) (t : M → R) x v)) +
        (show R →L[ℂ] R from mfderiv IM 𝓘(ℝ, R →L[ℂ] R) g.toFun x v) ((t : M → R) x) +
          ρ ((A : M → EM →L[ℝ] 𝔤) x v) (g.toFun x ((t : M → R) x)) =
      g.toFun x ((show R from mfderiv IM 𝓘(ℝ, R) (t : M → R) x v) +
        ρ ((A' : M → EM →L[ℝ] 𝔤) x v) ((t : M → R) x))
    rw [map_add, hlaw]
    abel
  have hZ (T : M → R →L[ℂ] R) (hT : ContMDiff IM 𝓘(ℝ, R →L[ℂ] R) ∞ T)
      (b : M → EM →L[ℝ] R) (hb : b ∈ zeroOneForms IM M R) :
      (fun x ↦ ((T x).restrictScalars ℝ).comp (b x)) ∈ zeroOneForms IM M R :=
    ⟨fun x ↦ by rw [hcomm, hb.1 x],
      (((restrictScalarsL ℂ R R ℝ ℝ).contMDiff.comp hT).comp
        (contMDiff_proj (TangentSpace IM))).clm_apply hb.2⟩
  have hZ' (b : M → EM →L[ℝ] R) :
      g.formsEquiv.symm b ∈ zeroOneForms IM M R ↔ b ∈ zeroOneForms IM M R :=
    ⟨fun hb ↦ g.formsEquiv.apply_symm_apply b ▸ hZ g.invFun g.contMDiff_invFun _ hb,
      hZ g.toFun g.contMDiff_toFun b⟩
  have hZ : (zeroOneForms IM M R).map g.formsEquiv.toLinearMap = zeroOneForms IM M R := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext b
    exact hZ' b
  have hV : ((zeroOneForms IM M R).comap (delBarLinear IM ρ (A : M → EM →L[ℝ] 𝔤))).map
      g.sectionsEquiv.toLinearMap = (zeroOneForms IM M R).comap (delBarLinear IM ρ A') := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext t
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, hint]
    exact hZ' _
  LinearMap.detLineCongr (g.sectionsEquiv.ofSubmodules _ _ hV)
    (g.formsEquiv.ofSubmodules _ _ hZ) (LinearMap.ext fun s ↦ Subtype.ext <| by
      have key : delBarLinear IM ρ A' (g.sectionsEquiv (s : smoothSections IM M R)) =
          g.formsEquiv (delBarLinear IM ρ (A : M → EM →L[ℝ] 𝔤) s) := by
        rw [← g.formsEquiv.apply_symm_apply (delBarLinear IM ρ A' _), ← hint,
          LinearEquiv.symm_apply_apply]
      exact key)

end GaugeTransformation

/-- The fundamental representation of `su(2) ≅ (ℝ³, ×)` on `ℂ²`: `ξ ↦ -(i/2) Σ_k ξ_k σ_k`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def suTwoFundamental : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun ξ := LinearMap.toContinuousLinearMap (Matrix.toLin' (-(Complex.I / 2) •
        !![(ξ 2 : ℂ), ξ 0 - Complex.I * ξ 1; ξ 0 + Complex.I * ξ 1, -ξ 2]))
      map_add' ξ η := by
        ext v i; fin_cases i <;>
          simp only [Fin.isValue, Pi.add_apply, Complex.ofReal_add, neg_add_rev, neg_smul,
            Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_of,
            Matrix.neg_cons, Matrix.neg_empty, Fin.zero_eta, Fin.mk_one,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.sum_univ_two, neg_mul, mul_neg, neg_neg, add_apply,
            Matrix.cons_mulVec, Matrix.empty_mulVec] <;> ring
      map_smul' t ξ := by
        ext v i; fin_cases i <;>
          simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, neg_smul,
            Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, mul_neg, Matrix.neg_of,
            Matrix.neg_cons, Matrix.neg_empty, neg_neg, Fin.zero_eta, Fin.mk_one,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.sum_univ_two, neg_mul, RingHom.id_apply, smul_apply,
            Matrix.cons_mulVec, Matrix.empty_mulVec, smul_add, smul_neg, Complex.real_smul] <;>
          ring }

/-- The complexified adjoint representation of `so(3) ≅ (ℝ³, ×)` on `ℂ³`: `ρ(ξ) v = ξ × v`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
def soThreeAdjoint : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun ξ := LinearMap.toContinuousLinearMap (crossProduct fun i ↦ (ξ i : ℂ))
      map_add' ξ η := by
        ext v i; fin_cases i <;>
          simp only [Pi.add_apply, Complex.ofReal_add, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.isValue, LinearMap.coe_toContinuousLinearMap', cross_apply, Nat.succ_eq_add_one,
            Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            add_apply] <;> ring
      map_smul' t ξ := by
        ext v i; fin_cases i <;>
          simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.isValue, LinearMap.coe_toContinuousLinearMap', cross_apply,
            Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, RingHom.id_apply, smul_apply, Complex.real_smul] <;> ring }

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- An `SU(2)` gauge transformation of the trivial bundle `Y × ℂ²` from `A` to `A'`: a gauge
transformation of `suTwoFundamental` with values in `SU(2)` (`g x = u x` for `u x ∈ SU(2)`).
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def IsSUTwoGauge [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y]
    {A A' : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)}
    (g : GaugeTransformation 𝓘(ℝ, ℂ) suTwoFundamental A A') : Prop :=
  ∀ x, ∃ u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
    g.toFun x = LinearMap.toContinuousLinearMap (Matrix.toLin' u)

variable (Y) in
/-- The moduli space `𝒜/𝒢` of `SU(2)` gauge fields on `Y` modulo `SU(2)` gauge transformations.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def suTwoGaugeClasses [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y] : Type _ :=
  Quot fun A A' : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ) ↦
    ∃ g : GaugeTransformation 𝓘(ℝ, ℂ) suTwoFundamental A A', IsSUTwoGauge g

/-- The gauge class `[A] ∈ 𝒜/𝒢` of an `SU(2)` gauge field `A` on `Y` (the projection
`𝒜 → 𝒜/𝒢`).
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
def suTwoGaugeClasses.mk [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y]
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : suTwoGaugeClasses Y :=
  Quot.mk _ A

/-- The coupled `∂̄_A` of the fundamental `SU(2)` `(b, c)` system on a compact Riemann surface:
`operator` in the two-dimensional representation `suTwoFundamental` on `ℂ²`.
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
abbrev suTwoOperator [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) :=
  operator 𝓘(ℝ, ℂ) suTwoFundamental A

/-- The fundamental `SU(2)` determinant line bundle over the gauge fields on a compact Riemann
surface: `det ∂̄_A` of `suTwoOperator A` (the instances are passed explicitly because
`LinearMap.detLine (suTwoOperator A)` does not elaborate with the submodules' instances).
See more: dijkgraaf-witten-topological-gauge-theories, pp. 32-33, prose.
Catalogue: qt-con-determinant-line-bundle-of-a-cauchy-riemann-operator-on-a-ri. -/
abbrev suTwoDetLineBundle [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Type _ :=
  @LinearMap.detLine ℂ _ _ _ (Submodule.addCommGroup _) (Submodule.module _)
    (Submodule.addCommGroup _) (Submodule.module _) (suTwoOperator A)

/-- The coupled `∂̄_A` of the adjoint `SO(3)` `(b, c)` system on a compact bosonic Riemann
surface: `operator` in the complexified adjoint representation `soThreeAdjoint` on `ℂ³`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
abbrev soThreeOperator [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) :=
  operator 𝓘(ℝ, ℂ) soThreeAdjoint A

/-- The fundamental `SO(3)` line bundle on a compact bosonic Riemann surface: `det ∂̄_A` of
`soThreeOperator A`, adjoint `(b, c)`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-fundamental-determinant-line-bundle-over-a-g-for-so-3-on-a-b. -/
abbrev soThreeDetLineBundle [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Type _ :=
  @LinearMap.detLine ℂ _ _ _ (Submodule.addCommGroup _) (Submodule.module _)
    (Submodule.addCommGroup _) (Submodule.module _) (soThreeOperator A)

variable [IsManifold 𝓘(ℂ) 1 Y] (L : Y → Type*) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle 1 ℂ L 𝓘(ℂ)]

/-- A section `w` of `K^{1/2} ⊗ R = Hom(L, R)` as the function `ℓ ↦ w_{π ℓ} ℓ` on `L`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
def spinorEval : (∀ x, L x →ₗ[ℂ] R) →ₗ[ℂ] (TotalSpace ℂ L → R) :=
  { toFun w ℓ := w ℓ.proj ℓ.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }

variable (R) in
/-- The smooth spin-1/2 fields `w ∈ Ω⁰(K^{1/2} ⊗ R)`: `spinorEval w` smooth on `L`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
def spinorSections : Submodule ℂ (∀ x, L x →ₗ[ℂ] R) :=
  (smoothSections (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (TotalSpace ℂ L) R).comap (spinorEval L)

variable (R) in
/-- The smooth `Hom(L, R)`-valued `(0,1)`-forms `β` on `Y`, read on `L` as `ℓ ↦ β_{πℓ}(ℓ) ∘ dπ`:
the smooth `(0,1)`-forms on `L` killing the vertical vectors and linear along each fibre.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
def spinorForms [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)] :
    Submodule ℂ (TotalSpace ℂ L → ℂ × ℂ →L[ℝ] R) where
  carrier := {b | b ∈ zeroOneForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (TotalSpace ℂ L) R ∧
    (∀ ℓ v, (show ℂ × ℂ →L[ℝ] ℂ from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) TotalSpace.proj ℓ) v = 0 → b ℓ v = 0) ∧
    ∀ x (c : ℂ) (l l' : L x), b ⟨x, c • l + l'⟩ = c • b ⟨x, l⟩ + b ⟨x, l'⟩}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun ℓ v hv ↦ by
      simp only [Pi.add_apply, add_apply, h.2.1 ℓ v hv, h'.2.1 ℓ v hv, add_zero],
    fun x c l l' ↦ by
      simp only [Pi.add_apply, h.2.2 x c l l', h'.2.2 x c l l', smul_add]; abel⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by
    simp only [Pi.zero_apply, smul_zero, add_zero]⟩
  smul_mem' c' _ h := ⟨Submodule.smul_mem _ c' h.1, fun ℓ v hv ↦ by
      simp only [Pi.smul_apply, smul_apply, h.2.1 ℓ v hv, smul_zero],
    fun x c l l' ↦ by simp only [Pi.smul_apply, h.2.2 x c l l', smul_add, smul_comm c' c]⟩

/-- `∂̄_A` on smooth spin-1/2 fields: `∂̄` on `L`, coupled to the pull-back `π^* A`, of
`spinorEval w`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
def spinorDelBar (ρ : 𝔤 →L[ℝ] R →L[ℂ] R) (A : Y → ℂ →L[ℝ] 𝔤) :
    spinorSections R L →ₗ[ℂ] (TotalSpace ℂ L → ℂ × ℂ →L[ℝ] R) :=
  delBarLinear (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ρ (fun ℓ : TotalSpace ℂ L ↦
    (A ℓ.proj).comp (show ℂ × ℂ →L[ℝ] ℂ from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) TotalSpace.proj ℓ)) ∘ₗ
    ((spinorEval L).domRestrict _).codRestrict _ fun w ↦ w.2

/-- The coupled `∂̄_A : Ω⁰(K^{1/2} ⊗ R) → Ω^{0,1}(K^{1/2} ⊗ R)` on spin-1/2 fields, for a smooth
gauge field `A` on a compact `Y`, on the smooth `w` with `∂̄_A w` a smooth `Hom(L, R)`-valued form.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
def spinorOperator [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R)
    (A : gaugeFields 𝓘(ℝ, ℂ) Y 𝔤) :
    (spinorForms R L).comap (spinorDelBar L ρ A) →ₗ[ℂ] spinorForms R L :=
  ((spinorDelBar L ρ A).domRestrict _).codRestrict _ fun w ↦ w.2

/-- The kernel of `∂̄_A` on spin-1/2 fields: the kernel of `spinorOperator`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
abbrev spinorKernel [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)] (ρ : 𝔤 →L[ℝ] R →L[ℂ] R)
    (A : gaugeFields 𝓘(ℝ, ℂ) Y 𝔤) :
    Submodule ℂ ((spinorForms R L).comap (spinorDelBar L ρ A)) :=
  LinearMap.ker (spinorOperator L ρ A)

set_option maxSynthPendingDepth 3 in
/-- The line of one real spin-1/2 adjoint field on a compact `(Σ, L)`: the Pfaffian line
`(det ker ∂̄_A)^*`, whose square is `det ∂̄_A` on `K^{1/2} ⊗ so(3)_ℂ` (`spinorOperator`).
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
abbrev soThreePfaffianLine [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)] (_σ : SpinBundle L)
    (A : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) : Type _ :=
  Module.Dual ℂ (Module.detLine ℂ ↥(spinorKernel L soThreeAdjoint A))

set_option maxSynthPendingDepth 3 in
/-- The isomorphism of Pfaffian lines `Pf_A ≃ Pf_{A'}` along a gauge transformation `g` from `A`
to `A'`, induced by `w ↦ g⁻¹ ∘ w` on the spin-1/2 fields, which carries `ker ∂̄_A` onto
`ker ∂̄_{A'}` (`∂̄_A (g w) = g ∂̄_{A'} w`): the descent datum of `soThreePfaffianLine` along the
gauge group.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-con-spin-structure-variant-of-the-so-3-determinant-line-bundle. -/
def pfaffianLineEquiv [IsManifold 𝓘(ℝ, ℂ) 1 Y] [CompactSpace Y]
    [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (TotalSpace ℂ L)] (σ : SpinBundle L)
    {A A' : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)}
    (g : GaugeTransformation 𝓘(ℝ, ℂ) soThreeAdjoint A A') :
    soThreePfaffianLine L σ A ≃ₗ[ℂ] soThreePfaffianLine L σ A' :=
  have hn : (∞ : ℕ∞ω) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hp : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (TotalSpace.proj : TotalSpace ℂ L → Y) :=
    Bundle.contMDiff_proj L
  have hT (T : Y → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
      (hT : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) ∞ T)
      (w : spinorSections (Fin 3 → ℂ) L) :
      (fun x ↦ (T x).toLinearMap ∘ₗ (w : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) x) ∈
        spinorSections (Fin 3 → ℂ) L :=
    ((restrictScalarsL ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ℝ ℝ).contMDiff.comp (hT.comp hp)).clm_apply w.2
  let e : spinorSections (Fin 3 → ℂ) L ≃ₗ[ℂ] spinorSections (Fin 3 → ℂ) L :=
    { toFun w := ⟨_, hT g.invFun g.contMDiff_invFun w⟩
      invFun w := ⟨_, hT g.toFun g.contMDiff_toFun w⟩
      map_add' _ _ := Subtype.ext <| funext fun x ↦ LinearMap.ext fun _ ↦ map_add (g.invFun x) _ _
      map_smul' c _ := Subtype.ext <| funext fun x ↦ LinearMap.ext fun _ ↦
        map_smul (g.invFun x) c _
      left_inv w := Subtype.ext <| funext fun x ↦ LinearMap.ext fun _ ↦
        congr($(g.comp_invFun x) _)
      right_inv w := Subtype.ext <| funext fun x ↦ LinearMap.ext fun _ ↦
        congr($(g.invFun_comp x) _) }
  have hcomm (T : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (B : ℂ × ℂ →L[ℝ] (Fin 3 → ℂ)) :
      antilinearPart ((T.restrictScalars ℝ).comp B) =
        (T.restrictScalars ℝ).comp (antilinearPart B) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [antilinearPart, LinearMap.coe_mk, AddHom.coe_mk, smul_apply, add_apply,
      comp_apply, coe_restrictScalars', map_smul, map_add]
  have hint (t : spinorSections (Fin 3 → ℂ) L) (ℓ : TotalSpace ℂ L) :
      spinorDelBar L soThreeAdjoint (A : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) (e.symm t) ℓ =
        ((g.toFun ℓ.proj).restrictScalars ℝ).comp
          (spinorDelBar L soThreeAdjoint (A' : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) t ℓ) := by
    have ht := ((t.2 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ))))).mdifferentiableAt (x := ℓ) hn
    have hpl := hp.mdifferentiableAt (x := ℓ) hn
    have hg := g.contMDiff_toFun.mdifferentiableAt (x := ℓ.proj) hn
    have hB : HasFDerivAt (fun p : ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) × (Fin 3 → ℂ) ↦ p.1 p.2)
        ((isBoundedBilinearMap_apply.deriv
          (g.toFun ℓ.proj, spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) ℓ)).restrictScalars ℝ)
        (g.toFun ℓ.proj, spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) ℓ) :=
      (isBoundedBilinearMap_apply.hasFDerivAt _).restrictScalars ℝ
    have hgt := (hasMFDerivAt_iff_hasFDerivAt.2 hB).comp ℓ
      ((hg.comp ℓ hpl).hasMFDerivAt.prodMk ht.hasMFDerivAt)
    have hch := mfderiv_comp ℓ hg hpl
    have hlaw (v : ℂ) (r : Fin 3 → ℂ) :
        g.toFun ℓ.proj (soThreeAdjoint ((A' : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) ℓ.proj v) r) =
          soThreeAdjoint ((A : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) ℓ.proj v) (g.toFun ℓ.proj r) +
            (show (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) from
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) g.toFun ℓ.proj v) r := by
      have hc (y : Fin 3 → ℂ) : g.toFun ℓ.proj (g.invFun ℓ.proj y) = y :=
        congr($(g.comp_invFun ℓ.proj) y)
      rw [g.map_gaugeField ℓ.proj v]
      simp only [add_apply, comp_apply, map_add, hc]
      exact congrArg (_ + ·) (hc _)
    change antilinearPart _ = ((g.toFun ℓ.proj).restrictScalars ℝ).comp (antilinearPart _)
    rw [← hcomm]
    refine congrArg antilinearPart ?_
    have hs : (((spinorEval L).domRestrict (spinorSections (Fin 3 → ℂ) L)).codRestrict
        (smoothSections (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (TotalSpace ℂ L) (Fin 3 → ℂ)) (fun w ↦ w.2)
          (e.symm t) : TotalSpace ℂ L → Fin 3 → ℂ) =
        (fun p : ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) × (Fin 3 → ℂ) ↦ p.1 p.2) ∘
          (fun ℓ ↦ ((g.toFun ∘ TotalSpace.proj) ℓ,
            spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) ℓ)) := rfl
    rw [hs, hgt.mfderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change g.toFun ℓ.proj (show Fin 3 → ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin 3 → ℂ) (spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ))) ℓ v) +
        (show (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (g.toFun ∘ TotalSpace.proj) ℓ v)
            (spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) ℓ) +
          soThreeAdjoint ((A : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) ℓ.proj
            (show ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) TotalSpace.proj ℓ v))
            (g.toFun ℓ.proj (spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) ℓ)) =
      g.toFun ℓ.proj ((show Fin 3 → ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin 3 → ℂ) (spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ))) ℓ v) +
        soThreeAdjoint ((A' : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) ℓ.proj
          (show ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) TotalSpace.proj ℓ v))
          (spinorEval L (t : ∀ x, L x →ₗ[ℂ] (Fin 3 → ℂ)) ℓ))
    rw [hch, map_add, hlaw]
    exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
  have hker (w : spinorSections (Fin 3 → ℂ) L) :
      spinorDelBar L soThreeAdjoint (A : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) w = 0 ↔
        spinorDelBar L soThreeAdjoint (A' : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) (e w) = 0 := by
    have h := hint (e w)
    rw [e.symm_apply_apply] at h
    have hc (x : Y) (y : Fin 3 → ℂ) : g.invFun x (g.toFun x y) = y :=
      congr($(g.invFun_comp x) y)
    refine ⟨fun h0 ↦ funext fun ℓ ↦ ContinuousLinearMap.ext fun v ↦ ?_,
      fun h0 ↦ funext fun ℓ ↦ ?_⟩
    · have h1 := congrArg (fun B : ℂ × ℂ →L[ℝ] (Fin 3 → ℂ) ↦ g.invFun ℓ.proj (B v)) (h ℓ)
      simp only [h0, Pi.zero_apply, zero_apply, map_zero, comp_apply, coe_restrictScalars',
        hc] at h1
      exact h1.symm
    · rw [h ℓ, h0, Pi.zero_apply, comp_zero]
  have hD (A₀ : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) (k : spinorKernel L soThreeAdjoint A₀) :
      spinorDelBar L soThreeAdjoint (A₀ : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) k.1.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp k.2)
  have hmem (A₀ : gaugeFields 𝓘(ℝ, ℂ) Y (Fin 3 → ℝ)) (w : spinorSections (Fin 3 → ℂ) L)
      (hw : spinorDelBar L soThreeAdjoint (A₀ : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) w = 0) :
      w ∈ (spinorForms (Fin 3 → ℂ) L).comap (spinorDelBar L soThreeAdjoint A₀) := by
    rw [Submodule.mem_comap, hw]
    exact zero_mem _
  have hker' (w : spinorSections (Fin 3 → ℂ) L)
      (hw : spinorDelBar L soThreeAdjoint (A' : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) w = 0) :
      spinorDelBar L soThreeAdjoint (A : Y → ℂ →L[ℝ] (Fin 3 → ℝ)) (e.symm w) = 0 :=
    (hker (e.symm w)).2 (by rw [e.apply_symm_apply]; exact hw)
  let eK : spinorKernel L soThreeAdjoint A ≃ₗ[ℂ] spinorKernel L soThreeAdjoint A' :=
    { toFun k := ⟨⟨e k.1.1, hmem A' _ ((hker k.1.1).1 (hD A k))⟩,
        LinearMap.mem_ker.mpr (Subtype.ext ((hker k.1.1).1 (hD A k)))⟩
      invFun k := ⟨⟨e.symm k.1.1, hmem A _ (hker' k.1.1 (hD A' k))⟩,
        LinearMap.mem_ker.mpr (Subtype.ext (hker' k.1.1 (hD A' k)))⟩
      map_add' _ _ := Subtype.ext (Subtype.ext (map_add e _ _))
      map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul e _ _))
      left_inv _ := Subtype.ext (Subtype.ext (e.symm_apply_apply _))
      right_inv _ := Subtype.ext (Subtype.ext (e.apply_symm_apply _)) }
  (Module.detLineCongr eK.symm).dualMap

end CauchyRiemann
