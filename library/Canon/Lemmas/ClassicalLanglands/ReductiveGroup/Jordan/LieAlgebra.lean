/-
The Jordan decomposition in the Lie algebra of an affine algebraic group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Jordan.SemisimplePart
import Canon.Lemmas.Hopf.SmoothReduced

/-!
# Jordan decomposition in the Lie algebra

Every element `ξ` of the Lie algebra of an affine algebraic group in characteristic zero has a
semisimple part in the Lie algebra, acting on every comodule as the semisimple part of the
action of `ξ`: the semisimple part of the invariant derivation of `ξ` is a derivation commuting
with left translations, hence invariant.

## Main results

* `RightComodule.iSup_maxGenEigenspace_convAction`: linear forms act locally finitely.
* `HopfAlgebra.PointDerivation.semisimplePart` and
  `RightComodule.lieAction_semisimplePart`.
* `RightComodule.lieAction_self_injective`: the Lie algebra acts faithfully on the functions.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace RightComodule

open HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {M : Type*} [AddCommGroup M] [Module k M] (P : RightComodule k H M)

/-- A linear form acts on a comodule locally finitely, so its generalised eigenspaces span. -/
theorem iSup_maxGenEigenspace_convAction [IsAlgClosed k] (φ : WithConv (H →ₗ[k] k)) :
    ⨆ μ, (P.convAction φ).maxGenEigenspace μ = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m ↦ ?_
  obtain ⟨W, hmW, hWfin, hW⟩ := P.exists_finite_stable m
  let f : Module.End k W := (P.convAction φ).restrict fun x hx ↦ hW.convAction_mem φ hx
  have hm : (⟨m, hmW⟩ : W) ∈ ⨆ μ, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    trivial
  suffices h : ∀ x ∈ ⨆ μ, f.maxGenEigenspace μ,
      (x : M) ∈ ⨆ μ, (P.convAction φ).maxGenEigenspace μ from h _ hm
  intro x hx
  induction hx using Submodule.iSup_induction' with
  | mem μ y hy =>
    exact Submodule.mem_iSup_of_mem μ
      (Module.End.intertwine_mem_maxGenEigenspace (L := W.subtype) (fun v ↦ rfl) hy)
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz

/-- The Lie algebra acts on a comodule locally finitely. -/
theorem iSup_maxGenEigenspace_lieAction [IsAlgClosed k] (ξ : PointDerivation k H) :
    ⨆ μ, (P.lieAction ξ).maxGenEigenspace μ = ⊤ :=
  P.iSup_maxGenEigenspace_convAction _

/-- The Lie algebra acts faithfully on the functions. -/
theorem lieAction_self_injective :
    Function.Injective (RightComodule.self k H).lieAction := fun ξ η h ↦
  PointDerivation.ext fun f ↦ by
    have h' := congrArg (fun φ ↦ counit (R := k) (φ f)) h
    simpa [lieAction_apply, convAction_self, counit_formTranslate] using h'

end RightComodule

namespace HopfAlgebra

variable {k : Type*} [Field k] [IsAlgClosed k] {H : Type*} [CommRing H] [HopfAlgebra k H]

namespace PointDerivation

/-- The generalised eigenspaces of an invariant derivation span the functions. -/
theorem iSup_maxGenEigenspace_invariantDerivation (ξ : PointDerivation k H) :
    ⨆ μ, Module.End.maxGenEigenspace (invariantDerivation k H ξ : H →ₗ[k] H) μ = ⊤ :=
  (RightComodule.self k H).iSup_maxGenEigenspace_convAction (toConv (toForm k H ξ))

/-- The semisimple part of an element of the Lie algebra: the value at the unit of the semisimple
part of its invariant derivation. -/
def semisimplePart (ξ : PointDerivation k H) : PointDerivation k H :=
  PointDerivation.mk
    (counit (R := k) ∘ₗ Module.End.semisimplePart (invariantDerivation k H ξ : H →ₗ[k] H)
      (iSup_maxGenEigenspace_invariantDerivation ξ))
    fun a b ↦ by
      simp only [LinearMap.comp_apply,
        Derivation.semisimplePart_leibniz _ (iSup_maxGenEigenspace_invariantDerivation ξ),
        map_add, Bialgebra.counit_mul]
      ring

variable [CharZero k] [Algebra.FiniteType k H]

/-- The semisimple part of an invariant derivation is the invariant derivation of the semisimple
part. -/
theorem formTranslate_semisimplePart (ξ : PointDerivation k H) :
    formTranslate k H (toConv (toForm k H ξ.semisimplePart)) =
      Module.End.semisimplePart (invariantDerivation k H ξ : H →ₗ[k] H)
        (iSup_maxGenEigenspace_invariantDerivation ξ) := by
  have : Algebra.Smooth k H := smooth_of_charZero
  refine LinearMap.ext fun f ↦ sub_eq_zero.1
    (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun g ↦ ?_)
  have hS := Module.End.semisimplePart_intertwine
    (iSup_maxGenEigenspace_invariantDerivation ξ) (iSup_maxGenEigenspace_invariantDerivation ξ)
    (leftShift g).toLinearMap (fun v ↦ (formTranslate_leftShift g _ v).symm) f
  rw [map_sub, sub_eq_zero]
  have h1 : g (formTranslate k H (toConv (toForm k H ξ.semisimplePart)) f) =
      toForm k H ξ.semisimplePart (leftShift g f) := by
    have h := apply_formTranslate (toConv g.toLinearMap) (toConv (toForm k H ξ.semisimplePart)) f
    rw [← apply_leftShift_linear g (toConv (toForm k H ξ.semisimplePart)) f] at h
    exact h
  rw [h1, semisimplePart, toForm_mk, LinearMap.comp_apply]
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply] at hS
  rw [← hS]
  have h := apply_leftShift g (Bialgebra.counitAlgHom k H)
    (Module.End.semisimplePart (invariantDerivation k H ξ : H →ₗ[k] H)
      (iSup_maxGenEigenspace_invariantDerivation ξ) f)
  rw [show toConv g * toConv (Bialgebra.counitAlgHom k H) = toConv g from mul_one _] at h
  exact h

end PointDerivation

end HopfAlgebra

namespace RightComodule

open HopfAlgebra

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {M : Type*} [AddCommGroup M] [Module k M]
  (P : RightComodule k H M)

/-- On every comodule the semisimple part acts as the semisimple part of the action. -/
theorem lieAction_semisimplePart (ξ : PointDerivation k H) :
    P.lieAction ξ.semisimplePart = Module.End.semisimplePart (P.lieAction ξ)
      (P.iSup_maxGenEigenspace_lieAction ξ) := by
  refine Module.End.ext_maxGenEigenspace (P.iSup_maxGenEigenspace_lieAction ξ) fun μ v hv ↦
    P.coact_injective ?_
  rw [Module.End.semisimplePart_apply _ (P.iSup_maxGenEigenspace_lieAction ξ) hv, map_smul,
    lieAction_apply, coact_convAction, PointDerivation.formTranslate_semisimplePart]
  let D : Module.End k H := (invariantDerivation k H ξ : H →ₗ[k] H)
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨n, hn⟩ := hv
  have key : ∀ n v, P.coact (((P.lieAction ξ - μ • (1 : Module.End k M)) ^ n) v) =
      (((D - μ • (1 : Module.End k H)) ^ n).lTensor M) (P.coact v) := by
    intro n
    induction n with
    | zero => intro v; simp [Module.End.one_eq_id]
    | succ n ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_eq_comp,
        LinearMap.lTensor_comp, LinearMap.comp_apply]
      congr 1
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
        LinearMap.lTensor_sub, LinearMap.lTensor_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply, lieAction_apply,
        coact_convAction]
      rfl
  have h0 : P.coact v ∈ LinearMap.ker (((D - μ • (1 : Module.End k H)) ^ n).lTensor M) := by
    rw [LinearMap.mem_ker, ← key, hn, map_zero]
  obtain ⟨y, hy⟩ : P.coact v ∈ LinearMap.range
      ((LinearMap.ker ((D - μ • (1 : Module.End k H)) ^ n)).subtype.lTensor M) := by
    rwa [← LinearMap.exact_iff.1 (Module.Flat.lTensor_exact M
      (LinearMap.exact_subtype_ker_map ((D - μ • (1 : Module.End k H)) ^ n)))]
  rw [← hy]
  clear hy h0
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul m x =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Submodule.subtype_apply,
      Module.End.semisimplePart_apply _ _
        ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, LinearMap.mem_ker.1 x.2⟩),
      TensorProduct.tmul_smul]

end RightComodule
