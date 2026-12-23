/-
Injective maps of affine torsors and factorisations through them.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Mathlib.RingTheory.Flat.Basic

/-!
# Injective maps of torsors

A map of torsors over an injective map of the bases is injective, as a torsor is flat over its
base.  An algebra map whose composite with an injective map of torsors is a map of torsors is
one itself, and the torsor property passes along an isomorphism of the bases.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.injective`
* `HopfAlgebra.AffineTorsor.Hom.ofComp`
* `RightComodule.IsAlgebraCoaction.IsTorsor.of_base_equiv`
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B B' C : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing C] [Algebra k C]
  {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- A map of torsors over an injective map of bases is injective. -/
theorem injective (c : Hom ψ T T') (hψ : Function.Injective ψ) :
    Function.Injective c.toAlgHom := by
  let _ : Algebra B B' := ψ.toAlgebra
  have := T.isTorsor.faithfullyFlat
  obtain ⟨e, he⟩ := c.exists_equiv_tmul
  intro a a' h
  have hrw : ∀ a, c.toAlgHom a = e (1 ⊗ₜ[B] a) := fun a ↦ by rw [he, map_one, one_mul]
  rw [hrw, hrw] at h
  exact Algebra.TensorProduct.includeRight_injective (A := B') (B := T.A) hψ (e.injective h)

/-- An algebra map into the source of an injective map of torsors is a map of torsors when its
composite is one. -/
def ofComp (j : Hom ψ T T') (hj : Function.Injective j.toAlgHom) {χ : C →ₐ[k] B}
    {χ' : C →ₐ[k] B'} (hχ : ∀ c, χ' c = ψ (χ c)) {U : AffineTorsor k H C} (g : Hom χ' U T')
    (f : U.A →ₐ[k] T.A) (hf : ∀ a, j.toAlgHom (f a) = g.toAlgHom a) : Hom χ U T where
  toAlgHom := f
  isEquivariant := LinearMap.ext fun a ↦ by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) j.toAlgHom.toLinearMap hj ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← LinearMap.rTensor_comp_apply, j.isEquivariant.apply,
      show j.toAlgHom.toLinearMap ∘ₗ f.toLinearMap = g.toAlgHom.toLinearMap from
        LinearMap.ext hf, g.isEquivariant.apply]
    exact congrArg T'.coaction.coact (hf a).symm
  map_algebraMap c := hj <| by
    rw [hf, g.map_algebraMap, j.map_algebraMap, hχ]

end HopfAlgebra.AffineTorsor.Hom

namespace RightComodule.IsAlgebraCoaction.IsTorsor

variable {k H R R' A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A] [Algebra k A]
  [Algebra R A] [IsScalarTower k R A] [Algebra R' A] [IsScalarTower k R' A]
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- The torsor property passes along an isomorphism of the bases. -/
theorem of_base_equiv (h : hP.IsTorsor R) (e : R' ≃+* R)
    (he : ∀ r, algebraMap R' A r = algebraMap R A (e r)) : hP.IsTorsor R' := by
  have hinv : P.IsInvariantOver R' := fun r ↦ he r ▸ h.isInvariantOver (e r)
  refine ⟨hinv, ?_, h.bijective_relShear_of_isEquivariant hP hinv (AlgHom.id k A)
    (LinearMap.ext fun a ↦ by simp [AlgHom.toLinearMap_id]) (fun r ↦ ⟨e.symm r, ?_⟩)
    fun u v _ huv ↦ huv⟩
  · let _ : Algebra R' R := e.toRingHom.toAlgebra
    have : IsScalarTower R' R A := .of_algebraMap_eq he
    have : Module.FaithfullyFlat R' R := .of_linearEquiv R' R'
      { e.symm with map_smul' := fun r x ↦ e.injective <| by simp [Algebra.smul_def,
          RingHom.algebraMap_toAlgebra] }
    have := h.faithfullyFlat
    exact Module.FaithfullyFlat.trans R' R A
  · rw [he, e.apply_symm_apply, AlgHom.id_apply]

end RightComodule.IsAlgebraCoaction.IsTorsor

end
