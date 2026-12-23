/-
Actions and torsors of isomorphic affine group schemes.
-/
import Canon.Lemmas.AffineGroup.Torsor.Basic
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction

/-!
# Actions and torsors of isomorphic affine group schemes

An action of an affine group scheme gives one of every group scheme with a homomorphism to it.  The
points act through the homomorphism, and for an isomorphism torsors stay torsors.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.GroupSchemeAction

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A : Type*} [CommRing A] [Algebra k A] {P : RightComodule k H A}
  {H' : Type*} [CommRing H'] [HopfAlgebra k H']

/-- The points act through the homomorphism. -/
theorem automorphisms_corestrict (hP : P.IsAlgebraCoaction) (φ : H →ₐc[k] H')
    (g : WithConv (H' →ₐ[k] k)) : automorphisms (isAlgebraCoaction_corestrict hP φ) g =
      automorphisms hP (toConv (g.ofConv.comp (φ : H →ₐ[k] H'))) :=
  AlgEquiv.ext fun a ↦ congrArg (TensorProduct.rid k A) (LinearMap.lTensor_comp_apply A
    g.ofConv.toLinearMap φ.toCoalgHom.toLinearMap (P.coact a)).symm

/-- A torsor under a group scheme is one under every isomorphic group scheme. -/
theorem isTorsor_corestrict {hP : P.IsAlgebraCoaction} {B : Type*} [CommRing B] [Algebra k B]
    [Algebra B A] [IsScalarTower k B A] (hB : hP.IsTorsor B) (e : H ≃ₐc[k] H') :
    (isAlgebraCoaction_corestrict hP (e : H →ₐc[k] H')).IsTorsor B := by
  let E : A ⊗[k] H ≃ₐ[k] A ⊗[k] H' := Algebra.TensorProduct.congr .refl (e : H ≃ₐ[k] H')
  have hE : ∀ a, (P.corestrict (e : H →ₐc[k] H').toCoalgHom).coact a = E (P.coact a) :=
    fun _ ↦ rfl
  have hinv : (P.corestrict (e : H →ₐc[k] H').toCoalgHom).IsInvariantOver B := fun b ↦ by
    rw [RightComodule.mem_invariants, hE, RightComodule.mem_invariants.1 (hB.isInvariantOver b)]
    simp [E]
  refine ⟨hinv, hB.faithfullyFlat, ?_⟩
  have h : ⇑((isAlgebraCoaction_corestrict hP (e : H →ₐc[k] H')).relShear hinv) =
      E ∘ hP.relShear hB.isInvariantOver := funext fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [Function.comp_apply, map_add] at hu hv ⊢; rw [hu, hv]
    | tmul a b =>
      rw [Function.comp_apply, RightComodule.IsAlgebraCoaction.relShear_tmul,
        RightComodule.IsAlgebraCoaction.relShear_tmul, map_mul, hE]
      simp [E]
  rw [h]
  exact E.bijective.comp hB.bijective_relShear

end ComplementaryLemmas.GroupSchemeAction
