import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorDescent
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# The associated module of a torsor and a representation is a vector bundle

A module whose base change along a faithfully flat algebra is finite projective is finite
projective. With the descent along torsors this gives that the equivariant elements of `B ⊗ V`
are a finite projective module over `A`, for a finite projective comodule `V`.
-/

open TensorProduct

namespace Module.FaithfullyFlat

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
  [AddCommGroup M] [Module A M]

/-- A module is finite projective if its base change along a faithfully flat algebra is. -/
theorem finite_projective_of_tensorProduct [Module.Finite B (B ⊗[A] M)]
    [Module.Projective B (B ⊗[A] M)] : Module.Finite A M ∧ Module.Projective A M := by
  have hfin : Module.Finite A M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  have hflat : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  refine ⟨hfin, ?_⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  have hK : Module.Finite B (B ⊗[A] LinearMap.ker f) := by
    let g := AlgebraTensorModule.lTensor B B f
    let ι := AlgebraTensorModule.lTensor B B (LinearMap.ker f).subtype
    have hg : Function.Surjective g := LinearMap.lTensor_surjective B hf
    have hι : Function.Injective ι :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
    have hex : Function.Exact ι g :=
      Module.Flat.lTensor_exact (M := B) (LinearMap.exact_subtype_ker_map f)
    have := Module.finitePresentation_of_projective B (B ⊗[A] M)
    have hfg : (LinearMap.ker g).FG := Module.FinitePresentation.fg_ker g hg
    rw [LinearMap.exact_iff.1 hex, ← Module.Finite.iff_fg] at hfg
    exact Module.Finite.equiv (LinearEquiv.ofInjective ι hι).symm
  have hKA : Module.Finite A (LinearMap.ker f) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  have : Module.FinitePresentation A M :=
    Module.finitePresentation_of_free_of_surjective f hf (Module.Finite.iff_fg.1 hKA)
  exact Module.Flat.projective_of_finitePresentation

end Module.FaithfullyFlat

namespace RightComodule

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B] {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [Module.Projective k V] (δ : RightComodule k H V) (ρ : B →ₐ[A] B ⊗[k] H)

/-- The equivariant elements of `B ⊗ V` form a finite projective module over `A`. -/
theorem finite_projective_equivariantElements [Module.FaithfullyFlat A B] [Module.Flat k B]
    (hassoc : ∀ b, TensorProduct.assoc k B H H
      ((ρ.restrictScalars k).toLinearMap.rTensor H (ρ b)) =
        (Coalgebra.comul (R := k) (A := H)).lTensor B (ρ b))
    (hcounit : ∀ b, TensorProduct.rid k B ((Coalgebra.counit (R := k) (A := H)).lTensor B (ρ b)) = b)
    (hsh : Function.Bijective (shearMap ρ)) :
    Module.Finite A (δ.equivariantElements ρ) ∧ Module.Projective A (δ.equivariantElements ρ) := by
  let e := LinearEquiv.ofBijective _
    (δ.bijective_liftBaseChange_equivariantElements ρ hassoc hcounit hsh)
  have : Module.Finite B (B ⊗[A] δ.equivariantElements ρ) := Module.Finite.equiv e.symm
  have : Module.Projective B (B ⊗[A] δ.equivariantElements ρ) := Module.Projective.of_equiv e.symm
  exact Module.FaithfullyFlat.finite_projective_of_tensorProduct (A := A) (B := B)
    (M := δ.equivariantElements ρ)

end RightComodule
