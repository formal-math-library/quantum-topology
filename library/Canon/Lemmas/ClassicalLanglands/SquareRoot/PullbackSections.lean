/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicGeometry/Restrict.lean
  Copyright (c) 2021 Andrew Yang. Authors: Andrew Yang
-/
/-
Sections of a fibre product over affine open sets.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Sections of a fibre product over affine open sets

Over affine open sets the functions on a fibre product are the tensor product of the functions on
the factors over those on the base, in the form of a bijective map out of a tensor product of
algebras. The base ring may be given by any ring isomorphic to the functions on the open set of
the base, as is the case for `Spec R`.

## Main results

* `Algebra.TensorProduct.bijective_lift_of_isPushout`
* `AlgebraicGeometry.bijective_lift_sections`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

/-- Algebra maps from the two sides of a pushout square of rings give a bijection from the tensor
product. -/
theorem Algebra.TensorProduct.bijective_lift_of_isPushout {R A B C : Type u} [CommRing R]
    [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    (φ : A →ₐ[R] C) (ψ : B →ₐ[R] C)
    (h : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R B))
      (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)) :
    Function.Bijective (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _) := by
  let h₀ := CommRingCat.isPushout_tensorProduct R A B
  have e : CommRingCat.ofHom (R := A ⊗[R] B)
      (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _).toRingHom =
        (h₀.isoIsPushout _ _ h).hom := by
    refine h₀.hom_ext ?_ ?_
    · rw [IsPushout.inl_isoIsPushout_hom]
      ext a
      simp
    · rw [IsPushout.inr_isoIsPushout_hom]
      ext b
      simp
  have : IsIso (CommRingCat.ofHom (R := A ⊗[R] B)
      (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _).toRingHom) := by
    rw [e]; infer_instance
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (R := A ⊗[R] B)
    (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _).toRingHom)

namespace AlgebraicGeometry

/-- The sections of a fibre product over affine open sets are a tensor product: given ring
structures over a ring `R` isomorphic to the sections on the base, compatible with the two
restriction maps, the map from `A ⊗[R] B` is bijective. -/
theorem bijective_lift_sections {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S}
    {iY : Y ⟶ T} (H : IsPullback g iY iX f) {US : S.Opens} {UT : T.Opens} {UX : X.Opens}
    {UY : Y.Opens} (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT) (hUX : IsAffineOpen UX)
    (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US) (hUY : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)
    {R : Type u} [CommRing R] [Algebra R Γ(X, UX)] [Algebra R Γ(T, UT)] [Algebra R Γ(Y, UY)]
    (e : CommRingCat.of R ≅ Γ(S, US))
    (hX : CommRingCat.ofHom (algebraMap R Γ(X, UX)) = e.hom ≫ iX.appLE US UX hUSX)
    (hT : CommRingCat.ofHom (algebraMap R Γ(T, UT)) = e.hom ≫ f.appLE US UT hUST)
    (φ : Γ(X, UX) →ₐ[R] Γ(Y, UY)) (ψ : Γ(T, UT) →ₐ[R] Γ(Y, UY))
    (hφ : CommRingCat.ofHom φ.toRingHom = g.appLE UX UY (by simp [hUY]))
    (hψ : CommRingCat.ofHom ψ.toRingHom = iY.appLE UT UY (by simp [hUY])) :
    Function.Bijective (Algebra.TensorProduct.lift φ ψ fun _ _ ↦ Commute.all _ _) := by
  refine Algebra.TensorProduct.bijective_lift_of_isPushout φ ψ ?_
  have hp := (isIso_pushoutSection_iff H hUST hUSX hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY hUS hUT hUX)
  refine hp.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [hX]
  · simp [hT]
  · simpa using hφ.symm
  · simpa using hψ.symm

end AlgebraicGeometry
