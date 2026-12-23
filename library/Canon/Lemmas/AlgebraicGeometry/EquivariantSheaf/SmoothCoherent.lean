/-
Derived pullbacks and tensor products on smooth covers.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorCoherent
import Canon.Lemmas.RingTheory.RegularLocal.SmoothDimension

/-!
# Bounded coherent objects on smooth covers

A smooth algebra over a field of characteristic zero is regular of finite Krull dimension, so its
finite modules have bounded projective dimension.  Hence, for finite covers with smooth rings of
functions, the derived pullback along any equivariant morphism to the cover and the derived tensor
product keep bounded coherent cohomology.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_derivedPullback_of_smooth`
* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_derivedTensor_of_smooth`
-/

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- **Derived pullback to a finite smooth cover keeps bounded coherent cohomology.** -/
theorem isBoundedCoherent_derivedPullback_of_smooth [Finite Q] [IsLocalizing X] [IsLocalizing Y]
    (φ : Map X Y) (hY : ∀ V, Algebra.Smooth ℂ (Y.ring V)) {A : DerivedCategory Y.Modules}
    (hA : isBoundedCoherent Y A) : isBoundedCoherent X ((derivedPullback φ).obj A) := by
  choose d hd using fun V =>
    have := hY V
    Algebra.Smooth.exists_hasProjectiveDimensionLE ℂ (Y.ring V)
  obtain ⟨m, hm⟩ := (Set.finite_range d).bddAbove
  exact isBoundedCoherent_derivedPullback φ m (fun V N hN =>
    have := hd V N hN
    hasProjectiveDimensionLT_of_ge _ (d V + 1) _ (Nat.succ_le_succ (hm ⟨V, rfl⟩))) hA

/-- The rings of a product of smooth covers are smooth. -/
theorem smooth_prod_ring (hX : ∀ U, Algebra.Smooth ℂ (X.ring U))
    (hY : ∀ V, Algebra.Smooth ℂ (Y.ring V)) (U : P × Q) :
    Algebra.Smooth ℂ ((X.prod Y).ring U) := by
  have := hX U.1
  have := hY U.2
  have : Algebra.Smooth (X.ring U.1) (X.ring U.1 ⊗[ℂ] Y.ring U.2) := inferInstance
  exact Algebra.Smooth.comp ℂ (X.ring U.1) (X.ring U.1 ⊗[ℂ] Y.ring U.2)

/-- **The derived tensor product on a finite smooth cover keeps bounded coherent cohomology.** -/
theorem isBoundedCoherent_derivedTensor_of_smooth [Finite P] [IsLocalizing X]
    (hX : ∀ U, Algebra.Smooth ℂ (X.ring U)) {A B : DerivedCategory X.Modules}
    (hA : isBoundedCoherent X A) (hB : isBoundedCoherent X B) :
    isBoundedCoherent X (((derivedTensor X).obj A).obj B) :=
  isBoundedCoherent_derivedPullback_of_smooth (Map.diagonal X) (smooth_prod_ring hX hX)
    (isBoundedCoherent_derivedExternalProduct hA hB)

end AlgebraicGeometry.GradedRingDiagram
