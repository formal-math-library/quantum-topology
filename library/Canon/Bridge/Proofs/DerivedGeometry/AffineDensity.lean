import Canon.Bridge.Proofs.InfinityFoundations.LeftFibrationDensity
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Prestacks as colimits of affine prestacks

The affine prestack `Spec A` is the slice under `A`, and the identity of `A` is an initial point of
it.  So maps from `Spec A` to a prestack are its points over `A`, and every prestack is the colimit
of the affine prestacks over it.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Chapter 2, 1.2.

## Main results

* `DerivedGeometry.Prestack.isExtendedAt_spec`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The inclusion of the identity point of an affine prestack is left anodyne. -/
theorem Spec.leftAnodyne_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    leftAnodyne (SSet.const (Spec.identityPoint A) : Δ[0] ⟶ (Spec A).points) := by
  have := animatedAlgebras.quasicategory k
  have h := (InfinityCat.HomInitial.isStronglyInitial_identity A).leftAnodyne
  rwa [SSet.yonedaEquiv_symm_zero] at h

/-- **Every prestack is the colimit of the affine prestacks over it.** -/
theorem isExtendedAt_spec [Quasicategory (prestacks k)] (Z : (prestacks k) _⦋0⦌) :
    InfinityCat.KanExtensions.IsExtendedAt (fun v => ∃ A, CoherentNerve.vertexOf (Spec A) = v)
      (𝟙 (prestacks k)) Z :=
  have : Quasicategory (InfinityFoundations.leftFibrationCategory (animatedAlgebras k)) :=
    ‹Quasicategory (prestacks k)›
  InfinityFoundations.isExtendedAt_leftFibrationCategory (fun A => ⟨Spec A, Spec.identityPoint A,
    ⟨A, rfl⟩, Spec.proj_identityPoint A, Spec.leftAnodyne_identityPoint A⟩) Z

end DerivedGeometry.Prestack
