import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.DualisablePoint
import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.UnitBaseChange
import Canon.Bridge.Proofs.InfinityCat.ModuleExteriorProduct.TensorProduct
import Canon.DerivedGeometry.ExteriorProduct

/-!
# Exterior products of affine prestacks are tensor products over `Vect`

For a product `p : Spec C ⟶ Spec A`, `q : Spec C ⟶ Spec B` over a field of characteristic zero,
an exterior product of quasi-coherent sheaves exhibits those on `Spec C` as the tensor product of
those on `Spec A` and `Spec B` over those on the point: pushforward to the point and along `q`
are conservative and preserve colimits, base change holds and `q` satisfies the projection
formula.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.3.5.

## Main results

* `DerivedGeometry.Prestack.isTensorProductOverVect_of_isProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Exterior products of affine prestacks are tensor products over `Vect`.** -/
theorem isTensorProductOverVect_of_isProduct {A B C : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (p : Spec C ⟶ Spec A) (q : Spec C ⟶ Spec B) (h : IsProduct p q)
    {P : sheafPairs (Spec A) (Spec B) ⟶ sheafModule (Spec C)} (hP : IsExteriorProduct p q P) :
    IsTensorProductOverVect P := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  have hf := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨_, hy⟩ := exists_isStronglyInitial_point (k := k)
  obtain ⟨_, ha⟩ := exists_isStronglyInitial_spec hT A
  obtain ⟨_, hb⟩ := exists_isStronglyInitial_spec hT B
  obtain ⟨_, hc⟩ := exists_isStronglyInitial_spec hT C
  obtain ⟨hPq, hAq, _, _, _, ⟨GA, ⟨adjA⟩⟩, hGA⟩ :=
    exists_pushforward_of_isStronglyInitial (toPoint (Spec A)) ha hy
  obtain ⟨hBq, hCq, _, _, _, ⟨Gq, ⟨adjq⟩⟩, hGq⟩ :=
    exists_pushforward_of_isStronglyInitial q hc hb
  have hPT := InfinityCat.IsExternalTensorProduct.isModuleTensorProduct
    (C := qcohMonoidal hf (point k)) (A := qcohMonoidal hf (Spec A))
    (B := qcohMonoidal hf (Spec B)) (T := qcohMonoidal hf (Spec C))
    (isPresentablySymmetricMonoidal_of_isStronglyInitial hy)
    (isCompactlyGenerated_of_isStronglyInitial hy) (fun _ hx => isDualisable_qcoh_point hx)
    (isPresentablySymmetricMonoidal_of_isStronglyInitial ha)
    (isPresentablySymmetricMonoidal_of_isStronglyInitial hb)
    (isPresentablySymmetricMonoidal_of_isStronglyInitial hc)
    (isSymMonFunctor_pullback hf (toPoint (Spec A)))
    (isSymMonFunctor_pullback hf (toPoint (Spec B)))
    (isSymMonFunctor_pullback hf (toPoint (Spec C))) (isSymMonFunctor_pullback hf p)
    (isSymMonFunctor_pullback hf q)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    adjA (hGA GA adjA).1 (hGA GA adjA).2.1 adjq (hGq Gq adjq).1 (hGq Gq adjq).2.1
    (hGq Gq adjq).2.2
    (isExchangeEquivalence_pullback_of_isProduct p q h hPq hAq hBq hCq adjA adjq) hP.2
  exact ⟨hPT.1, hPT.2.2.2.2.2⟩

end DerivedGeometry.Prestack
