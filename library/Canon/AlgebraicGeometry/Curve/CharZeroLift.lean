import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.WittVector.Domain

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

/-- The closed point `Spec k → Spec W(k)` of the spectrum of the Witt vectors of `k`: the spectrum
of the reduction map `W(k) → k`, `(a₀, a₁, …) ↦ a₀` (Mathlib's `WittVector.constantCoeff`), whose
kernel is the image `V(W(k))` of Verschiebung; it equals `(p)` when `k` is perfect of
characteristic `p`. Fibre products along it are the special fibres of schemes over `W(k)`.
See more: agkrrv-restricted-variation, §9.6.1.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
noncomputable def wittVectorSpecialPoint : Spec (.of k) ⟶ Spec (.of (WittVector p k)) :=
  Spec.map (CommRingCat.ofHom WittVector.constantCoeff)

variable [CharP k p]

/-- The geometric generic point `Spec k′ → Spec W(k)` of the spectrum of the Witt vectors of a
field `k` of characteristic `p`, where `k′` is an algebraic closure of the fraction field of the
domain `W(k)` (a field of characteristic `0`). It is the spectrum of the embedding `W(k) → k′`.
See more: agkrrv-restricted-variation, §9.6.1.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
noncomputable def wittVectorGeometricGenericPoint :
    Spec (.of (AlgebraicClosure (FractionRing (WittVector p k)))) ⟶
      Spec (.of (WittVector p k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (WittVector p k) (AlgebraicClosure (FractionRing (WittVector p k)))))

variable {k}

/-- A lift to characteristic zero (over the Witt vectors) of a scheme `f : X ⟶ Spec k` over a field
`k`, with no `CharP k p` (characteristic `p` is the intended case): a scheme `X_R` with a
morphism `X_R → Spec W(k)` that is proper and smooth of relative dimension `1` (a smooth proper
relative curve), with an isomorphism `X_R ×_{Spec W(k)} Spec k ≅ X` of schemes over `k`. Such
a lift exists only if `X` is a smooth proper curve over `k`, and it is not unique.
See more: agkrrv-restricted-variation, §9.6.1.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
structure Scheme.Hom.CharZeroLift {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) where
  /-- The lifted curve `X_R`. -/
  total : Scheme.{u}
  /-- The structure morphism `X_R → Spec W(k)`. -/
  hom : total ⟶ Spec (.of (WittVector p k))
  /-- `X_R` is proper over `W(k)`. -/
  isProper_hom : IsProper hom
  /-- `X_R` is smooth of relative dimension `1` over `W(k)`. -/
  smoothOfRelativeDimension_hom : SmoothOfRelativeDimension 1 hom
  /-- The identification of the special fibre `X_R ×_{W(k)} Spec k` with `X`. -/
  specialFibreIso : pullback hom (wittVectorSpecialPoint p k) ≅ X
  /-- The identification of the special fibre with `X` is an isomorphism over `Spec k`. -/
  specialFibreIso_hom_comp :
    specialFibreIso.hom ≫ f = pullback.snd hom (wittVectorSpecialPoint p k)

variable {p}

/-- The curve `X′` in characteristic zero attached to a lift `X_R` of a curve `X` over `k`: the
base change `X_R ×_{Spec W(k)} Spec k′` to an algebraic closure `k′` of `Frac W(k)`, as a scheme
over `Spec k′` (an object of `Over (Spec k′)`, the type read off the geometric generic point).
See more: agkrrv-restricted-variation, §9.6.1.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
noncomputable def Scheme.Hom.CharZeroLift.geometricGenericFibre {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (L : f.CharZeroLift p) :=
  Over.mk (pullback.snd L.hom (wittVectorGeometricGenericPoint p k))

end AlgebraicGeometry
