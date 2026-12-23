import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies
import Canon.Lemmas.RingTheory.TensorLocalizationAway
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FiniteStability

/-!
# Covers with localising restrictions

An affine cover in which every smaller open is cut out of a larger one by inverting one function,
with finitely generated rings of functions, has Noetherian rings and flat restrictions.  Such
covers are closed under products.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.IsLocalizing`: the condition.
* the instances for a point, for a product, and of `IsNoetherianFlat`.
-/

open TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- The rings are finitely generated and the restrictions invert one element. -/
class IsLocalizing (X : GradedRingDiagram P) : Prop where
  finiteType : ∀ U, Algebra.FiniteType ℂ (X.ring U)
  exists_away : ∀ {U V : P} (h : U ≤ V), ∃ g : X.ring U,
    letI := (X.res h).toRingHom.toAlgebra
    IsLocalization.Away g (X.ring V)

instance (X : GradedRingDiagram P) [hX : IsLocalizing X] : IsNoetherianFlat X where
  isNoetherianRing U := Algebra.FiniteType.isNoetherianRing ℂ _ (h := hX.finiteType U)
  flat {U V} h := by
    obtain ⟨g, hg⟩ := hX.exists_away h
    let := (X.res h).toRingHom.toAlgebra
    exact IsLocalization.flat (X.ring V) (Submonoid.powers g)

instance : IsLocalizing point where
  finiteType _ := inferInstanceAs (Algebra.FiniteType ℂ ℂ)
  exists_away _ := ⟨(1 : ℂ),
    show IsLocalization.Away (1 : ℂ) ℂ from
      IsLocalization.away_of_isUnit_of_bijective ℂ isUnit_one Function.bijective_id⟩

instance (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) [hX : IsLocalizing X]
    [hY : IsLocalizing Y] : IsLocalizing (X.prod Y) where
  finiteType U := by
    have := hX.finiteType U.1
    have := hY.finiteType U.2
    have h : Algebra.FiniteType (X.ring U.1) (X.ring U.1 ⊗[ℂ] Y.ring U.2) :=
      Algebra.FiniteType.baseChange (B := X.ring U.1)
    show Algebra.FiniteType ℂ (X.ring U.1 ⊗[ℂ] Y.ring U.2)
    exact Algebra.FiniteType.trans (S := X.ring U.1) ‹_› h
  exists_away h := by
    obtain ⟨g, hg⟩ := hX.exists_away h.1
    obtain ⟨k, hk⟩ := hY.exists_away h.2
    exact ⟨_, Algebra.TensorProduct.isLocalizationAway_map (X.res h.1) (Y.res h.2) g k hg hk⟩

end AlgebraicGeometry.GradedRingDiagram
