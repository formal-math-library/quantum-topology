import Canon.ClassicalLanglands.Picard.Rigidified
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Base change of schemes over a base in the second factor

For a map `f : T ⟶ S` over `B` the square formed by `X ◁ f` and the projections is cartesian, so
`X ◁ f` is an open immersion with range over the range of `f` if `f` is one. The section given by
a point of `X` splits the projection.

## Main results

* `AlgebraicGeometry.isPullback_whiskerLeft_left`, `AlgebraicGeometry.opensRange_whiskerLeft_left`.
* `AlgebraicGeometry.sectionAlong_snd`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {X : Over B}

lemma isPullback_whiskerLeft_left (X : Over B) {S T : Over B} (f : T ⟶ S) :
    IsPullback (X ◁ f).left (snd X T).left (snd X S).left f.left := by
  have h : IsPullback ((X ◁ f).left ≫ pullback.fst X.hom S.hom) (pullback.snd X.hom T.hom) X.hom
      (f.left ≫ S.hom) := by
    rw [Over.whiskerLeft_left_fst, Over.w f]
    exact IsPullback.of_hasPullback X.hom T.hom
  exact IsPullback.of_right h (Over.whiskerLeft_left_snd f) (IsPullback.of_hasPullback X.hom S.hom)

instance (X : Over B) {S T : Over B} (f : T ⟶ S) [IsOpenImmersion f.left] :
    IsOpenImmersion (X ◁ f).left :=
  MorphismProperty.of_isPullback (isPullback_whiskerLeft_left X f).flip inferInstance

lemma opensRange_whiskerLeft_left (X : Over B) {S T : Over B} (f : T ⟶ S)
    [IsOpenImmersion f.left] :
    (X ◁ f).left.opensRange = (snd X S).left ⁻¹ᵁ f.left.opensRange := by
  rw [← Scheme.Hom.image_top_eq_opensRange, ← Scheme.Hom.image_top_eq_opensRange,
    ← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (isPullback_whiskerLeft_left X f).flip ⊤]
  rfl

lemma sectionAlong_snd (x : 𝟙_ (Over B) ⟶ X) (S : Over B) :
    (sectionAlong x S).left ≫ (snd X S).left = 𝟙 S.left := by
  rw [← Over.comp_left, sectionAlong, lift_snd]
  rfl

end AlgebraicGeometry
