/-
A cap passes pants in one way.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPants

/-!
# A cap passes pants in one way

The two passages of a cap past pants are natural in the cap and in the pants, so their equality
between identities gives it for every cap and pants.

## Main results

* `Push.Forest.capThroughSwap_eq`: the two passages are equal.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.ArrowPair Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

omit [SymmetricMonoidalBicategory M] in
/-- Compatible pairs with equal first cells have equal second cells over an identity. -/
theorem right_eq_of_left_eq {Y Z : ArrowPair M} {f g : Y ⟶ Z} {η θ : f ≅ g}
    [hη : IsCompatiblePair η.hom] [hθ : IsCompatiblePair θ.hom]
    (hl : Hom₂.left η.hom = Hom₂.left θ.hom) {k : Y.right ⟶ Y.left} (ε : k ≫ Y.hom ≅ 𝟙 Y.right) :
    Hom₂.right η.hom = Hom₂.right θ.hom := by
  have e : Y.hom ◁ Hom₂.right η.hom = Y.hom ◁ Hom₂.right θ.hom := by
    rw [← cancel_mono (Hom.square g).hom, hη.commutes, hθ.commutes, hl]
  have e' : 𝟙 Y.right ◁ Hom₂.right η.hom = 𝟙 Y.right ◁ Hom₂.right θ.hom := by
    rw [← cancel_epi (ε.hom ▷ _), ← whisker_exchange, ← whisker_exchange, comp_whiskerLeft,
      comp_whiskerLeft, e]
  simpa using e'

omit [SymmetricMonoidalBicategory M] in
/-- Compatible pairs with equal second cells have equal first cells over an identity. -/
theorem left_eq_of_right_eq {Y Z : ArrowPair M} {f g : Y ⟶ Z} {η θ : f ≅ g}
    [hη : IsCompatiblePair η.hom] [hθ : IsCompatiblePair θ.hom]
    (hr : Hom₂.right η.hom = Hom₂.right θ.hom) {k : Z.right ⟶ Z.left}
    (ε : Z.hom ≫ k ≅ 𝟙 Z.left) : Hom₂.left η.hom = Hom₂.left θ.hom := by
  have e : Hom₂.left η.hom ▷ Z.hom = Hom₂.left θ.hom ▷ Z.hom := by
    rw [← cancel_epi (Hom.square f).hom, ← hη.commutes, ← hθ.commutes, hr]
  exact whiskerRight_injective_of_iso ε e

/-- Three nested identities are the identity. -/
def tensorIdThree (a b c d : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 c) (𝟙 d))) ≅
      𝟙 (tensorObj a (tensorObj b (tensorObj c d))) :=
  tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (tensorId c d) ≪≫ tensorId b _) ≪≫ tensorId a _

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- The two ways agree at a counit which is an identity. -/
theorem capThroughSwap_unit {b c d : M} (m : tensorObj b c ⟶ d) (X : M) :
    capThroughSwap (𝟙 (unit : M)) m X = capBehind (𝟙 (unit : M)) m X := by
  let B : ArrowPair M := ⟨b, b, 𝟙 b⟩
  let C : ArrowPair M := ⟨c, c, 𝟙 c⟩
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let m' : tensorObj B C ⟶ (⟨tensorObj b c, d, m⟩ : ArrowPair M) :=
    ⟨𝟙 (tensorObj b c), m, whiskerRightIso (tensorId b c) m⟩
  have := isCompatiblePair_capThroughSwap (𝟙 (unit : ArrowPair M)) m' X'
  have := isCompatiblePair_capBehind (𝟙 (unit : ArrowPair M)) m' X'
  refine Iso.ext (right_eq_of_left_eq (η := capThroughSwap (𝟙 (unit : ArrowPair M)) m' X')
    (θ := capBehind (𝟙 (unit : ArrowPair M)) m' X') ?_
    (k := 𝟙 _) (λ_ _ ≪≫ tensorIdThree b c unit X))
  exact congrArg Iso.hom (capThroughSwap_id b c X)

set_option maxHeartbeats 1000000 in
-- The components of the pairs unfold to the cells.
/-- **A cap passes pants in one way**, whether by its square or through the exchange. -/
theorem capThroughSwap_eq {x b c d : M} (e : x ⟶ unit) (m : tensorObj b c ⟶ d) (X : M) :
    capThroughSwap e m X = capBehind e m X := by
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let D' : ArrowPair M := ⟨d, d, 𝟙 d⟩
  let m' : tensorObj (⟨b, b, 𝟙 b⟩ : ArrowPair M) ⟨c, c, 𝟙 c⟩ ⟶ D' :=
    ⟨m, m, whiskerRightIso (tensorId b c) m ≪≫ λ_ m ≪≫ (ρ_ m).symm⟩
  let e' : (⟨x, unit, e⟩ : ArrowPair M) ⟶ unit :=
    ⟨e, 𝟙 (unit : M), Iso.refl _⟩
  have := isCompatiblePair_capThroughSwap e' m' X'
  have := isCompatiblePair_capBehind e' m' X'
  refine Iso.ext (left_eq_of_right_eq (η := capThroughSwap e' m' X')
    (θ := capBehind e' m' X') ?_ (k := 𝟙 _) (ρ_ _ ≪≫ tensorId d X))
  exact congrArg Iso.hom (capThroughSwap_unit m X)

end BordismPresentation.Push.Forest
