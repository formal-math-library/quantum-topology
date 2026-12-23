/-
Values of divided letters along additive maps of categories.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedEnveloping.Presentation

/-!
# Values of divided letters along additive maps

If additive maps between the groups of morphisms of two categories preserve identities and
composition and carry one family of values of divided letters to another, then the second family
satisfies the relations when the first does.

## Main statements

* `Canon.GeneralizedRootDatum.DividedFamily.respects_of_map`,
  `Canon.RootDatum.DividedFamily.respects_of_map`.
-/

open CategoryTheory

namespace Canon

universe w w' v v'

variable {I X : Type*} [AddCommGroup X] {𝒞 : Type w} [Category.{w'} 𝒞] [Preadditive 𝒞]
  {𝒟 : Type v} [Category.{v'} 𝒟] [Preadditive 𝒟]

open RootDatum (DividedWordList)

namespace GeneralizedRootDatum.DividedFamily

variable {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X} (G : R.DividedFamily 𝒞)
  (G' : R.DividedFamily 𝒟) (f : ∀ x y, (G.obj x ⟶ G.obj y) →+ (G'.obj x ⟶ G'.obj y))
  (hone : ∀ x, f x x (𝟙 _) = 𝟙 _)
  (hcomp : ∀ x y z (u : G.obj x ⟶ G.obj y) (v : G.obj y ⟶ G.obj z),
    f x z (u ≫ v) = f x y u ≫ f y z v)
  (hhom : ∀ x y s a h, f x y (G.hom x y s a h) = G'.hom x y s a h)

include hone hcomp hhom

/-- The maps carry the values of words to the values of words. -/
theorem map_value (x : X) : ∀ (y : X) (w : DividedWordList I),
    f x y (G.value x y w) = G'.value x y w
  | y, [] => by
    by_cases h : x = y
    · subst h
      rw [value_nil, value_nil, hone]
    · simp [value, h]
  | y, (s, a) :: w => by rw [value, value, hcomp, hhom, map_value x _ w]

/-- The second family satisfies the relations when the first does. -/
theorem respects_of_map (hG : G.Respects) : G'.Respects where
  upper c hc x y := by
    have h := congrArg (f x y) (hG.upper c hc x y)
    simpa only [map_zero, map_finsuppSum, map_zsmul, map_value G G' f hone hcomp hhom] using h
  lower c hc x y := by
    have h := congrArg (f x y) (hG.lower c hc x y)
    simpa only [map_zero, map_finsuppSum, map_zsmul, map_value G G' f hone hcomp hhom] using h
  straighten x y i j a b := by
    have h := congrArg (f x y) (hG.straighten x y i j a b)
    simpa only [map_sum, map_zsmul, map_value G G' f hone hcomp hhom] using h

end GeneralizedRootDatum.DividedFamily

namespace RootDatum.DividedFamily

variable {D : CartanDatum I} {R : RootDatum D X} [Linear integralLaurent 𝒞]
  [Linear integralLaurent 𝒟] (G : R.DividedFamily 𝒞) (G' : R.DividedFamily 𝒟)
  (f : ∀ x y, (G.obj x ⟶ G.obj y) →ₗ[integralLaurent] (G'.obj x ⟶ G'.obj y))
  (hone : ∀ x, f x x (𝟙 _) = 𝟙 _)
  (hcomp : ∀ x y z (u : G.obj x ⟶ G.obj y) (v : G.obj y ⟶ G.obj z),
    f x z (u ≫ v) = f x y u ≫ f y z v)
  (hhom : ∀ x y s a h, f x y (G.hom x y s a h) = G'.hom x y s a h)

include hone hcomp hhom

/-- The maps carry the values of words to the values of words. -/
theorem map_value (x : X) : ∀ (y : X) (w : DividedWordList I), f x y (G.value x y w) = G'.value x y w
  | y, [] => by
    by_cases h : x = y
    · subst h
      rw [value_nil, value_nil, hone]
    · simp [value, h]
  | y, (s, a) :: w => by rw [value, value, hcomp, hhom, map_value x _ w]

/-- The second family satisfies the relations when the first does. -/
theorem respects_of_map (hG : G.Respects) : G'.Respects where
  upper c hc x y := by
    have h := congrArg (f x y) (hG.upper c hc x y)
    simpa only [map_zero, map_finsuppSum, map_smul, map_value G G' f hone hcomp hhom] using h
  lower c hc x y := by
    have h := congrArg (f x y) (hG.lower c hc x y)
    simpa only [map_zero, map_finsuppSum, map_smul, map_value G G' f hone hcomp hhom] using h
  straighten x y i j a b := by
    have h := congrArg (f x y) (hG.straighten x y i j a b)
    simpa only [map_sum, map_smul, map_value G G' f hone hcomp hhom] using h

end RootDatum.DividedFamily

end Canon
