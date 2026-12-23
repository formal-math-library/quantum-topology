/-
Tests for bimonads.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Bimonad
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Coaction
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Degree
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Identity
import Canon.Lemmas.CategoryTheory.HopfMonadModels.RelationalMonoid
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Writer

/-!
# Tests for bimonads

* The identity monad, the monad `M × -` of a monoid on types and the monad of `- × S` on the
  opposite of types, whose comultiplication need not be invertible, are bimonads.
* None of the four laws follows from the other three: scalars on degrees break only the law of
  the unit and the comultiplication, the empty monad on sets and relations only that of the unit
  and the counit, three elements under `max` only that of the multiplication and the
  comultiplication, and a partial product only that of the multiplication and the counit.
-/

namespace CategoryTheory.Monad.BimonadSanity

universe v u

open MonoidalCategory HopfMonadSanity

/-- The identity monad is a bimonad. -/
theorem identity_isBimonad (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (identity C).IsBimonad where
  unit_δ X Y := by simp
  unit_counit := by simp
  mul_δ X Y := by simp
  mul_counit := by simp

/-- The monad `M × -` of a monoid is a bimonad. -/
theorem writer_isBimonad (M : Type) [Monoid M] : (writer M).IsBimonad where
  unit_δ _ _ := rfl
  unit_counit := rfl
  mul_δ _ _ := rfl
  mul_counit := rfl

/-- A bimonad need not have invertible comultiplication: `- × ℕ` under multiplication is one. -/
theorem coaction_nat_isBimonad : (coactionMonad ℕ).IsBimonad where
  unit_δ _ _ := rfl
  unit_counit := rfl
  mul_δ _ _ := rfl
  mul_counit := rfl

/-- The comultiplication scaled by `cut` breaks the law of the unit and the comultiplication. -/
theorem not_isBimonad_twisted : ¬ Degree.twisted.IsBimonad := fun h => by
  have := congrArg Degree.Mor.scalar (h.unit_δ ⟨1⟩ ⟨1⟩)
  change 1 * Degree.cut 1 1 = 1 * 1 at this
  simp [Degree.cut] at this

/-- The monad sending every set to the empty set breaks the law of the unit and the counit. -/
theorem not_isBimonad_empty : ¬ RelMonoid.empty.monad.IsBimonad := fun h => by
  have := (congrArg (fun r => r.rel PUnit.unit PUnit.unit) h.unit_counit).mpr rfl
  obtain ⟨⟨e, _⟩, -⟩ := this
  exact nomatch e

/-- Three elements under `max` break the law of the multiplication and the comultiplication:
`(1, 1)` is a product of parts of `1` and `1`, `(2, 2)` is one of `1` and `2` but no part of `2`. -/
theorem not_isBimonad_maxThree : ¬ RelMonoid.maxThree.monad.IsBimonad := fun h => by
  have := (congrArg (fun r => r.rel (1, (2, (PUnit.unit, PUnit.unit)))
    ((2, PUnit.unit), (2, PUnit.unit)))
    (h.mul_δ (𝟙_ RelObj) (𝟙_ RelObj))).mpr
      ⟨(1, ((1, PUnit.unit), (2, PUnit.unit))),
        ⟨rfl, by decide, rfl, rfl⟩,
        ((2, (1, PUnit.unit)), (2, (2, PUnit.unit))), ⟨by decide, rfl, rfl⟩,
        ⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨e, _⟩, ⟨he, -⟩, he', -⟩ := this
  obtain rfl : e = (2 : Fin 3) := he
  change RelMonoid.maxThree.copy 2 2 2 at he'
  exact absurd he' (by decide)

/-- A product `z z` that is undefined breaks the law of the multiplication and the counit. -/
theorem not_isBimonad_partialMul : ¬ RelMonoid.partialMul.monad.IsBimonad := fun h => by
  have := (congrArg (fun r => r.rel (true, (true, PUnit.unit)) PUnit.unit) h.mul_counit).mpr
    ⟨(true, PUnit.unit), ⟨rfl, trivial⟩, trivial⟩
  obtain ⟨e, ⟨⟨he, -⟩, -⟩, -⟩ := this
  simp at he

end CategoryTheory.Monad.BimonadSanity
