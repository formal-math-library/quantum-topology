import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor

/-!
# Braided equivalence of Drinfeld centres with inherited linear structures

The Drinfeld centre of a linear monoidal category with bilinear tensor product has exactly one
inherited additive and linear structure, the one that the library puts on it.  So the centres
of two such categories are braided equivalent for some inherited structures exactly when they
are braided equivalent for the structures of the library
(`TensorCat.DrinfeldCenter.exists_isInherited_isBraidedEquivalent_iff`).
-/

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace TensorCat

namespace DrinfeldCenter

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- For linear monoidal categories `C` and `D` with bilinear tensor products, the Drinfeld
centres are braided equivalent for some inherited additive and linear structures exactly when
they are braided equivalent for their own additive and linear structures: these are the only
inherited ones. -/
theorem exists_isInherited_isBraidedEquivalent_iff [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalPreadditive D] [MonoidalLinear k D] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter D)) (_ : Linear k (DrinfeldCenter D)),
      IsInherited k C ∧ IsInherited k D ∧
        IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D)) ↔
      IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) := by
  constructor
  · rintro ⟨P, L, P', L', h, h', hB⟩
    obtain rfl := h.preadditive_eq
    obtain rfl := h.linear_eq
    obtain rfl := h'.preadditive_eq
    obtain rfl := h'.linear_eq
    exact hB
  · intro hB
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, isInherited k C,
      isInherited k D, hB⟩

end DrinfeldCenter

end TensorCat
