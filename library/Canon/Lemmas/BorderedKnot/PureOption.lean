/-
Pure elements or zero in the algebra of a slice.
-/
import Canon.BorderedKnot.SliceAlgebra

/-!
# Pure elements or zero

Products and differentials of elements that are pure or zero, compared through their data.

## Main results

* `BorderedKnot.PureElement.map_ofData`: the data of `PureElement.ofData`.
* `BorderedKnot.SliceAlgebra.pureOf_eq`: `pureOf` in terms of the monomial weight.
-/

namespace BorderedKnot

open SliceState

namespace PureElement

variable {m k : ℕ} {S : Finset ℕ}

/-- The data of a pure element given by admissible data. -/
theorem map_ofData (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ)
    (h1 : ∀ t, |countFrom x.1 t - countFrom y.1 t| ≤ W t)
    (h2 : ∀ t, Even ((W t : ℤ) - (countFrom x.1 t - countFrom y.1 t)))
    (h3 : ∀ t, t = 0 ∨ m < t → W t = 0) (h4 : J ⊆ S ∩ Finset.Icc 1 m) :
    (ofData (S := S) x y W J).map toPure = SlicePure.keep m ⟨x.1, y.1, W, J⟩ := by
  classical
  unfold ofData SlicePure.keep
  by_cases v : Vanishes m x.1 y.1 W
  · rw [dif_neg fun h => h.2.2.2.2 v, if_pos v]; rfl
  · rw [dif_pos ⟨h1, h2, h3, h4, v⟩, if_neg v]; rfl

/-- The data of a product of two optional pure elements. -/
theorem map_bind_mul (o o' : Option (PureElement m k S)) :
    (o.bind fun u => o'.bind fun v => mul u v).map toPure =
      (o.map toPure).bind fun u => (o'.map toPure).bind fun v => SlicePure.mul m u v := by
  cases o <;> cases o' <;> simp [map_mul]

end PureElement

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- An element given by total weights, by the monomial weight instead. -/
theorem pureOf_eq (x y : IdemState m k) (T : ℕ → ℤ) (W : ℕ → ℕ) (J : Finset ℕ)
    (h : ∀ t, T t = W t + if t ∈ J then 2 else 0) :
    (pureOf x y T J : SliceAlgebra m k S) = ofOption (PureElement.ofData x y W J) := by
  unfold pureOf
  rw [if_pos fun t => by rw [h t]; split <;> omega]
  congr 2
  funext t
  rw [h t]
  simp

end SliceAlgebra

end BorderedKnot
