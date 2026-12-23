/-
The words in degree zero of the composable algebra of a conormal torus and a fibre sphere.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Coprod.Basic

/-!
# Words in degree zero

In degree zero the summand from `K` to `K` is the free algebra on the pure chords of degree zero
and the homology classes of the torus, which do not commute with the chords.

* `KnotContact.ChordWord`, `KnotContact.ChordAlgebra`: the words and the algebra.
* `KnotContact.alternatingWord`: the word of classes and chords along a boundary.
-/

noncomputable section

namespace KnotContact

/-- The words in the letters `A` and the homology classes of the torus, the exponents of the
longitude and of the meridian, which do not commute with the letters. -/
abbrev ChordWord (A : Type) : Type :=
  Monoid.Coprod (Multiplicative (ℤ × ℤ)) (FreeMonoid A)

/-- The free `ℤ`-algebra on the letters `A` and the group ring of the homology classes. -/
abbrev ChordAlgebra (A : Type) : Type :=
  MonoidAlgebra ℤ (ChordWord A)

/-- The word made of the classes `β 0, …, β m` alternating with the letters `b`:
`β 0 b 0 β 1 ⋯ b (m - 1) β m`. -/
def alternatingWord {A : Type} {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → A) :
    ChordWord A :=
  Monoid.Coprod.inl (β 0) * (List.ofFn fun i : Fin m =>
    Monoid.Coprod.inr (FreeMonoid.of (b i)) * Monoid.Coprod.inl (β i.succ)).prod

end KnotContact
