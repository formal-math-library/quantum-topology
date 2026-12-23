import Mathlib.Data.Complex.Basic
import Canon.KashiwaraVergne.Ass

/-!
# Formal series in two noncommuting letters with complex coefficients

Le, Murakami and Ohtsuki write the Drinfeld associator as an element of the algebra
`ℂ⟨⟨A, B⟩⟩` of formal series in two letters `A`, `B` that do not commute. This file names that
algebra: it is the completed free associative algebra on two letters over the complex numbers.

## Main definitions

* `Associator.ComplexSeriesAB`: the algebra `ℂ⟨⟨A, B⟩⟩`.
-/

namespace Associator

/-- The complex algebra `ℂ⟨⟨A, B⟩⟩` of formal series in two letters `A` and `B` that do not
commute. An element is a formal sum `∑ c_w w`, finite or not, over the finite words `w` in the
two letters, the empty word among them, with an arbitrary complex coefficient `c_w` for each
word. Sums and multiples by a complex number are taken coefficient by coefficient, and the
product extends the concatenation of words bilinearly: the coefficient of `w` in a product is
the finite sum, over the ways of cutting `w` into a beginning and an end, of the products of
the two coefficients.

It is the completed free associative algebra `KV.Ass ℂ (Fin 2)` on two letters: the letter `A`
is `KV.Ass.gen 0`, the letter `B` is `KV.Ass.gen 1`, a word is a list of letters, and the
coefficient `c_w` of a series is its image under `KV.Ass.coeff w`.

See more: le-murakami-ohtsuki p.6 -/
noncomputable abbrev ComplexSeriesAB : Subalgebra ℂ (PowerSeries (FreeAlgebra ℂ (Fin 2))) :=
  KV.Ass ℂ (Fin 2)

end Associator
