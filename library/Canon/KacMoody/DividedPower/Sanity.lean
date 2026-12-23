/-
Tests for the divided-power 1-morphisms of the Kac–Moody 2-categories and their classes.
-/
import Canon.Bicategory.Presented.Graded.Sanity
import Canon.KacMoody.DividedPower
import Canon.KacMoody.DividedPower.Idempotent.Sanity
import Canon.KacMoody.StandardDatum
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.NilHecke
import Canon.Lemmas.Bicategory.Retract
import Canon.Lemmas.KacMoody.DividedPowerCommutation
import Canon.Lemmas.KacMoody.DividedPowerFactorial
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.DividedPowerOrder
import Canon.Lemmas.KacMoody.DividedPowerThree
import Canon.Lemmas.KacMoody.DividedPowerUngraded
import Canon.Lemmas.KacMoody.HalfDecategorificationThree
import Canon.Lemmas.KacMoody.RankOne
import Canon.Lemmas.KacMoody.RankOneDividedPower
import Canon.Lemmas.KacMoody.RankOneGraded
import Canon.Lemmas.KacMoody.RankOneThree
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.KacMoody.SameColourRouquier
import Canon.Lemmas.KacMoody.SerreMate
import Canon.Lemmas.KacMoody.SerreRouquier
import Canon.Lemmas.KacMoody.SerreUngraded
import Canon.Lemmas.KacMoody.Spanning.Datum
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for divided-power 1-morphisms and their classes

The tests are about the notions of `Canon/KacMoody/DividedPower.lean`, for a signed sequence
with divided powers `w`; they use the tests of the words and of the idempotent `e_w` in
`Canon/KacMoody/DividedPower/Idempotent/Sanity.lean`.

* The classes `KacMoody.U.divClass`, `KacMoody.A.divClass`, `KacMoody.A.gradedDivClass` and the
  object `KacMoody.U.divPowObj`: without divided powers they are the classes of the 1-morphisms
  themselves, for the second divided power of `E_i` the class of `U` is that of `E_i E_i 1_λ`
  with the shift `-d_i` and the idempotent `e_{+i, 2}` and the graded class of `A` that of
  `E_i E_i 1_λ` with the shift `d_i` and the idempotent `b_2`, the grading shift of
  `E_{ε i}^{(a)} 1_λ` is `-d_i a (a - 1) / 2`, `U.divClass` is the class of `U.divPowObj` without
  further shift, and
  `T ^ s` times it is the class of the object shifted by `s`. The idempotent of the object
  `U.divPowObj` is `e_w` for every shift, and the identity without divided powers. In `A` the
  one-letter sequences give the classes of `E_i 1_λ` and `F_i 1_λ`, and the class of
  `E_i^{(2)} 1_λ` is that of `E_i E_i 1_λ` with the dot followed by the crossing as idempotent.
* Products: the classes multiply, `[E_{w w'} 1_λ] = [E_w 1_μ] [E_{w'} 1_λ]` for all signed
  sequences with divided powers, the sequence on the right first, in `U.divClass`,
  `A.divClass` and `A.gradedDivClass`; in the graded cases the grading shifts add. This is the
  horizontal product of the idempotents, `divIdem_append` and `divPowIdem_append`.
* Commutation of `E_i` and `F_j` for `i ≠ j`: the sideways crossing `σ_ij` from `E_i F_j 1_λ`
  to `F_j E_i 1_λ` is invertible, in `A` with the inverse `ψ_ij` that Rouquier adjoins and in
  `U` with the sideways crossing `σ'_ij`, and all of them have degree zero; hence
  `[E_i 1_{λ - α_j}] [F_j 1_λ] = [F_j 1_{λ + α_i}] [E_i 1_λ]` for `A.divClass`,
  `A.gradedDivClass` and `U.divClass`, with no power of the variable.
* The square of `E_i`: by the nil Hecke relations between the dots and the crossing of two
  strands, `[E_i 1_{λ + α_i}] [E_i 1_λ] = (T ^ d_i + T ^ (-d_i)) [E_i^{(2)} 1_λ]` for
  `U.divClass` and `A.gradedDivClass`, and `[E_i 1_{λ + α_i}] [E_i 1_λ] = 2 [E_i^{(2)} 1_λ]`
  for `A.divClass`. This fixes the sign of the grading shift. For `U.divPowObj` the same relation
  is an isomorphism of objects, `E_i E_i 1_λ ≅ E_i^{(2)} 1_λ {d_i} ⊕ E_i^{(2)} 1_λ {-d_i}`.
* `E_i` and `F_i` of the same colour in `U`: by the relations of `sl₂` of Khovanov and Lauda,
  `E_i F_i 1_λ ≅ F_i E_i 1_λ ⊕ 1_λ` when `⟨h_i, λ⟩ = 1` and `F_i E_i 1_λ ≅ E_i F_i 1_λ ⊕ 1_λ`
  when `⟨h_i, λ⟩ = -1`, with no grading shift, as isomorphisms for `U.divPowObj` and as relations
  `[E_i F_i 1_λ] = [F_i E_i 1_λ] + [1_λ]`, `[F_i E_i 1_λ] = [E_i F_i 1_λ] + [1_λ]` for
  `U.divClass`; and `[E_i F_i 1_λ] = [F_i E_i 1_λ]` when `⟨h_i, λ⟩ = 0`. The summand `1_λ` is
  cut out by a cap, a cup and the bubble parameter `c λ i`.
* The 2-category of Khovanov and Lauda: at their parameters, the matrix
  `Q = KacMoody.standardDatum k C` and all bubble parameters `1` over a field, `U.divClass` and
  `U.divPowObj` satisfy the relation of the square of `E_i` and the commutation of `E_i` and `F_j`
  for `i ≠ j`. For `sl₂` (one index, weights `ℤ`, simple root `2`, `d = 1`) the relation reads
  `[E 1_{λ + 2}] [E 1_λ] = (T + T⁻¹) [E^{(2)} 1_λ]`, and `[E F 1_1] = [F E 1_1] + [1_1]`,
  `[E F 1_0] = [F E 1_0]`, `[F E 1_{-1}] = [E F 1_{-1}] + [1_{-1}]`, with
  `E F 1_1 ≅ F E 1_1 ⊕ 1_1` for `U.divPowObj`. The two-dimensional representation gives a trace
  on the classes, for which `[E 1_{-1}]` has trace `1`, so that this class is not zero and the
  1-morphism `E 1_{-1}` of `U.divPowObj` is not a zero object; and `E` and `F` do not commute
  there: the classes of `E F 1_1` and `F E 1_1` are different.
* The two idempotents: in `A` the divided power of one letter `(+, i, n)` is cut out by `b_n`,
  the staircase of dots followed by the crossing of all the strands. For every sequence `w` the
  class in `A.divClass` is also the class of the image of the idempotent `e_w` of Khovanov and
  Lauda, whose factors stand in the other order, and the class in `A.gradedDivClass` is the
  class of that image with the opposite grading shift: the image of `b_n` has the shift
  `d_i n (n - 1) / 2` and the image of `e_{+i, n}` the shift `-d_i n (n - 1) / 2`.
  With the shift `-d_i` in place of `d_i`, the class of `b_2 E_i E_i 1_λ` is `T ^ (-2 d_i)` times
  the graded divided power and satisfies the relation with the further factor `T ^ (2 d_i)`, the
  form `E_s^n ≃ v^{n (n - 1) d_s} [n]_s! E_s^{(n)}` that p.33 prints for `n = 2`, and not the
  relation `θ_s^2 = [2]_s θ_s^{(2)}` of the quantum divided powers.
* The cube of `E_i`: on three strands the identity of `E_i E_i E_i 1_λ` is the sum of six
  orthogonal idempotents that factor through the idempotent `e_{+i, 3}`, built from the Schubert
  polynomials in the dots and their dual basis (`Canon/Lemmas/KacMoody/DividedPowerThree.lean`).
  Hence `[E_i 1_{λ + 2 α_i}] [E_i 1_{λ + α_i}] [E_i 1_λ] = [3]_i ! [E_i^{(3)} 1_λ]` for
  `U.divClass`, with `[3]_i ! = (T ^ d_i + T ^ (-d_i)) (T ^ (2 d_i) + 1 + T ^ (-2 d_i))`, also
  at the parameters of Khovanov and Lauda; and for `U.divPowObj`, `E_i E_i E_i 1_λ` is the direct
  sum of the six shifts of `E_i^{(3)} 1_λ` by `-3 d_i`, `-d_i`, `-d_i`, `d_i`, `d_i`, `3 d_i`.
  These are the cases `m = 3` of `E_i^m 1_λ ≅ (E_i^{(m)} 1_λ)^{⊕ [m]_i !}`.
* All powers of `E_i`: on `n` strands the identity of `E_i^n 1_λ` is the sum of `n!` orthogonal
  idempotents that factor through `e_{+i, n}`, built strand by strand from the powers of the
  last dot and the elementary symmetric polynomials in the others
  (`Canon/Lemmas/KLR/NilHeckeFactorial.lean`, `Canon/Lemmas/KacMoody/DividedPowerFactorial.lean`).
  Hence, for every `n`, the class of the sequence of `n` letters `E_i` is
  `[n]_i ! [E_i^{(n)} 1_λ]` for `U.divClass`, with `[n]_i !` the product of the quantum integers
  `[j + 1]_i = T ^ (-j d_i) + T ^ ((2 - j) d_i) + ⋯ + T ^ (j d_i)` for `j < n`, also at the
  parameters of Khovanov and Lauda; and for `U.divPowObj` the 1-morphism `E_i ⋯ E_i 1_λ` is the
  direct sum of `n!` shifts of `E_i^{(n)} 1_λ` whose multiplicities are the coefficients of
  `[n]_i !`. This is the decomposition `E_{+i}^m 1_λ ≅ (E_{+i}^{(m)} 1_λ)^{⊕ [m]_i !}` of the
  source for every `m`.
* `E_i` and `F_i` of the same colour at every weight: when `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism
  `E_i F_i 1_λ` is the direct sum of `F_i E_i 1_λ` and of the `d` shifts of `1_λ` by
  `d_i (d - 1 - 2 t)`, `t < d`, and when `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism `F_i E_i 1_λ` is the
  direct sum of `E_i F_i 1_λ` and of the same shifts of `1_λ`, as isomorphisms for `U.divPowObj`
  and as relations `[E_i F_i 1_λ] = [F_i E_i 1_λ] + [d]_i [1_λ]`,
  `[F_i E_i 1_λ] = [E_i F_i 1_λ] + [d]_i [1_λ]` for `U.divClass`, with the quantum integer
  `[d]_i = ∑_{t < d} T ^ (d_i (d - 1 - 2 t))`. The copy `t` of `1_λ` is cut out by dots, a cap,
  a cup and the fake bubbles (`Canon/Lemmas/KacMoody/SameColour.lean`). For `sl₂` at the
  parameters of Khovanov and Lauda this is `[E F 1_n] = [F E 1_n] + [n] [1_n]` and
  `[F E 1_{-n}] = [E F 1_{-n}] + [n] [1_{-n}]` for every `n ≥ 0`.
* All powers of `F_i`: the dots and the opposites of the crossings of `F_i^n 1_λ` satisfy the
  relations of the nilHecke ring, and the idempotent `e_{-i, n}`, with its sign
  `(-1) ^ (n (n - 1) / 2)`, is the staircase of dots times the longest word in them. Hence, for
  every `n`, the class of the sequence of `n` letters `F_i` is `[n]_i ! [F_i^{(n)} 1_λ]` for
  `U.divClass`, and for `U.divPowObj` the 1-morphism `F_i ⋯ F_i 1_λ` is the direct sum of `n!`
  shifts of `F_i^{(n)} 1_λ` whose multiplicities are the coefficients of `[n]_i !`: the
  decomposition `E_{-i}^m 1_λ ≅ (E_{-i}^{(m)} 1_λ)^{⊕ [m]_i !}` of the source for every `m`.
* Two orthogonal colours: when `a_ij = 0` and `Q i j = Q j i = 1`, as at the parameters of
  Khovanov and Lauda, the crossings `τ_ij` and `τ_ji` are inverse isomorphisms of degree zero,
  so `E_i E_j 1_λ ≅ E_j E_i 1_λ` for `U.divPowObj` and `[E_i E_j 1_λ] = [E_j E_i 1_λ]` for
  `U.divClass`. At the parameters of Khovanov and Lauda this is the relation (3.57) for
  `d_ij = 0`, whose two sides have one term each, written with the letters of exponent `0`:
  `E_{+i^{(0)} +j +i^{(1)}} 1_λ ≅ E_{+i^{(1)} +j +i^{(0)}} 1_λ`.
* The same colour in Rouquier's 2-category: the relations that invert the map `ρ_{i,λ}` split
  `E_i F_i 1_λ` into `F_i E_i 1_λ` and `d` copies of `1_λ` when `⟨h_i, λ⟩ = d ≥ 0`, and
  `F_i E_i 1_λ` into `E_i F_i 1_λ` and `d` copies of `1_λ` when `⟨h_i, λ⟩ = -d ≤ 0`
  (`Canon/Lemmas/KacMoody/SameColourRouquier.lean`). Hence
  `[E_i F_i 1_λ] = [F_i E_i 1_λ] + d [1_λ]` for `A.divClass` and
  `[E_i F_i 1_λ] = [F_i E_i 1_λ] + [d]_i [1_λ]` for `A.gradedDivClass`, with
  `[d]_i = ∑_{t < d} T ^ (d_i (d - 1 - 2 t))`, and the same with `E_i` and `F_i` exchanged when
  `⟨h_i, λ⟩ = -d`: the case `m = n = 1` of Lemma 4.14 of Rouquier.
* Products of divided powers in `A.divClass`: `a! b! [E_i^{(a)}] [E_i^{(b)}] = (a + b)!
  [E_i^{(a + b)}]`; the powers of `E_i` and `F_j` commute for `i ≠ j`, hence their divided powers
  after multiplication by `m! n!`; and `[E_i F_i^{(2)} 1_λ] = [F_i^{(2)} E_i 1_λ] + r [F_i 1_λ]`
  with `r = ⟨h_i, λ⟩ - 1`, taken twice.
* Blocks of `F_i` and blocks of three letters in `A.divClass`: the dots and the opposites of
  the crossings of downward strands satisfy the nil Hecke relations, so
  `[F_i 1_{λ - α_i}] [F_i 1_λ] = 2 [F_i^{(2)} 1_λ]`; on three strands the identity is the sum of
  six orthogonal idempotents that factor through the idempotent `e_{±i, 3}` of Khovanov and
  Lauda, whose image has the class of the divided power, by the Schubert polynomials in the
  dots and their dual basis, so the cubes of `E_i` and of `F_i` are `6 [E_i^{(3)} 1_λ]` and
  `6 [F_i^{(3)} 1_λ]`.
* The trace of the two-dimensional representation of `sl₂` in Rouquier's 2-category (one index,
  weights `ℤ`, simple root `2`, so that `Q = 0`): the class `[E 1_{-1}]` of `A.divClass` has
  trace `1` and is not zero.
* All powers of `E_i` and of `F_i` in Rouquier's 2-category, Lemma 4.1 of the source and its
  graded form: for every `n` the class of `E_i ⋯ E_i 1_λ` is `n! [E_i^{(n)} 1_λ]` for
  `A.divClass` and `[n]_i ! [E_i^{(n)} 1_λ]` for `A.gradedDivClass`, with the quantum factorial
  that is invariant under `T ↦ T⁻¹` and no further power of the variable, and the same for
  `F_i` (`Canon/Lemmas/KacMoody/DividedPowerUngraded.lean`,
  `Canon/Lemmas/KacMoody/DividedPowerFactorial.lean`).
* The graded classes are not zero and see the shift: in Rouquier's 2-category of `sl₂` over a
  field with its grading, the two-dimensional representation gives, for every integer `s`, a
  trace on the classes of the shifted 1-morphisms that reads off the shift `s`
  (`Canon/Lemmas/KacMoody/RankOneGraded.lean`). Hence `T ^ t [E 1_{-1}]` of
  `A.gradedDivClass` is not zero for any `t`, and `T ^ t [E 1_{-1}] = T ^ t' [E 1_{-1}]` only
  when `t = t'`.
* The Serre relations: for two colours `s ≠ t` with `a_st = -1`,
  `[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0` for `U.divClass`,
  `A.divClass` and `A.gradedDivClass`, at every weight and with no power of the variable
  (`Canon/Lemmas/KacMoody/SerreRouquier.lean`); and for every `a_ij` the sum
  `∑_l (-1)^l [E_{e i}^{(1 - a_ij - l)} E_{e j} E_{e i}^{(l)} 1_λ]` over `0 ≤ l ≤ 1 - a_ij` is
  zero for `U.divClass` and `A.gradedDivClass`, for the `E_i` and for the `F_i`
  (`Canon/Lemmas/KacMoody/SerreMate.lean`). The hypotheses on `Q` hold at the parameters of
  Khovanov and Lauda, where the relations hold for every Cartan datum.
* Lemma 4.14 for all exponents, with no factorial multiple: over a field, for a symmetric
  matrix with invertible leading coefficients, `[E_i^{(m)}]` and `[F_j^{(n)}]` commute for
  `i ≠ j`, and for one colour `[E_i^{(m)} F_i^{(n)} 1_λ]` is
  `∑_a choose(m - n + ⟨h_i, λ⟩, a) [F_i^{(n - a)} E_i^{(m - a)} 1_λ]` in `A.divClass`, with the
  same formula with `E` and `F` exchanged, the binomial coefficients being those of an integer
  (`Canon/Lemmas/KacMoody/DividedPowerCommutation.lean`). At the parameters of Khovanov and
  Lauda all the hypotheses hold, and for `sl₂` this gives
  `[E^{(2)} F^{(2)} 1_2] = [F^{(2)} E^{(2)} 1_2] + 2 [F E 1_2] + [1_2]`.
* The grading shift of the second divided power is forced: in Rouquier's 2-category of `sl₂`
  over a field, `(T + T⁻¹) T ^ t [E^{(2)} 1_{-2}] = [E 1_0] [E 1_{-2}]` for `A.gradedDivClass`
  only when `t = 0`, by the three-dimensional representation
  (`Canon/Lemmas/KacMoody/RankOneThree.lean`). So the image of `b_2` with the opposite shift
  does not satisfy the relation of the quantum divided powers.
* The grading shifts are forced in the 2-category of Khovanov and Lauda as well: for `sl₂` over
  a field, at their parameters, `(T + T⁻¹) T ^ t [E^{(2)} 1_{-2}] = [E 1_0] [E 1_{-2}]` for
  `U.divClass` only when `t = 0`, and `E E 1_{-2} ≅ E^{(2)} 1_{-2} {t + 1} ⊕ E^{(2)} 1_{-2} {t - 1}`
  for `U.divPowObj` only when `t = 0`; the class and the object of the one-letter sequence are
  those of the generating 1-morphism `E 1_{-2}` with no shift and with no other one, for
  `U.divClass`, `U.divPowObj` and `A.gradedDivClass`. The graded dimensions of the
  three-dimensional representation, carried to `U` along the substitution of Brundan's theorem,
  tell the shifts apart (`Canon/Lemmas/KacMoody/RankOneThreeU.lean`,
  `Canon/Lemmas/KacMoody/RankOneDividedPower.lean`).
-/

namespace KacMoody.DividedPower

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Classes

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- A sequence without divided powers has no grading shift. -/
theorem divShift_eq_zero (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) :
    divShift C w = 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s.2.2 = 0 ∨ s.2.2 = 1 := by
      have := hw1 s (by simp)
      omega
    have ih' := ih fun t ht => hw1 t (by simp [ht])
    simp only [divShift, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    rcases hs with hs | hs <;> simp [hs]

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the class of a signed sequence without divided powers (all exponents at most `1`)
is the class of its 1-morphism `E_w 1_λ`, with no shift and no idempotent. -/
theorem U_divClass_eq_classOf (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ w lam mu hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (U.word k α h Q c w lam mu hw) 0 :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have h1 : U.divIdem k α h Q c w lam mu hw = 𝟙 _ := divIdem_eq_id w hw1 lam mu hw
  exact SplitGrothendieck.classOfShiftedIdem_congr _
    (divShift_eq_zero C w hw1) h1 _ _ (Category.id_comp _) (Grading.id_mem _)

/-- In `U`, the class of the empty sequence is the identity of `λ` in the split Grothendieck
category: `[1_λ]`. -/
theorem U_divClass_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [] lam lam hw = 𝟙 _ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [] (by simp) lam lam hw).trans
    (SplitGrothendieck.classOf_id (Shifted.mk (U.obj k α h Q c lam)))

/-- In `U`, the class of the one-letter sequence `(+, i, 1)` is the class of `E_i 1_λ`. -/
theorem U_divClass_E (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] lam (lam + α i) hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (U.E k α h Q c i lam (lam + α i) rfl) 0 :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam))
          (Shifted.mk (U.obj k α h Q c (lam + α i)))) :=
  U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(1, i, 1)] (by simp) lam (lam + α i) hw

/-- In `U`, the class of the one-letter sequence `(-, i, 1)` is the class of `F_i 1_λ`. -/
theorem U_divClass_F (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1)] lam (lam - α i) hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (U.F k α h Q c i lam (lam - α i) rfl) 0 :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam))
          (Shifted.mk (U.obj k α h Q c (lam - α i)))) :=
  U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(-1, i, 1)] (by simp) lam (lam - α i) hw

/-- In `U`, the class of the second divided power `E_i^{(2)} 1_λ` is the class of `E_i E_i 1_λ`
with the grading shift `-d_i` and the idempotent `e_{+i, 2}`. -/
theorem U_divClass_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 2)] lam mu hw =
      SplitGrothendieck.classOfShiftedIdem (U.word k α h Q c [(1, i, 2)] lam mu hw)
        (-(C.d i : ℤ)) (U.divIdem k α h Q c [(1, i, 2)] lam mu hw)
        (U.divIdem_comp_self k α h Q c hQ0 [(1, i, 2)] lam mu hw)
        (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, 2)] lam mu hw) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact SplitGrothendieck.classOfShiftedIdem_congr _ (by simp [divShift]) rfl _ _ _ _

/-- The divided-power 1-morphism `E_w 1_λ {s}` of `U` is a summand of the single 1-morphism
`E_ŵ 1_λ` shifted by `divShift C w + s`. -/
theorem U_divObj_X (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s).X.X PUnit.unit =
      (Shifted.Hom.mk (U.word k α h Q c w lam mu hw) (divShift C w + s) :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))) :=
  rfl

/-- The grading shift of the divided power `E_{ε i}^{(a)} 1_λ {s}` of `U` is
`s - d_i a (a - 1) / 2`. -/
theorem U_divObj_shift_single (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, a)] = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.divPowObj k α h Q c C hα hQ0 hQ [(ε, i, a)] lam mu hw s).X.X PUnit.unit).shift =
      s - (C.d i : ℤ) * (a.choose 2 : ℤ) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  change divShift C [(ε, i, a)] + s = _
  simp [divShift]
  ring

/-- The grading shift of the second divided power `E_{ε i}^{(2)} 1_λ` of `U` is `-d_i`. -/
theorem U_divObj_shift_two (ε : ℤˣ) (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, 2)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.divPowObj k α h Q c C hα hQ0 hQ [(ε, i, 2)] lam mu hw 0).X.X PUnit.unit).shift =
      -(C.d i : ℤ) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  change divShift C [(ε, i, 2)] + 0 = _
  simp [divShift]

/-- In `U`, the class of a signed sequence with divided powers is the class of its
divided-power 1-morphism `E_w 1_λ {0}` without further shift, an object of the completed
category of shifted 1-morphisms. -/
theorem U_divClass_eq_of_divObj (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ w lam mu hw =
      KTheory.SplitK0.of (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  suffices H : ∀ (t : ℤ), divShift C w = t →
      U.divClass k α h Q c C hα hQ0 hQ w lam mu hw =
        KTheory.SplitK0.of ((karOfIdem (Shifted.Hom.mk (U.word k α h Q c w lam mu hw) t :
            Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu)))
          ⟨U.divIdem k α h Q c w lam mu hw, Grading.mem_of_eq (sub_self _).symm
            (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)⟩
          (Subtype.ext (U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)) :
          Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
            Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu))))) from
    H _ (add_zero _).symm
  intro t ht
  subst ht
  rfl

/-- In `A`, the class of a signed sequence without divided powers (all exponents at most `1`)
is the class of its 1-morphism. -/
theorem A_divClass_eq_classOf (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    A.divClass k α h Q hQ0 w lam mu hw =
      SplitGrothendieck.classOf (A.word k α h Q w lam mu hw) :=
  SplitGrothendieck.classOfIdem_congr _ (divPowIdem_eq_id w hw1 lam mu hw) _ (Category.id_comp _)

/-- In `A`, the class of the empty sequence is the identity of `λ` in the split Grothendieck
category. -/
theorem A_divClass_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    A.divClass k α h Q hQ0 [] lam lam hw = 𝟙 _ :=
  (A_divClass_eq_classOf k α h Q hQ0 [] (by simp) lam lam hw).trans
    (SplitGrothendieck.classOf_id (A.obj k α h Q lam))

/-- In `A` with its grading, the class of a signed sequence without divided powers is the class
of its 1-morphism, with no shift. -/
theorem A_gradedDivClass_eq_classOf (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1)
    (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ w lam mu hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (A.word k α h Q w lam mu hw) 0 :
        Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q mu))) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have h1 : A.divIdem k α h Q w lam mu hw = 𝟙 _ := divPowIdem_eq_id w hw1 lam mu hw
  exact SplitGrothendieck.classOfShiftedIdem_congr _
    (by rw [A.divPowShift_eq_neg, divShift_eq_zero C w hw1, neg_zero]) h1 _ _
    (Category.id_comp _) (Grading.id_mem _)

/-- In `A` with its grading, the class of the second divided power `E_i^{(2)} 1_λ` is the class
of `E_i E_i 1_λ` with the grading shift `d_i` and the idempotent `b_2`. -/
theorem A_gradedDivClass_up_two (i : I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 2)] lam mu hw =
      SplitGrothendieck.classOfShiftedIdem (A.word k α h Q [(1, i, 2)] lam mu hw)
        (C.d i : ℤ) (A.divIdem k α h Q [(1, i, 2)] lam mu hw)
        (A.divIdem_comp_self k α h Q hQ0 [(1, i, 2)] lam mu hw)
        (A.divIdem_mem_deg k α h Q C hα hQ0 hQ [(1, i, 2)] lam mu hw) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  exact SplitGrothendieck.classOfShiftedIdem_congr _ (by simp [A.divPowShift]) rfl _ _ _ _

/-- The idempotent of the divided-power 1-morphism `E_w 1_λ {s}` of `U` is `e_w`, for every
shift `s`: the object is the pair `(E_ŵ 1_λ, e_w)`. -/
theorem U_divObj_p (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ((U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s).p PUnit.unit PUnit.unit).1 =
      U.divIdem k α h Q c w lam mu hw :=
  rfl

/-- Without divided powers (all exponents at most `1`) the object `E_w 1_λ {s}` of `U` is the
1-morphism `E_w 1_λ` itself shifted by `s`: its idempotent is the identity and its shift is
`s`. -/
theorem U_divObj_of_le_one (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ t ∈ w, t.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s).p = 𝟙 _ ∧
      ((U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s).X.X PUnit.unit).shift = s := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine ⟨?_, ?_⟩
  · have h1 : U.divIdem k α h Q c w lam mu hw = 𝟙 _ := divIdem_eq_id w hw1 lam mu hw
    let F : (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c mu) :=
      Shifted.Hom.mk (U.word k α h Q c w lam mu hw) (divShift C w + s)
    have h2 : (⟨U.divIdem k α h Q c w lam mu hw, Grading.mem_of_eq (sub_self _).symm
        (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)⟩ : F ⟶ F) = 𝟙 F :=
      Subtype.ext h1
    exact (congrArg matOfMap h2).trans (matOfMap_id F)
  · change divShift C w + s = s
    rw [divShift_eq_zero C w hw1, zero_add]

/-- In `A`, the class of the one-letter sequence `(+, i, 1)` is the class of `E_i 1_λ`. -/
theorem A_divClass_E (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i) :
    A.divClass k α h Q hQ0 [(1, i, 1)] lam (lam + α i) hw =
      SplitGrothendieck.classOf (A.E k α h Q i lam (lam + α i) rfl) :=
  A_divClass_eq_classOf k α h Q hQ0 [(1, i, 1)] (by simp) lam (lam + α i) hw

/-- In `A`, the class of the one-letter sequence `(-, i, 1)` is the class of `F_i 1_λ`. -/
theorem A_divClass_F (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i) :
    A.divClass k α h Q hQ0 [(-1, i, 1)] lam (lam - α i) hw =
      SplitGrothendieck.classOf (A.F k α h Q i lam (lam - α i) rfl) :=
  A_divClass_eq_classOf k α h Q hQ0 [(-1, i, 1)] (by simp) lam (lam - α i) hw

/-- In `A`, the class of the second divided power `E_i^{(2)} 1_λ` is the class of `E_i E_i 1_λ`
with the idempotent `b_2`, the dot on the strand `E_i 1_{λ + α_i}` followed by the crossing. -/
theorem A_divClass_up_two (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    ∃ he, A.divClass k α h Q hQ0 [(1, i, 2)] lam (lam + α i + α i) hw =
      SplitGrothendieck.classOfIdem
        (A.E k α h Q i lam (lam + α i) rfl ≫ A.E k α h Q i (lam + α i) (lam + α i + α i) rfl)
        ((A.E k α h Q i lam (lam + α i) rfl ◁ A.dot k α h Q i (lam + α i) :
            A.E k α h Q i lam (lam + α i) rfl ≫
              A.E k α h Q i (lam + α i) (lam + α i + α i) rfl ⟶ _) ≫
          A.cross k α h Q i i lam) he := by
  have h1 := A_divIdem_up_two_eq_dot_comp_cross k α h Q i lam hw
  have h2 := A.divIdem_comp_self k α h Q hQ0 [(1, i, 2)] lam (lam + α i + α i) hw
  rw [h1] at h2
  exact ⟨h2, SplitGrothendieck.classOfIdem_congr _ h1 _ _⟩

/-- In `A` with its grading, the class of the empty sequence is the identity of `λ` in the split
Grothendieck category of the shifted 1-morphisms. -/
theorem A_gradedDivClass_nil (lam : X) (hw : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [] lam lam hw = 𝟙 _ := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  exact (A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ [] (by simp) lam lam hw).trans
    (SplitGrothendieck.classOf_id (Shifted.mk (A.obj k α h Q lam)))

/-- In `A` with its grading, the class of the one-letter sequence `(+, i, 1)` is the class of
`E_i 1_λ` without shift. -/
theorem A_gradedDivClass_E (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] lam (lam + α i) hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (A.E k α h Q i lam (lam + α i) rfl) 0 :
        Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q (lam + α i)))) :=
  A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ [(1, i, 1)] (by simp) lam (lam + α i) hw

/-- In `A` with its grading, the class of the one-letter sequence `(-, i, 1)` is the class of
`F_i 1_λ` without shift. -/
theorem A_gradedDivClass_F (i : I) (lam : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, i, 1)] lam (lam - α i) hw =
      SplitGrothendieck.classOf (Shifted.Hom.mk (A.F k α h Q i lam (lam - α i) rfl) 0 :
        Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q (lam - α i)))) :=
  A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ [(-1, i, 1)] (by simp) lam (lam - α i) hw

end Classes

section Square

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the square of `E_i` is the second divided power taken `[2]_i` times: the product of
the classes of `E_i 1_λ` and `E_i 1_{λ + α_i}` is `(T ^ d_i + T ^ (-d_i)) [E_i^{(2)} 1_λ]`. -/
theorem U_divClass_E_comp_E (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i)
    (hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] lam (lam + α i) hw1 ≫
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] (lam + α i) (lam + α i + α i) hw2 =
      (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) :
          LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  have ht : cell (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
        (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (-(2 * (C.d i : ℤ))) := by
    refine mk_mem_grading_deg _ _ _ ?_
    have h1 := gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] i i []
    rw [C.cartan_diag] at h1
    exact mem_homogeneousPart_of_eq h1 (by ring)
  have hx : cell (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
        (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (2 * (C.d i : ℤ)) :=
    mk_mem_grading_deg _ _ _
      (gen_dot_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] i [(1, i)])
  have hy : cell (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [(1, i)] (Gen.dot i) []) (dot_snd_mem_cells i lam) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
        (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (2 * (C.d i : ℤ)) :=
    mk_mem_grading_deg _ _ _
      (gen_dot_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [(1, i)] i [])
  have key := SplitGrothendieck.classOf_eq_smul_of_nilHecke (B := U k α h Q c)
    (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (C.d i : ℤ) _ _ _ ht hx hy
    (dot_fst_comp_cross hR i lam (lam + α i + α i) hw)
    (dot_snd_comp_cross hR i lam (lam + α i + α i) hw)
    (cross_comp_cross hR i (hQ0 i) lam (lam + α i + α i) hw)
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(1, i, 1)] (by simp) lam (lam + α i) hw1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(1, i, 1)] (by simp) (lam + α i)
      (lam + α i + α i) hw2,
    SplitGrothendieck.classOf_comp, U_divClass_up_two]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · congr 1
    exact SplitGrothendieck.classOfShiftedIdem_congr (B := U k α h Q c) _ rfl
      (divIdem_up_two i lam _ hw).symm _ _ _ _

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In `U`, the square of `E_i` is the direct sum of two shifts of the second divided power: in
the category of shifted 1-morphisms from `λ` to `λ + 2 α_i` completed by formal finite direct
sums and images of idempotents, `E_i E_i 1_λ` is isomorphic to
`E_i^{(2)} 1_λ {d_i} ⊕ E_i^{(2)} 1_λ {-d_i}`. -/
theorem U_divObj_E_E_iso (i : I) (lam : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (1, i, 1)] lam (lam + α i + α i) hw' 0 ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw (C.d i : ℤ) ⊞
        U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw (-(C.d i : ℤ))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  have ht : cell (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
        (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (-(2 * (C.d i : ℤ))) := by
    refine mk_mem_grading_deg _ _ _ ?_
    have h1 := gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] i i []
    rw [C.cartan_diag] at h1
    exact mem_homogeneousPart_of_eq h1 (by ring)
  have hx : cell (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
        (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (2 * (C.d i : ℤ)) :=
    mk_mem_grading_deg _ _ _
      (gen_dot_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] i [(1, i)])
  have hy : cell (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [(1, i)] (Gen.dot i) []) (dot_snd_mem_cells i lam) ∈
      (U.grading k α h Q c C hα hQ0 hQ).deg (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
        (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (2 * (C.d i : ℤ)) :=
    mk_mem_grading_deg _ _ _
      (gen_dot_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [(1, i)] i [])
  obtain ⟨key⟩ := SplitGrothendieck.nonempty_iso_biprod_of_nilHecke (B := U k α h Q c)
    (U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw) (C.d i : ℤ) _ _ _ ht hx hy
    (dot_fst_comp_cross hR i lam (lam + α i + α i) hw)
    (dot_snd_comp_cross hR i lam (lam + α i + α i) hw)
    (cross_comp_cross hR i (hQ0 i) lam (lam + α i + α i) hw)
  obtain ⟨i₀⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
    (s := divShift C [(1, i, 1), (1, i, 1)] + 0) (s' := 0)
    (by rw [divShift_eq_zero C _ (by simp), add_zero])
    (e := U.divIdem k α h Q c [(1, i, 1), (1, i, 1)] lam (lam + α i + α i) hw') (e' := 𝟙 _)
    (divIdem_eq_id _ (by simp) lam _ hw')
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw') (Category.id_comp _) (Grading.id_mem _)
  obtain ⟨i₁⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
    (s := 0) (s' := divShift C [(1, i, 2)] + (C.d i : ℤ)) (by simp [divShift])
    (e' := U.divIdem k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
    (divIdem_up_two i lam _ hw).symm
    (nilHecke_idem _ _ _ (dot_fst_comp_cross hR i lam (lam + α i + α i) hw)
      (cross_comp_cross hR i (hQ0 i) lam (lam + α i + α i) hw))
    (Grading.mem_of_eq (by ring) (Grading.comp_mem ht hx))
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw)
  obtain ⟨i₂⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
    (s := -(2 * (C.d i : ℤ))) (s' := divShift C [(1, i, 2)] + -(C.d i : ℤ))
    (by simp [divShift]; ring)
    (e' := U.divIdem k α h Q c [(1, i, 2)] lam (lam + α i + α i) hw)
    (divIdem_up_two i lam _ hw).symm
    (nilHecke_idem _ _ _ (dot_fst_comp_cross hR i lam (lam + α i + α i) hw)
      (cross_comp_cross hR i (hQ0 i) lam (lam + α i + α i) hw))
    (Grading.mem_of_eq (by ring) (Grading.comp_mem ht hx))
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw)
  exact ⟨i₀ ≪≫ key ≪≫ Limits.biprod.mapIso i₁ i₂⟩

/-- In `A` with its grading, the square of `E_i` is the second divided power taken `[2]_i`
times: the product of the classes of `E_i 1_λ` and `E_i 1_{λ + α_i}` is
`(T ^ d_i + T ^ (-d_i)) [E_i^{(2)} 1_λ]`. -/
theorem A_gradedDivClass_E_comp_E (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i)
    (hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] lam (lam + α i) hw1 ≫
        A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] (lam + α i) (lam + α i + α i) hw2 =
      (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) :
          LaurentPolynomial ℤ) •
        A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have ht : cell (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
      (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [] (Gen.cross i i) []) (cross_mem_cells i lam) ∈
      (A.grading k α h Q C hα hQ0 hQ).deg (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
        (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw) (-(2 * (C.d i : ℤ))) := by
    refine mk_mem_grading_deg _ _ _ ?_
    have h1 := gen_cross_mem_homogeneousPart (k := k) (α := α) C h (invDeg C h) lam [] i i []
    rw [C.cartan_diag] at h1
    exact mem_homogeneousPart_of_eq h1 (by ring)
  have hx : cell (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
      (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [] (Gen.dot i) [(1, i)]) (dot_fst_mem_cells i lam) ∈
      (A.grading k α h Q C hα hQ0 hQ).deg (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
        (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw) (2 * (C.d i : ℤ)) :=
    mk_mem_grading_deg _ _ _
      (gen_dot_mem_homogeneousPart (k := k) (α := α) C h (invDeg C h) lam [] i [(1, i)])
  have hy : cell (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
      (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
      (gen k α lam [(1, i)] (Gen.dot i) []) (dot_snd_mem_cells i lam) ∈
      (A.grading k α h Q C hα hQ0 hQ).deg (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw)
        (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw) (2 * (C.d i : ℤ)) :=
    mk_mem_grading_deg _ _ _
      (gen_dot_mem_homogeneousPart (k := k) (α := α) C h (invDeg C h) lam [(1, i)] i [])
  have key := SplitGrothendieck.classOf_eq_smul_of_nilHecke (B := A k α h Q)
    (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw) (C.d i : ℤ) _ _ _ ht hx hy
    (dot_fst_comp_cross hR i lam (lam + α i + α i) hw)
    (dot_snd_comp_cross hR i lam (lam + α i + α i) hw)
    (cross_comp_cross hR i (hQ0 i) lam (lam + α i + α i) hw)
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ [(1, i, 1)] (by simp) lam (lam + α i) hw1,
    A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ [(1, i, 1)] (by simp) (lam + α i)
      (lam + α i + α i) hw2,
    SplitGrothendieck.classOf_comp,
    A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ [(1, i, 2)]]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · congr 1
    exact SplitGrothendieck.classOfShiftedIdem_congr (B := A k α h Q) _ (by simp [divShift])
      (divIdem_up_two i lam _ hw).symm _ _ _ _

/-- In `A` without grading, the square of `E_i` is two copies of the second divided power: the
product of the classes of `E_i 1_λ` and `E_i 1_{λ + α_i}` is `2 [E_i^{(2)} 1_λ]`. -/
theorem A_divClass_E_comp_E (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i)
    (hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    A.divClass k α h Q hQ0 [(1, i, 1)] lam (lam + α i) hw1 ≫
        A.divClass k α h Q hQ0 [(1, i, 1)] (lam + α i) (lam + α i + α i) hw2 =
      2 • A.divClass k α h Q hQ0 [(1, i, 2)] lam (lam + α i + α i) hw := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have key := SplitGrothendieck.classOf_eq_two_nsmul_of_nilHecke (B := A k α h Q)
    (A.word k α h Q [(1, i, 2)] lam (lam + α i + α i) hw) _ _ _
    (dot_fst_comp_cross hR i lam (lam + α i + α i) hw)
    (dot_snd_comp_cross hR i lam (lam + α i + α i) hw)
    (cross_comp_cross hR i (hQ0 i) lam (lam + α i + α i) hw)
  rw [A_divClass_eq_classOf k α h Q hQ0 [(1, i, 1)] (by simp) lam (lam + α i) hw1,
    A_divClass_eq_classOf k α h Q hQ0 [(1, i, 1)] (by simp) (lam + α i) (lam + α i + α i) hw2,
    SplitGrothendieck.classOf_comp, A.divClass_eq_classOfIdem k α h Q hQ0 [(1, i, 2)]]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · congr 1
    exact SplitGrothendieck.classOfIdem_congr (B := A k α h Q) _
      (divIdem_up_two i lam _ hw).symm _ _

end Square

section Shift

variable (C : QuantumGroup.CartanDatum I)

omit [AddCommGroup X] in
/-- The empty sequence is not shifted. -/
theorem divShift_nil : divShift C [] = 0 := rfl

omit [AddCommGroup X] in
/-- The shift of a concatenation is the sum of the shifts. -/
theorem divShift_append (w w' : List (ℤˣ × I × ℕ)) :
    divShift C (w ++ w') = divShift C w + divShift C w' := by
  simp [divShift]

omit [AddCommGroup X] in
/-- `E_i^(2)` is shifted by `-d_i`. -/
theorem divShift_two (ε : ℤˣ) (i : I) : divShift C [(ε, i, 2)] = -(C.d i : ℤ) := by
  simp [divShift]

omit [AddCommGroup X] in
/-- `E_i^(3)` is shifted by `-3 d_i`. -/
theorem divShift_three (ε : ℤˣ) (i : I) : divShift C [(ε, i, 3)] = -(3 * (C.d i : ℤ)) := by
  simp [divShift, Nat.choose]
  ring

omit [AddCommGroup X] in
/-- Twice the shift of `E_i^(a)` is `-d_i a (a - 1)`. -/
theorem two_mul_divShift (ε : ℤˣ) (i : I) (a : ℕ) :
    2 * divShift C [(ε, i, a)] = -((C.d i : ℤ) * a * (a - 1)) := by
  have h : ((a.choose 2 : ℕ) : ℤ) * 2 = a * (a - 1) := by
    have h2 := Nat.choose_two_right a
    have h3 : a.choose 2 * 2 = a * (a - 1) := by
      rw [h2]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
    rcases a with _ | a
    · simp
    · have := congrArg (Nat.cast : ℕ → ℤ) h3
      push_cast at this ⊢
      linarith
  simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linear_combination (-(C.d i : ℤ)) * h

omit [AddCommGroup X] in
/-- The shifts of Rouquier's graded `E_i^(2)` and `E_i^(3)` are `d_i` and `3 d_i`, those of the
empty sequence and of a single strand are `0`, and shifts add up along a concatenation. -/
theorem A_divPowShift_values (ε : ℤˣ) (i : I) (w w' : List (ℤˣ × I × ℕ)) :
    A.divPowShift C [] = 0 ∧ A.divPowShift C [(ε, i, 1)] = 0 ∧
      A.divPowShift C [(ε, i, 2)] = (C.d i : ℤ) ∧
      A.divPowShift C [(ε, i, 3)] = 3 * (C.d i : ℤ) ∧
      A.divPowShift C (w ++ w') = A.divPowShift C w + A.divPowShift C w' := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [A.divPowShift, Nat.choose]
  ring

omit [AddCommGroup X] in
/-- On one letter, of either sign, the shift of the graded divided powers of `A` is the shift of
the graded divided powers `E_s^(n)` of Rouquier's category `B`. -/
theorem A_divPowShift_single_eq_B_divShift (ε : ℤˣ) (i : I) (n : ℕ) :
    A.divPowShift C [(ε, i, n)] = B.divShift C i n := by
  simp [A.divPowShift, B.divShift]

end Shift

section Shifts

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the object `E_w 1_λ {s}` is the grading shift by `s` of the divided-power
1-morphism: its class is `T ^ s` times the class `[E_w 1_λ]`. -/
theorem U_T_smul_divClass (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (LaurentPolynomial.T s : LaurentPolynomial ℤ) • U.divClass k α h Q c C hα hQ0 hQ w lam mu hw =
      KTheory.SplitK0.of (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  unfold U.divClass
  rw [SplitGrothendieck.T_smul_classOfShiftedIdem]
  unfold SplitGrothendieck.classOfShiftedIdem U.divPowObj
  rw [SplitGrothendieck.classOfIdem_eq]

end Shifts

section Products

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In `A`, the classes of products of divided powers multiply: the class of a concatenation is
the composite of the classes, the sequence on the right first. -/
theorem A_divClass_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    A.divClass k α h Q hQ0 (w ++ w') lam nu hww' =
      A.divClass k α h Q hQ0 w' lam mu hw' ≫ A.divClass k α h Q hQ0 w mu nu hw :=
  SplitGrothendieck.classOfIdem_eq_comp_of_eqToHom (divHom_append w w' lam mu nu hw' hw hww')
    (divPowIdem_append w w' lam mu nu hw' hw hww') _ _ _

/-- In `A` with its grading, the classes of products of divided powers multiply and the grading
shifts add: the class of a concatenation is the composite of the classes, the sequence on the
right first. -/
theorem A_gradedDivClass_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ (w ++ w') lam nu hww' =
      A.gradedDivClass k α h Q C hα hQ0 hQ w' lam mu hw' ≫
        A.gradedDivClass k α h Q C hα hQ0 hQ w mu nu hw := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom (B := A k α h Q)
    (divHom_append w w' lam mu nu hw' hw hww') (by simp [A.divPowShift, add_comm])
    (divPowIdem_append w w' lam mu nu hw' hw hww') _ _ _ _ _ _

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the classes of divided-power 1-morphisms multiply and the grading shifts add:
`[E_{w w'} 1_λ] = [E_w 1_μ] [E_{w'} 1_λ]`, the composite in which the sequence on the right
acts first. -/
theorem U_divClass_append (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) (hw : mu + QuantumGroup.Udot.wtDiv α w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv α (w ++ w') = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ (w ++ w') lam nu hww' =
      U.divClass k α h Q c C hα hQ0 hQ w' lam mu hw' ≫
        U.divClass k α h Q c C hα hQ0 hQ w mu nu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom (B := U k α h Q c)
    (divHom_append w w' lam mu nu hw' hw hww') (by rw [divShift_append, add_comm])
    (divIdem_append w w' lam mu nu hw' hw hww') _ _ _ _ _ _

end Products

section Commute

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The sideways crossing `σ_ij` is a span of diagrams from the plain sequence of
`[(1, i, 1), (-1, j, 1)]` to that of `[(-1, j, 1), (1, i, 1)]`. -/
theorem sigma_mem_cells_plain {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
    (i j : I) (lam : X) :
    sigma (Ex := Ex) k α lam i j ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 1), (-1, j, 1)]) (plainWord [(-1, j, 1), (1, i, 1)]) := by
  have h := sigma_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam i j
  simpa [plainWord] using h

/-- The inverse `ψ_ij` of the sideways crossing is a span of diagrams from the plain sequence of
`[(-1, j, 1), (1, i, 1)]` to that of `[(1, i, 1), (-1, j, 1)]`. -/
theorem psi_mem_cells_plain (i j : I) (lam : X) :
    psi k h lam i j ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam
        (plainWord [(-1, j, 1), (1, i, 1)]) (plainWord [(1, i, 1), (-1, j, 1)]) := by
  have h1 := psi_mem_cells (k := k) (α := α) h lam i j
  simpa [plainWord] using h1

/-- In `A`, for `i ≠ j` the sideways crossing `σ_ij` from `E_i F_j 1_λ` to `F_j E_i 1_λ` and the
generator `ψ_ij` adjoined by Rouquier are inverse to each other. -/
theorem A_sigma_comp_psi (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    let f := A.word k α h Q [(1, i, 1), (-1, j, 1)] lam nu h1
    let g := A.word k α h Q [(-1, j, 1), (1, i, 1)] lam nu h2
    let σ : f ⟶ g := cell f g (sigma k α lam i j) (sigma_mem_cells_plain k α i j lam)
    let ψ : g ⟶ f := cell g f (psi k h lam i j) (psi_mem_cells_plain k α h i j lam)
    σ ≫ ψ = 𝟙 f ∧ ψ ≫ σ = 𝟙 g := by
  intro f g σ ψ
  constructor
  · have e1 : σ ≫ ψ = cell f f (sigma k α lam i j * psi k h lam i j)
        (mul_mem_cells (sigma_mem_cells_plain k α i j lam) (psi_mem_cells_plain k α h i j lam)) :=
      rfl
    have e2 : 𝟙 f = cell f f 1 (one_mem_cells _ _) := rfl
    rw [e1, e2]
    refine cell_eq_cell_iff.2 ?_
    have hmem : sigma k α lam i j * psi k h lam i j - 1 ∈
        invRel k α h lam [(1, i), (-1, j)] [(1, i), (-1, j)] :=
      Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩
    exact mem_ideal_of_mem (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h _ _ _ hmem)
  · have e1 : ψ ≫ σ = cell g g (psi k h lam i j * sigma k α lam i j)
        (mul_mem_cells (psi_mem_cells_plain k α h i j lam) (sigma_mem_cells_plain k α i j lam)) :=
      rfl
    have e2 : 𝟙 g = cell g g 1 (one_mem_cells _ _) := rfl
    rw [e1, e2]
    refine cell_eq_cell_iff.2 ?_
    have hmem : psi k h lam i j * sigma k α lam i j - 1 ∈
        invRel k α h lam [(-1, j), (1, i)] [(-1, j), (1, i)] :=
      Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
    exact mem_ideal_of_mem (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      (Set.mem_union_right _ hmem) (invRel_subset_cells h _ _ _ hmem)

/-- In `A`, the classes of `E_i F_j 1_λ` and `F_j E_i 1_λ` are equal for `i ≠ j`: the sideways
crossing, one of the 2-morphisms that Rouquier inverts, is an isomorphism between them. -/
theorem A_divClass_E_F_eq_F_E (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    A.divClass k α h Q hQ0 [(1, i, 1), (-1, j, 1)] lam nu h1 =
      A.divClass k α h Q hQ0 [(-1, j, 1), (1, i, 1)] lam nu h2 := by
  obtain ⟨e1, e2⟩ := A_sigma_comp_psi k α h Q i j hij lam nu h1 h2
  rw [A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam nu h1,
    A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam nu h2]
  exact SplitGrothendieck.classOf_eq_of_iso ⟨_, _, e1, e2⟩

/-- In `A`, the classes of `E_i` and `F_j` commute for `i ≠ j`:
`[E_i 1_{λ - α_j}] [F_j 1_λ] = [F_j 1_{λ + α_i}] [E_i 1_λ]`. -/
theorem A_divClass_F_comp_E_of_ne (i j : I) (hij : i ≠ j) (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = nu) :
    A.divClass k α h Q hQ0 [(-1, j, 1)] lam mu hj ≫ A.divClass k α h Q hQ0 [(1, i, 1)] mu nu hi =
      A.divClass k α h Q hQ0 [(1, i, 1)] lam mu' hi' ≫
        A.divClass k α h Q hQ0 [(-1, j, 1)] mu' nu hj' := by
  have h1 : lam + QuantumGroup.Udot.wtDiv α ([(1, i, 1)] ++ [(-1, j, 1)]) = nu := by
    rw [← hi, ← hj]
    simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have h2 : lam + QuantumGroup.Udot.wtDiv α ([(-1, j, 1)] ++ [(1, i, 1)]) = nu := by
    rw [← hj', ← hi']
    simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    abel
  rw [← A_divClass_append k α h Q hQ0 [(1, i, 1)] [(-1, j, 1)] lam mu nu hj hi h1,
    ← A_divClass_append k α h Q hQ0 [(-1, j, 1)] [(1, i, 1)] lam mu' nu hi' hj' h2]
  exact A_divClass_E_F_eq_F_E k α h Q hQ0 i j hij lam nu h1 h2

/-- In `A` with its grading, the classes of `E_i F_j 1_λ` and `F_j E_i 1_λ` are equal for
`i ≠ j`, with no grading shift: the sideways crossing and its inverse have degree zero. -/
theorem A_gradedDivClass_E_F_eq_F_E (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1), (-1, j, 1)] lam nu h1 =
      A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, j, 1), (1, i, 1)] lam nu h2 := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  obtain ⟨e1, e2⟩ := A_sigma_comp_psi k α h Q i j hij lam nu h1 h2
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam nu h1,
    A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam nu h2]
  have hσ : cell (A.word k α h Q [(1, i, 1), (-1, j, 1)] lam nu h1)
      (A.word k α h Q [(-1, j, 1), (1, i, 1)] lam nu h2) (sigma k α lam i j)
      (sigma_mem_cells_plain k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (invDeg C h) hα lam i j)
  have hψ : cell (A.word k α h Q [(-1, j, 1), (1, i, 1)] lam nu h2)
      (A.word k α h Q [(1, i, 1), (-1, j, 1)] lam nu h1) (psi k h lam i j)
      (psi_mem_cells_plain k α h i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (psi_mem_homogeneousPart lam i j)
  exact SplitGrothendieck.classOf_eq_of_iso (B := Shifted (A k α h Q))
    ⟨(⟨_, Grading.mem_of_eq (sub_self _).symm hσ⟩ :
        (Shifted.Hom.mk (A.word k α h Q [(1, i, 1), (-1, j, 1)] lam nu h1) 0 :
          Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q nu))) ⟶
        Shifted.Hom.mk (A.word k α h Q [(-1, j, 1), (1, i, 1)] lam nu h2) 0),
      ⟨_, Grading.mem_of_eq (sub_self _).symm hψ⟩, Subtype.ext e1, Subtype.ext e2⟩

/-- In `A` with its grading, the classes of `E_i` and `F_j` commute for `i ≠ j`:
`[E_i 1_{λ - α_j}] [F_j 1_λ] = [F_j 1_{λ + α_i}] [E_i 1_λ]`, with no power of the variable. -/
theorem A_gradedDivClass_F_comp_E_of_ne (i j : I) (hij : i ≠ j) (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = nu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, j, 1)] lam mu hj ≫
        A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] mu nu hi =
      A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] lam mu' hi' ≫
        A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, j, 1)] mu' nu hj' := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have h1 : lam + QuantumGroup.Udot.wtDiv α ([(1, i, 1)] ++ [(-1, j, 1)]) = nu := by
    rw [← hi, ← hj]
    simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have h2 : lam + QuantumGroup.Udot.wtDiv α ([(-1, j, 1)] ++ [(1, i, 1)]) = nu := by
    rw [← hj', ← hi']
    simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    abel
  rw [← A_gradedDivClass_append k α h Q C hα hQ0 hQ [(1, i, 1)] [(-1, j, 1)] lam mu nu hj hi h1,
    ← A_gradedDivClass_append k α h Q C hα hQ0 hQ [(-1, j, 1)] [(1, i, 1)] lam mu' nu hi' hj' h2]
  exact A_gradedDivClass_E_F_eq_F_E k α h Q C hα hQ0 hQ i j hij lam nu h1 h2

end Commute

section CommuteU

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The sideways crossing `σ'_ij` is a span of diagrams from the plain sequence of
`[(-1, j, 1), (1, i, 1)]` to that of `[(1, i, 1), (-1, j, 1)]`. -/
theorem sigma'_mem_cells_plain (i j : I) (lam : X) :
    sigma' k α lam i j ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord [(-1, j, 1), (1, i, 1)]) (plainWord [(1, i, 1), (-1, j, 1)]) := by
  have h1 := sigma'_mem_cells (k := k) (α := α) lam i j
  simpa [plainWord] using h1

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, for `i ≠ j` the sideways crossings `σ_ij` from `E_i F_j 1_λ` to `F_j E_i 1_λ` and
`σ'_ij` back are inverse to each other. -/
theorem U_sigma_comp_sigma' (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    let f := U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1
    let g := U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2
    let σ : f ⟶ g := cell f g (sigma k α lam i j) (sigma_mem_cells_plain k α i j lam)
    let σ' : g ⟶ f := cell g f (sigma' k α lam i j) (sigma'_mem_cells_plain k α i j lam)
    σ ≫ σ' = 𝟙 f ∧ σ' ≫ σ = 𝟙 g := by
  intro f g σ σ'
  have hR : ∀ lam x y, extendedRel k α h c lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_right
  constructor
  · have e1 : σ ≫ σ' = cell f f (sigma k α lam i j * sigma' k α lam i j)
        (mul_mem_cells (sigma_mem_cells_plain k α i j lam) (sigma'_mem_cells_plain k α i j lam)) :=
      rfl
    have e2 : 𝟙 f = cell f f 1 (one_mem_cells _ _) := rfl
    rw [e1, e2]
    have hmem : sigma k α lam i j * sigma' k α lam i j - 1 ∈
        extendedRel k α h c lam [(1, i), (-1, j)] [(1, i), (-1, j)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))
  · have e1 : σ' ≫ σ = cell g g (sigma' k α lam i j * sigma k α lam i j)
        (mul_mem_cells (sigma'_mem_cells_plain k α i j lam) (sigma_mem_cells_plain k α i j lam)) :=
      rfl
    have e2 : 𝟙 g = cell g g 1 (one_mem_cells _ _) := rfl
    rw [e1, e2]
    have hmem : sigma' k α lam i j * sigma k α lam i j - 1 ∈
        extendedRel k α h c lam [(-1, j), (1, i)] [(-1, j), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))

/-- In `U`, the classes of `E_i F_j 1_λ` and `F_j E_i 1_λ` are equal for `i ≠ j`, with no
grading shift: the sideways crossings are inverse isomorphisms of degree zero. -/
theorem U_divClass_E_F_eq_F_E (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, j, 1)] lam nu h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(-1, j, 1), (1, i, 1)] lam nu h2 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨e1, e2⟩ := U_sigma_comp_sigma' k α h Q c i j hij lam nu h1 h2
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam nu h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam nu h2]
  have hσ : cell (U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1)
      (U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2) (sigma k α lam i j)
      (sigma_mem_cells_plain k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i j)
  have hσ' : cell (U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2)
      (U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1) (sigma' k α lam i j)
      (sigma'_mem_cells_plain k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (sigma'_mem_homogeneousPart hα lam i j)
  exact SplitGrothendieck.classOf_eq_of_iso (B := Shifted (U k α h Q c))
    ⟨(⟨_, Grading.mem_of_eq (sub_self _).symm hσ⟩ :
        (Shifted.Hom.mk (U.word k α h Q c [(1, i, 1), (-1, j, 1)] lam nu h1) 0 :
          Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c nu))) ⟶
        Shifted.Hom.mk (U.word k α h Q c [(-1, j, 1), (1, i, 1)] lam nu h2) 0),
      ⟨_, Grading.mem_of_eq (sub_self _).symm hσ'⟩, Subtype.ext e1, Subtype.ext e2⟩

/-- In `U`, the classes of `E_i` and `F_j` commute for `i ≠ j`:
`[E_i 1_{λ - α_j}] [F_j 1_λ] = [F_j 1_{λ + α_i}] [E_i 1_λ]`, with no power of the variable. -/
theorem U_divClass_F_comp_E_of_ne (i j : I) (hij : i ≠ j) (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(-1, j, 1)] lam mu hj ≫
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] mu nu hi =
      U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] lam mu' hi' ≫
        U.divClass k α h Q c C hα hQ0 hQ [(-1, j, 1)] mu' nu hj' := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have h1 : lam + QuantumGroup.Udot.wtDiv α ([(1, i, 1)] ++ [(-1, j, 1)]) = nu := by
    rw [← hi, ← hj]
    simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have h2 : lam + QuantumGroup.Udot.wtDiv α ([(-1, j, 1)] ++ [(1, i, 1)]) = nu := by
    rw [← hj', ← hi']
    simp only [QuantumGroup.Udot.wtDiv, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    abel
  rw [← U_divClass_append k α h Q c C hα hQ0 hQ [(1, i, 1)] [(-1, j, 1)] lam mu nu hj hi h1,
    ← U_divClass_append k α h Q c C hα hQ0 hQ [(-1, j, 1)] [(1, i, 1)] lam mu' nu hi' hj' h2]
  exact U_divClass_E_F_eq_F_E k α h Q c C hα hQ0 hQ i j hij lam nu h1 h2

end CommuteU

section SameColour

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The counit `ε_i` is a span of diagrams from the plain sequence of `[(1, i, 1), (-1, i, 1)]`
to the empty sequence. -/
theorem counit_mem_cells_plain {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
    (i : I) (lam : X) :
    gen (Ex := Ex) k α lam [] (Gen.counit i) [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord [(1, i, 1), (-1, i, 1)]) (plainWord []) := by
  have h := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i []
  simpa [plainWord] using h

/-- The unit `η'_i` of the second duality is a span of diagrams from the empty sequence to the
plain sequence of `[(1, i, 1), (-1, i, 1)]`. -/
theorem lunit_mem_cells_plain (i : I) (lam : X) :
    gen k α lam [] (Gen.lunit i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord []) (plainWord [(1, i, 1), (-1, i, 1)]) := by
  have h1 := gen_lunit_mem_cells (k := k) (α := α) lam [] i []
  simpa [plainWord] using h1

/-- The unit `η_i` is a span of diagrams from the empty sequence to the plain sequence of
`[(-1, i, 1), (1, i, 1)]`. -/
theorem unit_mem_cells_plain {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
    (i : I) (lam : X) :
    gen (Ex := Ex) k α lam [] (Gen.unit i) [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (plainWord []) (plainWord [(-1, i, 1), (1, i, 1)]) := by
  have h := gen_unit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i []
  simpa [plainWord] using h

/-- The counit `ε'_i` of the second duality is a span of diagrams from the plain sequence of
`[(-1, i, 1), (1, i, 1)]` to the empty sequence. -/
theorem lcounit_mem_cells_plain (i : I) (lam : X) :
    gen k α lam [] (Gen.lcounit i) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord [(-1, i, 1), (1, i, 1)]) (plainWord []) := by
  have h1 := gen_lcounit_mem_cells (k := k) (α := α) lam [] i []
  simpa [plainWord] using h1

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = 1` the 1-morphism `E_i F_i 1_λ` splits into
`F_i E_i 1_λ` and `1_λ`: the sideways crossing `σ_ii` to `F_i E_i 1_λ` and `-σ'_ii` back, the
counit `ε` to `1_λ` and the unit `η'` divided by the bubble parameter `c λ i` back are
2-morphisms of degree zero with `σ ≫ ψ + ε ≫ η = 𝟙`, `ψ ≫ σ = 𝟙` and `η ≫ ε = 𝟙`. -/
theorem U_E_F_retracts (i : I) (lam : X) (hd : h i lam = 1)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let f := U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1
    let g := U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2
    let u := U.word k α h Q c [] lam lam h0
    let σ : f ⟶ g := cell f g (sigma k α lam i i) (sigma_mem_cells_plain k α i i lam)
    let ψ : g ⟶ f := cell g f (-sigma' k α lam i i)
      (neg_mem (sigma'_mem_cells_plain k α i i lam))
    let ε : f ⟶ u := cell f u (gen k α lam [] (Gen.counit i) [])
      (counit_mem_cells_plain k α i lam)
    let η : u ⟶ f := cell u f ((((c lam i)⁻¹ : kˣ) : k) • gen k α lam [] (Gen.lunit i) [])
      (Submodule.smul_mem _ _ (lunit_mem_cells_plain k α i lam))
    (σ ∈ Grading.deg f g 0 ∧ ψ ∈ Grading.deg g f 0 ∧ ε ∈ Grading.deg f u 0 ∧
        η ∈ Grading.deg u f 0) ∧
      σ ≫ ψ + ε ≫ η = 𝟙 f ∧ ψ ≫ σ = 𝟙 g ∧ η ≫ ε = 𝟙 u := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro f g u σ ψ ε η
  have hc : gen k α lam [] (Gen.counit i) [] ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 :=
    mem_homogeneousPart_of_eq (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
      (by simp [wordAct, hd])
  have hl : gen k α lam [] (Gen.lunit i) [] ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 :=
    mem_homogeneousPart_of_eq (gen_lunit_mem_homogeneousPart (C := C) (h := h) lam [] i [])
      (by simp [wordAct, hd])
  refine ⟨⟨mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i),
    mk_mem_grading_deg _ _ _ (neg_mem (sigma'_mem_homogeneousPart hα lam i i)),
    mk_mem_grading_deg _ _ _ hc, mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _ hl)⟩,
    ?_, ?_, ?_⟩
  · have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
        extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have hb : ccwBubble k α h c lam i 0 = algebraMap k _ (((c lam i)⁻¹ : kˣ) : k) := by
      simp [ccwBubble, invSeries, hd]
    simp only [hd, Int.toNat_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.sub_self, pow_zero, one_mul, mul_one, hb] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : sigma k α lam i i * -sigma' k α lam i i +
        gen k α lam [] (Gen.counit i) [] *
          ((((c lam i)⁻¹ : kˣ) : k) • gen k α lam [] (Gen.lunit i) []) - 1 =
        -(1 + sigma k α lam i i * sigma' k α lam i i -
          gen k α lam [] (Gen.counit i) [] * algebraMap k _ (((c lam i)⁻¹ : kˣ) : k) *
            gen k α lam [] (Gen.lunit i) []) := by
      rw [mul_neg, Algebra.algebraMap_eq_smul_one]
      simp only [mul_smul_comm, mul_one, smul_mul_assoc]
      abel
    rw [h4]
    exact neg_mem h3
  · have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
        extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have hneg : (-1 : ℤ).toNat = 0 := rfl
    simp only [hd, hneg, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : -sigma' k α lam i i * sigma k α lam i i - 1 =
        -(1 + sigma' k α lam i i * sigma k α lam i i) := by
      rw [neg_mul]; abel
    rw [h4]
    exact neg_mem h3
  · have hmem : bubbleCW k α lam i 0 - algebraMap k _ (c lam i : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, 0, by simp [hd], rfl, rfl, rfl⟩)))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    refine cell_eq_cell_iff.2 ?_
    have h4 : (((c lam i)⁻¹ : kˣ) : k) • gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.counit i) [] - 1 =
        (((c lam i)⁻¹ : kˣ) : k) • (bubbleCW k α lam i 0 - algebraMap k _ (c lam i : k)) := by
      simp [bubbleCW, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
    rw [h4]
    exact Submodule.smul_mem _ _ h3

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = 1` the 1-morphism `E_i F_i 1_λ` is the sum of
`F_i E_i 1_λ` and `1_λ`, with no grading shift: `[E_i F_i 1_λ] = [F_i E_i 1_λ] + [1_λ]` for
`U.divClass`. -/
theorem U_divClass_E_F_eq_F_E_add_one (i : I) (lam : X) (hd : h i lam = 1)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 +
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h0]
  obtain ⟨⟨d1, d2, d3, d4⟩, r1, r2, r3⟩ :=
    U_E_F_retracts k α h Q c C hα hQ0 hQ i lam hd h1 h2 h0
  exact SplitGrothendieck.classOf_eq_add_of_retracts (B := U k α h Q c) _ _ _ _ _ _ _
    d1 d2 d3 d4 r1 r2 r3

/-- In `U`, the divided-power 1-morphism `U.divPowObj` of a signed sequence without divided
powers, without further shift, is the 1-morphism of the sequence with no shift and the identity
as idempotent, up to isomorphism in the completed category of shifted 1-morphisms. -/
theorem U_divObj_iso_of_le_one (w : List (ℤˣ × I × ℕ)) (hw1 : ∀ s ∈ w, s.2.2 ≤ 1) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0 ≅
      karOfIdem (B := Shifted (U k α h Q c)) (a := Shifted.mk (U.obj k α h Q c lam))
        (b := Shifted.mk (U.obj k α h Q c mu))
        (Shifted.Hom.mk (U.word k α h Q c w lam mu hw) 0) (𝟙 _) (Category.id_comp _)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c w lam mu hw) (s := divShift C w + 0) (s' := 0)
    (by rw [divShift_eq_zero C _ hw1, add_zero])
    (e := U.divIdem k α h Q c w lam mu hw) (e' := 𝟙 _) (divIdem_eq_id _ hw1 lam _ hw)
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw) (Category.id_comp _)
    (Grading.id_mem _)

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = 1` the 1-morphism `E_i F_i 1_λ` is isomorphic to
`F_i E_i 1_λ ⊕ 1_λ`, with no grading shift, for the divided-power 1-morphisms `U.divPowObj`, in
the category of shifted 1-morphisms from `λ` to `λ` completed by formal finite direct sums and
images of idempotents. -/
theorem U_divObj_E_F_iso (i : I) (lam : X) (hd : h i lam = 1)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 0 ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 0 ⊞
        U.divPowObj k α h Q c C hα hQ0 hQ [] lam lam h0 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨⟨d1, d2, d3, d4⟩, r1, r2, r3⟩ :=
    U_E_F_retracts k α h Q c C hα hQ0 hQ i lam hd h1 h2 h0
  obtain ⟨key⟩ := SplitGrothendieck.nonempty_iso_biprod_of_retracts (B := U k α h Q c) _ _ _ _ _
    _ _ d1 d2 d3 d4 r1 r2 r3
  obtain ⟨i₁⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1
  obtain ⟨i₂⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2
  obtain ⟨i₀⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h0
  exact ⟨i₁ ≪≫ key ≪≫ (Limits.biprod.mapIso i₂ i₀).symm⟩

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -1` the 1-morphism `F_i E_i 1_λ` splits into
`E_i F_i 1_λ` and `1_λ`: the sideways crossing `-σ'_ii` to `E_i F_i 1_λ` and `σ_ii` back, the
counit `ε'` to `1_λ` and the unit `η` multiplied by the bubble parameter `c λ i` back are
2-morphisms of degree zero with `σ ≫ ψ + ε ≫ η = 𝟙`, `ψ ≫ σ = 𝟙` and `η ≫ ε = 𝟙`. -/
theorem U_F_E_retracts (i : I) (lam : X) (hd : h i lam = -1)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let f := U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2
    let g := U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1
    let u := U.word k α h Q c [] lam lam h0
    let σ : f ⟶ g := cell f g (-sigma' k α lam i i)
      (neg_mem (sigma'_mem_cells_plain k α i i lam))
    let ψ : g ⟶ f := cell g f (sigma k α lam i i) (sigma_mem_cells_plain k α i i lam)
    let ε : f ⟶ u := cell f u (gen k α lam [] (Gen.lcounit i) [])
      (lcounit_mem_cells_plain k α i lam)
    let η : u ⟶ f := cell u f ((c lam i : k) • gen k α lam [] (Gen.unit i) [])
      (Submodule.smul_mem _ _ (unit_mem_cells_plain k α i lam))
    (σ ∈ Grading.deg f g 0 ∧ ψ ∈ Grading.deg g f 0 ∧ ε ∈ Grading.deg f u 0 ∧
        η ∈ Grading.deg u f 0) ∧
      σ ≫ ψ + ε ≫ η = 𝟙 f ∧ ψ ≫ σ = 𝟙 g ∧ η ≫ ε = 𝟙 u := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro f g u σ ψ ε η
  have hc : gen k α lam [] (Gen.lcounit i) [] ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 :=
    mem_homogeneousPart_of_eq (gen_lcounit_mem_homogeneousPart (C := C) (h := h) lam [] i [])
      (by simp [wordAct, hd])
  have hl : gen k α lam [] (Gen.unit i) [] ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 :=
    mem_homogeneousPart_of_eq (gen_unit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
      (by simp [wordAct, hd])
  refine ⟨⟨mk_mem_grading_deg _ _ _ (neg_mem (sigma'_mem_homogeneousPart hα lam i i)),
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i),
    mk_mem_grading_deg _ _ _ hc, mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _ hl)⟩,
    ?_, ?_, ?_⟩
  · have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
        extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have hb : cwBubble k α h c lam i 0 = algebraMap k _ (c lam i : k) := by
      simp [cwBubble, invSeries, hd]
    simp only [hd, neg_neg, Int.toNat_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.sub_self, pow_zero, one_mul, mul_one, hb] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : -sigma' k α lam i i * sigma k α lam i i +
        gen k α lam [] (Gen.lcounit i) [] * ((c lam i : k) • gen k α lam [] (Gen.unit i) []) - 1 =
        -(1 + sigma' k α lam i i * sigma k α lam i i -
          gen k α lam [] (Gen.lcounit i) [] * algebraMap k _ (c lam i : k) *
            gen k α lam [] (Gen.unit i) []) := by
      rw [neg_mul, Algebra.algebraMap_eq_smul_one]
      simp only [mul_smul_comm, mul_one, smul_mul_assoc]
      abel
    rw [h4]
    exact neg_mem h3
  · have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
        extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    have hneg : (-1 : ℤ).toNat = 0 := rfl
    simp only [hd, hneg, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : sigma k α lam i i * -sigma' k α lam i i - 1 =
        -(1 + sigma k α lam i i * sigma' k α lam i i) := by
      rw [mul_neg]; abel
    rw [h4]
    exact neg_mem h3
  · have hmem : bubbleCCW k α lam i 0 - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k) ∈
        extendedRel k α h c lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, 0, by simp [hd], rfl, rfl, rfl⟩)))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    refine cell_eq_cell_iff.2 ?_
    have h4 : (c lam i : k) • gen k α lam [] (Gen.unit i) [] *
          gen k α lam [] (Gen.lcounit i) [] - 1 =
        (c lam i : k) • (bubbleCCW k α lam i 0 -
          algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) := by
      simp [bubbleCCW, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]
    rw [h4]
    exact Submodule.smul_mem _ _ h3


/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -1` the 1-morphism `F_i E_i 1_λ` is the sum of
`E_i F_i 1_λ` and `1_λ`, with no grading shift: `[F_i E_i 1_λ] = [E_i F_i 1_λ] + [1_λ]` for
`U.divClass`. -/
theorem U_divClass_F_E_eq_E_F_add_one (i : I) (lam : X) (hd : h i lam = -1)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 =
      U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 +
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h0]
  obtain ⟨⟨d1, d2, d3, d4⟩, r1, r2, r3⟩ :=
    U_F_E_retracts k α h Q c C hα hQ0 hQ i lam hd h1 h2 h0
  exact SplitGrothendieck.classOf_eq_add_of_retracts (B := U k α h Q c) _ _ _ _ _ _ _
    d1 d2 d3 d4 r1 r2 r3

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -1` the 1-morphism `F_i E_i 1_λ` is isomorphic to
`E_i F_i 1_λ ⊕ 1_λ`, with no grading shift, for the divided-power 1-morphisms `U.divPowObj`. -/
theorem U_divObj_F_E_iso (i : I) (lam : X) (hd : h i lam = -1)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 0 ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 0 ⊞
        U.divPowObj k α h Q c C hα hQ0 hQ [] lam lam h0 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨⟨d1, d2, d3, d4⟩, r1, r2, r3⟩ :=
    U_F_E_retracts k α h Q c C hα hQ0 hQ i lam hd h1 h2 h0
  obtain ⟨key⟩ := SplitGrothendieck.nonempty_iso_biprod_of_retracts (B := U k α h Q c) _ _ _ _ _
    _ _ d1 d2 d3 d4 r1 r2 r3
  obtain ⟨i₁⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1
  obtain ⟨i₂⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2
  obtain ⟨i₀⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h0
  exact ⟨i₂ ≪≫ key ≪≫ (Limits.biprod.mapIso i₁ i₀).symm⟩

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = 0` the classes of `E_i F_i 1_λ` and `F_i E_i 1_λ`
are equal, with no grading shift: the sideways crossings `σ_ii` and `-σ'_ii` are inverse
isomorphisms of degree zero. -/
theorem U_divClass_E_F_eq_F_E_self (i : I) (lam : X) (hd : h i lam = 0)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2]
  have hσ : cell (U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1)
      (U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2) (sigma k α lam i i)
      (sigma_mem_cells_plain k α i i lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i)
  have hσ' : cell (U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2)
      (U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1) (-sigma' k α lam i i)
      (neg_mem (sigma'_mem_cells_plain k α i i lam)) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (neg_mem (sigma'_mem_homogeneousPart hα lam i i))
  have hz : (0 : ℤ).toNat = 0 := rfl
  let f := U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1
  let g := U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2
  let σ : f ⟶ g := cell f g (sigma k α lam i i) (sigma_mem_cells_plain k α i i lam)
  let ψ : g ⟶ f := cell g f (-sigma' k α lam i i)
    (neg_mem (sigma'_mem_cells_plain k α i i lam))
  have e1 : σ ≫ ψ = 𝟙 f := by
    have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
        extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    simp only [hd, hz, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : sigma k α lam i i * -sigma' k α lam i i - 1 =
        -(1 + sigma k α lam i i * sigma' k α lam i i) := by
      rw [mul_neg]; abel
    rw [h4]
    exact neg_mem h3
  have e2 : ψ ≫ σ = 𝟙 g := by
    have hmem : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) ∈
        extendedRel k α h c lam [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))
    have h3 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
    simp only [hd, neg_zero, hz, Finset.range_zero, Finset.sum_empty, sub_zero] at h3
    refine cell_eq_cell_iff.2 ?_
    have h4 : -sigma' k α lam i i * sigma k α lam i i - 1 =
        -(1 + sigma' k α lam i i * sigma k α lam i i) := by
      rw [neg_mul]; abel
    rw [h4]
    exact neg_mem h3
  exact SplitGrothendieck.classOf_eq_of_iso (B := Shifted (U k α h Q c))
    ⟨(⟨_, Grading.mem_of_eq (sub_self _).symm hσ⟩ :
        (Shifted.Hom.mk (U.word k α h Q c [(1, i, 1), (-1, i, 1)] lam lam h1) 0 :
          Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c lam))) ⟶
        Shifted.Hom.mk (U.word k α h Q c [(-1, i, 1), (1, i, 1)] lam lam h2) 0),
      ⟨_, Grading.mem_of_eq (sub_self _).symm hσ'⟩, Subtype.ext e1, Subtype.ext e2⟩

end SameColour

section KhovanovLauda

/-! ### At the parameters of Khovanov and Lauda

The 2-category of Khovanov and Lauda of a Cartan datum `C` over a field `k` is `U` with the
matrix `Q = KacMoody.standardDatum k C` and with all bubble parameters equal to `1`. -/

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]

/-- In the 2-category of Khovanov and Lauda of a Cartan datum over a field, with their matrix
`Q` and all bubble parameters `1`, the square of `E_i` is the second divided power taken
`[2]_i` times: `[E_i 1_{λ + α_i}] [E_i 1_λ] = (T ^ d_i + T ^ (-d_i)) [E_i^{(2)} 1_λ]`. -/
theorem U_divClass_standardDatum_E_comp_E (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i)
    (hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 1)] lam (lam + α i) hw1 ≫
        U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 1)] (lam + α i) (lam + α i + α i) hw2 =
      (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) :
          LaurentPolynomial ℤ) •
        U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 2)] lam (lam + α i + α i) hw :=
  U_divClass_E_comp_E k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out i lam hw1 hw2 hw

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In the 2-category of Khovanov and Lauda of a Cartan datum over a field, with their matrix
`Q` and all bubble parameters `1`, the 1-morphism `E_i E_i 1_λ` is isomorphic to
`E_i^{(2)} 1_λ {d_i} ⊕ E_i^{(2)} 1_λ {-d_i}`, for the divided-power 1-morphisms `U.divPowObj`. -/
theorem U_divObj_standardDatum_E_E_iso (i : I) (lam : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, i, 1)] = lam + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
        Fact.out [(1, i, 1), (1, i, 1)] lam (lam + α i + α i) hw' 0 ≅
      U.divPowObj k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 2)] lam (lam + α i + α i) hw (C.d i : ℤ) ⊞
        U.divPowObj k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 2)] lam (lam + α i + α i) hw (-(C.d i : ℤ))) :=
  U_divObj_E_E_iso k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out i lam hw' hw

/-- In the 2-category of Khovanov and Lauda of a Cartan datum over a field, with their matrix
`Q` and all bubble parameters `1`, the classes of `E_i F_j 1_λ` and `F_j E_i 1_λ` are equal for
`i ≠ j`, with no grading shift. -/
theorem U_divClass_standardDatum_E_F_eq_F_E (i j : I) (hij : i ≠ j) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 1), (-1, j, 1)] lam nu h1 =
      U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(-1, j, 1), (1, i, 1)] lam nu h2 :=
  U_divClass_E_F_eq_F_E k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out i j hij lam nu h1 h2

/-- The Cartan datum of `sl₂`: one index, Cartan matrix `(2)` and `d = 1`. -/
def sl2Datum : QuantumGroup.CartanDatum Unit where
  cartan := fun _ _ => 2
  d := fun _ => 1
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j hij => absurd (Subsingleton.elim i j) hij
  d_pos := fun _ => Nat.one_pos
  symm := fun _ _ => rfl

open RankOne

/-- The two-dimensional representation of `sl₂` gives a trace on the classes of the 2-category
of Khovanov and Lauda of `sl₂` over a field `k` (one index, weights `ℤ`, simple root `2`, simple
coroot the identity, their matrix `Q` and bubble parameter `1`): an additive map from the
morphisms from `a` to `b` of the split Grothendieck category to `k` that sends the class
`[f{t}, e]` to the value of the idempotent `e` in the representation. -/
theorem exists_trace_sl2 (a b : ℤ) :
    letI := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
      (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) a)) :
          SplitGrothendieck (Shifted (U k root coroot (standardDatum k sl2Datum)
            (fun _ _ => 1)))) ⟶
        SplitGrothendieck.mk (Shifted.mk
          (U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) b))) →+ k,
      ∀ (f : U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) a ⟶
          U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) b) (t : ℤ)
        (e : f ⟶ f) (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0),
        χ (SplitGrothendieck.classOfShiftedIdem f t e he hdeg) =
          characterU (standardDatum k sl2Datum) 1 0 f f e := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (B := Shifted (U k root coroot (standardDatum k sl2Datum) fun _ _ => 1))
    (a := Shifted.mk (U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) a))
    (b := Shifted.mk (U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) b))
    (fun F : Shifted.Hom
        (Shifted.mk (U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) a))
        (Shifted.mk (U.obj k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) b)) =>
      ((characterU (standardDatum k sl2Datum) (1 : kˣ) (0 : k) F.hom F.hom).toAddMonoidHom).comp
        (AddSubgroup.subtype _))
    (fun η θ => by
      show characterU _ _ _ _ _ (η.1 ≫ θ.1) = characterU _ _ _ _ _ (θ.1 ≫ η.1)
      rw [characterU_comp, characterU_comp, mul_comm])
  exact ⟨χ, fun f t e he hdeg => hχ _ _ _⟩

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field (one index, weights `ℤ`,
simple root `2`, simple coroot the identity, their matrix `Q`, bubble parameter `1`), the class
`[E 1_{-1}]` is not zero: the two-dimensional representation gives it the trace `1`. -/
theorem U_divClass_sl2_E_ne_zero :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out [(1, (), 1)] (-1) 1 (by simp [QuantumGroup.Udot.wtDiv]) ≠ 0 := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  have hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 1)] = 1 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  obtain ⟨χ, hχ⟩ := exists_trace_sl2 k (-1) 1
  intro h0
  have h1 : χ (U.divClass k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
      (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (-1) 1 hw) = χ 0 :=
    congrArg χ h0
  unfold U.divClass at h1
  rw [hχ, map_zero] at h1
  have h2 : U.divIdem k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) [(1, (), 1)] (-1)
      1 hw = 𝟙 _ := divIdem_eq_id _ (by simp) _ _ hw
  rw [h2] at h1
  have h3 : characterU (standardDatum k sl2Datum) (1 : kˣ) (0 : k) _ _
      (𝟙 (U.word k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) [(1, (), 1)] (-1) 1
        hw)) = 1 :=
    characterU_id_E (standardDatum k sl2Datum) (1 : kˣ) (0 : k)
  exact one_ne_zero (h3.symm.trans h1)

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, the divided-power 1-morphism
`E 1_{-1}` of `U.divPowObj` is not a zero object. -/
theorem U_divObj_sl2_E_not_isZero :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    ¬ Limits.IsZero (U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out [(1, (), 1)] (-1) 1 (by simp [QuantumGroup.Udot.wtDiv]) 0) := by
  let _ := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out
  intro h0
  exact U_divClass_sl2_E_ne_zero k
    ((U_divClass_eq_of_divObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out [(1, (), 1)] (-1) 1 _).trans (KTheory.SplitK0.of_isZero h0))

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, where `d = 1`, the square of
`E` is the second divided power taken `[2]` times:
`[E 1_{λ + 2}] [E 1_λ] = (T + T⁻¹) [E^{(2)} 1_λ]`. -/
theorem U_divClass_sl2_E_comp_E (lam : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1)] lam (lam + 2)
          (by simp [QuantumGroup.Udot.wtDiv]) ≫
        U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (lam + 2) (lam + 2 + 2)
          (by simp [QuantumGroup.Udot.wtDiv]) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 2)] lam (lam + 2 + 2)
          (by simp [QuantumGroup.Udot.wtDiv]; ring) :=
  U_divClass_E_comp_E k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out () lam _ _ _

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, where `d = 1`, the
1-morphism `E E 1_λ` is isomorphic to `E^{(2)} 1_λ {1} ⊕ E^{(2)} 1_λ {-1}`, for the
divided-power 1-morphisms `U.divPowObj`. -/
theorem U_divObj_sl2_E_E_iso (lam : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (1, (), 1)] lam (lam + 2 + 2)
        (by simp [QuantumGroup.Udot.wtDiv]; ring) 0 ≅
      U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 2)] lam (lam + 2 + 2)
          (by simp [QuantumGroup.Udot.wtDiv]; ring) 1 ⊞
        U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 2)] lam (lam + 2 + 2)
          (by simp [QuantumGroup.Udot.wtDiv]; ring) (-1)) :=
  U_divObj_E_E_iso k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out () lam _ _

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, `E F 1_1` is the sum of
`F E 1_1` and `1_1`: `[E F 1_1] = [F E 1_1] + [1_1]`, the relation of `sl₂` at the weight `1`. -/
theorem U_divClass_sl2_E_F_eq_F_E_add_one :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] 1 1
        (by simp [QuantumGroup.Udot.wtDiv]) =
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] 1 1
          (by simp [QuantumGroup.Udot.wtDiv]) +
        U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [] 1 1 (by simp [QuantumGroup.Udot.wtDiv]) :=
  U_divClass_E_F_eq_F_E_add_one k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out () 1 rfl _ _ _

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, the 1-morphism `E F 1_1` is
isomorphic to `F E 1_1 ⊕ 1_1`, for the divided-power 1-morphisms `U.divPowObj`. -/
theorem U_divObj_sl2_E_F_iso :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] 1 1
        (by simp [QuantumGroup.Udot.wtDiv]) 0 ≅
      U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] 1 1
          (by simp [QuantumGroup.Udot.wtDiv]) 0 ⊞
        U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [] 1 1 (by simp [QuantumGroup.Udot.wtDiv]) 0) :=
  U_divObj_E_F_iso k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out () 1 rfl _ _ _

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, `F E 1_{-1}` is the sum of
`E F 1_{-1}` and `1_{-1}`: `[F E 1_{-1}] = [E F 1_{-1}] + [1_{-1}]`, the relation of `sl₂` at
the weight `-1`. -/
theorem U_divClass_sl2_F_E_eq_E_F_add_one :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] (-1) (-1)
        (by simp [QuantumGroup.Udot.wtDiv]) =
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] (-1) (-1)
          (by simp [QuantumGroup.Udot.wtDiv]) +
        U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [] (-1) (-1) (by simp [QuantumGroup.Udot.wtDiv]) :=
  U_divClass_F_E_eq_E_F_add_one k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out () (-1) rfl _ _ _

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, the classes of `E F 1_0` and
`F E 1_0` are equal: the relation of `sl₂` at the weight `0`. -/
theorem U_divClass_sl2_E_F_eq_F_E_zero :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] 0 0
        (by simp [QuantumGroup.Udot.wtDiv]) =
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] 0 0
        (by simp [QuantumGroup.Udot.wtDiv]) :=
  U_divClass_E_F_eq_F_E_self k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out () 0 rfl _ _

/-- Something that fails: in the 2-category of Khovanov and Lauda of `sl₂` over a field, `E`
and `F` do not commute as `E_i` and `F_j` do for `i ≠ j`: the classes of `E F 1_1` and of
`F E 1_1` are different. The two-dimensional representation gives the first the trace `1` and
the second the trace `0`. -/
theorem U_divClass_sl2_E_F_ne_F_E :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] 1 1
        (by simp [QuantumGroup.Udot.wtDiv]) ≠
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] 1 1
        (by simp [QuantumGroup.Udot.wtDiv]) := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  have h1 : (1 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 1), (-1, (), 1)] = 1 := by
    simp [QuantumGroup.Udot.wtDiv]
  have h2 : (1 : ℤ) + QuantumGroup.Udot.wtDiv root [(-1, (), 1), (1, (), 1)] = 1 := by
    simp [QuantumGroup.Udot.wtDiv]
  obtain ⟨χ, hχ⟩ := exists_trace_sl2 k 1 1
  intro h0
  have h3 : χ (U.divClass k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
        (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] 1 1 h1) =
      χ (U.divClass k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
        (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] 1 1 h2) :=
    congrArg χ h0
  unfold U.divClass at h3
  rw [hχ, hχ] at h3
  have e1 : U.divIdem k root coroot (standardDatum k sl2Datum) (fun _ _ => 1)
      [(1, (), 1), (-1, (), 1)] 1 1 h1 = 𝟙 _ := divIdem_eq_id _ (by simp) _ _ h1
  rw [e1] at h3
  have h4 : characterU (standardDatum k sl2Datum) (1 : kˣ) (0 : k) _ _
      (𝟙 (U.word k root coroot (standardDatum k sl2Datum) (fun _ _ => 1)
        [(1, (), 1), (-1, (), 1)] 1 1 h1)) = 1 :=
    character_id (charHom_U (standardDatum k sl2Datum) (1 : kˣ) (0 : k)) supported_EF
  have h5 : characterU (standardDatum k sl2Datum) (1 : kˣ) (0 : k) _ _
      (U.divIdem k root coroot (standardDatum k sl2Datum) (fun _ _ => 1)
        [(-1, (), 1), (1, (), 1)] 1 1 h2) = 0 :=
    character_eq_zero (charHom_U (standardDatum k sl2Datum) (1 : kˣ) (0 : k))
      (fun hs => by
        have h6 : Supported (act root) support (1 : ℤ) [(-1, ()), (1, ())] := hs.1
        have h7 := h6.2.1
        simp [wordAct, act, root, support] at h7) _
  rw [h4, h5] at h3
  exact one_ne_zero h3

end KhovanovLauda

section Order

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In `A`, the class of a product of divided powers is also the class of the image of the
idempotent `e_w` of Khovanov and Lauda, in which the two factors of each block stand in the
other order and the blocks of `F_i` carry a sign: the two idempotents cut isomorphic summands
out of `E_ŵ 1_λ`, for every signed sequence with divided powers `w`. -/
theorem A_divClass_eq_classOfIdem_divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    ∃ he : (KacMoody.divIdem w lam mu hw :
          A.word k α h Q w lam mu hw ⟶ A.word k α h Q w lam mu hw) ≫
        KacMoody.divIdem w lam mu hw = KacMoody.divIdem w lam mu hw,
      A.divClass k α h Q hQ0 w lam mu hw =
        SplitGrothendieck.classOfIdem (A.word k α h Q w lam mu hw)
          (KacMoody.divIdem w lam mu hw) he :=
  ⟨_, A.divClass_eq_classOfIdem k α h Q hQ0 w lam mu hw⟩

/-- In `A` with its grading, the class of a product of graded divided powers is also the class
of the image of the idempotent `e_w` of Khovanov and Lauda with the opposite grading shift,
the sum of the `-d_i a (a - 1) / 2` over the letters `(ε, i, a)`: the two descriptions of the
divided power `E_i^{(n)}`, by `b_n` with the shift `d_i n (n - 1) / 2` and by the idempotent of
Khovanov and Lauda with the shift `-d_i n (n - 1) / 2`, agree. -/
theorem A_gradedDivClass_eq_classOfShiftedIdem_divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    let f := A.word k α h Q w lam mu hw
    let e : f ⟶ f := KacMoody.divIdem w lam mu hw
    ∃ (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0),
      A.gradedDivClass k α h Q C hα hQ0 hQ w lam mu hw =
        SplitGrothendieck.classOfShiftedIdem f (divShift C w) e he hdeg := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  exact ⟨_, _, A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ w lam mu hw⟩

/-- In `A`, the class of the divided power `E_i^{(n)} 1_λ` is the class of the 1-morphism
`E_i^n 1_λ` with the idempotent `b_n`, the staircase of dots `S` followed by the crossing `L`
of all the strands. -/
theorem A_divClass_single_up (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    let f := A.word k α h Q [(1, i, n)] lam mu hw
    let L : f ⟶ f := cell f f (longCross k α lam 1 i n [] [])
      (longCross_mem_cells_single 1 i n lam)
    let S : f ⟶ f := cell f f (stairDots k α lam 1 i n [] [])
      (stairDots_mem_cells_single 1 i n lam)
    ∃ he : (S ≫ L) ≫ (S ≫ L) = S ≫ L,
      A.divClass k α h Q hQ0 [(1, i, n)] lam mu hw =
        SplitGrothendieck.classOfIdem f (S ≫ L) he := by
  intro f L S
  have hid : A.divIdem k α h Q [(1, i, n)] lam mu hw = S ≫ L :=
    (A_divIdem_single_up k α h Q i n lam mu hw).1
  have he := A.divIdem_comp_self k α h Q hQ0 [(1, i, n)] lam mu hw
  rw [hid] at he
  exact ⟨he, SplitGrothendieck.classOfIdem_congr f hid _ _⟩

/-- In `A` with its grading, the class of the divided power `E_i^{(n)} 1_λ` is the class of the
1-morphism `E_i^n 1_λ` with the idempotent `b_n`, the staircase of dots `S` followed by the
crossing `L` of all the strands, and with the grading shift `d_i n (n - 1) / 2`. -/
theorem A_gradedDivClass_single_up (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    let f := A.word k α h Q [(1, i, n)] lam mu hw
    let L : f ⟶ f := cell f f (longCross k α lam 1 i n [] [])
      (longCross_mem_cells_single 1 i n lam)
    let S : f ⟶ f := cell f f (stairDots k α lam 1 i n [] [])
      (stairDots_mem_cells_single 1 i n lam)
    ∃ (he : (S ≫ L) ≫ (S ≫ L) = S ≫ L) (hdeg : S ≫ L ∈ Grading.deg f f 0),
      A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem f ((C.d i : ℤ) * (n.choose 2 : ℤ)) (S ≫ L)
          he hdeg := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  intro f L S
  have hid : A.divIdem k α h Q [(1, i, n)] lam mu hw = S ≫ L :=
    (A_divIdem_single_up k α h Q i n lam mu hw).1
  have he := A.divIdem_comp_self k α h Q hQ0 [(1, i, n)] lam mu hw
  have hdeg : A.divIdem k α h Q [(1, i, n)] lam mu hw ∈ Grading.deg f f 0 :=
    A.divIdem_mem_deg k α h Q C hα hQ0 hQ [(1, i, n)] lam mu hw
  rw [hid] at he hdeg
  exact ⟨he, hdeg,
    SplitGrothendieck.classOfShiftedIdem_congr f (by simp [A.divPowShift]) hid _ _ _ _⟩

/-- The shift of the opposite sign. In `A` with its grading, the class of `E_i E_i 1_λ` with
the idempotent `b_2`, the dot `S` followed by the crossing `L`, and with the grading shift
`-d_i` satisfies
`[E_i 1_{λ + α_i}] [E_i 1_λ] = T ^ (2 d_i) (T ^ d_i + T ^ (-d_i)) [b_2 E_i E_i 1_λ {-d_i}]`:
the case `n = 2` of the form `E_s^n ≃ v^{n (n - 1) d_s} [n]_s! E_s^{(n)}`, with the factor
`v^{n (n - 1) d_s}`, that p.33 prints. That class is `T ^ (-2 d_i)` times the graded divided
power `[E_i^{(2)} 1_λ]`, whose own relation `[E_i]^2 = (T ^ d_i + T ^ (-d_i)) [E_i^{(2)}]`
(`A_gradedDivClass_E_comp_E`) is the relation `θ_s θ_s = (v_s + v_s⁻¹) θ_s^{(2)}` of the quantum
divided powers, which a functor as on p.46 respects. -/
theorem A_gradedDivClass_E_comp_E_opposite_shift (i : I) (lam : X) :
    letI := A.grading k α h Q C hα hQ0 hQ
    let f := A.word k α h Q [(1, i, 2)] lam (lam + α i + α i)
      (by simp [QuantumGroup.Udot.wtDiv, two_smul, add_assoc])
    let L : f ⟶ f := cell f f (longCross k α lam 1 i 2 [] [])
      (longCross_mem_cells_single 1 i 2 lam)
    let S : f ⟶ f := cell f f (stairDots k α lam 1 i 2 [] [])
      (stairDots_mem_cells_single 1 i 2 lam)
    let e : f ⟶ f := S ≫ L
    ∃ (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0),
      A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] lam (lam + α i)
            (by simp [QuantumGroup.Udot.wtDiv]) ≫
          A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1)] (lam + α i) (lam + α i + α i)
            (by simp [QuantumGroup.Udot.wtDiv]) =
        (LaurentPolynomial.T (2 * (C.d i : ℤ)) *
          (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ))) :
            LaurentPolynomial ℤ) •
          SplitGrothendieck.classOfShiftedIdem f (-(C.d i : ℤ)) e he hdeg := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 2)] = lam + α i + α i := by
    simp [QuantumGroup.Udot.wtDiv, two_smul, add_assoc]
  intro f L S e
  obtain ⟨he, hdeg, hcls⟩ := A_gradedDivClass_single_up k α h Q C hα hQ0 hQ i 2 lam
    (lam + α i + α i) hw
  refine ⟨he, hdeg, ?_⟩
  have h1 : A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 2)] lam (lam + α i + α i) hw =
      (LaurentPolynomial.T (2 * (C.d i : ℤ)) : LaurentPolynomial ℤ) •
        SplitGrothendieck.classOfShiftedIdem f (-(C.d i : ℤ)) (S ≫ L) he hdeg := by
    rw [SplitGrothendieck.T_smul_classOfShiftedIdem, hcls]
    exact SplitGrothendieck.classOfShiftedIdem_congr f (by simp; ring) rfl _ _ _ _
  rw [A_gradedDivClass_E_comp_E k α h Q C hα hQ0 hQ i lam hw1 hw2 hw, h1, smul_smul,
    mul_comm (LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ)) :
      LaurentPolynomial ℤ)]

end Order

section Cube

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the cube of `E_i` is the third divided power taken `[3]_i ! = [2]_i [3]_i` times:
the product of the classes of `E_i 1_λ`, `E_i 1_{λ + α_i}` and `E_i 1_{λ + 2 α_i}` is
`(T ^ d_i + T ^ (-d_i)) (T ^ (2 d_i) + 1 + T ^ (-2 d_i)) [E_i^{(3)} 1_λ]`. -/
theorem U_divClass_E_comp_E_comp_E (i : I) (lam : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] lam (lam + α i)
          (by simp [QuantumGroup.Udot.wtDiv]) ≫
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] (lam + α i) (lam + α i + α i)
          (by simp [QuantumGroup.Udot.wtDiv]) ≫
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1)] (lam + α i + α i) (lam + α i + α i + α i)
          (by simp [QuantumGroup.Udot.wtDiv]) =
      ((LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ))) *
          (LaurentPolynomial.T (2 * (C.d i : ℤ)) + 1 +
            LaurentPolynomial.T (-(2 * (C.d i : ℤ)))) : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, 3)] lam (lam + α i + α i + α i)
          (by simp [QuantumGroup.Udot.wtDiv]; abel) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw3 : lam + α i + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] =
      lam + α i + α i + α i := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = lam + α i + α i + α i := by
    simp [QuantumGroup.Udot.wtDiv]; abel
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  have key := classOfShiftedIdem_divHom_three (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) i lam (lam + α i + α i + α i) hw Q hR hQ0 C (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y)) 0
  have hT : ∀ m t : ℤ, -(3 * (C.d i : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          U.divClass k α h Q c C hα hQ0 hQ [(1, i, 3)] lam (lam + α i + α i + α i) hw =
        SplitGrothendieck.classOfShiftedIdem
          (U.word k α h Q c [(1, i, 3)] lam (lam + α i + α i + α i) hw) t
          (U.divIdem k α h Q c [(1, i, 3)] lam (lam + α i + α i + α i) hw)
          (U.divIdem_comp_self k α h Q c hQ0 [(1, i, 3)] lam (lam + α i + α i + α i) hw)
          (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, 3)] lam (lam + α i + α i + α i) hw) :=
    fun m t hm => (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(1, i, 3)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift, Nat.choose]; ring) rfl _ _ _ _)
  have hpoly : ((LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ))) *
      (LaurentPolynomial.T (2 * (C.d i : ℤ)) + 1 + LaurentPolynomial.T (-(2 * (C.d i : ℤ)))) :
      LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-(3 * (C.d i : ℤ))) + LaurentPolynomial.T (-(C.d i : ℤ)) +
        LaurentPolynomial.T (-(C.d i : ℤ)) + LaurentPolynomial.T (C.d i : ℤ) +
        LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (3 * (C.d i : ℤ)) := by
    simp only [add_mul, mul_add, mul_one, ← LaurentPolynomial.T_add]
    rw [show (C.d i : ℤ) + 2 * (C.d i : ℤ) = 3 * (C.d i : ℤ) by ring,
      show (C.d i : ℤ) + -(2 * (C.d i : ℤ)) = -(C.d i : ℤ) by ring,
      show -(C.d i : ℤ) + 2 * (C.d i : ℤ) = (C.d i : ℤ) by ring,
      show -(C.d i : ℤ) + -(2 * (C.d i : ℤ)) = -(3 * (C.d i : ℤ)) by ring]
    abel
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(1, i, 1)] (by simp) lam (lam + α i) hw1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(1, i, 1)] (by simp) (lam + α i)
      (lam + α i + α i) hw2,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ [(1, i, 1)] (by simp) (lam + α i + α i)
      (lam + α i + α i + α i) hw3,
    SplitGrothendieck.classOf_comp, SplitGrothendieck.classOf_comp, hpoly, add_smul, add_smul,
    add_smul, add_smul, add_smul]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · rw [Fin.sum_univ_six]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hT _ _ ?_).symm (hT _ _ ?_).symm) (hT _ _ ?_).symm) (hT _ _ ?_).symm)
      (hT _ _ ?_).symm) (hT _ _ ?_).symm <;> simp [schubertDeg] <;> ring

/-- In `U`, the cube of `E_i` is the direct sum of six shifts of the third divided power: in
the category of shifted 1-morphisms from `λ` to `λ + 3 α_i` completed by formal finite direct
sums and images of idempotents, `E_i E_i E_i 1_λ` is isomorphic to the direct sum of the
`E_i^{(3)} 1_λ {s}` for `s = -3 d_i, -d_i, -d_i, d_i, d_i, 3 d_i`. -/
theorem U_divObj_E_E_E_iso (i : I) (lam : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, i, 1), (1, i, 1)] =
      lam + α i + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = lam + α i + α i + α i) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (1, i, 1), (1, i, 1)] lam
        (lam + α i + α i + α i) hw' 0 ≅
      ⨁ fun j : Fin 6 => U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 3)] lam (lam + α i + α i + α i)
        hw (![-3, -1, -1, 1, 1, 3] j * (C.d i : ℤ))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨key⟩ := nonempty_karOfIdem_divHom_three_iso (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) i lam (lam + α i + α i + α i) hw Q hR hQ0 C (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y)) 0
    (fun j => divShift C [(1, i, 3)] + ![-3, -1, -1, 1, 1, 3] j * (C.d i : ℤ))
    (fun j => by fin_cases j <;> simp [divShift, schubertDeg, Nat.choose] <;> ring)
  obtain ⟨i₀⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c [(1, i, 3)] lam (lam + α i + α i + α i) hw)
    (s := divShift C [(1, i, 1), (1, i, 1), (1, i, 1)] + 0) (s' := 0)
    (by rw [divShift_eq_zero C _ (by simp), add_zero])
    (e := U.divIdem k α h Q c [(1, i, 1), (1, i, 1), (1, i, 1)] lam (lam + α i + α i + α i) hw')
    (e' := 𝟙 _) (divIdem_eq_id _ (by simp) lam _ hw')
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw') (Category.id_comp _) (Grading.id_mem _)
  exact ⟨i₀ ≪≫ key⟩

end Cube

section CubeKhovanovLauda

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]

/-- At the parameters of Khovanov and Lauda (a field `k`, their matrix `Q` for the Cartan datum
and all bubble parameters `1`), the cube of `E_i` is `[3]_i !` times the third divided power:
`[E_i 1_{λ + 2 α_i}] [E_i 1_{λ + α_i}] [E_i 1_λ] =
(q ^ d_i + q ^ (-d_i)) (q ^ (2 d_i) + 1 + q ^ (-2 d_i)) [E_i^{(3)} 1_λ]`, the case `m = 3` of
`E_i^m 1_λ ≅ (E_i^{(m)} 1_λ)^{⊕ [m]_i !}`. -/
theorem U_divClass_E_comp_E_comp_E_standardDatum (i : I) (lam : X) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 1)] lam (lam + α i) (by simp [QuantumGroup.Udot.wtDiv]) ≫
      U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 1)] (lam + α i) (lam + α i + α i) (by simp [QuantumGroup.Udot.wtDiv]) ≫
      U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 1)] (lam + α i + α i) (lam + α i + α i + α i)
        (by simp [QuantumGroup.Udot.wtDiv]) =
      ((LaurentPolynomial.T (C.d i : ℤ) + LaurentPolynomial.T (-(C.d i : ℤ))) *
          (LaurentPolynomial.T (2 * (C.d i : ℤ)) + 1 +
            LaurentPolynomial.T (-(2 * (C.d i : ℤ)))) : LaurentPolynomial ℤ) •
        U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, 3)] lam (lam + α i + α i + α i) (by simp [QuantumGroup.Udot.wtDiv]; abel) :=
  U_divClass_E_comp_E_comp_E k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out i lam

end CubeKhovanovLauda

section Factorial

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the `n`-th power of `E_i` is the `n`-th divided power taken `[n]_i !` times, for
every `n`: the class of the sequence of `n` letters `E_i`, the 1-morphism `E_i ⋯ E_i 1_λ`, is
`[n]_i ! [E_i^{(n)} 1_λ]`, where `[n]_i ! = [1]_i [2]_i ⋯ [n]_i` is the product over `j < n` of
the quantum integers `[j + 1]_i = T ^ (-j d_i) + T ^ ((2 - j) d_i) + ⋯ + T ^ (j d_i)`. -/
theorem U_divClass_replicate_E (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        U.divClass k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y))
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          U.divClass k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (U.word k α h Q c [(1, i, n)] lam mu hw) t
          (U.divIdem k α h Q c [(1, i, n)] lam mu hw)
          (U.divIdem_comp_self k α h Q c hQ0 [(1, i, n)] lam mu hw)
          (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw) :=
    fun m t hm => (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(1, i, n)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : U.word k α h Q c (List.replicate n (1, i, 1)) lam mu hw' =
      U.word k α h Q c [(1, i, n)] lam mu hw := divHom_replicate_eq 1 i n lam mu hw' hw
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    ← sum_T_eq_prod_quantum (C.d i : ℤ) n e (hc _ _), Finset.sum_smul]
  refine Eq.trans ?_ ((hcl 0).trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => (hT _ _ ?_).symm
    ring

/-- In `U`, the `n`-th power of `E_i` is the direct sum of `n!` shifts of the `n`-th divided
power, for every `n`: in the category of shifted 1-morphisms from `λ` to `μ` completed by
formal finite direct sums and images of idempotents, the 1-morphism `E_i ⋯ E_i 1_λ` of `n`
letters `E_i` is isomorphic to the direct sum of the `E_i^{(n)} 1_λ {(2 e_j - n (n - 1) / 2) d_i}`
over a finite type of indices `j` with degrees `e_j` whose generating function `∑ j, q ^ e_j` is
`∏ j < n, (1 + q + ⋯ + q ^ j)`: the multiplicities of the shifts are the coefficients of the
quantum factorial `[n]_i !`. -/
theorem U_divObj_replicate_E_iso (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ (List.replicate n (1, i, 1)) lam mu hw' 0 ≅
        ⨁ fun j : ι => U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, n)] lam mu hw
          ((2 * (e j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, -, hiso⟩ := exists_classOfShiftedIdem_divHom_single (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y))
  obtain ⟨key⟩ := hiso 0
    (fun j => divShift C [(1, i, n)] + (2 * (e j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))
    (fun j => by simp [divShift]; ring)
  have h1 : ∀ s ∈ List.replicate n ((1 : ℤˣ), i, 1), s.2.2 ≤ 1 :=
    fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl
  obtain ⟨i₀⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c (List.replicate n (1, i, 1)) lam mu hw')
    (s := divShift C (List.replicate n (1, i, 1)) + 0) (s' := 0)
    (by rw [divShift_eq_zero C _ h1, add_zero])
    (e := U.divIdem k α h Q c (List.replicate n (1, i, 1)) lam mu hw')
    (e' := 𝟙 _) (divIdem_eq_id _ h1 lam _ hw')
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw') (Category.id_comp _) (Grading.id_mem _)
  obtain ⟨i₁⟩ := nonempty_karOfIdem_id_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c (List.replicate n (1, i, 1)) lam mu hw')
    (f' := U.word k α h Q c [(1, i, n)] lam mu hw) (divHom_replicate_eq 1 i n lam mu hw' hw) 0
  exact ⟨ι, inferInstance, e, hc, ⟨i₀ ≪≫ i₁ ≪≫ key⟩⟩

end Factorial

section FactorialKhovanovLauda

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]

/-- At the parameters of Khovanov and Lauda (a field `k`, their matrix `Q` for the Cartan datum
and all bubble parameters `1`), for every `n` the class of `E_i ⋯ E_i 1_λ` (`n` letters) is
`[n]_i ! [E_i^{(n)} 1_λ]`, the relation `E_i^n 1_λ ≅ (E_i^{(n)} 1_λ)^{⊕ [n]_i !}` on classes. -/
theorem U_divClass_replicate_E_standardDatum (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        (List.replicate n (1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, i, n)] lam mu hw :=
  U_divClass_replicate_E k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out i n lam mu hw' hw

end FactorialKhovanovLauda

section SameColourSum

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the class of the identity 1-morphism `1_λ` shifted by `s` is `T ^ s` times the class
`[1_λ]` of `U.divClass`. -/
theorem U_classOf_unit_shift (lam : X) (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    SplitGrothendieck.classOf (Shifted.Hom.mk (U.word k α h Q c [] lam lam h0) s :
        Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c lam))) =
      (LaurentPolynomial.T s : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h0]
  exact ((SplitGrothendieck.T_smul_classOfShiftedIdem (U.word k α h Q c [] lam lam h0) 0 s
    (𝟙 _) (Category.id_comp _) (Grading.id_mem _)).trans
    (SplitGrothendieck.classOfShiftedIdem_congr _ (zero_add s) rfl _ _ (Category.id_comp _)
      (Grading.id_mem _))).symm

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism `E_i F_i 1_λ` is the sum of
`F_i E_i 1_λ` and of the `d` shifts of `1_λ` by `d_i (d - 1 - 2 t)`, `t < d`:
`[E_i F_i 1_λ] = [F_i E_i 1_λ] + ∑_{t < d} T ^ (d_i (d - 1 - 2 t)) [1_λ]` for `U.divClass`,
the relation `E_i F_i 1_λ = F_i E_i 1_λ + [d]_i 1_λ` of the quantum group. -/
theorem U_divClass_E_F_eq_F_E_add_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 +
        ∑ t ∈ Finset.range d,
          (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
            U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2]
  obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
    U.exists_retracts_E_F k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts (B := U k α h Q c) _ _ _
    (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3,
    ← Fin.sum_univ_eq_sum_range (fun t =>
      (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0) d]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    U_classOf_unit_shift k α h Q c C hα hQ0 hQ lam h0 _)

/-- In `U`, the divided-power 1-morphism `U.divPowObj` of the empty sequence with the shift `s` is
the identity 1-morphism `1_λ` shifted by `s`, up to isomorphism in the completed category of
shifted 1-morphisms. -/
theorem U_divObj_nil_iso (lam : X) (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) (s : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [] lam lam h0 s ≅
      karOfIdem (B := Shifted (U k α h Q c)) (a := Shifted.mk (U.obj k α h Q c lam))
        (b := Shifted.mk (U.obj k α h Q c lam))
        (Shifted.Hom.mk (U.word k α h Q c [] lam lam h0) s) (𝟙 _) (Category.id_comp _)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c [] lam lam h0) (s := divShift C [] + s) (s' := s)
    (by rw [divShift_eq_zero C _ (by simp), zero_add])
    (e := U.divIdem k α h Q c [] lam lam h0) (e' := 𝟙 _) (divIdem_eq_id _ (by simp) lam _ h0)
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ h0)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ h0) (Category.id_comp _)
    (Grading.id_mem _)

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism `E_i F_i 1_λ` is isomorphic
to the direct sum of `F_i E_i 1_λ` and of the `d` shifts of `1_λ` by `d_i (d - 1 - 2 t)`,
`t < d`, for the divided-power 1-morphisms `U.divPowObj`, in the category of shifted 1-morphisms
from `λ` to `λ` completed by formal finite direct sums and images of idempotents. -/
theorem U_divObj_E_F_iso_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 0 ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 0 ⊞
        ⨁ fun t : Fin d => U.divPowObj k α h Q c C hα hQ0 hQ [] lam lam h0
          ((C.d i : ℤ) * (d - 1 - 2 * t))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
    U.exists_retracts_E_F k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
  obtain ⟨key⟩ := SplitGrothendieck.nonempty_iso_biprod_biproduct_of_retracts
    (B := U k α h Q c) _ _ _ (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))
    σ ψ p q d1 d2 d3 d4 r1 r2 r3
  obtain ⟨i₁⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1
  obtain ⟨i₂⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2
  have i₀ := fun t : Fin d => U_divObj_nil_iso k α h Q c C hα hQ0 hQ lam h0
    ((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))
  exact ⟨i₁ ≪≫ key ≪≫
    (Limits.biprod.mapIso i₂ (Limits.biproduct.mapIso fun t => (i₀ t).some)).symm⟩

/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism `F_i E_i 1_λ` is the sum of
`E_i F_i 1_λ` and of the `d` shifts of `1_λ` by `d_i (d - 1 - 2 t)`, `t < d`:
`[F_i E_i 1_λ] = [E_i F_i 1_λ] + ∑_{t < d} T ^ (d_i (d - 1 - 2 t)) [1_λ]` for `U.divClass`. -/
theorem U_divClass_F_E_eq_E_F_add_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 =
      U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 +
        ∑ t ∈ Finset.range d,
          (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
            U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2]
  obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
    U.exists_retracts_F_E k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts (B := U k α h Q c) _ _ _
    (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3,
    ← Fin.sum_univ_eq_sum_range (fun t =>
      (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
        U.divClass k α h Q c C hα hQ0 hQ [] lam lam h0) d]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    U_classOf_unit_shift k α h Q c C hα hQ0 hQ lam h0 _)

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In `U`, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism `F_i E_i 1_λ` is isomorphic
to the direct sum of `E_i F_i 1_λ` and of the `d` shifts of `1_λ` by `d_i (d - 1 - 2 t)`,
`t < d`, for the divided-power 1-morphisms `U.divPowObj`. -/
theorem U_divObj_F_E_iso_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 0 ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 0 ⊞
        ⨁ fun t : Fin d => U.divPowObj k α h Q c C hα hQ0 hQ [] lam lam h0
          ((C.d i : ℤ) * (d - 1 - 2 * t))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨σ, ψ, p, q, d1, d2, d3, d4, r1, r2, r3⟩ :=
    U.exists_retracts_F_E k α h c Q C hα hQ0 hQ i lam d hd h1 h2 h0
  obtain ⟨key⟩ := SplitGrothendieck.nonempty_iso_biprod_biproduct_of_retracts
    (B := U k α h Q c) _ _ _ (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))
    σ ψ p q d1 d2 d3 d4 r1 r2 r3
  obtain ⟨i₁⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h1
  obtain ⟨i₂⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam lam h2
  have i₀ := fun t : Fin d => U_divObj_nil_iso k α h Q c C hα hQ0 hQ lam h0
    ((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ)))
  exact ⟨i₂ ≪≫ key ≪≫
    (Limits.biprod.mapIso i₁ (Limits.biproduct.mapIso fun t => (i₀ t).some)).symm⟩

end SameColourSum

section SameColourSumKhovanovLauda

variable (k : Type w) [Field k]

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, at every weight `n ≥ 0` the
1-morphism `E F 1_n` is the sum of `F E 1_n` and of the shifts of `1_n` by `n - 1 - 2 t`,
`t < n`: `[E F 1_n] = [F E 1_n] + ∑_{t < n} T ^ (n - 1 - 2 t) [1_n]`, the relation
`E F 1_n = F E 1_n + [n] 1_n` of quantum `sl₂` with the quantum integer `[n]`. -/
theorem U_divClass_sl2_E_F_eq_F_E_add_sum (n : ℕ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] (n : ℤ) n
        (by simp [QuantumGroup.Udot.wtDiv]) =
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] (n : ℤ) n
          (by simp [QuantumGroup.Udot.wtDiv]) +
        ∑ t ∈ Finset.range n, (LaurentPolynomial.T ((n : ℤ) - 1 - 2 * t) : LaurentPolynomial ℤ) •
          U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
            (fun _ => if_pos rfl) Fact.out [] (n : ℤ) n (by simp [QuantumGroup.Udot.wtDiv]) := by
  have key := U_divClass_E_F_eq_F_E_add_sum k (fun _ : Unit => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out () (n : ℤ) n rfl
    (by simp [QuantumGroup.Udot.wtDiv]) (by simp [QuantumGroup.Udot.wtDiv])
    (by simp [QuantumGroup.Udot.wtDiv])
  simpa [sl2Datum] using key

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, at every weight `-n ≤ 0` the
1-morphism `F E 1_{-n}` is the sum of `E F 1_{-n}` and of the shifts of `1_{-n}` by
`n - 1 - 2 t`, `t < n`: `[F E 1_{-n}] = [E F 1_{-n}] + ∑_{t < n} T ^ (n - 1 - 2 t) [1_{-n}]`. -/
theorem U_divClass_sl2_F_E_eq_E_F_add_sum (n : ℕ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] (-(n : ℤ)) (-n)
        (by simp [QuantumGroup.Udot.wtDiv]) =
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] (-(n : ℤ)) (-n)
          (by simp [QuantumGroup.Udot.wtDiv]) +
        ∑ t ∈ Finset.range n, (LaurentPolynomial.T ((n : ℤ) - 1 - 2 * t) : LaurentPolynomial ℤ) •
          U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
            (fun _ => if_pos rfl) Fact.out [] (-(n : ℤ)) (-n)
            (by simp [QuantumGroup.Udot.wtDiv]) := by
  have key := U_divClass_F_E_eq_E_F_add_sum k (fun _ : Unit => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out () (-(n : ℤ)) n rfl
    (by simp [QuantumGroup.Udot.wtDiv]) (by simp [QuantumGroup.Udot.wtDiv])
    (by simp [QuantumGroup.Udot.wtDiv])
  simpa [sl2Datum] using key

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, at every weight `n ≥ 0` the
1-morphism `E F 1_n` is isomorphic to the direct sum of `F E 1_n` and of the shifts of `1_n` by
`n - 1 - 2 t`, `t < n`, for the divided-power 1-morphisms `U.divPowObj`. -/
theorem U_divObj_sl2_E_F_iso_sum (n : ℕ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (-1, (), 1)] (n : ℤ) n
        (by simp [QuantumGroup.Udot.wtDiv]) 0 ≅
      U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(-1, (), 1), (1, (), 1)] (n : ℤ) n
          (by simp [QuantumGroup.Udot.wtDiv]) 0 ⊞
        ⨁ fun t : Fin n => U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [] (n : ℤ) n (by simp [QuantumGroup.Udot.wtDiv])
          ((n : ℤ) - 1 - 2 * t)) := by
  have key := U_divObj_E_F_iso_sum k (fun _ : Unit => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out () (n : ℤ) n rfl
    (by simp [QuantumGroup.Udot.wtDiv]) (by simp [QuantumGroup.Udot.wtDiv])
    (by simp [QuantumGroup.Udot.wtDiv])
  simpa [sl2Datum] using key

end SameColourSumKhovanovLauda

section FactorialDown

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, the `n`-th power of `F_i` is the `n`-th divided power taken `[n]_i !` times, for
every `n`: the class of the sequence of `n` letters `F_i`, the 1-morphism `F_i ⋯ F_i 1_λ`, is
`[n]_i ! [F_i^{(n)} 1_λ]`, where `[n]_i ! = [1]_i [2]_i ⋯ [n]_i` is the product over `j < n` of
the quantum integers `[j + 1]_i = T ^ (-j d_i) + T ^ ((2 - j) d_i) + ⋯ + T ^ (j d_i)`. The
divided power `F_i^{(n)} 1_λ` carries the idempotent `e_{-i, n}` with its sign
`(-1) ^ (n (n - 1) / 2)`. -/
theorem U_divClass_replicate_F (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        U.divClass k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single_down
    (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C
    (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y))
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          U.divClass k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (U.word k α h Q c [(-1, i, n)] lam mu hw) t
          (U.divIdem k α h Q c [(-1, i, n)] lam mu hw)
          (U.divIdem_comp_self k α h Q c hQ0 [(-1, i, n)] lam mu hw)
          (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw) :=
    fun m t hm => (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(-1, i, n)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : U.word k α h Q c (List.replicate n (-1, i, 1)) lam mu hw' =
      U.word k α h Q c [(-1, i, n)] lam mu hw := divHom_replicate_eq (-1) i n lam mu hw' hw
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    ← sum_T_eq_prod_quantum (C.d i : ℤ) n e (hc _ _), Finset.sum_smul]
  refine Eq.trans ?_ ((hcl 0).trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => (hT _ _ ?_).symm
    ring

/-- In `U`, the `n`-th power of `F_i` is the direct sum of `n!` shifts of the `n`-th divided
power, for every `n`: in the category of shifted 1-morphisms from `λ` to `μ` completed by
formal finite direct sums and images of idempotents, the 1-morphism `F_i ⋯ F_i 1_λ` of `n`
letters `F_i` is isomorphic to the direct sum of the `F_i^{(n)} 1_λ {(2 e_j - n (n - 1) / 2) d_i}`
over a finite type of indices `j` with degrees `e_j` whose generating function `∑ j, q ^ e_j` is
`∏ j < n, (1 + q + ⋯ + q ^ j)`: the multiplicities of the shifts are the coefficients of the
quantum factorial `[n]_i !`. -/
theorem U_divObj_replicate_F_iso (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ (List.replicate n (-1, i, 1)) lam mu hw' 0 ≅
        ⨁ fun j : ι => U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, n)] lam mu hw
          ((2 * (e j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, -, hiso⟩ := exists_classOfShiftedIdem_divHom_single_down
    (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C
    (leftDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y))
  obtain ⟨key⟩ := hiso 0
    (fun j => divShift C [(-1, i, n)] + (2 * (e j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))
    (fun j => by simp [divShift]; ring)
  have h1 : ∀ s ∈ List.replicate n ((-1 : ℤˣ), i, 1), s.2.2 ≤ 1 :=
    fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl
  obtain ⟨i₀⟩ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c (List.replicate n (-1, i, 1)) lam mu hw')
    (s := divShift C (List.replicate n (-1, i, 1)) + 0) (s' := 0)
    (by rw [divShift_eq_zero C _ h1, add_zero])
    (e := U.divIdem k α h Q c (List.replicate n (-1, i, 1)) lam mu hw')
    (e' := 𝟙 _) (divIdem_eq_id _ h1 lam _ hw')
    (U.divIdem_comp_self k α h Q c hQ0 _ lam _ hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam _ hw') (Category.id_comp _) (Grading.id_mem _)
  obtain ⟨i₁⟩ := nonempty_karOfIdem_id_iso_of_eq (B := U k α h Q c)
    (f := U.word k α h Q c (List.replicate n (-1, i, 1)) lam mu hw')
    (f' := U.word k α h Q c [(-1, i, n)] lam mu hw) (divHom_replicate_eq (-1) i n lam mu hw' hw) 0
  exact ⟨ι, inferInstance, e, hc, ⟨i₀ ≪≫ i₁ ≪≫ key⟩⟩

end FactorialDown

section Orthogonal

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The crossing `τ_ij` is a span of diagrams from the plain sequence of
`[(1, i, 1), (1, j, 1)]` to that of `[(1, j, 1), (1, i, 1)]`. -/
theorem cross_mem_cells_plain (i j : I) (lam : X) :
    gen k α lam [] (Gen.cross i j) [] ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (plainWord [(1, i, 1), (1, j, 1)]) (plainWord [(1, j, 1), (1, i, 1)]) := by
  have h1 := gen_cross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam [] i j []
  simpa [plainWord] using h1

variable [Fact (IsBubbleCompatible α h Q c)]

/-- In `U`, when `Q j i = 1` the crossing `τ_ij` from `E_i E_j 1_λ` to `E_j E_i 1_λ` followed by
the crossing `τ_ji` back is the identity. -/
theorem U_cross_comp_cross_of_eq_one (i j : I) (hji : Q j i = 1) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(1, j, 1), (1, i, 1)] = nu) :
    let f := U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1
    let g := U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2
    let τ : f ⟶ g := cell f g (gen k α lam [] (Gen.cross i j) [])
      (cross_mem_cells_plain k α i j lam)
    let τ' : g ⟶ f := cell g f (gen k α lam [] (Gen.cross j i) [])
      (cross_mem_cells_plain k α j i lam)
    τ ≫ τ' = 𝟙 f := by
  intro f g τ τ'
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  have e1 : τ ≫ τ' = cell f f
      (gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [])
      (mul_mem_cells (cross_mem_cells_plain k α i j lam) (cross_mem_cells_plain k α j i lam)) :=
    rfl
  have e2 : 𝟙 f = cell f f 1 (one_mem_cells _ _) := rfl
  rw [e1, e2]
  have hmem : gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] - 1 ∈
      coreRel (Ex := LeftGen I X) k α Q lam [(1, i), (1, j)] [(1, i), (1, j)] := by
    refine Or.inl ⟨i, j, rfl, rfl, ?_⟩
    rw [hji, KLRAlgebra.evalTwo_one]
  exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
    (coreRel_subset_cells Q lam _ _ hmem))

/-- For two colours with `a_ij = 0` the entry `a_ji` is zero as well. -/
theorem cartan_eq_zero_symm {i j : I} (h0 : C.cartan i j = 0) : C.cartan j i = 0 := by
  have hs := C.symm i j
  rw [h0, mul_zero] at hs
  exact (mul_eq_zero.1 hs.symm).resolve_left (by exact_mod_cast (C.d_pos j).ne')

/-- In `U`, for two colours `i`, `j` with `a_ij = 0` and `Q i j = Q j i = 1`, the crossings
`τ_ij` and `τ_ji` are inverse isomorphisms of degree zero between `E_i E_j 1_λ` and
`E_j E_i 1_λ`, so the two 1-morphisms have the same class, with no grading shift:
`[E_i E_j 1_λ] = [E_j E_i 1_λ]` for `U.divClass`. -/
theorem U_divClass_E_E_eq_of_eq_one (i j : I) (hij : Q i j = 1) (hji : Q j i = 1)
    (h0 : C.cartan i j = 0) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(1, j, 1), (1, i, 1)] = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, i, 1), (1, j, 1)] lam nu h1 =
      U.divClass k α h Q c C hα hQ0 hQ [(1, j, 1), (1, i, 1)] lam nu h2 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have e1 := U_cross_comp_cross_of_eq_one k α h Q c i j hji lam nu h1 h2
  have e2 := U_cross_comp_cross_of_eq_one k α h Q c j i hij lam nu h2 h1
  rw [U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam nu h1,
    U_divClass_eq_classOf k α h Q c C hα hQ0 hQ _ (by simp) lam nu h2]
  have hτ : cell (U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1)
      (U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2) (gen k α lam [] (Gen.cross i j) [])
      (cross_mem_cells_plain k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] i j [])
      (by rw [h0, mul_zero, neg_zero]))
  have hτ' : cell (U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2)
      (U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1) (gen k α lam [] (Gen.cross j i) [])
      (cross_mem_cells_plain k α j i lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] j i [])
      (by rw [cartan_eq_zero_symm C h0, mul_zero, neg_zero]))
  exact SplitGrothendieck.classOf_eq_of_iso (B := Shifted (U k α h Q c))
    ⟨(⟨_, Grading.mem_of_eq (sub_self _).symm hτ⟩ :
        (Shifted.Hom.mk (U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1) 0 :
          Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c nu))) ⟶
        Shifted.Hom.mk (U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2) 0),
      ⟨_, Grading.mem_of_eq (sub_self _).symm hτ'⟩, Subtype.ext e1, Subtype.ext e2⟩

/-- In `U`, for two colours `i`, `j` with `a_ij = 0` and `Q i j = Q j i = 1`, the 1-morphisms
`E_i E_j 1_λ` and `E_j E_i 1_λ` are isomorphic, with no grading shift, for the divided-power
1-morphisms `U.divPowObj`, in the category of shifted 1-morphisms completed by formal finite direct
sums and images of idempotents. -/
theorem U_divObj_E_E_iso_of_eq_one (i j : I) (hij : Q i j = 1) (hji : Q j i = 1)
    (h0 : C.cartan i j = 0) (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(1, j, 1), (1, i, 1)] = nu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, 1), (1, j, 1)] lam nu h1 0 ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(1, j, 1), (1, i, 1)] lam nu h2 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have e1 := U_cross_comp_cross_of_eq_one k α h Q c i j hji lam nu h1 h2
  have e2 := U_cross_comp_cross_of_eq_one k α h Q c j i hij lam nu h2 h1
  have hτ : cell (U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1)
      (U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2) (gen k α lam [] (Gen.cross i j) [])
      (cross_mem_cells_plain k α i j lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] i j [])
      (by rw [h0, mul_zero, neg_zero]))
  have hτ' : cell (U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2)
      (U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1) (gen k α lam [] (Gen.cross j i) [])
      (cross_mem_cells_plain k α j i lam) ∈ Grading.deg _ _ 0 :=
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam [] j i [])
      (by rw [cartan_eq_zero_symm C h0, mul_zero, neg_zero]))
  obtain ⟨i₁⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam nu h1
  obtain ⟨i₂⟩ := U_divObj_iso_of_le_one k α h Q c C hα hQ0 hQ _ (by simp) lam nu h2
  exact ⟨i₁ ≪≫ karOfIdemIso (B := Shifted (U k α h Q c)) (Category.id_comp _) (Category.id_comp _)
    (⟨_, Grading.mem_of_eq (sub_self _).symm hτ⟩ :
        (Shifted.Hom.mk (U.word k α h Q c [(1, i, 1), (1, j, 1)] lam nu h1) 0 :
          Shifted.Hom (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c nu))) ⟶
        Shifted.Hom.mk (U.word k α h Q c [(1, j, 1), (1, i, 1)] lam nu h2) 0)
    ⟨_, Grading.mem_of_eq (sub_self _).symm hτ'⟩ (Subtype.ext e1) (Subtype.ext e2) ≪≫ i₂.symm⟩

end Orthogonal

section OrthogonalKhovanovLauda

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]

/-- At the parameters of Khovanov and Lauda (a field `k`, their matrix `Q` for the Cartan datum
and all bubble parameters `1`), for two colours `i ≠ j` with `a_ij = 0` the two sides of the
relation (3.57) have one term each (`d_ij = 0`, `a = 0`), and
`[E_{+i^{(0)} +j +i^{(1)}} 1_λ] = [E_{+i^{(1)} +j +i^{(0)}} 1_λ]` for `U.divClass`: the classes
of `E_j E_i 1_λ` and `E_i E_j 1_λ` are equal, with no grading shift. -/
theorem U_divClass_standardDatum_serre_zero (i j : I) (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 0), (1, j, 1), (1, i, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1), (1, i, 0)] = nu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 0), (1, j, 1), (1, i, 1)] lam nu h1 =
      U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 1), (1, j, 1), (1, i, 0)] lam nu h2 := by
  let _ := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out
  have h1' : lam + QuantumGroup.Udot.wtDiv α [(1, j, 1), (1, i, 1)] = nu := by
    rw [← h1]
    simp [QuantumGroup.Udot.wtDiv]
  have h2' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1)] = nu := by
    rw [← h2]
    simp [QuantumGroup.Udot.wtDiv]
  have hw1 : U.word k α h (standardDatum k C) (fun _ _ => 1) [(1, i, 0), (1, j, 1), (1, i, 1)]
      lam nu h1 = U.word k α h (standardDatum k C) (fun _ _ => 1) [(1, j, 1), (1, i, 1)] lam nu
        h1' := rfl
  have hw2 : U.word k α h (standardDatum k C) (fun _ _ => 1) [(1, i, 1), (1, j, 1), (1, i, 0)]
      lam nu h2 = U.word k α h (standardDatum k C) (fun _ _ => 1) [(1, i, 1), (1, j, 1)] lam nu
        h2' := rfl
  have key := U_divClass_E_E_eq_of_eq_one k α h (standardDatum k C) (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out j i
    (by simp [standardDatum, Ne.symm hij, cartan_eq_zero_symm C h0])
    (by simp [standardDatum, hij, h0]) (cartan_eq_zero_symm C h0) lam nu h1' h2'
  rw [U_divClass_eq_classOf k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out _ (by simp) lam nu h1,
    U_divClass_eq_classOf k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out _ (by simp) lam nu h2, hw1, hw2,
    ← U_divClass_eq_classOf k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out _ (by simp) lam nu h1',
    ← U_divClass_eq_classOf k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out _ (by simp) lam nu h2']
  exact key

/-- At the parameters of Khovanov and Lauda, for two colours `i ≠ j` with `a_ij = 0` the two
sides of the relation (3.57) are isomorphic: `E_{+i^{(0)} +j +i^{(1)}} 1_λ ≅
E_{+i^{(1)} +j +i^{(0)}} 1_λ` for the divided-power 1-morphisms `U.divPowObj`, that is
`E_j E_i 1_λ ≅ E_i E_j 1_λ` with no grading shift. -/
theorem U_divObj_standardDatum_serre_zero (i j : I) (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (lam nu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 0), (1, j, 1), (1, i, 1)] = nu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1), (1, i, 0)] = nu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
        Fact.out [(1, i, 0), (1, j, 1), (1, i, 1)] lam nu h1 0 ≅
      U.divPowObj k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, i, 1), (1, j, 1), (1, i, 0)] lam nu h2 0) := by
  let _ := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out
  have h1' : lam + QuantumGroup.Udot.wtDiv α [(1, j, 1), (1, i, 1)] = nu := by
    rw [← h1]
    simp [QuantumGroup.Udot.wtDiv]
  have h2' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (1, j, 1)] = nu := by
    rw [← h2]
    simp [QuantumGroup.Udot.wtDiv]
  obtain ⟨key⟩ := U_divObj_E_E_iso_of_eq_one k α h (standardDatum k C) (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out j i
    (by simp [standardDatum, Ne.symm hij, cartan_eq_zero_symm C h0])
    (by simp [standardDatum, hij, h0]) (cartan_eq_zero_symm C h0) lam nu h1' h2'
  obtain ⟨a⟩ := U_divObj_iso_of_le_one k α h (standardDatum k C) (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out _ (by simp) lam nu h1
  obtain ⟨a'⟩ := U_divObj_iso_of_le_one k α h (standardDatum k C) (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out _ (by simp) lam nu h1'
  obtain ⟨b⟩ := U_divObj_iso_of_le_one k α h (standardDatum k C) (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out _ (by simp) lam nu h2
  obtain ⟨b'⟩ := U_divObj_iso_of_le_one k α h (standardDatum k C) (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out _ (by simp) lam nu h2'
  exact ⟨a ≪≫ a'.symm ≪≫ key ≪≫ b' ≪≫ b.symm⟩

end OrthogonalKhovanovLauda

section SameColourSumRouquier

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In `A` with its grading, the class of the identity 1-morphism `1_λ` shifted by `s` is
`T ^ s` times the class `[1_λ]` of `A.gradedDivClass`. -/
theorem A_classOf_unit_shift (lam : X) (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) (s : ℤ) :
    letI := A.grading k α h Q C hα hQ0 hQ
    SplitGrothendieck.classOf (Shifted.Hom.mk (A.word k α h Q [] lam lam h0) s :
        Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q lam))) =
      (LaurentPolynomial.T s : LaurentPolynomial ℤ) •
        A.gradedDivClass k α h Q C hα hQ0 hQ [] lam lam h0 := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam lam h0]
  exact ((SplitGrothendieck.T_smul_classOfShiftedIdem (A.word k α h Q [] lam lam h0) 0 s
    (𝟙 _) (Category.id_comp _) (Grading.id_mem _)).trans
    (SplitGrothendieck.classOfShiftedIdem_congr _ (zero_add s) rfl _ _ (Category.id_comp _)
      (Grading.id_mem _))).symm

/-- In `A` with its grading, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism
`E_i F_i 1_λ` is the sum of `F_i E_i 1_λ` and of the `d` shifts of `1_λ` by
`d_i (d - 1 - 2 t)`, `t < d`:
`[E_i F_i 1_λ] = [F_i E_i 1_λ] + ∑_{t < d} T ^ (d_i (d - 1 - 2 t)) [1_λ]` for
`A.gradedDivClass`. -/
theorem A_gradedDivClass_E_F_eq_F_E_add_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 =
      A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 +
        ∑ t ∈ Finset.range d,
          (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
            A.gradedDivClass k α h Q C hα hQ0 hQ [] lam lam h0 := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam lam h1,
    A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam lam h2]
  obtain ⟨σ, ψ, p, q, ⟨r1, r2, r3⟩, hdeg⟩ :=
    A.exists_retracts_E_F k α h Q i lam d hd h1 h2 h0
  obtain ⟨d1, d2, d3, d4⟩ := hdeg C hα hQ0 hQ
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts (B := A k α h Q) _ _ _
    (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3,
    ← Fin.sum_univ_eq_sum_range (fun t =>
      (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
        A.gradedDivClass k α h Q C hα hQ0 hQ [] lam lam h0) d]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    A_classOf_unit_shift k α h Q C hα hQ0 hQ lam h0 _)

/-- In `A` with its grading, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism
`F_i E_i 1_λ` is the sum of `E_i F_i 1_λ` and of the `d` shifts of `1_λ` by
`d_i (d - 1 - 2 t)`, `t < d`:
`[F_i E_i 1_λ] = [E_i F_i 1_λ] + ∑_{t < d} T ^ (d_i (d - 1 - 2 t)) [1_λ]` for
`A.gradedDivClass`. -/
theorem A_gradedDivClass_F_E_eq_E_F_add_sum (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, i, 1), (1, i, 1)] lam lam h2 =
      A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, 1), (-1, i, 1)] lam lam h1 +
        ∑ t ∈ Finset.range d,
          (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
            A.gradedDivClass k α h Q C hα hQ0 hQ [] lam lam h0 := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam lam h1,
    A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ _ (by simp) lam lam h2]
  obtain ⟨σ, ψ, p, q, ⟨r1, r2, r3⟩, hdeg⟩ :=
    A.exists_retracts_F_E k α h Q i lam d hd h2 h1 h0
  obtain ⟨d1, d2, d3, d4⟩ := hdeg C hα hQ0 hQ
  rw [SplitGrothendieck.classOf_eq_add_sum_of_retracts (B := A k α h Q) _ _ _
    (fun t : Fin d => (C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))) σ ψ p q d1 d2 d3 d4 r1 r2 r3,
    ← Fin.sum_univ_eq_sum_range (fun t =>
      (LaurentPolynomial.T ((C.d i : ℤ) * (d - 1 - 2 * t)) : LaurentPolynomial ℤ) •
        A.gradedDivClass k α h Q C hα hQ0 hQ [] lam lam h0) d]
  exact congrArg _ (Finset.sum_congr rfl fun t _ =>
    A_classOf_unit_shift k α h Q C hα hQ0 hQ lam h0 _)

/-- In `A` without grading, at a weight `λ` with `⟨h_i, λ⟩ = d ≥ 0` the 1-morphism
`E_i F_i 1_λ` is the sum of `F_i E_i 1_λ` and of `d` copies of `1_λ`:
`[E_i F_i 1_λ] = [F_i E_i 1_λ] + d [1_λ]` for `A.divClass`. -/
theorem A_divClass_E_F_eq_F_E_add_nsmul (i : I) (lam : X) (d : ℕ) (hd : h i lam = d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    A.divClass k α h Q hQ0 [(1, i, 1), (-1, i, 1)] lam lam h1 =
      A.divClass k α h Q hQ0 [(-1, i, 1), (1, i, 1)] lam lam h2 +
        d • A.divClass k α h Q hQ0 [] lam lam h0 := by
  rw [A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam lam h1,
    A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam lam h2,
    A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam lam h0]
  obtain ⟨σ, ψ, p, q, ⟨r1, r2, r3⟩, -⟩ :=
    A.exists_retracts_E_F k α h Q i lam d hd h1 h2 h0
  rw [SplitGrothendieck.classOf_eq_add_card_nsmul_of_retracts (B := A k α h Q) _ _ _
    σ ψ p q r1 r2 r3, Fintype.card_fin]

/-- In `A` without grading, at a weight `λ` with `⟨h_i, λ⟩ = -d ≤ 0` the 1-morphism
`F_i E_i 1_λ` is the sum of `E_i F_i 1_λ` and of `d` copies of `1_λ`:
`[F_i E_i 1_λ] = [E_i F_i 1_λ] + d [1_λ]` for `A.divClass`. -/
theorem A_divClass_F_E_eq_E_F_add_nsmul (i : I) (lam : X) (d : ℕ) (hd : h i lam = -d)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam)
    (h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam) :
    A.divClass k α h Q hQ0 [(-1, i, 1), (1, i, 1)] lam lam h2 =
      A.divClass k α h Q hQ0 [(1, i, 1), (-1, i, 1)] lam lam h1 +
        d • A.divClass k α h Q hQ0 [] lam lam h0 := by
  rw [A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam lam h1,
    A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam lam h2,
    A_divClass_eq_classOf k α h Q hQ0 _ (by simp) lam lam h0]
  obtain ⟨σ, ψ, p, q, ⟨r1, r2, r3⟩, -⟩ :=
    A.exists_retracts_F_E k α h Q i lam d hd h2 h1 h0
  rw [SplitGrothendieck.classOf_eq_add_card_nsmul_of_retracts (B := A k α h Q) _ _ _
    σ ψ p q r1 r2 r3, Fintype.card_fin]

end SameColourSumRouquier

section Blocks

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (hQ0 : ∀ i, Q i i = 0)

/-- In `A` without grading, the square of `F_i` is two copies of the second divided power: the
product of the classes of `F_i 1_λ` and `F_i 1_{λ - α_i}` is `2 [F_i^{(2)} 1_λ]`. The dots and
the opposites of the crossings of the two downward strands satisfy the nil Hecke relations. -/
theorem A_divClass_F_comp_F (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i)
    (hw2 : lam - α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i - α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = lam - α i - α i) :
    A.divClass k α h Q hQ0 [(-1, i, 1)] lam (lam - α i) hw1 ≫
        A.divClass k α h Q hQ0 [(-1, i, 1)] (lam - α i) (lam - α i - α i) hw2 =
      2 • A.divClass k α h Q hQ0 [(-1, i, 2)] lam (lam - α i - α i) hw := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have key : ∀ (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu),
      SplitGrothendieck.classOf (A.word k α h Q [(-1, i, 2)] lam mu hw) =
        2 • A.divClass k α h Q hQ0 [(-1, i, 2)] lam mu hw := by
    intro lam mu hw
    rw [A.divClass_eq_classOfIdem k α h Q hQ0 [(-1, i, 2)]]
    obtain rfl : lam = wtUp α i mu 2 := by
      rw [wtUp_eq, ← hw]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    let f : (PresentedBicategory.mk (wtUp α i mu 2) : PresentedBicategory k (act α)
        (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)) ⟶
          PresentedBicategory.mk mu := divHom [(-1, i, 2)] (wtUp α i mu 2) mu hw
    have hfF : f = Fb α (invReg h) (invDom h) (invCod h)
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i mu 2 :=
      Subtype.ext (by rw [Fb_val]; simp [f, divHom, homMk, plainWord])
    have hN : KLRAlgebra.IsNilHecke (blockDot f (-1) i [] [] 2)
        (fun r => -blockCross f (-1) i [] [] 2 r) 2 := by
      rw [hfF]
      exact isNilHecke_Fb Q hR i mu 2 (hQ0 i)
    have hval : f.1 = [] ++ List.replicate 2 (-1, i) ++ [] := by
      simp [f, divHom, homMk, plainWord]
    have h1 : (blockDot f (-1) i [] [] 2 0 : f ⟶ f) ≫ (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) =
        (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) ≫ (blockDot f (-1) i [] [] 2 1 : f ⟶ f) + 𝟙 f :=
      hN.cross_dot_lo 0 (by norm_num)
    have h2 : (blockDot f (-1) i [] [] 2 1 : f ⟶ f) ≫ (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) =
        (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) ≫ (blockDot f (-1) i [] [] 2 0 : f ⟶ f) - 𝟙 f :=
      eq_sub_of_add_eq (hN.dot_cross_lo 0 (by norm_num)).symm
    have h3 : (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) ≫ (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) =
        0 := hN.cross_sq 0 (by norm_num)
    have he : (-blockCross f (-1) i [] [] 2 0 : f ⟶ f) ≫ (blockDot f (-1) i [] [] 2 0 : f ⟶ f) =
        KacMoody.divIdem [(-1, i, 2)] (wtUp α i mu 2) mu hw := by
      refine Eq.trans ?_ (divIdem_down_two i (wtUp α i mu 2) mu hw).symm
      rw [blockCross_eq_cell f (-1) i [] [] 2 hval (by norm_num),
        blockDot_eq_cell f (-1) i [] [] 2 hval (by norm_num), Preadditive.neg_comp, cell_comp_cell]
      congr 1
    have key2 := SplitGrothendieck.classOf_eq_two_nsmul_of_nilHecke (B := A k α h Q)
      (A.word k α h Q [(-1, i, 2)] (wtUp α i mu 2) mu hw) _ _ _ h1 h2 h3
    refine key2.trans ?_
    congr 1
    exact SplitGrothendieck.classOfIdem_congr (B := A k α h Q) _ he _ _
  rw [A_divClass_eq_classOf k α h Q hQ0 [(-1, i, 1)] (by simp) lam (lam - α i) hw1,
    A_divClass_eq_classOf k α h Q hQ0 [(-1, i, 1)] (by simp) (lam - α i) (lam - α i - α i) hw2,
    SplitGrothendieck.classOf_comp]
  exact Eq.trans rfl (key lam _ hw)

/-- In `A` without grading, the cube of `E_i` is six copies of the third divided power: the
product of the classes of `E_i 1_λ`, `E_i 1_{λ + α_i}` and `E_i 1_{λ + 2 α_i}` is
`6 [E_i^{(3)} 1_λ]`. The identity of `E_i E_i E_i 1_λ` is the sum of six orthogonal idempotents
that factor through the idempotent `e_{+i, 3}` of Khovanov and Lauda, whose image has the class
of the divided power, by the Schubert polynomials in the dots and their dual basis. -/
theorem A_divClass_E_comp_E_comp_E (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i)
    (hw2 : lam + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i)
    (hw3 : lam + α i + α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam + α i + α i + α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = lam + α i + α i + α i) :
    A.divClass k α h Q hQ0 [(1, i, 1)] lam (lam + α i) hw1 ≫
        A.divClass k α h Q hQ0 [(1, i, 1)] (lam + α i) (lam + α i + α i) hw2 ≫
        A.divClass k α h Q hQ0 [(1, i, 1)] (lam + α i + α i) (lam + α i + α i + α i) hw3 =
      6 • A.divClass k α h Q hQ0 [(1, i, 3)] lam (lam + α i + α i + α i) hw := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have key : ∀ (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = mu),
      SplitGrothendieck.classOf (A.word k α h Q [(1, i, 3)] lam mu hw) =
        6 • A.divClass k α h Q hQ0 [(1, i, 3)] lam mu hw := by
    intro lam mu hw
    rw [A.divClass_eq_classOfIdem k α h Q hQ0 [(1, i, 3)]]
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
        (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)) ⟶
          PresentedBicategory.mk mu := divHom [(1, i, 3)] lam mu hw
    have hval : f.1 = [] ++ List.replicate 3 (1, i) ++ [] := by
      simp [f, divHom, homMk, plainWord]
    have hN := isNilHecke_blockUp f i [] [] 3 Q hR (hQ0 i) hval
    have he₀ : (KLRAlgebra.nilStair (blockDot f 1 i [] [] 3) 3 *
        KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 : f ⟶ f) ≫
        (KLRAlgebra.nilStair (blockDot f 1 i [] [] 3) 3 *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 : f ⟶ f) =
        KLRAlgebra.nilStair (blockDot f 1 i [] [] 3) 3 *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 :=
      hN.stair_mul_long_mul_self le_rfl
    have h₁ : ∀ a b : Fin 6,
        (KLRAlgebra.schubert (blockDot f 1 i [] [] 3) a *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 : f ⟶ f) ≫
        (KLRAlgebra.nilStair (blockDot f 1 i [] [] 3) 3 *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 *
          KLRAlgebra.schubertDual (blockDot f 1 i [] [] 3) b : f ⟶ f) =
        if a = b then (KLRAlgebra.nilStair (blockDot f 1 i [] [] 3) 3 *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 : f ⟶ f) else 0 := fun a b =>
      (hN.nilStair_mul_nilLong_mul_schubertDual_mul b a).trans (if_congr eq_comm rfl rfl)
    have h₂ : ∑ a : Fin 6,
        (KLRAlgebra.nilStair (blockDot f 1 i [] [] 3) 3 *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 *
          KLRAlgebra.schubertDual (blockDot f 1 i [] [] 3) a : f ⟶ f) ≫
        (KLRAlgebra.schubert (blockDot f 1 i [] [] 3) a *
          KLRAlgebra.nilLong (blockCross f 1 i [] [] 3) 3 : f ⟶ f) = 𝟙 f :=
      hN.sum_schubert_mul_nilLong_mul
    have key3 := classOf_eq_sum_of_factor (B := A k α h Q)
      (f := A.word k α h Q [(1, i, 3)] lam mu hw) (g := A.word k α h Q [(1, i, 3)] lam mu hw)
      he₀ _ _ h₁ h₂
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at key3
    refine key3.trans ?_
    congr 1
    refine SplitGrothendieck.classOfIdem_congr (B := A k α h Q) _ ?_ _ _
    have hm : blockIdem k α lam 1 i 3 [] [] ∈
        cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam
          f.1 f.1 := by
      rw [hval]; exact blockIdem_mem_cells lam 1 i 3 [] []
    have h3 := toEnd_blockIdem f 1 i [] [] 3 hval
    rw [if_pos rfl, one_smul, toEnd_of_mem f hm] at h3
    exact h3.symm.trans (cell_congr (by simp [seqIdem, plainWord]))
  rw [A_divClass_eq_classOf k α h Q hQ0 [(1, i, 1)] (by simp) lam (lam + α i) hw1,
    A_divClass_eq_classOf k α h Q hQ0 [(1, i, 1)] (by simp) (lam + α i) (lam + α i + α i) hw2,
    A_divClass_eq_classOf k α h Q hQ0 [(1, i, 1)] (by simp) (lam + α i + α i)
      (lam + α i + α i + α i) hw3,
    SplitGrothendieck.classOf_comp, SplitGrothendieck.classOf_comp]
  exact Eq.trans rfl (key lam _ hw)

/-- In `A` without grading, the cube of `F_i` is six copies of the third divided power: the
product of the classes of `F_i 1_λ`, `F_i 1_{λ - α_i}` and `F_i 1_{λ - 2 α_i}` is
`6 [F_i^{(3)} 1_λ]`: the identity is the sum of six orthogonal idempotents that factor through
the idempotent `e_{-i, 3}` of Khovanov and Lauda, with its sign `(-1) ^ 3`, whose image has
the class of the divided power. -/
theorem A_divClass_F_comp_F_comp_F (i : I) (lam : X)
    (hw1 : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i)
    (hw2 : lam - α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i - α i)
    (hw3 : lam - α i - α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i - α i - α i)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 3)] = lam - α i - α i - α i) :
    A.divClass k α h Q hQ0 [(-1, i, 1)] lam (lam - α i) hw1 ≫
        A.divClass k α h Q hQ0 [(-1, i, 1)] (lam - α i) (lam - α i - α i) hw2 ≫
        A.divClass k α h Q hQ0 [(-1, i, 1)] (lam - α i - α i) (lam - α i - α i - α i) hw3 =
      6 • A.divClass k α h Q hQ0 [(-1, i, 3)] lam (lam - α i - α i - α i) hw := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have key : ∀ (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 3)] = mu),
      SplitGrothendieck.classOf (A.word k α h Q [(-1, i, 3)] lam mu hw) =
        6 • A.divClass k α h Q hQ0 [(-1, i, 3)] lam mu hw := by
    intro lam mu hw
    rw [A.divClass_eq_classOfIdem k α h Q hQ0 [(-1, i, 3)]]
    obtain rfl : lam = wtUp α i mu 3 := by
      rw [wtUp_eq, ← hw]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    let f : (PresentedBicategory.mk (wtUp α i mu 3) : PresentedBicategory k (act α)
        (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)) ⟶
          PresentedBicategory.mk mu := divHom [(-1, i, 3)] (wtUp α i mu 3) mu hw
    have hfF : f = Fb α (invReg h) (invDom h) (invCod h)
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) i mu 3 :=
      Subtype.ext (by rw [Fb_val]; simp [f, divHom, homMk, plainWord])
    have hN : KLRAlgebra.IsNilHecke (blockDot f (-1) i [] [] 3)
        (fun r => -blockCross f (-1) i [] [] 3 r) 3 := by
      rw [hfF]
      exact isNilHecke_Fb Q hR i mu 3 (hQ0 i)
    have hval : f.1 = [] ++ List.replicate 3 (-1, i) ++ [] := by
      simp [f, divHom, homMk, plainWord]
    have he₀ : (KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3 *
        KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 : f ⟶ f) ≫
        (KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3 *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 : f ⟶ f) =
        KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3 *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 :=
      hN.stair_mul_long_mul_self le_rfl
    have h₁ : ∀ a b : Fin 6,
        (KLRAlgebra.schubert (blockDot f (-1) i [] [] 3) a *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 : f ⟶ f) ≫
        (KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3 *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 *
          KLRAlgebra.schubertDual (blockDot f (-1) i [] [] 3) b : f ⟶ f) =
        if a = b then (KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3 *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 : f ⟶ f) else 0 :=
      fun a b =>
        (hN.nilStair_mul_nilLong_mul_schubertDual_mul b a).trans (if_congr eq_comm rfl rfl)
    have h₂ : ∑ a : Fin 6,
        (KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3 *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 *
          KLRAlgebra.schubertDual (blockDot f (-1) i [] [] 3) a : f ⟶ f) ≫
        (KLRAlgebra.schubert (blockDot f (-1) i [] [] 3) a *
          KLRAlgebra.nilLong (fun r => -blockCross f (-1) i [] [] 3 r) 3 : f ⟶ f) = 𝟙 f :=
      hN.sum_schubert_mul_nilLong_mul
    have key3 := classOf_eq_sum_of_factor (B := A k α h Q)
      (f := A.word k α h Q [(-1, i, 3)] (wtUp α i mu 3) mu hw)
      (g := A.word k α h Q [(-1, i, 3)] (wtUp α i mu 3) mu hw) he₀ _ _ h₁ h₂
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at key3
    refine key3.trans ?_
    congr 1
    refine SplitGrothendieck.classOfIdem_congr (B := A k α h Q) _ ?_ _ _
    have hm : blockIdem k α (wtUp α i mu 3) (-1) i 3 [] [] ∈
        cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
          (wtUp α i mu 3) f.1 f.1 := by
      rw [hval]; exact blockIdem_mem_cells (wtUp α i mu 3) (-1) i 3 [] []
    have h3 := toEnd_blockIdem f (-1) i [] [] 3 hval
    rw [if_neg (by decide), neg_one_pow_smul, toEnd_of_mem f hm] at h3
    rw [KacMoody.nilLong_neg, ← mul_assoc,
      ← ((Commute.neg_one_left (KLRAlgebra.nilStair (blockDot f (-1) i [] [] 3) 3)).pow_left
        _).eq, mul_assoc]
    exact h3.symm.trans (cell_congr (by simp [seqIdem, plainWord]))
  rw [A_divClass_eq_classOf k α h Q hQ0 [(-1, i, 1)] (by simp) lam (lam - α i) hw1,
    A_divClass_eq_classOf k α h Q hQ0 [(-1, i, 1)] (by simp) (lam - α i) (lam - α i - α i) hw2,
    A_divClass_eq_classOf k α h Q hQ0 [(-1, i, 1)] (by simp) (lam - α i - α i)
      (lam - α i - α i - α i) hw3,
    SplitGrothendieck.classOf_comp, SplitGrothendieck.classOf_comp]
  exact Eq.trans rfl (key lam _ hw)

end Blocks

section RankOneTraces

open RankOne

variable (k : Type w) [Field k]

/-- In Rouquier's 2-category of `sl₂` over a field (one index, weights `ℤ`, simple root `2`,
simple coroot the identity, so that `Q = 0`), the class `[E 1_{-1}]` of `A.divClass` is not
zero: the two-dimensional representation gives it the trace `1`. -/
theorem A_divClass_sl2_E_ne_zero :
    A.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ => rfl) [(1, (), 1)] (-1) 1 (by simp [QuantumGroup.Udot.wtDiv]) ≠ 0 := by
  have hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 1)] = 1 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (fun f : A.obj k root coroot (fun _ _ => 0) (-1) ⟶ A.obj k root coroot (fun _ _ => 0) 1 =>
      (characterA (fun _ _ => 0) (0 : k) f f).toAddMonoidHom)
    (fun η θ => by
      show characterA _ _ _ _ (η ≫ θ) = characterA _ _ _ _ (θ ≫ η)
      rw [characterA_comp, characterA_comp, mul_comm])
  intro h0
  have h1 : χ (A.divClass k root coroot (fun _ _ => 0) (fun _ => rfl) [(1, (), 1)] (-1) 1 hw) =
      χ 0 := congrArg χ h0
  unfold A.divClass at h1
  rw [hχ, map_zero] at h1
  have h2 : A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-1) 1 hw = 𝟙 _ :=
    divPowIdem_eq_id _ (by simp) _ _ hw
  rw [h2] at h1
  have h3 : characterA (fun _ _ => 0) (0 : k) _ _
      (𝟙 (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-1) 1 hw)) = 1 :=
    characterA_id_E (fun _ _ => 0) (0 : k)
  exact one_ne_zero (h3.symm.trans h1)

end RankOneTraces

section FactorialRouquier

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- Lemma 4.1 of Rouquier for `E_i`, for every `n`: in `A` without grading the `n`-th power of
`E_i` is `n!` copies of the `n`-th divided power, `[E_i ⋯ E_i 1_λ] = n! [E_i^{(n)} 1_λ]`. -/
theorem A_divClass_replicate_E (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    A.divClass k α h Q hQ0 (List.replicate n (1, i, 1)) lam mu hw' =
      n.factorial • A.divClass k α h Q hQ0 [(1, i, n)] lam mu hw := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hword : A.word k α h Q (List.replicate n (1, i, 1)) lam mu hw' =
      A.word k α h Q [(1, i, n)] lam mu hw := divHom_replicate_eq 1 i n lam mu hw' hw
  rw [A_divClass_eq_classOf k α h Q hQ0 (List.replicate n (1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    A.divClass_eq_classOfIdem k α h Q hQ0 [(1, i, n)]]
  exact classOf_divHom_single_up (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
    i n lam mu hw Q hR hQ0

/-- Lemma 4.1 of Rouquier for `F_i`, for every `n`: in `A` without grading the `n`-th power of
`F_i` is `n!` copies of the `n`-th divided power, `[F_i ⋯ F_i 1_λ] = n! [F_i^{(n)} 1_λ]`. -/
theorem A_divClass_replicate_F (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    A.divClass k α h Q hQ0 (List.replicate n (-1, i, 1)) lam mu hw' =
      n.factorial • A.divClass k α h Q hQ0 [(-1, i, n)] lam mu hw := by
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hword : A.word k α h Q (List.replicate n (-1, i, 1)) lam mu hw' =
      A.word k α h Q [(-1, i, n)] lam mu hw := divHom_replicate_eq (-1) i n lam mu hw' hw
  rw [A_divClass_eq_classOf k α h Q hQ0 (List.replicate n (-1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    A.divClass_eq_classOfIdem k α h Q hQ0 [(-1, i, n)]]
  exact classOf_divHom_single_down (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
    i n lam mu hw Q hR hQ0

/-- The product of two divided powers of the same `E_i` in `A` without grading:
`a! b! [E_i^{(a)}] [E_i^{(b)}] = (a + b)! [E_i^{(a + b)}]`. -/
theorem A_divClass_E_comp_E_factorial (i : I) (a b : ℕ) (lam mu nu : X)
    (hb : lam + QuantumGroup.Udot.wtDiv α [(1, i, b)] = mu)
    (ha : mu + QuantumGroup.Udot.wtDiv α [(1, i, a)] = nu)
    (hab : lam + QuantumGroup.Udot.wtDiv α [(1, i, a + b)] = nu) :
    (a.factorial * b.factorial) • (A.divClass k α h Q hQ0 [(1, i, b)] lam mu hb ≫
        A.divClass k α h Q hQ0 [(1, i, a)] mu nu ha) =
      (a + b).factorial • A.divClass k α h Q hQ0 [(1, i, a + b)] lam nu hab := by
  have key : ∀ (n : ℕ) (x y : X), x + QuantumGroup.Udot.wtDiv α [(1, i, n)] = y →
      x + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = y := fun n x y hxy => by
    rw [← hxy]
    simp [QuantumGroup.Udot.wtDiv]
  have hrep : lam + QuantumGroup.Udot.wtDiv α
      (List.replicate a (1, i, 1) ++ List.replicate b (1, i, 1)) = nu := by
    rw [← List.replicate_add]
    exact key _ _ _ hab
  rw [← A_divClass_replicate_E k α h Q hQ0 i (a + b) lam nu (key _ _ _ hab) hab,
    mul_comm, mul_smul, ← Preadditive.comp_nsmul,
    ← A_divClass_replicate_E k α h Q hQ0 i a mu nu (key _ _ _ ha) ha, ← Preadditive.nsmul_comp,
    ← A_divClass_replicate_E k α h Q hQ0 i b lam mu (key _ _ _ hb) hb,
    ← A_divClass_append k α h Q hQ0 _ _ lam mu nu (key _ _ _ hb) (key _ _ _ ha) hrep]
  congr 1
  exact (List.replicate_add ..).symm

/-- In `A` without grading the `n`-th power of `F_j` commutes with `E_i` for `i ≠ j`. -/
theorem A_divClass_replicate_F_comp_E_of_ne (i j : I) (hij : i ≠ j) (n : ℕ) :
    ∀ (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) = nu),
    A.divClass k α h Q hQ0 (List.replicate n (-1, j, 1)) lam mu hj ≫
        A.divClass k α h Q hQ0 [(1, i, 1)] mu nu hi =
      A.divClass k α h Q hQ0 [(1, i, 1)] lam mu' hi' ≫
        A.divClass k α h Q hQ0 (List.replicate n (-1, j, 1)) mu' nu hj' := by
  induction n with
  | zero =>
    intro lam mu mu' nu hj hi hi' hj'
    simp only [List.replicate_zero] at hj hj' ⊢
    obtain rfl : lam = mu := by simpa [QuantumGroup.Udot.wtDiv] using hj
    obtain rfl : mu' = nu := by simpa [QuantumGroup.Udot.wtDiv] using hj'
    rw [A_divClass_nil k α h Q hQ0 lam hj, A_divClass_nil k α h Q hQ0 mu' hj', Category.id_comp,
      Category.comp_id]
  | succ n ih =>
    intro lam mu mu' nu hj hi hi' hj'
    simp only [List.replicate_succ] at hj hj' ⊢
    rw [← hj] at hi
    rw [← hi'] at hj'
    have e1 : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) - α j = mu := by
      rw [← hj]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have e2 : mu' + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) - α j = nu := by
      rw [← hj', ← hi']
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have f1 : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) +
        QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = mu := by
      rw [← e1]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have f2 : mu' + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) +
        QuantumGroup.Udot.wtDiv α [(-1, j, 1)] = nu := by
      rw [← e2]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have f3 : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) +
        QuantumGroup.Udot.wtDiv α [(1, i, 1)] =
          mu' + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) := by
      rw [← hi']
      abel
    subst hj
    erw [A_divClass_append k α h Q hQ0 [(-1, j, 1)] (List.replicate n (-1, j, 1)) lam
        (lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1))) _ rfl f1,
      A_divClass_append k α h Q hQ0 [(-1, j, 1)] (List.replicate n (-1, j, 1)) mu'
        (mu' + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1))) nu rfl f2]
    rw [Category.assoc, A_divClass_F_comp_E_of_ne k α h Q hQ0 i j hij _ _ _ nu f1 hi f3 f2,
      ← Category.assoc, ih lam _ mu' _ rfl f3 hi' rfl, Category.assoc]

/-- In `A` without grading the powers of `E_i` and `F_j` commute for `i ≠ j`. -/
theorem A_divClass_replicate_F_comp_replicate_E_of_ne (i j : I) (hij : i ≠ j) (m n : ℕ) :
    ∀ (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1)) = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1)) = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) = nu),
    A.divClass k α h Q hQ0 (List.replicate n (-1, j, 1)) lam mu hj ≫
        A.divClass k α h Q hQ0 (List.replicate m (1, i, 1)) mu nu hi =
      A.divClass k α h Q hQ0 (List.replicate m (1, i, 1)) lam mu' hi' ≫
        A.divClass k α h Q hQ0 (List.replicate n (-1, j, 1)) mu' nu hj' := by
  induction m with
  | zero =>
    intro lam mu mu' nu hj hi hi' hj'
    simp only [List.replicate_zero] at hi hi' ⊢
    obtain rfl : mu = nu := by simpa [QuantumGroup.Udot.wtDiv] using hi
    obtain rfl : lam = mu' := by simpa [QuantumGroup.Udot.wtDiv] using hi'
    rw [A_divClass_nil k α h Q hQ0 lam hi', A_divClass_nil k α h Q hQ0 mu hi, Category.id_comp,
      Category.comp_id]
  | succ m ih =>
    intro lam mu mu' nu hj hi hi' hj'
    simp only [List.replicate_succ] at hi hi' ⊢
    have f1 : mu + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1)) +
        QuantumGroup.Udot.wtDiv α [(1, i, 1)] = nu := by
      rw [← hi]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have f2 : lam + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1)) +
        QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu' := by
      rw [← hi']
      simp [QuantumGroup.Udot.wtDiv]
      abel
    have f3 : lam + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1)) +
        QuantumGroup.Udot.wtDiv α (List.replicate n (-1, j, 1)) =
          mu + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1)) := by
      rw [← hj]
      abel
    erw [A_divClass_append k α h Q hQ0 [(1, i, 1)] (List.replicate m (1, i, 1)) mu
        (mu + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1))) nu rfl f1,
      A_divClass_append k α h Q hQ0 [(1, i, 1)] (List.replicate m (1, i, 1)) lam
        (lam + QuantumGroup.Udot.wtDiv α (List.replicate m (1, i, 1))) mu' rfl f2]
    rw [← Category.assoc, ih lam mu _ _ hj rfl rfl f3, Category.assoc,
      A_divClass_replicate_F_comp_E_of_ne k α h Q hQ0 i j hij n _ _ _ nu f3 f1 f2 hj',
      ← Category.assoc]

/-- The commutation of the divided powers for `i ≠ j` in `A` without grading, up to the
factor `m! n!`: `m! n! [E_i^{(m)}] [F_j^{(n)}] = m! n! [F_j^{(n)}] [E_i^{(m)}]`. -/
theorem A_divClass_divPow_F_comp_E_of_ne (i j : I) (hij : i ≠ j) (m n : ℕ) (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, j, n)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, m)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, m)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, j, n)] = nu) :
    (m.factorial * n.factorial) • (A.divClass k α h Q hQ0 [(-1, j, n)] lam mu hj ≫
        A.divClass k α h Q hQ0 [(1, i, m)] mu nu hi) =
      (m.factorial * n.factorial) • (A.divClass k α h Q hQ0 [(1, i, m)] lam mu' hi' ≫
        A.divClass k α h Q hQ0 [(-1, j, n)] mu' nu hj') := by
  have key : ∀ (e : ℤˣ) (l : I) (r : ℕ) (x y : X),
      x + QuantumGroup.Udot.wtDiv α [(e, l, r)] = y →
      x + QuantumGroup.Udot.wtDiv α (List.replicate r (e, l, 1)) = y := fun e l r x y hxy => by
    rw [← hxy]
    simp [QuantumGroup.Udot.wtDiv, mul_smul, natCast_zsmul]
  have hc := A_divClass_replicate_F_comp_replicate_E_of_ne k α h Q hQ0 i j hij m n lam mu mu' nu
    (key _ _ _ _ _ hj) (key _ _ _ _ _ hi) (key _ _ _ _ _ hi') (key _ _ _ _ _ hj')
  rw [A_divClass_replicate_F k α h Q hQ0 j n lam mu _ hj,
    A_divClass_replicate_E k α h Q hQ0 i m mu nu _ hi,
    A_divClass_replicate_E k α h Q hQ0 i m lam mu' _ hi',
    A_divClass_replicate_F k α h Q hQ0 j n mu' nu _ hj'] at hc
  simpa only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, ← mul_smul,
    mul_comm n.factorial] using hc

/-- In `A` without grading `[E_i F_i 1_λ] = [F_i E_i 1_λ] + ⟨h_i, λ⟩ [1_λ]` at every weight. -/
theorem A_divClass_F_comp_E_self (i : I) (lam mu mu' : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam) :
    A.divClass k α h Q hQ0 [(-1, i, 1)] lam mu hj ≫ A.divClass k α h Q hQ0 [(1, i, 1)] mu lam hi =
      A.divClass k α h Q hQ0 [(1, i, 1)] lam mu' hi' ≫
        A.divClass k α h Q hQ0 [(-1, i, 1)] mu' lam hj' + h i lam • 𝟙 _ := by
  have h1 : lam + QuantumGroup.Udot.wtDiv α ([(1, i, 1)] ++ [(-1, i, 1)]) = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have h2 : lam + QuantumGroup.Udot.wtDiv α ([(-1, i, 1)] ++ [(1, i, 1)]) = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have h0 : lam + QuantumGroup.Udot.wtDiv α [] = lam := by simp [QuantumGroup.Udot.wtDiv]
  rw [← A_divClass_append k α h Q hQ0 [(1, i, 1)] [(-1, i, 1)] lam mu lam hj hi h1,
    ← A_divClass_append k α h Q hQ0 [(-1, i, 1)] [(1, i, 1)] lam mu' lam hi' hj' h2,
    ← A_divClass_nil k α h Q hQ0 lam h0]
  rcases Int.eq_nat_or_neg (h i lam) with ⟨d, hd | hd⟩
  · rw [hd, natCast_zsmul]
    exact A_divClass_E_F_eq_F_E_add_nsmul k α h Q hQ0 i lam d hd h1 h2 h0
  · rw [hd, neg_smul, natCast_zsmul]
    refine eq_add_neg_of_add_eq ?_
    exact (A_divClass_F_E_eq_E_F_add_nsmul k α h Q hQ0 i lam d hd h1 h2 h0).symm

/-- The case `m = 1`, `n = 2` of Lemma 4.14 of Rouquier in the classes without grading, taken
twice: `2 [E_i F_i^{(2)} 1_λ] = 2 [F_i^{(2)} E_i 1_λ] + 2 r [F_i 1_λ]` with
`r = ⟨h_i, λ⟩ - 1`. -/
theorem A_divClass_F_two_comp_E (i : I) (hh : h i (α i) = 2) (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = nu)
    (hF : lam + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = nu) :
    2 • (A.divClass k α h Q hQ0 [(-1, i, 2)] lam mu hj ≫
        A.divClass k α h Q hQ0 [(1, i, 1)] mu nu hi) =
      2 • (A.divClass k α h Q hQ0 [(1, i, 1)] lam mu' hi' ≫
          A.divClass k α h Q hQ0 [(-1, i, 2)] mu' nu hj') +
        (2 * (h i lam - 1)) • A.divClass k α h Q hQ0 [(-1, i, 1)] lam nu hF := by
  obtain rfl : nu = lam - α i := by
    rw [← hF]
    simp [QuantumGroup.Udot.wtDiv]
    abel
  obtain rfl : mu = lam - α i - α i := by
    rw [← hj]
    simp [QuantumGroup.Udot.wtDiv]
    abel
  obtain rfl : mu' = lam + α i := by
    rw [← hi']
    simp [QuantumGroup.Udot.wtDiv]
  have g2 : lam - α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam - α i - α i := by
    simp [QuantumGroup.Udot.wtDiv]
    abel
  have g3 : lam + α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam + α i - α i := by
    simp [QuantumGroup.Udot.wtDiv]
  have g4 : lam + α i - α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] =
      lam + α i - α i - α i := by
    simp [QuantumGroup.Udot.wtDiv]
    abel
  have g5 : lam + α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have g6 : lam - α i + QuantumGroup.Udot.wtDiv α [(1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have g7 : lam + α i + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = lam + α i - α i - α i := by
    simp [QuantumGroup.Udot.wtDiv]
    abel
  have hsq : A.divClass k α h Q hQ0 [(-1, i, 1)] (lam + α i) lam g5 ≫
      A.divClass k α h Q hQ0 [(-1, i, 1)] lam (lam - α i) hF =
        2 • A.divClass k α h Q hQ0 [(-1, i, 2)] (lam + α i) (lam - α i) hj' := by
    have e : ∀ (x z : X) (hx : lam + α i + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = x)
        (hz : x + QuantumGroup.Udot.wtDiv α [(-1, i, 1)] = z)
        (hxz : lam + α i + QuantumGroup.Udot.wtDiv α [(-1, i, 2)] = z),
        x = lam + α i - α i → z = lam + α i - α i - α i →
        A.divClass k α h Q hQ0 [(-1, i, 1)] (lam + α i) x hx ≫
            A.divClass k α h Q hQ0 [(-1, i, 1)] x z hz =
          2 • A.divClass k α h Q hQ0 [(-1, i, 2)] (lam + α i) z hxz := by
      rintro x z hx hz hxz rfl rfl
      exact A_divClass_F_comp_F k α h Q hQ0 i (lam + α i) g3 g4 g7
    exact e _ _ g5 hF hj' (by abel) (by abel)
  rw [← Preadditive.nsmul_comp, ← A_divClass_F_comp_F k α h Q hQ0 i lam hF g2 hj,
    Category.assoc, A_divClass_F_comp_E_self k α h Q hQ0 i (lam - α i) _ lam g2 hi g6 hF,
    Preadditive.comp_add, ← Category.assoc,
    A_divClass_F_comp_E_self k α h Q hQ0 i lam (lam - α i) (lam + α i) hF g6 hi' g5,
    Preadditive.add_comp, Category.assoc, hsq, Preadditive.comp_nsmul, Preadditive.comp_zsmul,
    Category.comp_id, Preadditive.zsmul_comp, Category.id_comp, add_assoc, ← add_smul]
  congr 2
  rw [map_sub, hh]
  ring

/-- In `A` with its grading, the `n`-th power of `E_i` is the `n`-th divided power taken
`[n]_i !` times, for every `n`: the class of `E_i ⋯ E_i 1_λ` is `[n]_i ! [E_i^{(n)} 1_λ]`, where
`[n]_i !` is the product over `j < n` of the quantum integers
`[j + 1]_i = T ^ (-j d_i) + T ^ ((2 - j) d_i) + ⋯ + T ^ (j d_i)`, with no further power of the
variable. -/
theorem A_gradedDivClass_replicate_E (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ (List.replicate n (1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, n)] lam mu hw := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single (regEx := invReg h)
    (domEx := invDom h) (codEx := invCod h) i n lam mu hw Q hR hQ0 C (invDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (invRel_homogeneous hα lam x y))
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          A.gradedDivClass k α h Q C hα hQ0 hQ [(1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (A.word k α h Q [(1, i, n)] lam mu hw) t
          (KacMoody.divIdem [(1, i, n)] lam mu hw)
          (KacMoody.divIdem_comp_self Q hR hQ0 [(1, i, n)] lam mu hw)
          (by exact divIdem_mem_grading_deg C (invDeg C h) hα _ [(1, i, n)] lam mu hw) := by
    intro m t hm
    rw [A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ [(1, i, n)]]
    exact (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(1, i, n)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : A.word k α h Q (List.replicate n (1, i, 1)) lam mu hw' =
      A.word k α h Q [(1, i, n)] lam mu hw := divHom_replicate_eq 1 i n lam mu hw' hw
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ (List.replicate n (1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    ← sum_T_eq_prod_quantum (C.d i : ℤ) n e (hc _ _), Finset.sum_smul]
  refine Eq.trans ?_ ((hcl 0).trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => (hT _ _ ?_).symm
    ring

/-- In `A` with its grading, the `n`-th power of `F_i` is the `n`-th divided power taken
`[n]_i !` times, for every `n`: the class of `F_i ⋯ F_i 1_λ` is `[n]_i ! [F_i^{(n)} 1_λ]`, with
the same quantum factorial and no further power of the variable. -/
theorem A_gradedDivClass_replicate_F (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (-1, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ (List.replicate n (-1, i, 1)) lam mu hw' =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) : LaurentPolynomial ℤ)) •
        A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, i, n)] lam mu hw := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  obtain ⟨ι, _, e, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single_down
    (regEx := invReg h) (domEx := invDom h) (codEx := invCod h) i n lam mu hw Q hR hQ0 C
    (invDeg C h) hα
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (invRel_homogeneous hα lam x y))
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          A.gradedDivClass k α h Q C hα hQ0 hQ [(-1, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (A.word k α h Q [(-1, i, n)] lam mu hw) t
          (KacMoody.divIdem [(-1, i, n)] lam mu hw)
          (KacMoody.divIdem_comp_self Q hR hQ0 [(-1, i, n)] lam mu hw)
          (by exact divIdem_mem_grading_deg C (invDeg C h) hα _ [(-1, i, n)] lam mu hw) := by
    intro m t hm
    rw [A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ [(-1, i, n)]]
    exact (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(-1, i, n)]) m _
      _ _).trans (SplitGrothendieck.classOfShiftedIdem_congr _
        (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : A.word k α h Q (List.replicate n (-1, i, 1)) lam mu hw' =
      A.word k α h Q [(-1, i, n)] lam mu hw := divHom_replicate_eq (-1) i n lam mu hw' hw
  rw [A_gradedDivClass_eq_classOf k α h Q C hα hQ0 hQ (List.replicate n (-1, i, 1))
    (fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl) lam mu hw', hword,
    ← sum_T_eq_prod_quantum (C.d i : ℤ) n e (hc _ _), Finset.sum_smul]
  refine Eq.trans ?_ ((hcl 0).trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => (hT _ _ ?_).symm
    ring

end FactorialRouquier

section RankOneTracesGraded

open RankOne

variable (k : Type w) [Field k]

/-- The two-dimensional representation of `sl₂` gives graded traces on the classes of Rouquier's
2-category of `sl₂` over a field `k` with its grading (one index, weights `ℤ`, simple root `2`,
simple coroot the identity, `d = 1`, `Q = 0`): for every integer `s`, an additive map from the
morphisms from `a` to `b` of the split Grothendieck category of the shifted 1-morphisms to `k`
that sends the class `[f{t}, e]` to the value of the idempotent `e` in the representation when
`t = s`, and to zero when `t ≠ s`. -/
theorem A_exists_shiftTrace_sl2 (a b s : ℤ) :
    letI := A.grading k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (A.obj k root coroot (fun _ _ => 0) a)) :
          SplitGrothendieck (Shifted (A k root coroot (fun _ _ => 0)))) ⟶
        SplitGrothendieck.mk (Shifted.mk (A.obj k root coroot (fun _ _ => 0) b))) →+ k,
      ∀ (f : A.obj k root coroot (fun _ _ => 0) a ⟶ A.obj k root coroot (fun _ _ => 0) b)
        (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0),
        χ (SplitGrothendieck.classOfShiftedIdem f t e he hdeg) =
          if t = s then characterA (fun _ _ => 0) (0 : k) f f e else 0 :=
  exists_shiftTrace_A k sl2Datum (fun _ _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) a b s

/-- In Rouquier's 2-category of `sl₂` over a field with its grading (one index, weights `ℤ`,
simple root `2`, simple coroot the identity, `d = 1`, `Q = 0`), the class `[E 1_{-1}]` of
`A.gradedDivClass` sees the grading shift: its multiples by two powers of the variable are
equal only when the two powers are equal. The graded traces of the two-dimensional
representation tell the shifts apart. -/
theorem A_gradedDivClass_sl2_E_T_smul_eq_iff (t t' : ℤ) :
    letI := A.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      sl2Datum (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
        A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          sl2Datum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-1) 1
          (by simp [QuantumGroup.Udot.wtDiv]) =
      (LaurentPolynomial.T t' : LaurentPolynomial ℤ) •
        A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          sl2Datum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-1) 1
          (by simp [QuantumGroup.Udot.wtDiv]) ↔ t = t' := by
  let _ := A.grading k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 1)] = 1 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0]⟩
  obtain ⟨χ, hχ⟩ := A_exists_shiftTrace_sl2 k (-1) 1
    (A.divPowShift sl2Datum [(1, (), 1)] + t)
  have h1 : χ ((LaurentPolynomial.T t : LaurentPolynomial ℤ) •
      A.gradedDivClass k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-1) 1 hw) =
      χ ((LaurentPolynomial.T t' : LaurentPolynomial ℤ) •
      A.gradedDivClass k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-1) 1 hw) :=
    congrArg χ h0
  unfold A.gradedDivClass at h1
  rw [SplitGrothendieck.T_smul_classOfShiftedIdem, SplitGrothendieck.T_smul_classOfShiftedIdem,
    hχ, hχ, if_pos rfl] at h1
  have h2 : A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-1) 1 hw = 𝟙 _ :=
    divPowIdem_eq_id _ (by simp) _ _ hw
  rw [h2] at h1
  have h3 : characterA (fun _ _ => 0) (0 : k) _ _
      (𝟙 (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-1) 1 hw)) = 1 :=
    characterA_id_E (fun _ _ => 0) (0 : k)
  rw [h3] at h1
  by_contra hne
  rw [if_neg (fun h => hne (add_left_cancel h).symm)] at h1
  exact one_ne_zero h1

/-- In Rouquier's 2-category of `sl₂` over a field with its grading (one index, weights `ℤ`,
simple root `2`, simple coroot the identity, `d = 1`, `Q = 0`), the class `[E 1_{-1}]` of
`A.gradedDivClass` is not zero, and neither is any of its multiples by a power of the variable:
the graded trace of the two-dimensional representation in its own shift gives it the
value `1`. -/
theorem A_gradedDivClass_sl2_E_ne_zero (t : ℤ) :
    letI := A.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      sl2Datum (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
      A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
        sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-1) 1
        (by simp [QuantumGroup.Udot.wtDiv]) ≠ 0 := by
  let _ := A.grading k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hw : (-1 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 1)] = 1 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  obtain ⟨χ, hχ⟩ := A_exists_shiftTrace_sl2 k (-1) 1
    (A.divPowShift sl2Datum [(1, (), 1)] + t)
  intro h0
  have h1 : χ ((LaurentPolynomial.T t : LaurentPolynomial ℤ) •
      A.gradedDivClass k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-1) 1 hw) = χ 0 :=
    congrArg χ h0
  unfold A.gradedDivClass at h1
  rw [SplitGrothendieck.T_smul_classOfShiftedIdem, hχ, if_pos rfl, map_zero] at h1
  have h2 : A.divIdem k root coroot (fun _ _ => 0) [(1, (), 1)] (-1) 1 hw = 𝟙 _ :=
    divPowIdem_eq_id _ (by simp) _ _ hw
  rw [h2] at h1
  have h3 : characterA (fun _ _ => 0) (0 : k) _ _
      (𝟙 (A.word k root coroot (fun _ _ => 0) [(1, (), 1)] (-1) 1 hw)) = 1 :=
    characterA_id_E (fun _ _ => 0) (0 : k)
  exact one_ne_zero (h3.symm.trans h1)

end RankOneTracesGraded

section Serre

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The quantum Serre relation for `a_st = -1` among the classes of `U.divClass`, at every
weight and with no power of the variable:
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0`, when the monomials of
`Q s t` are `u`, with an invertible coefficient, and powers of `v`. -/
theorem U_divClass_serre_three
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    U.divClass k α h Q c C hα hQ0 hQ [(1, s, 2), (1, t, 1)] lam mu h₁ -
        U.divClass k α h Q c C hα hQ0 hQ [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      U.divClass k α h Q c C hα hQ0 hQ [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 :=
  U.divClass_serre k α Q h c C hα hQ0 hQ hQs hst h1 hu hm lam mu h₁ h₂ h₃

/-- The quantum Serre relations for every `a_ij` among the classes of `U.divClass`, for the
`E_i` (`e = 1`) and for the `F_i` (`e = -1`), at every weight and with no power of the
variable: `∑_{l = 0}^{1 - a_ij} (-1)^l [E_{e i}^{(1 - a_ij - l)} E_{e j} E_{e i}^{(l)} 1_λ] = 0`,
when each `Q_ij(u, v)` with `i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower
degree in `u`. -/
theorem U_divClass_serre
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • U.divClass k α h Q c C hα hQ0 hQ
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 :=
  U.sum_neg_one_pow_smul_divClass k α Q h c C hα hQ0 hQ hQs hu hm e i j hij lam mu hw

/-- The quantum Serre relation for `a_st = -1` among the classes of `A.gradedDivClass`, at
every weight and with no power of the variable:
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0`. -/
theorem A_gradedDivClass_serre_three
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {s t : I} (hst : s ≠ t) (h1 : C.cartan s t = -1)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ [(1, s, 2), (1, t, 1)] lam mu h₁ -
        A.gradedDivClass k α h Q C hα hQ0 hQ [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      A.gradedDivClass k α h Q C hα hQ0 hQ [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 :=
  A.gradedDivClass_serre k α Q h C hα hQ0 hQ hQs hst h1 hu hm lam mu h₁ h₂ h₃

/-- The quantum Serre relations for every `a_ij` among the classes of `A.gradedDivClass`, for
the `E_i` (`e = 1`) and for the `F_i` (`e = -1`), at every weight and with no power of the
variable. -/
theorem A_gradedDivClass_serre
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • A.gradedDivClass k α h Q C hα hQ0 hQ
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 :=
  A.sum_neg_one_pow_smul_gradedDivClass k α Q h C hα hQ0 hQ hQs hu hm e i j hij lam mu hw

/-- The Serre relation of the enveloping algebra for `a_st = -1` among the classes of
`A.divClass`, at every weight:
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0`. -/
theorem A_divClass_serre_three
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {s t : I} (hst : s ≠ t)
    (hu : IsUnit ((Q s t).coeff (Finsupp.single 0 1)))
    (hm : ∀ m ∈ (Q s t).support, m = Finsupp.single 0 1 ∨ m 0 = 0) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    A.divClass k α h Q hQ0 [(1, s, 2), (1, t, 1)] lam mu h₁ -
        A.divClass k α h Q hQ0 [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      A.divClass k α h Q hQ0 [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 :=
  A.divClass_serre k α Q h hQ0 hQs hst hu hm lam mu h₁ h₂ h₃

/-- The Serre relations of the enveloping algebra for every `a_ij` among the classes of
`A.divClass`, for the `E_i` (`e = 1`) and for the `F_i` (`e = -1`), at every weight:
`∑_{l = 0}^{1 - a_ij} (-1)^l [E_{e i}^{(1 - a_ij - l)} E_{e j} E_{e i}^{(l)} 1_λ] = 0`, when
each `Q_ij(u, v)` with `i ≠ j` is `c u^{-a_ij}`, with `c` invertible, plus terms of lower degree
in `u`; the matrix `Q` need not be homogeneous. -/
theorem A_divClass_serre
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hu : ∀ s t, s ≠ t → IsUnit ((Q s t).coeff (Finsupp.single 0 (-C.cartan s t).toNat)))
    (hm : ∀ s t, s ≠ t → ∀ mon ∈ (Q s t).support,
      mon = Finsupp.single 0 (-C.cartan s t).toNat ∨ mon 0 < (-C.cartan s t).toNat)
    (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) • A.divClass k α h Q hQ0
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 :=
  A.sum_neg_one_pow_smul_divClass k α Q h C hQ0 hQs hu hm e i j hij lam mu hw

end Serre

section SerreStandardDatum

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)

variable [Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1)]

/-- In the 2-category of Khovanov and Lauda of a Cartan datum over a field, with their matrix
`Q` and all bubble parameters `1`, the quantum Serre relations hold among the classes of
`U.divClass`, with no hypothesis on the datum:
`∑_{l = 0}^{1 - a_ij} (-1)^l [E_{e i}^{(1 - a_ij - l)} E_{e j} E_{e i}^{(l)} 1_λ] = 0` for the
`E_i` (`e = 1`) and for the `F_i` (`e = -1`), for all `i ≠ j` and at every weight. -/
theorem U_divClass_standardDatum_serre (e : ℤˣ) (i j : I) (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + QuantumGroup.Udot.wtDiv α
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
      U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0 :=
  U.sum_neg_one_pow_smul_divClass k α (standardDatum k C) h (fun _ _ => 1) C hα
    (fun _ => if_pos rfl) Fact.out (fun s t => standardDatum_swap k C s t)
    (fun _ _ hst => isUnit_coeff_standardDatum k C hst)
    (fun _ _ hst mon hmon => standardDatum_support k C hst mon hmon) e i j hij lam mu hw

/-- In the 2-category of Khovanov and Lauda of a Cartan datum over a field, with their matrix
`Q` and all bubble parameters `1`, two colours `s ≠ t` with `a_st = -1`, as two neighbours of a
simply-laced diagram, satisfy the quantum Serre relation
`[E_s^{(2)} E_t 1_λ] - [E_s E_t E_s 1_λ] + [E_t E_s^{(2)} 1_λ] = 0` among the classes of
`U.divClass`, at every weight and with no power of the variable. -/
theorem U_divClass_standardDatum_serre_three {s t : I} (hst : s ≠ t)
    (h1 : C.cartan s t = -1) (lam mu : X)
    (h₁ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 2), (1, t, 1)] = mu)
    (h₂ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, 1), (1, t, 1), (1, s, 1)] = mu)
    (h₃ : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), t, 1), (1, s, 2)] = mu) :
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, s, 2), (1, t, 1)] lam mu h₁ -
        U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
          [(1, s, 1), (1, t, 1), (1, s, 1)] lam mu h₂ +
      U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl) Fact.out
        [(1, t, 1), (1, s, 2)] lam mu h₃ = 0 := by
  have e : (-C.cartan s t).toNat = 1 := by rw [h1]; rfl
  have hu := isUnit_coeff_standardDatum k C hst
  have hm := standardDatum_support k C hst
  rw [e] at hu hm
  exact U.divClass_serre k α (standardDatum k C) h (fun _ _ => 1) C hα (fun _ => if_pos rfl)
    Fact.out (fun s t => standardDatum_swap k C s t) hst h1 hu
    (fun m hm' => (hm m hm').imp id fun h0 => by omega) lam mu h₁ h₂ h₃

end SerreStandardDatum

section Commutation

variable (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (hunit : ∀ i j, i ≠ j →
    IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hα hQ c hQsymm hunit

/-- Lemma 4.14 of Rouquier for two colours: over a field the classes of the divided powers of
`E_i` and `F_j` commute for `i ≠ j`, with all exponents and with no factorial multiple. -/
theorem A_divClass_divPow_F_comp_divPow_E_of_ne (i j : I) (hij : i ≠ j) (m n : ℕ)
    (lam mu mu' nu : X)
    (hj : lam + QuantumGroup.Udot.wtDiv α [(-1, j, n)] = mu)
    (hi : mu + QuantumGroup.Udot.wtDiv α [(1, i, m)] = nu)
    (hi' : lam + QuantumGroup.Udot.wtDiv α [(1, i, m)] = mu')
    (hj' : mu' + QuantumGroup.Udot.wtDiv α [(-1, j, n)] = nu) :
    A.divClass k α h Q hQ0 [(-1, j, n)] lam mu hj ≫
        A.divClass k α h Q hQ0 [(1, i, m)] mu nu hi =
      A.divClass k α h Q hQ0 [(1, i, m)] lam mu' hi' ≫
        A.divClass k α h Q hQ0 [(-1, j, n)] mu' nu hj' := by
  have h1 : lam + QuantumGroup.Udot.wtDiv α ([(1, i, m)] ++ [(-1, j, n)]) = nu := by
    rw [← hi, ← hj]
    simp [QuantumGroup.Udot.wtDiv]
    abel
  have h2 : lam + QuantumGroup.Udot.wtDiv α ([(-1, j, n)] ++ [(1, i, m)]) = nu := by
    rw [← hj', ← hi']
    simp [QuantumGroup.Udot.wtDiv]
    abel
  rw [← A_divClass_append k α h Q hQ0 _ _ lam mu nu hj hi h1,
    ← A_divClass_append k α h Q hQ0 _ _ lam mu' nu hi' hj' h2]
  exact A.divClass_divPow_commute k α h Q C hα hQ0 hQ c hQsymm hunit i j hij m n lam nu h1 h2

/-- Lemma 4.14 of Rouquier for one colour, for all exponents and both orders (`e = 1` moves the
powers of `E_i` to the right, `e = -1` those of `F_i`): with `r = m - n + e ⟨h_i, λ⟩`,
`[E_{ei}^{(m)} E_{-ei}^{(n)} 1_λ] = ∑ a, choose r a [E_{-ei}^{(n-a)} E_{ei}^{(m-a)} 1_λ]`. -/
theorem A_divClass_divPow_comp_divPow_self (i : I) (e : ℤˣ) (m n : ℕ) (lam mu nu : X)
    (hn : lam + QuantumGroup.Udot.wtDiv α [(-e, i, n)] = mu)
    (hm : mu + QuantumGroup.Udot.wtDiv α [(e, i, m)] = nu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, m), (-e, i, n)] = nu) :
    A.divClass k α h Q hQ0 [(-e, i, n)] lam mu hn ≫
        A.divClass k α h Q hQ0 [(e, i, m)] mu nu hm =
      ∑ a : Fin (min m n + 1), Ring.choose ((m : ℤ) - n + (e : ℤ) * h i lam) (a : ℕ) •
        A.divClass k α h Q hQ0 [(-e, i, n - (a : ℕ)), (e, i, m - (a : ℕ))] lam nu
          (wtDiv_swap_sub α e i m n lam nu hw a) :=
  (A_divClass_append k α h Q hQ0 [(e, i, m)] [(-e, i, n)] lam mu nu hn hm hw).symm.trans
    (A.divClass_divPow_commutation k α h Q C hα hQ0 hQ c hQsymm hunit i e m n lam nu hw)

end Commutation

section CommutationStandardDatum

variable (k : Type w) [Field k]

/-- At the parameters of Khovanov and Lauda of any Cartan datum the hypotheses hold: the classes
of the divided powers of `E_i` and `F_j` commute for `i ≠ j`. -/
theorem A_divClass_standardDatum_divPow_commute (α : I → X) (h : I → X →+ ℤ)
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (i j : I)
    (hij : i ≠ j) (m n : ℕ) (lam mu : X)
    (h1 : lam + QuantumGroup.Udot.wtDiv α [(1, i, m), (-1, j, n)] = mu)
    (h2 : lam + QuantumGroup.Udot.wtDiv α [(-1, j, n), (1, i, m)] = mu) :
    A.divClass k α h (standardDatum k C) (fun _ => if_pos rfl)
        [(1, i, m), (-1, j, n)] lam mu h1 =
      A.divClass k α h (standardDatum k C) (fun _ => if_pos rfl)
        [(-1, j, n), (1, i, m)] lam mu h2 :=
  have : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
    ⟨isBubbleCompatible_standardDatum C k hα⟩
  A.divClass_divPow_commute k α h (standardDatum k C) C hα (fun _ => if_pos rfl)
    Fact.out (fun _ _ => 1)
    (fun i j => standardDatum_swap k C j i) (fun _ _ hij => isUnit_coeff_standardDatum k C hij)
    i j hij m n lam mu h1 h2

/-- For `sl₂` over a field, at the weight `2`:
`[E^{(2)} F^{(2)} 1_2] = [F^{(2)} E^{(2)} 1_2] + 2 [F E 1_2] + [1_2]`, with no factorial multiple;
the coefficients are the binomial coefficients of `r = 2 - 2 + 2`. -/
theorem A_divClass_sl2_E_two_F_two
    (h0 : (2 : ℤ) + QuantumGroup.Udot.wtDiv RankOne.root [(1, (), 2), (-1, (), 2)] = 2)
    (h1 : (2 : ℤ) + QuantumGroup.Udot.wtDiv RankOne.root [(-1, (), 2), (1, (), 2)] = 2)
    (h2 : (2 : ℤ) + QuantumGroup.Udot.wtDiv RankOne.root [(-1, (), 1), (1, (), 1)] = 2) :
    A.divClass k RankOne.root RankOne.coroot (standardDatum k sl2Datum) (fun _ => if_pos rfl)
        [(1, (), 2), (-1, (), 2)] 2 2 h0 =
      A.divClass k RankOne.root RankOne.coroot (standardDatum k sl2Datum) (fun _ => if_pos rfl)
          [(-1, (), 2), (1, (), 2)] 2 2 h1 +
        2 • A.divClass k RankOne.root RankOne.coroot (standardDatum k sl2Datum)
          (fun _ => if_pos rfl) [(-1, (), 1), (1, (), 1)] 2 2 h2 +
        𝟙 _ := by
  have : Fact (IsBubbleCompatible RankOne.root RankOne.coroot (standardDatum k sl2Datum)
      fun _ _ => 1) := ⟨isBubbleCompatible_standardDatum sl2Datum k fun _ _ => rfl⟩
  rw [A.divClass_divPow_commutation k RankOne.root RankOne.coroot (standardDatum k sl2Datum)
    sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
    Fact.out (fun _ _ => 1)
    (fun i j => standardDatum_swap k sl2Datum j i)
    (fun _ _ hij => isUnit_coeff_standardDatum k sl2Datum hij) () 1 2 2 2 2 h0]
  have hr : (((2 : ℕ) : ℤ) - (2 : ℕ) + ((1 : ℤˣ) : ℤ) * RankOne.coroot () (2 : ℤ)) =
      ((2 : ℕ) : ℤ) := by
    simp [RankOne.coroot]
  simp only [hr, Ring.choose_natCast]
  refine (Fin.sum_univ_three (M := _) _).trans ?_
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, one_smul]
  have e : A.divClass k RankOne.root RankOne.coroot (standardDatum k sl2Datum)
      (fun _ => if_pos rfl) [(-1, (), 0), (1, (), 0)] 2 2
        (by simp [QuantumGroup.Udot.wtDiv]) = 𝟙 _ :=
    (A_divClass_eq_classOf k RankOne.root RankOne.coroot (standardDatum k sl2Datum)
      (fun _ => if_pos rfl) [(-1, (), 0), (1, (), 0)] (by simp) 2 2 _).trans
      (SplitGrothendieck.classOf_id _)
  rw [e]
  rfl

end CommutationStandardDatum

section RankOneThree

open RankOne

variable (k : Type w) [Field k]

/-- In Rouquier's 2-category of `sl₂` over a field with its grading (one index, weights `ℤ`,
simple root `2`, simple coroot the identity, `d = 1`, `Q = 0`), the grading shift of the second
divided power `E^{(2)} 1_{-2}` of `A.gradedDivClass` is forced by the relation of the quantum
divided powers: `(T + T⁻¹) T ^ t [E^{(2)} 1_{-2}] = [E 1_0] [E 1_{-2}]` holds only for `t = 0`.
In particular it fails for `t = -2`, that is for the image of `b_2` with the opposite grading
shift. The three-dimensional representation of `sl₂` tells the shifts of `E E 1_{-2}` apart. -/
theorem A_gradedDivClass_sl2_two_shift_iff (t : ℤ) :
    letI := A.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      sl2Datum (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        ((LaurentPolynomial.T t : LaurentPolynomial ℤ) •
          A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
            (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 2)] (-2) 2
            (by simp [QuantumGroup.Udot.wtDiv])) =
      A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          sl2Datum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-2) 0
          (by simp [QuantumGroup.Udot.wtDiv]) ≫
        A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          sl2Datum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] 0 2
          (by simp [QuantumGroup.Udot.wtDiv]) ↔ t = 0 := by
  let _ := A.grading k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hw1 : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 1)] = -2 + root () := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw2 : (-2 : ℤ) + root () + QuantumGroup.Udot.wtDiv root [(1, (), 1)] =
      -2 + root () + root () := by
    simp [QuantumGroup.Udot.wtDiv]
  have hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [(1, (), 2)] = -2 + root () + root () := by
    simp [QuantumGroup.Udot.wtDiv, root]
  have key := A_gradedDivClass_E_comp_E k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl)
    (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-2) hw1 hw2 hw
  have hEE : A.gradedDivClass k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl)
        (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-2)
        (-2 + root ()) hw1 ≫
      A.gradedDivClass k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-2 + root ())
        (-2 + root () + root ()) hw2 =
      SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
          A.E k root coroot (fun _ _ => 0) () 0 2 rfl) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) := by
    rw [A_gradedDivClass_E k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-2) hw1,
      A_gradedDivClass_E k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-2 + root ()) hw2,
      SplitGrothendieck.classOf_comp]
    rfl
  constructor
  · intro h0
    refine classOfShiftedIdem_E_E_shift_injective k sl2Datum (fun _ _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) t ?_
    have h1 : SplitGrothendieck.classOfShiftedIdem
          (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
            A.E k root coroot (fun _ _ => 0) () 0 2 rfl) t (𝟙 _)
          (Category.id_comp _) (Grading.id_mem _) =
        (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
          SplitGrothendieck.classOfShiftedIdem
            (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
              A.E k root coroot (fun _ _ => 0) () 0 2 rfl) 0 (𝟙 _)
            (Category.id_comp _) (Grading.id_mem _) :=
      ((SplitGrothendieck.T_smul_classOfShiftedIdem _ 0 t _ _ _).trans
        (SplitGrothendieck.classOfShiftedIdem_congr _ (zero_add t) rfl _ _ _ _)).symm
    refine h1.trans ((congrArg (fun x => (LaurentPolynomial.T t : LaurentPolynomial ℤ) • x)
      (hEE.symm.trans key)).trans (Eq.trans ?_ (h0.trans hEE)))
    beta_reduce
    rw [smul_smul, mul_comm, mul_smul]
    rfl
  · rintro rfl
    rw [LaurentPolynomial.T_zero, one_smul]
    exact key.symm

end RankOneThree

section RankOneThreeU

open RankOne

variable (k : Type w) [Field k]

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field (one index, weights `ℤ`,
simple root `2`, simple coroot the identity, `d = 1`, their matrix `Q`, bubble parameter `1`),
the grading shift of the second divided power `E^{(2)} 1_{-2}` of `U.divClass` is forced by the
relation of the quantum divided powers: `(T + T⁻¹) T ^ t [E^{(2)} 1_{-2}] = [E 1_0] [E 1_{-2}]`
holds only for `t = 0`. The three-dimensional representation of `sl₂` tells the shifts of
`E E 1_{-2}` apart. -/
theorem U_divClass_sl2_two_shift_iff (t : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        ((LaurentPolynomial.T t : LaurentPolynomial ℤ) •
          U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
            (fun _ => if_pos rfl) Fact.out [(1, (), 2)] (-2) 2
            (by simp [QuantumGroup.Udot.wtDiv])) =
      U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (-2) 0
          (by simp [QuantumGroup.Udot.wtDiv]) ≫
        U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1)] 0 2
          (by simp [QuantumGroup.Udot.wtDiv]) ↔ t = 0 := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  have hw1 : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = 0 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  have hw2 : (0 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = 2 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  have hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = 2 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  constructor
  · intro h0
    have h1 := U_add_eq_of_classOfShiftedIdem_comp_eq k sl2Datum (fun _ _ => rfl)
      (standardDatum k sl2Datum) (fun _ => if_pos rfl) Fact.out
      (divShift sl2Datum [((1 : ℤˣ), (), 2)] + t) (divShift sl2Datum [((1 : ℤˣ), (), 1)])
      (divShift sl2Datum [((1 : ℤˣ), (), 1)]) hw1 hw2 hw
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw1)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw1)
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw2)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw2)
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw)
      (by
        rw [← SplitGrothendieck.T_smul_classOfShiftedIdem]
        exact h0.symm)
    simp [divShift, sl2Datum] at h1
    omega
  · rintro rfl
    rw [LaurentPolynomial.T_zero, one_smul]
    exact (U_divClass_sl2_E_comp_E k (-2)).symm

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, the grading shift of the
second divided power `E^{(2)} 1_{-2}` of `U.divPowObj` is forced by the decomposition of
`E E 1_{-2}`: the 1-morphism `E E 1_{-2}` is isomorphic to
`E^{(2)} 1_{-2} {t + 1} ⊕ E^{(2)} 1_{-2} {t - 1}` only for `t = 0`. -/
theorem U_divObj_sl2_E_E_iso_shift_iff (t : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1), (1, (), 1)] (-2) 2
        (by simp [QuantumGroup.Udot.wtDiv]) 0 ≅
      U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 2)] (-2) 2
          (by simp [QuantumGroup.Udot.wtDiv]) (t + 1) ⊞
        U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 2)] (-2) 2
          (by simp [QuantumGroup.Udot.wtDiv]) (t - 1)) ↔ t = 0 := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  have hw' : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1), (1, (), 1)] = 2 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  have hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 2)] = 2 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  constructor
  · intro h0
    obtain ⟨iso⟩ := h0
    have h1 := classOfShiftedIdem_eq_add_of_karOfIdem_iso _ _ _
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw')
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw')
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw)
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw) iso
    have h2 := U_add_eq_of_classOfShiftedIdem_eq_add k sl2Datum (fun _ _ => rfl)
      (standardDatum k sl2Datum) (fun _ => if_pos rfl) Fact.out
      (divShift sl2Datum [((1 : ℤˣ), (), 2)] + t)
      (divShift sl2Datum [((1 : ℤˣ), (), 1), (1, (), 1)] + 0) hw' hw
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw')
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw')
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw)
      (h1.trans (congrArg₂ (· + ·)
        (SplitGrothendieck.classOfShiftedIdem_congr
          (U.word k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw)
          (by simp [sl2Datum]; ring) rfl _ _ _ _)
        (SplitGrothendieck.classOfShiftedIdem_congr
          (U.word k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) [(1, (), 2)] (-2) 2 hw)
          (by simp [sl2Datum]; ring) rfl _ _ _ _)))
    simp [divShift, sl2Datum] at h2
    omega
  · rintro rfl
    exact U_divObj_sl2_E_E_iso k (-2)

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, the class of the one-letter
sequence `(+, 1)` of `U.divClass` is the class of the generating 1-morphism `E 1_{-2}` with no
grading shift, and with no other one: `T ^ t [E 1_{-2}]` is the class of `E 1_{-2}` only for
`t = 0`. -/
theorem U_divClass_sl2_E_shift_iff (t : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
        U.divClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
          (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (-2) 0
          (by simp [QuantumGroup.Udot.wtDiv]) =
      SplitGrothendieck.classOf (Shifted.Hom.mk
        (U.E k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) () (-2) 0 rfl) 0 :
        Shifted.Hom (Shifted.mk (U.obj k (fun _ : Unit => (2 : ℤ))
            (fun _ => AddMonoidHom.id ℤ) (standardDatum k sl2Datum) (fun _ _ => 1) (-2)))
          (Shifted.mk (U.obj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (standardDatum k sl2Datum) (fun _ _ => 1) 0))) ↔ t = 0 := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  have hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = 0 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  constructor
  · intro h0
    have h1 := U_eq_zero_of_classOfShiftedIdem_eq_classOf k sl2Datum (fun _ _ => rfl)
      (standardDatum k sl2Datum) (fun _ => if_pos rfl) Fact.out
      (divShift sl2Datum [((1 : ℤˣ), (), 1)] + t) hw rfl
      (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw)
      (U.divIdem_mem_deg k root coroot _ _ sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
        Fact.out _ _ _ hw)
      (by
        rw [← SplitGrothendieck.T_smul_classOfShiftedIdem]
        exact h0)
    simpa [divShift] using h1
  · rintro rfl
    rw [LaurentPolynomial.T_zero, one_smul]
    exact U_divClass_E k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
      (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out () (-2) hw

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a field, the object `E 1_{-2} {t}`
of `U.divPowObj` is isomorphic to the generating 1-morphism `E 1_{-2}` without grading shift only
for `t = 0`. -/
theorem U_divObj_sl2_E_iso_iff (t : ℤ) :
    letI := U.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl)
      Fact.out
    Nonempty (U.divPowObj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum (fun _ _ => rfl)
        (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (-2) 0
        (by simp [QuantumGroup.Udot.wtDiv]) t ≅
      karOfIdem (B := Shifted (U k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1)))
        (a := Shifted.mk (U.obj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) (-2)))
        (b := Shifted.mk (U.obj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) 0))
        (Shifted.Hom.mk (U.E k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          (standardDatum k sl2Datum) (fun _ _ => 1) () (-2) 0 rfl) 0) (𝟙 _)
        (Category.id_comp _)) ↔ t = 0 := by
  let _ := U.grading k root coroot (standardDatum k sl2Datum) (fun _ _ => 1) sl2Datum
    (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out
  have hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = 0 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  constructor
  · intro h0
    have h1 := U_eq_zero_of_nonempty_iso k sl2Datum (fun _ _ => rfl)
      (standardDatum k sl2Datum) (fun _ => if_pos rfl) Fact.out
      (divShift sl2Datum [((1 : ℤˣ), (), 1)] + t) hw _
      (Subtype.ext (U.divIdem_comp_self k root coroot _ _ (fun _ => if_pos rfl) _ _ _ hw)) h0
    simpa [divShift] using h1
  · rintro rfl
    exact U_divObj_iso_of_le_one k root coroot (standardDatum k sl2Datum) (fun _ _ => 1)
      sl2Datum (fun _ _ => rfl) (fun _ => if_pos rfl) Fact.out [(1, (), 1)] (by simp) (-2) 0 hw

/-- In Rouquier's 2-category of `sl₂` over a field with its grading (`Q = 0`), the class of
the one-letter sequence `(+, 1)` of `A.gradedDivClass` is the class of the generating
1-morphism `E 1_{-2}` with no grading shift, and with no other one: `T ^ t [E 1_{-2}]` is the
class of `E 1_{-2}` only for `t = 0`. -/
theorem A_gradedDivClass_sl2_E_shift_iff (t : ℤ) :
    letI := A.grading k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      sl2Datum (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
        A.gradedDivClass k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          sl2Datum (fun _ _ => rfl) (fun _ => rfl)
          (fun i j hij => absurd (Subsingleton.elim i j) hij) [(1, (), 1)] (-2) 0
          (by simp [QuantumGroup.Udot.wtDiv]) =
      SplitGrothendieck.classOf (Shifted.Hom.mk
        (A.E k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-2) 0
          rfl) 0 :
        Shifted.Hom (Shifted.mk (A.obj k (fun _ : Unit => (2 : ℤ))
            (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (-2)))
          (Shifted.mk (A.obj k (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            (fun _ _ => 0) 0))) ↔ t = 0 := by
  let _ := A.grading k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hw : (-2 : ℤ) + QuantumGroup.Udot.wtDiv root [((1 : ℤˣ), (), 1)] = 0 := by
    simp [QuantumGroup.Udot.wtDiv, root]
  constructor
  · intro h0
    have h1 := A_eq_zero_of_classOfShiftedIdem_eq_classOf k sl2Datum (fun _ _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (divShift sl2Datum [((1 : ℤˣ), (), 1)] + t) hw rfl
      (A.divIdem_comp_self k root coroot _ (fun _ => rfl) _ _ _ hw)
      (A.divIdem_mem_deg k root coroot _ sl2Datum (fun _ _ => rfl) (fun _ => rfl)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) _ _ _ hw)
      (by
        rw [← SplitGrothendieck.T_smul_classOfShiftedIdem]
        exact h0)
    simpa [divShift] using h1
  · rintro rfl
    rw [LaurentPolynomial.T_zero, one_smul]
    exact A_gradedDivClass_E k root coroot (fun _ _ => 0) sl2Datum (fun _ _ => rfl)
      (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) () (-2) hw

end RankOneThreeU

end KacMoody.DividedPower
