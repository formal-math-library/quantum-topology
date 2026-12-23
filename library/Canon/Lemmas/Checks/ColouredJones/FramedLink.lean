import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.FramedNormalized
import Canon.Lemmas.Knot.Transverse.ClosedBraidSums

/-!
# The coloured Jones polynomials as invariants of framed links

The quantum trace of a braid word is the coloured Jones polynomial of the closure of the braid with
the framing of its plane (Garoufalidis and Lê, Section 3.1).  So it depends only on this framed
link, and a change of the framing multiplies it by a power of the variable (Chmutov, Duzhin and
Mostovoy, 11.2.3).  This file proves both for framed links in the 3-sphere, whose framings are
integers.

* `framed_eq_T_mul_framed`: the polynomials of one link with two framings.
* `framed_eq_T_mul_unnormalized_of_knot`: the polynomials of a framed knot and of the knot.
* `framedNormalized_eq_normalized`: for a knot with the framing `0` the quotient by `[N]` is the
  normalised polynomial of the knot.
-/

open Braid ColoredJones LaurentPolynomial
open scoped Manifold

namespace Checks.ColouredJones

section Link

variable {n n' m : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m → ReshetikhinTuraev.Component w'}

/-- The exponent sum of a braid word is the sum of the framings of its framed closure and of the
linking numbers of its components. -/
theorem wordExponent_eq_sum_linkingMatrix (h : IsFramedClosure w L e) :
    wordExponent w = ∑ a, ∑ b, L.toLink.linkingMatrix L.framing a b := by
  simp only [h.linkingMatrix_apply]
  obtain ⟨f, L₀, hf, -, he, -⟩ := h
  simp only [he, hf.sum_linkingMatrix_eq_exponentSum, wordExponent_eq_exponentSum]

/-- The exponent sums of two braid words whose framed closures have isotopic links differ by the
difference of the framings. -/
theorem wordExponent_eq_add_sum_sub (h : IsFramedClosure w L e) (h' : IsFramedClosure w' L' e')
    (hL : L.toLink.IsotopicB L'.toLink) :
    wordExponent w' = wordExponent w + ∑ c, (L'.framing c - L.framing c) := by
  rw [wordExponent_eq_sum_linkingMatrix h, wordExponent_eq_sum_linkingMatrix h',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨-, L₀, -, hL₀, -⟩ := h'
  have hab : ∀ b, L'.toLink.linkingMatrix L'.framing a b =
      L.toLink.linkingMatrix L.framing a b + if a = b then L'.framing a - L.framing a else 0 := by
    intro b
    simp only [Knot.Link.linkingMatrix, Matrix.of_apply,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL₀,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere (hL.trans hL₀)]
    split_ifs <;> ring
  simp only [hab, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Two braid words whose framed closures have isotopic links have the same unframed coloured Jones
polynomials. -/
theorem unnormalized_eq_of_isFramedClosure (h : IsFramedClosure w L e)
    (h' : IsFramedClosure w' L' e') (hL : L.toLink.IsotopicB L'.toLink) (N : ℕ) :
    unnormalized N n w = unnormalized N n' w' := by
  obtain ⟨f, L₀, hf, hL₀, -⟩ := h
  obtain ⟨f', L₀', hf', hL₀', -⟩ := h'
  cases m with
  | zero =>
    obtain rfl : n = 0 := by
      by_contra hn
      exact (hf.1 ⟨0, Nat.pos_of_ne_zero hn⟩).exists.choose.elim0
    obtain rfl : n' = 0 := by
      by_contra hn
      exact (hf'.1 ⟨0, Nat.pos_of_ne_zero hn⟩).exists.choose.elim0
    have hw : ∀ u : List (Fin (0 - 1) × Bool), u = [] := fun u => by
      cases u with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    rw [hw w, hw w']
  | succ m =>
    have hc := ClosedBraid.isClosure_of_isClosedBraid ⟨f, hf⟩
    have hc' := ClosedBraid.isClosure_of_isClosedBraid ⟨f', hf'⟩
    exact unnormalized_eq_of_markovEquiv N w w'
      (markovEquiv_of_equivalent_closures (one_le_of_isClosure hc) (one_le_of_isClosure hc') hc hc'
        (Knot.Link.isotopic_of_isotopic_toSphere
          ((hL₀.symm.trans hL).trans hL₀')).equivalent)

/-- **The polynomial of a framed link.**  Let the braid words `w` and `w'` present one link of the
3-sphere with two framings.  Their quantum traces for the colour `N` differ by the factor
`T ^ (-(N ^ 2 - 1) * d)`, where `d` is the sum of the differences of the framings; in particular
words that present the same framed link have the same quantum trace. -/
theorem framed_eq_T_mul_framed (h : IsFramedClosure w L e) (h' : IsFramedClosure w' L' e')
    (hL : L.toLink.IsotopicB L'.toLink) (N : ℕ) :
    framed N n' w' =
      T (-(((N : ℤ) ^ 2 - 1) * ∑ c, (L'.framing c - L.framing c))) * framed N n w := by
  rw [framed_eq_T_mul_unnormalized, framed_eq_T_mul_unnormalized,
    unnormalized_eq_of_isFramedClosure h h' hL, wordExponent_eq_add_sum_sub h h' hL, ← mul_assoc,
    ← T_add]
  congr 2
  ring

end Link

section Knot

variable {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {e : Fin 1 → ReshetikhinTuraev.Component w}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The exponent sum of a braid word whose framed closure is a knot is the framing of the knot. -/
theorem wordExponent_eq_framing (h : IsFramedClosure w K e) : wordExponent w = K.framing 0 := by
  rw [wordExponent_eq_sum_linkingMatrix h]
  simp [Knot.Link.linkingMatrix]

/-- **The framed and the unframed polynomial of a knot.**  Let the braid word `w` present the knot
`K` with its framing, and let `w'` be any braid word that presents the knot without the framing.
The polynomial of the framed knot is `T ^ (-(N ^ 2 - 1) * K.framing 0)` times the unframed
polynomial `ColoredJones.unnormalized N n' w'`. -/
theorem framed_eq_T_mul_unnormalized_of_knot (h : IsFramedClosure w K e)
    (h' : IsClosure (BraidGroup.mk n' (FreeGroup.mk w')) K₀) (hK : K₀.toSphere.IsotopicB K.toLink)
    (N : ℕ) :
    framed N n w = T (-(((N : ℤ) ^ 2 - 1) * K.framing 0)) * unnormalized N n' w' := by
  obtain ⟨f, L₀, hf, hL₀, -⟩ := id h
  have hc := ClosedBraid.isClosure_of_isClosedBraid ⟨f, hf⟩
  rw [framed_eq_T_mul_unnormalized, wordExponent_eq_framing h,
    unnormalized_eq_of_markovEquiv N w w'
      (markovEquiv_of_equivalent_closures (one_le_of_isClosure hc) (one_le_of_isClosure h') hc h'
        (Knot.Link.isotopic_of_isotopic_toSphere (hL₀.symm.trans hK.symm)).equivalent)]

/-- **A knot with the framing `0`.**  If the braid word `w` presents the knot `K` with the framing
`0`, then its polynomial divided by `[N]` is the normalised polynomial of every braid word that
presents the knot. -/
theorem framedNormalized_eq_normalized (h : IsFramedClosure w K e) (h0 : K.framing 0 = 0)
    (h' : IsClosure (BraidGroup.mk n' (FreeGroup.mk w')) K₀) (hK : K₀.toSphere.IsotopicB K.toLink)
    (N : ℕ) : framedNormalized N n w = normalized N n' w' := by
  obtain ⟨f, L₀, hf, hL₀, -⟩ := id h
  have hc := ClosedBraid.isClosure_of_isClosedBraid ⟨f, hf⟩
  rw [framedNormalized_eq_T_mul_normalized, wordExponent_eq_framing h, h0, mul_zero, neg_zero,
    T_zero, one_mul]
  exact normalized_eq_normalized_of_isClosure hc h'
    (Knot.Link.isotopic_of_isotopic_toSphere (hL₀.symm.trans hK.symm)).equivalent N

end Knot

end Checks.ColouredJones
