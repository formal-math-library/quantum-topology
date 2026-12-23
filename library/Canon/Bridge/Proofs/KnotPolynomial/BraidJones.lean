/-
The coloured Jones polynomial of a braid word and of the diagram of its closure.
-/
import Canon.Bridge.Proofs.KnotPolynomial.BraidWeights
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Braid.Basic
import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Normalisation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleBraiding

/-!
# The coloured Jones polynomials of braid words and of diagrams

The other part of the library reads coloured Jones polynomials from the brackets of the cables of a diagram.
For the diagram of the closure of a braid word this is the polynomial of the word in the variable
`A = T⁻¹`.

## Main results

* `ColoredJones.coloredBracket_closureDiagram`: the coloured bracket of an ascending closed
  braid, of any number of components.
* `ColoredJones.coloredJones_closureDiagram_link`: its coloured Jones polynomial, with the sign
  of a link.
* `ColoredJones.coloredJones_closureDiagram`: for a word closing to a knot the polynomial is
  `ColoredJones.unnormalized` with `T` inverted.
* `ColoredJones.coloredJones_closureDiagram_eq_wordFunction`: for all integral colours it is
  `ColoredJones.wordFunction`.
* `ColoredJones.reducedColoredJones_closureDiagram`: the reduced polynomial is the normalised
  one.
-/

noncomputable section

open LaurentPolynomial

namespace ColoredJones

open Canon.QHolonomicity (bracketUnit)

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The exponent sum of a word is the writhe of the diagram of its closure. -/
theorem writhe_closureDiagram_eq_wordExponent :
    (Canon.BraidWord.closureDiagram w).writhe = wordExponent w := by
  rw [Canon.BraidWord.writhe_closureDiagram]
  induction w with
  | nil => simp [wordExponent]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b <;> simp [wordExponent] at ih ⊢ <;> rw [ih]

/-- A sign as a power of `-1` in the rational functions. -/
theorem intLaurentToRatFunc_negOnePow (z : ℤ) :
    Canon.intLaurentToRatFunc (C (z.negOnePow : ℤ)) =
      (((-1 : (RatFunc ℚ)ˣ) ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [eq_intCast, map_intCast]
  rcases Int.even_or_odd z with h | h
  · rw [Int.negOnePow_even _ h, Even.neg_one_zpow h]
    simp
  · rw [Int.negOnePow_odd _ h, Odd.neg_one_zpow h]
    simp

/-- The coloured bracket of an ascending closed braid that moves every position is the framed
polynomial of the word with `T` inverted, up to the sign of the turnings. -/
theorem coloredBracket_closureDiagram (hm : 0 < m) (hw : ∀ p, Canon.BraidWord.IsTouched w p)
    (hasc : Canon.BraidWord.IsAscending w) (n : ℕ) :
    ((Canon.BraidWord.closureDiagram w).coloredBracket fun _ => (n : ℤ) - 1) =
      C ((((n : ℤ) - 1) * m).negOnePow : ℤ) * invert (framed n m w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  apply Canon.QHolonomicity.intLaurentToRatFunc_injective
  have hnet := Canon.QHolonomicity.intLaurentToRatFunc_coloredBracket
    (Canon.BraidWord.closureDiagram w) (Canon.MelvinMorton.axisTurning w)
    (Canon.MelvinMorton.kauffmanBracket_cable_closureDiagram hw hm hasc) fun _ => n
  have hc := Canon.QHolonomicity.network_const (D := Canon.BraidWord.closureDiagram w)
    (A := bracketUnit) (s := Canon.MelvinMorton.axisTurning w)
    (Canon.QHolonomicity.WeightModule.irreducible bracketUnit n)
  replace hnet := hnet.trans hc
  have hfree : (Canon.BraidWord.closureDiagram w).numFreeCircles = 0 := by
    show (Finset.univ.filter fun p => ∀ c, ¬ Canon.BraidWord.Touches w c p).card = 0
    exact Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun p _ hp => (hw p).elim hp
  rw [hfree, pow_zero, mul_one] at hnet
  have htrace : _ = _ := (congrArg
    ((Canon.BraidWord.closureDiagram w).stateWeightSum
      (Canon.MelvinMorton.irreducibleWeight bracketUnit n))
    (Canon.MelvinMorton.axisWeight_closingWeight bracketUnit w n)).symm.trans
    ((Canon.MelvinMorton.stateWeightSum_closureDiagram w hw _ _).trans
      (sum_closingWeight_wordMatrix w))
  replace hnet := hnet.trans htrace
  rw [toA_apply] at hnet
  rw [map_mul, intLaurentToRatFunc_negOnePow]
  exact hnet

/-- The coloured bracket of the closure of the word without letters. -/
theorem coloredBracket_closureDiagram_nil (n : ℕ) :
    ((Canon.BraidWord.closureDiagram ([] : Canon.BraidWord m)).coloredBracket
        fun _ => (n : ℤ) - 1) =
      C ((((n : ℤ) - 1) * m).negOnePow : ℤ) * invert (framed n m []) := by
  apply Canon.QHolonomicity.intLaurentToRatFunc_injective
  rw [map_mul, intLaurentToRatFunc_negOnePow, ← toA_apply, ← sum_closingWeight_wordMatrix,
    Canon.LinkDiagram.coloredBracket_of_numCrossings_eq_zero _ rfl]
  simp only [Canon.MelvinMorton.wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply_eq,
    mul_one]
  rw [← Fintype.sum_pow (fun a => Canon.MelvinMorton.closingWeight bracketUnit n a) m,
    Finset.prod_const, Finset.card_univ, map_pow]
  have hcard : Fintype.card (Canon.BraidWord.closureDiagram ([] : Canon.BraidWord m)).Component =
      m := by
    have : IsEmpty (Fin (Canon.BraidWord.closureDiagram ([] : Canon.BraidWord m)).numCrossings) :=
      Fin.isEmpty
    have hnone : IsEmpty {x // x ∈ Finset.univ.image
        (Canon.BraidWord.closureDiagram ([] : Canon.BraidWord m)).componentSlots} :=
      ⟨fun x => by obtain ⟨v, -, -⟩ := Finset.mem_image.1 x.2; exact isEmptyElim v.1⟩
    rw [Fintype.card_sum, Fintype.card_eq_zero, zero_add, Fintype.card_fin]
    show (Finset.univ.filter fun p => ∀ c, ¬ Canon.BraidWord.Touches ([] : Canon.BraidWord m) c p
      ).card = m
    rw [Finset.filter_true_of_mem fun p _ c => Fin.elim0 c, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  congr 1
  have hsum : ∑ a : Fin n, Canon.MelvinMorton.closingWeight bracketUnit n a =
      Canon.qInt (-bracketUnit ^ 2) n := by
    rw [← Canon.QHolonomicity.circleTrace_irreducible bracketUnit n]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
    simp only [Canon.MelvinMorton.closingWeight, Canon.QHolonomicity.WeightModule.irreducible,
      Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  rw [hsum]
  rcases n with _ | k
  · simp [Canon.qInt, Canon.qNat, Polynomial.Chebyshev.S_neg_one]
  · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
      ← Canon.chebyshevS_eval_eq_qInt, Polynomial.hom_eval₂,
      Canon.QHolonomicity.circleValue_eq_laurentVariable, map_sub, map_neg, map_pow, map_pow,
      ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
    congr 1
    rw [← Canon.QHolonomicity.map_laurentVariable]
    simp [Units.coe_map, inv_pow, sub_eq_add_neg]

/-- The coloured Jones polynomial of a closed braid whose coloured bracket is the framed
polynomial with the sign of the turnings. -/
theorem coloredJones_of_coloredBracket {n : ℕ}
    (h : ((Canon.BraidWord.closureDiagram w).coloredBracket fun _ => (n : ℤ) - 1) =
      C ((((n : ℤ) - 1) * m).negOnePow : ℤ) * invert (framed n m w)) :
    (Canon.BraidWord.closureDiagram w).coloredJones n =
      C ((((n : ℤ) - 1) * (1 + wordExponent w + m)).negOnePow : ℤ) *
        invert (unnormalized n m w) := by
  rw [Canon.LinkDiagram.coloredJones, h, writhe_closureDiagram_eq_wordExponent, unnormalized,
    map_mul, invert_T, mul_add ((n : ℤ) - 1) (1 + wordExponent w) (m : ℤ), Int.negOnePow_add,
    Units.val_mul, map_mul]
  ring

/-- The coloured Jones polynomial of an ascending closed braid of any number of components that
moves every position. -/
theorem coloredJones_closureDiagram_link (hm : 0 < m)
    (hw : ∀ p, Canon.BraidWord.IsTouched w p) (hasc : Canon.BraidWord.IsAscending w) (n : ℕ) :
    (Canon.BraidWord.closureDiagram w).coloredJones n =
      C ((((n : ℤ) - 1) * (1 + wordExponent w + m)).negOnePow : ℤ) *
        invert (unnormalized n m w) :=
  coloredJones_of_coloredBracket w (coloredBracket_closureDiagram w hm hw hasc n)

/-- Rotations and exchanges of distant letters keep the polynomial of a word. -/
theorem unnormalized_eq_of_rotationEquiv {w w' : List (Fin (m - 1) × Bool)}
    (h : Canon.BraidWord.RotationEquiv w w') (n : ℕ) :
    unnormalized n m w = unnormalized n m w' := by
  induction h with
  | refl => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | append_comm a b =>
    refine unnormalized_eq_of_markovEquiv n _ _ ?_
    have e : ∀ u v : List (Fin (m - 1) × Bool), Braid.BraidGroup.mk m (FreeGroup.mk (u ++ v)) =
        Braid.BraidGroup.mk m (FreeGroup.mk u) * Braid.BraidGroup.mk m (FreeGroup.mk v) :=
      fun u v => by rw [← map_mul, FreeGroup.mul_mk]
    rw [e, e]
    have h := Braid.MarkovEquiv.conj (Braid.BraidGroup.mk m (FreeGroup.mk a))
      (Braid.BraidGroup.mk m (FreeGroup.mk a) * Braid.BraidGroup.mk m (FreeGroup.mk b))
    rwa [inv_mul_cancel_left] at h
  | @comm_cons x y h w =>
    refine unnormalized_congr n m ?_
    have e : ∀ (z : Fin (m - 1) × Bool) (v : List (Fin (m - 1) × Bool)),
        Braid.BraidGroup.mk m (FreeGroup.mk (z :: v)) =
          Braid.BraidGroup.mk m (FreeGroup.mk [z]) * Braid.BraidGroup.mk m (FreeGroup.mk v) :=
      fun z v => by rw [← map_mul, FreeGroup.mul_mk]; rfl
    have hσ : Commute (Braid.BraidGroup.σ x.1) (Braid.BraidGroup.σ y.1) :=
      h.elim Braid.BraidGroup.σ_comm Braid.BraidGroup.σ_comm'
    have hz : ∀ z : Fin (m - 1) × Bool, Braid.BraidGroup.mk m (FreeGroup.mk [z]) =
        cond z.2 (Braid.BraidGroup.σ z.1) (Braid.BraidGroup.σ z.1)⁻¹ := by
      rintro ⟨i, _ | _⟩
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
          Braid.BraidGroup.mk_of]
        rfl
      · exact Braid.BraidGroup.mk_of i
    have hc : Commute (Braid.BraidGroup.mk m (FreeGroup.mk [x]))
        (Braid.BraidGroup.mk m (FreeGroup.mk [y])) := by
      rw [hz, hz]
      cases x.2 <;> cases y.2 <;> simp [hσ]
    rw [e x (y :: w), e y w, e y (x :: w), e x w, ← mul_assoc, ← mul_assoc, hc.eq]

/-- A word whose closure is a knot has a strand. -/
theorem pos_of_isKnotDiagram (hK : (Canon.BraidWord.closureDiagram w).IsKnotDiagram) : 0 < m := by
  have h : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w)))) = 1 := by
    rw [← Canon.BraidWord.numComponents_closureDiagram]
    exact hK
  obtain ⟨-, ⟨q⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  induction q using Quotient.ind with
  | _ p => exact p.pos

/-- For a word whose closure is a knot the coloured Jones polynomial of the diagram is the
polynomial of the word with `T` inverted. -/
theorem coloredJones_closureDiagram (hK : (Canon.BraidWord.closureDiagram w).IsKnotDiagram)
    (n : ℕ) :
    (Canon.BraidWord.closureDiagram w).coloredJones n = invert (unnormalized n m w) := by
  have hm : 0 < m := pos_of_isKnotDiagram w hK
  have hsign : ∀ v : List (Fin (m - 1) × Bool),
      (Canon.BraidWord.closureDiagram v).IsKnotDiagram →
        ((((n : ℤ) - 1) * (1 + wordExponent v + m)).negOnePow : ℤ) = 1 := by
    intro v hv
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have he := Canon.MelvinMorton.even_writhe_sub hv
    rw [writhe_closureDiagram_eq_wordExponent] at he
    rw [Int.negOnePow_even, Units.val_one]
    refine Even.mul_left ?_ _
    rw [show 1 + wordExponent v + ((k + 1 : ℕ) : ℤ) = wordExponent v + -(k : ℤ) + 2 * (k + 1) by
      push_cast; ring]
    exact he.add (even_two_mul _)
  rcases le_or_gt 2 m with h2 | h1
  · obtain ⟨v, hasc, hrot⟩ := Canon.BraidWord.exists_isAscending_rotationEquiv w hK
    have hiso := hrot.closureIso
    have hKv : (Canon.BraidWord.closureDiagram v).IsKnotDiagram :=
      (Canon.UnorientedDiagram.IsIso.numComponents_eq
        (Canon.LinkDiagram.IsIso.toUnoriented hiso)).symm.trans hK
    rw [hiso.coloredJones_eq, coloredJones_closureDiagram_link v hm
      (Canon.MelvinMorton.isTouched_of_isKnotDiagram h2 hKv) hasc, hsign v hKv, map_one, one_mul,
      unnormalized_eq_of_rotationEquiv hrot]
  · obtain rfl : m = 1 := by omega
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => Fin.elim0 x.1
    rw [coloredJones_of_coloredBracket _ (coloredBracket_closureDiagram_nil n), hsign [] hK,
      map_one, one_mul]

/-- For all integral colours the coloured Jones polynomial of a closed braid that is a knot is
the function of the word. -/
theorem coloredJones_closureDiagram_eq_wordFunction
    (hK : (Canon.BraidWord.closureDiagram w).IsKnotDiagram) :
    (Canon.BraidWord.closureDiagram w).coloredJones = wordFunction ℤ m w := by
  have hinv : ∀ p : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit p = invert p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T z a =>
      rw [map_mul, map_mul, eval₂_C, eval₂_T, invert_T, invert_C, eq_intCast, eq_intCast]
      congr 1
      rw [← Int.mul_neg_one z]
      obtain ⟨j, rfl | rfl⟩ := z.eq_nat_or_neg
      · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
      · rw [zpow_neg, zpow_natCast]
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, ← T_add, ← T_zero]
        congr 1
        ring
  have h0 : unnormalized 0 m w = 0 := by
    rw [unnormalized_of_ne_zero 0 (pos_of_isKnotDiagram w hK).ne']
    simp [QuantumGroup.qInt]
  funext z
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [wordFunction, Int.natAbs_natCast, hinv, coloredJones_closureDiagram w hK]
    rcases n with _ | k
    · simp [h0]
    · simp
  · rw [Canon.LinkDiagram.coloredJones_neg hK, wordFunction, Int.natAbs_neg, Int.natAbs_natCast,
      hinv, coloredJones_closureDiagram w hK]
    rcases n with _ | k
    · simp [h0]
    · rw [Int.sign_neg, Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero k)]
      simp

/-- The reduced coloured Jones polynomial of a closed braid that is a knot is the normalised
polynomial of the word with `T` inverted. -/
theorem reducedColoredJones_closureDiagram
    (hK : (Canon.BraidWord.closureDiagram w).IsKnotDiagram) {n : ℕ} (hn : n ≠ 0) :
    (Canon.BraidWord.closureDiagram w).reducedColoredJones n = toA (normalized n m w) := by
  have hm : m ≠ 0 := (pos_of_isKnotDiagram w hK).ne'
  have hq : Canon.intLaurentToRatFunc (Canon.bracketQInt n) =
      toA (QuantumGroup.qInt v (n : ℤ)) := by
    rw [toA_apply, invert_qInt, Canon.bracketQInt, QuantumGroup.otherQInt_eq]
    congr 2
    exact Units.ext rfl
  rw [Canon.LinkDiagram.reducedColoredJones, coloredJones_closureDiagram w hK, ← toA_apply,
    unnormalized_of_ne_zero n hm, map_mul, hq, mul_div_cancel_left₀]
  rw [← hq, Canon.MelvinMorton.intLaurentToRatFunc_bracketQInt]
  refine Canon.qInt_ne_zero _ ?_
  rw [← Units.val_pow_eq_pow_val, ← pow_mul]
  exact fun h => by
    have := Canon.QHolonomicity.bracketUnit_zpow_inj ((2 * (2 * n) : ℕ) : ℤ) (Units.ext (by rw [zpow_natCast]; simpa using h))
    omega

end ColoredJones

end
