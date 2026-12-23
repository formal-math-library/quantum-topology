/-
Tests for the idempotent of a divided-power sequence.
-/
import Canon.KLR.DividedSequenceIdempotent
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.NilIdempotent
import Canon.Lemmas.KLR.IndecomposableProjective
import Canon.KLR.NilIdempotent.Sanity

/-!
# Tests for `KLRAlgebra.dividedSeqIdem`

* Link: it is the idempotent `KLRAlgebra.divIdem` that cuts out the module `P_i` of the class
  `KLRAlgebra.K0.divClass`.
* Values: the empty sequence has the idempotent `1`; a sequence with one block `i^(n)` has the
  idempotent `e_{i,n}` of the nilHecke ring, so `1` for `n = 0` and `n = 1` and `x_1 τ_1` for
  `n = 2`; a first block `i^(1)` contributes the unit of `R(i)`; for two strands of the colours
  `0` and `1` the sequence `0^(1) 1^(1)` has the idempotent of the sequence `01`, the first
  block on the left.
* Properties: it is an idempotent, homogeneous of degree `0`.
* Non-example: the idempotent of `i^(2)` is neither `0` nor the unit.
-/

namespace KLRAlgebra.DividedSeqIdemSanity

universe u v

open scoped TensorProduct

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- Link. The idempotent of a divided-power sequence is the idempotent `divIdem` that cuts out
the graded projective module `P_i` of the sequence. -/
theorem dividedSeqIdem_eq_divIdem : ∀ w : List (I × ℕ), dividedSeqIdem Q w = divIdem Q w
  | [] => rfl
  | p :: w => by
    change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w) =
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem Q w)
    rw [dividedSeqIdem_eq_divIdem w]

/-- Value. The empty sequence has the idempotent `1`. -/
theorem dividedSeqIdem_nil : dividedSeqIdem Q ([] : List (I × ℕ)) = 1 :=
  rfl

/-- Property. `1_i` is an idempotent. -/
theorem dividedSeqIdem_mul_self :
    ∀ w : List (I × ℕ), dividedSeqIdem Q w * dividedSeqIdem Q w = dividedSeqIdem Q w
  | [] => one_mul 1
  | p :: w => by
    change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w) *
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w) =
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, nilIdem_mul_self,
      dividedSeqIdem_mul_self w]

/-- Property. `1_i` is homogeneous of degree `0`. -/
theorem dividedSeqIdem_mem_grading (c : I → I → ℤ) :
    ∀ w : List (I × ℕ), dividedSeqIdem Q w ∈ grading c Q (divContent w) 0
  | [] => one_mem_grading c Q _
  | p :: w => by
    have h := juxt_mem_grading Q c (nilIdem_mem_grading Q c p.1 p.2)
      (dividedSeqIdem_mem_grading c w)
    rw [add_zero] at h
    exact h

/-- Value. A sequence with one block `i^(n)` has the idempotent `e_{i,n}` of the nilHecke ring
on `n` strands of the colour `i`. -/
theorem dividedSeqIdem_singleton (p : I × ℕ) :
    dividedSeqIdem Q [p] =
      congr Q (add_zero (p.2 • ({p.1} : Multiset I))).symm (nilIdem Q p.1 p.2) := by
  have h := juxt_tmul_one Q (ν := p.2 • ({p.1} : Multiset I)) (nilIdem Q p.1 p.2)
  change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
  rw [← congr_symm_apply Q (add_zero (p.2 • ({p.1} : Multiset I)))]
  exact (AlgEquiv.eq_symm_apply _).2 h

/-- Value. For `n = 0` and `n = 1` the block `i^(n)` has the idempotent `1`. -/
theorem dividedSeqIdem_small (i : I) :
    dividedSeqIdem Q [(i, 0)] = 1 ∧ dividedSeqIdem Q [(i, 1)] = 1 := by
  constructor
  · rw [dividedSeqIdem_singleton]
    change congr Q _ (nilIdem Q i 0) = 1
    rw [nilIdem_zero, map_one]
  · rw [dividedSeqIdem_singleton]
    change congr Q _ (nilIdem Q i 1) = 1
    rw [nilIdem_one, map_one]

/-- Value. The block `i^(2)` has the idempotent `e_{i,2} = x_1 τ_1`: a dot on the first strand
times the crossing. -/
theorem dividedSeqIdem_two (i : I) (a : Fin (Multiset.card (2 • ({i} : Multiset I)) - 1)) :
    dividedSeqIdem Q [(i, 2)] = congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm
      (dotSum Q (lo a) * crossSum Q a) := by
  rw [dividedSeqIdem_singleton]
  change congr Q _ (nilIdem Q i 2) = _
  rw [NilIdempotentSanity.nilIdem_two Q i a]

/-- Non-example. Over a nonzero ring the idempotent of `i^(2)` is neither `0` nor the unit of
`R(2i)`. -/
theorem dividedSeqIdem_two_ne [Nontrivial k] (i : I) :
    dividedSeqIdem Q [(i, 2)] ≠ 0 ∧ dividedSeqIdem Q [(i, 2)] ≠ 1 := by
  rw [dividedSeqIdem_singleton]
  change congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm (nilIdem Q i 2) ≠ 0 ∧
    congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm (nilIdem Q i 2) ≠ 1
  obtain ⟨h0, h1⟩ := nilIdem_two_ne Q i
  refine ⟨fun h => h0 ?_, fun h => h1 ?_⟩
  · exact (congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm).injective
      (h.trans (map_zero _).symm)
  · exact (congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm).injective
      (h.trans (map_one _).symm)

/-- Value. A first block `i^(1)` contributes the unit of `R(i)`: the idempotent of `i^(1) w`
is the diagram of `1_w` with the strands of `R(i)` placed on its left. -/
theorem dividedSeqIdem_cons_one (i : I) (w : List (I × ℕ)) :
    dividedSeqIdem Q ((i, 1) :: w) =
      juxt Q ((1 : ℕ) • ({i} : Multiset I)) (divContent w) (1 ⊗ₜ[k] dividedSeqIdem Q w) := by
  change juxt Q _ _ (nilIdem Q i 1 ⊗ₜ[k] dividedSeqIdem Q w) = _
  rw [nilIdem_one]

end General

section Examples

/-- Example. For two strands of the colours `0` and `1`, the divided-power sequence
`0^(1) 1^(1)` has the idempotent of the sequence `01`, the first block on the left. -/
theorem dividedSeqIdem_example :
    ∀ s : Seq (divContent [((0 : Fin 2), 1), (1, 1)]), (∀ a, ((s.1 a : Fin 2) : ℕ) = a.1) →
      dividedSeqIdem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) [(0, 1), (1, 1)] =
        idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) s := by
  intro s hs
  let Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ := fun _ _ => 1
  obtain ⟨i₀⟩ := Seq.nonempty ((1 : ℕ) • ({0} : Multiset (Fin 2)))
  obtain ⟨j₀⟩ := Seq.nonempty (divContent [((1 : Fin 2), 1)])
  have hall0 : ∀ x ∈ (1 : ℕ) • ({0} : Multiset (Fin 2)), x = 0 := fun x hx => by
    rw [one_nsmul, Multiset.mem_singleton] at hx
    exact hx
  have hall1 : ∀ x ∈ divContent [((1 : Fin 2), 1)], x = 1 := fun x hx => by
    have h : divContent [((1 : Fin 2), 1)] = {1} := by decide
    rw [h, Multiset.mem_singleton] at hx
    exact hx
  have hi : idem Q i₀ = 1 :=
    idem_eq_one_of_forall_eq Q (fun x hx y hy => (hall0 x hx).trans (hall0 y hy).symm) i₀
  have hj : idem Q j₀ = 1 :=
    idem_eq_one_of_forall_eq Q (fun x hx y hy => (hall1 x hx).trans (hall1 y hy).symm) j₀
  have h1 : dividedSeqIdem Q [(0, 1), (1, 1)] = idem Q (i₀.append j₀) := by
    rw [dividedSeqIdem_cons_one, (dividedSeqIdem_small Q (1 : Fin 2)).2, ← hi, ← hj]
    exact juxt_idem_tmul_idem Q i₀ j₀
  rw [h1]
  congr 1
  refine Subtype.ext (funext fun c => ?_)
  have hval : ∀ x y : Fin 2, (x : ℕ) = (y : ℕ) → x = y := fun x y h => Fin.ext h
  refine hval _ _ ?_
  rw [hs c]
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Seq.append_posLeft]
    have h0 : i₀.1 a = 0 := hall0 _ (Seq.mem i₀ a)
    have ha : a.1 = 0 := by
      have := a.2
      simp only [one_nsmul, Multiset.card_singleton] at this
      omega
    rw [h0]
    simp [posLeft, ha]
  · rw [Seq.append_posRight]
    have h0 : j₀.1 b = 1 := hall1 _ (Seq.mem j₀ b)
    have hb : b.1 = 0 := by
      have := b.2
      have h : Multiset.card (divContent [((1 : Fin 2), 1)]) = 1 := by decide
      omega
    rw [h0]
    simp [posRight, hb]

/-- Non-example. For one colour over the rational numbers, the idempotent of `0^(2)` is not the
unit of the nilHecke ring on two strands. -/
theorem dividedSeqIdem_two_ne_one_example :
    dividedSeqIdem (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) [((0 : Fin 1), 2)] ≠ 1 :=
  (dividedSeqIdem_two_ne _ _).2

end Examples

end KLRAlgebra.DividedSeqIdemSanity
