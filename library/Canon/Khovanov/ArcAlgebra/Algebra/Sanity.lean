/-
Tests of the arc algebra and its grading.
-/
import Canon.Khovanov.ArcAlgebra.Algebra

/-!
# Tests of the arc algebra

`H⁰` is the ring of integers in degree zero; `H¹` is `A` with `1` in degree zero and `X` in degree
two and `X² = 0`; `H²` has rank twelve, idempotents at the two matchings, a zero product between
non-composable summands, the product `Δ m` between the summands off the diagonal and is not
commutative; the summands have the ranks and shifts of the source and all degrees lie between
`0` and `2 n`, for every `n`.
-/

namespace KhovanovArc.ArcAlgebra.Sanity

open TangleB

/-- The basis vector of the arc algebra at a generator. -/
def basisVector {n : ℕ} (v : Generator (vertical n) (verticalState n)) : ArcAlgebra n :=
  Pi.single v 1

/-- The element of `H¹` with the given label on its circle. -/
def labelled (t : Bool) : ArcAlgebra 1 := fun v => if ∀ C, v.2 C = t then 1 else 0

/-- A coordinate of an element on the standard basis. -/
def coordinate {n : ℕ} (x : ArcAlgebra n) (u : Generator (vertical n) (verticalState n)) : ℤ :=
  x u

theorem grading_carrier (n : ℕ) (d : ℤ) (x : ArcAlgebra n) :
    x ∈ grading n d ↔ ∀ v, x v ≠ 0 → v.degree = d :=
  Iff.rfl

theorem add_apply {n : ℕ} (x y : ArcAlgebra n) (v : Generator (vertical n) (verticalState n)) :
    (x + y) v = x v + y v :=
  rfl

theorem card_basis_zero : Fintype.card (Generator (vertical 0) (verticalState 0)) = 1 := by
  decide +kernel

theorem card_basis_one : Fintype.card (Generator (vertical 1) (verticalState 1)) = 2 := by
  decide +kernel

theorem card_basis_two : Fintype.card (Generator (vertical 2) (verticalState 2)) = 12 := by
  decide +kernel

theorem degree_zero_of_n_zero : ∀ x : ArcAlgebra 0, x ∈ grading 0 0 :=
  fun _ v _ => (show ∀ w : Generator (vertical 0) (verticalState 0), w.degree = 0 by
    decide +kernel) v

/-- `H⁰` is the ring of integers: its one coordinate is an isomorphism of rings. -/
theorem nonempty_ringEquiv_zero : Nonempty (ArcAlgebra 0 ≃+* ℤ) := by
  obtain ⟨g, hg⟩ : ∃ g : Generator (vertical 0) (verticalState 0), ∀ v, v = g := by
    obtain ⟨g, hg⟩ := Fintype.card_eq_one_iff.1 card_basis_zero
    exact ⟨g, hg⟩
  have : Subsingleton (Generator (vertical 0) (verticalState 0)) :=
    ⟨fun a b => (hg a).trans (hg b).symm⟩
  have hc : ∀ v w u : Generator (vertical 0) (verticalState 0),
      leftCoeff (vertical 0) (verticalState 0) v w u = 1 := by
    decide +kernel
  refine ⟨{
    toFun := fun x => coordinate x g
    invFun := fun t _ => t
    left_inv := fun x => funext fun v => congrArg (coordinate x) (hg v).symm
    right_inv := fun _ => rfl
    map_mul' := fun x y => ?_
    map_add' := fun x y => add_apply x y g }⟩
  show ∑ p, ∑ q, coordinate x p * coordinate y q *
    leftCoeff (vertical 0) (verticalState 0) p q g = coordinate x g * coordinate y g
  rw [Fintype.sum_subsingleton _ g, Fintype.sum_subsingleton _ g, hc, mul_one]

theorem one_apply_one : ∀ v, (1 : ArcAlgebra 1) v = labelled false v := by
  show ∀ v : Generator (vertical 1) (verticalState 1),
    unitVector 1 v = if ∀ C, v.2 C = false then 1 else 0
  decide +kernel

theorem labelled_true_mem : labelled true ∈ grading 1 2 := by
  show ∀ v : Generator (vertical 1) (verticalState 1),
    (if ∀ C, v.2 C = true then (1 : ℤ) else 0) ≠ 0 → v.degree = 2
  decide +kernel

theorem labelled_false_mem : labelled false ∈ grading 1 0 := by
  show ∀ v : Generator (vertical 1) (verticalState 1),
    (if ∀ C, v.2 C = false then (1 : ℤ) else 0) ≠ 0 → v.degree = 0
  decide +kernel

theorem labelled_true_notMem : labelled true ∉ grading 1 1 := by
  show ¬∀ v : Generator (vertical 1) (verticalState 1),
    (if ∀ C, v.2 C = true then (1 : ℤ) else 0) ≠ 0 → v.degree = 1
  decide +kernel

theorem x_mul_x : ∀ v, (labelled true * labelled true) v = 0 := by
  show ∀ v, leftMul (vertical 1) (verticalState 1)
    (fun w => if ∀ C, w.2 C = true then 1 else 0) (fun w => if ∀ C, w.2 C = true then 1 else 0) v =
      0
  decide +kernel

theorem one_mul_x : ∀ v, (labelled false * labelled true) v = labelled true v := by
  show ∀ v, leftMul (vertical 1) (verticalState 1)
    (fun w => if ∀ C, w.2 C = false then 1 else 0) (fun w => if ∀ C, w.2 C = true then 1 else 0) v =
      if ∀ C, v.2 C = true then 1 else 0
  decide +kernel

theorem degree_range_two :
    ∀ v : Generator (vertical 2) (verticalState 2), 0 ≤ v.degree ∧ v.degree ≤ 4 := by
  decide +kernel

theorem degree_two_counts :
    (Finset.univ.filter fun v : Generator (vertical 2) (verticalState 2) => v.degree = 0).card = 2 ∧
    (Finset.univ.filter fun v : Generator (vertical 2) (verticalState 2) => v.degree = 1).card = 2 ∧
    (Finset.univ.filter fun v : Generator (vertical 2) (verticalState 2) => v.degree = 2).card = 4 ∧
    (Finset.univ.filter fun v : Generator (vertical 2) (verticalState 2) => v.degree = 4).card =
      2 := by
  decide +kernel

theorem mul_eq_zero_of_ne {n : ℕ} {v w : Generator (vertical n) (verticalState n)}
    (h : w.1.2 ≠ v.1.1) : basisVector v * basisVector w = 0 := by
  have key : ∀ u, leftCoeff (vertical n) (verticalState n) v w u = 0 := by
    obtain ⟨⟨c, d⟩, ℓ⟩ := v
    obtain ⟨⟨a, c'⟩, ℓ'⟩ := w
    rintro ⟨⟨a', d'⟩, ℓ''⟩
    exact dif_neg fun e => h e.1
  refine funext fun u => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rcases eq_or_ne p v with rfl | hp
  · rcases eq_or_ne q w with rfl | hq
    · exact mul_eq_zero_of_right _ (key u)
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (Pi.single_eq_of_ne hq _)) _
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left (Pi.single_eq_of_ne hp _) _) _

theorem basisVector_mul {n : ℕ} (v w u : Generator (vertical n) (verticalState n)) :
    (basisVector v * basisVector w) u = leftCoeff (vertical n) (verticalState n) v w u := by
  show bilinearOfCoeff (leftCoeff (vertical n) (verticalState n)) (Pi.single v 1) (Pi.single w 1)
    u = _
  simp [bilinearOfCoeff, Pi.single_apply]

theorem not_commutative : ∃ v w : Generator (vertical 2) (verticalState 2),
    ∃ u, (basisVector v * basisVector w) u ≠ (basisVector w * basisVector v) u := by
  simp only [basisVector_mul]
  decide +kernel

/-- The ring `H¹` is commutative; it is `A`. -/
theorem commutative_one : ∀ v w u : Generator (vertical 1) (verticalState 1),
    (basisVector v * basisVector w) u = (basisVector w * basisVector v) u := by
  simp only [basisVector_mul]
  decide +kernel

/-- In `H²` there are products `1 ⊗ 1 ↦ 1 ⊗ X + X ⊗ 1`: some product of basis vectors has two
basis vectors in it, and no product of basis vectors has more. -/
theorem product_terms_two :
    (∀ v w : Generator (vertical 2) (verticalState 2),
      (Finset.univ.filter fun u => coordinate (basisVector v * basisVector w) u ≠ 0).card ≤ 2) ∧
    ∃ v w : Generator (vertical 2) (verticalState 2),
      (Finset.univ.filter fun u => coordinate (basisVector v * basisVector w) u ≠ 0).card = 2 := by
  simp only [coordinate, basisVector_mul]
  decide +kernel

/-- Every product of two basis vectors of `H²` has the coefficients `0` and `1` only: the split
`1 ↦ 1 ⊗ X + X ⊗ 1` has no sign. -/
theorem product_coeff_two : ∀ v w u : Generator (vertical 2) (verticalState 2),
    coordinate (basisVector v * basisVector w) u = 0 ∨
      coordinate (basisVector v * basisVector w) u = 1 := by
  simp only [coordinate, basisVector_mul]
  decide +kernel

/-- The four summands of `H²` have the ranks `4`, `2`, `2`, `4`, the diagonal ones in the degrees
`0`, `2`, `2`, `4` and the other two in the degrees `1`, `3`. -/
theorem summands_two : ∀ p : Matching 2 × Matching 2,
    ((Finset.univ.filter fun v : Generator (vertical 2) (verticalState 2) => v.1 = p).card =
      if p.1 = p.2 then 4 else 2) ∧
    (Finset.univ.filter fun v : Generator (vertical 2) (verticalState 2) => v.1 = p).image
      (fun v => v.degree) = if p.1 = p.2 then {0, 2, 4} else {1, 3} := by
  decide +kernel

/-- The product of the two summands off the diagonal of `H²` is `Δ m`: with coefficient one it
goes to each basis vector of the target summand of the sum of the degrees, so `1 · 1` is
`1 ⊗ X + X ⊗ 1`, `X · 1` is `X ⊗ X` and `X · X` is zero. -/
theorem offDiagonal_mul_two : ∀ v w u : Generator (vertical 2) (verticalState 2),
    v.1.1 ≠ v.1.2 → w.1.2 = v.1.1 → w.1.1 = v.1.2 →
    coordinate (basisVector v * basisVector w) u =
      if u.1 = (w.1.1, v.1.2) ∧ u.degree = v.degree + w.degree then 1 else 0 := by
  simp only [coordinate, basisVector_mul]
  decide +kernel

/-- The rank of `Hⁿ` is the sum over the pairs of matchings of two to the number of circles. -/
theorem card_basis (n : ℕ) : Fintype.card (Generator (vertical n) (verticalState n)) =
    ∑ p : Matching n × Matching n,
      2 ^ Fintype.card (Circle (vertical n) (verticalState n) p.1 p.2) :=
  (Fintype.card_congr (Equiv.refl (Σ p : Matching n × Matching n,
    (Circle (vertical n) (verticalState n) p.1 p.2 → Bool)))).trans
      (Fintype.card_sigma.trans (Finset.sum_congr rfl fun p _ => by
        rw [Fintype.card_fun, Fintype.card_bool]))

/-- Three matchings of six points: `01, 23, 45`, then `05, 14, 23`, then `05, 12, 34`. -/
def sixPoints : Fin 3 → Matching 3 :=
  ![⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![1, 0, 3, 2, 5, 4] j), by decide⟩,
    ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![5, 4, 3, 2, 1, 0] j), by decide⟩,
    ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![5, 2, 1, 4, 3, 0] j), by decide⟩]

/-- The summands of `H³` at these pairs are `A ⊗ A ⊗ A`, `A ⊗ A` and `A`. -/
theorem summands_three : ∀ i : Fin 3,
    Fintype.card (Circle (vertical 3) (verticalState 3) (sixPoints 0) (sixPoints i)) = 3 - i := by
  decide +kernel

/-- The summand `F(W(c) a){n}` starts in degree `n` minus the number of its circles. -/
theorem degree_all_one {n : ℕ} (a c : Matching n) :
    Generator.degree (⟨(a, c), fun _ => false⟩ : Generator (vertical n) (verticalState n)) =
      (n : ℤ) - Fintype.card (Circle (vertical n) (verticalState n) a c) := by
  simp [Generator.degree]
  ring

/-- Two matchings close the vertical segments to at most `n` circles: each circle passes at least
two points of the bottom line. -/
theorem card_circle_le {n : ℕ} (a c : Matching n) :
    Fintype.card (Circle (vertical n) (verticalState n) a c) ≤ n := by
  classical
  let f : Fin (2 * n) → Circle (vertical n) (verticalState n) a c :=
    fun i => Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i)))
  have hf : Function.Surjective f := Quotient.ind fun p => by
    rcases p with (x | i | j) | l
    · exact x.1.elim0
    · exact ⟨i, rfl⟩
    · exact ⟨j, Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩
    · exact l.elim0
  have hp : ∀ i, f (a.partner i) = f i := fun i => by
    refine (Quotient.sound ?_).symm
    exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  have h2 : ∀ C ∈ (Finset.univ : Finset (Circle (vertical n) (verticalState n) a c)),
      2 ≤ (Finset.univ.filter fun i => f i = C).card := fun C _ => by
    obtain ⟨i, rfl⟩ := hf C
    exact Finset.one_lt_card.2 ⟨i, by simp, a.partner i, by simp [hp], (a.partner_ne i).symm⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := (Finset.univ : Finset (Fin (2 * n)))) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have h' := Finset.card_nsmul_le_sum _ _ 2 h2
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, Finset.card_univ, smul_eq_mul] at h'
  omega

/-- The arc algebra lives in the degrees from `0` to `2 n`. -/
theorem degree_range {n : ℕ} (v : Generator (vertical n) (verticalState n)) :
    0 ≤ v.degree ∧ v.degree ≤ 2 * n := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := v
  have h := card_circle_le a c
  have ht := Finset.card_filter_le
    (Finset.univ : Finset (Circle (vertical n) (verticalState n) a c)) (fun C => ℓ C = true)
  have hf := Finset.card_filter_le
    (Finset.univ : Finset (Circle (vertical n) (verticalState n) a c)) (fun C => ℓ C = false)
  rw [Finset.card_univ] at ht hf
  unfold Generator.degree
  dsimp only
  omega

/-- Outside the degrees from `0` to `2 n` the grading is zero. -/
theorem grading_eq_bot {n : ℕ} {d : ℤ} (hd : d < 0 ∨ 2 * (n : ℤ) < d) : grading n d = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx => funext fun v => by_contra fun h => by
    have := degree_range v
    have := hx v h
    omega

theorem decompose_total (n : ℕ) : DirectSum.IsInternal (grading n) :=
  isInternal_grading n

theorem mul_mem_grading {n : ℕ} {i j : ℤ} {x y : ArcAlgebra n} (hx : x ∈ grading n i)
    (hy : y ∈ grading n j) : x * y ∈ grading n (i + j) :=
  SetLike.mul_mem_graded hx hy

end KhovanovArc.ArcAlgebra.Sanity
