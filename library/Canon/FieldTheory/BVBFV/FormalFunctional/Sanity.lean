import Canon.FieldTheory.BVBFV.FormalFunctional
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FurtherNotions.BVBFV.DerivationBracket
import Canon.Lemmas.FurtherNotions.BVBFV.OnePart
import Canon.Lemmas.FurtherNotions.BVBFV.SymmetricAlgebra
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for formal functionals

The coordinates of a space of lines with given degrees are formal functions.  Odd coordinates
anticommute and square to zero, even ones commute; `exp x` has all derivatives one and
`exp (x ^ 2 / 2)` the Gaussian moments; a linear substitution multiplies coefficients; a
derivation obeys the signed Leibniz rule.

In general: a family of vector spaces indexed by the integers is a graded space, and so are its
shifts; the formal functions of even coordinates are the sequences of symmetric multilinear forms,
those of odd ones the sequences of alternating forms; they form a graded commutative algebra, on
even lines that of power series, with the exponential of Mathlib, on odd lines an exterior algebra,
on finitely many lines of any degrees the completed graded symmetric algebra of the coordinates;
the exponential turns sums into products; derivations obey the Leibniz and the chain rule and are
closed under the graded commutator; between families the graded maps with one component on each
part are the families of linear maps, and so are all graded maps once lists of components of the
same sum are identified.
-/

noncomputable section

namespace BVBFV.FormalFunctionalSanity

open scoped DirectSum

/-- Lines with the given degrees. -/
@[reducible] def lines {n : ℕ} (d : Fin n → ℤ) : GradedSpace.{0} where
  Index := Fin n
  space _ := ℝ
  degree := d

/-- The basis vector of a line. -/
@[reducible] def unit {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : (lines d).Point := ⟨i, (1 : ℝ)⟩

/-- The coordinate on a line. -/
def coord {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : List (lines d).Point → ℝ
  | [⟨j, v⟩] => if j = i then v else 0
  | _ => 0

/-- The bilinear function pairing the `i`-th entry with the `k`-th, in this order; for `i = k` it
gives the coefficients of half the square of a coordinate. -/
def ordered {n : ℕ} (d : Fin n → ℤ) (i k : Fin n) : List (lines d).Point → ℝ
  | [⟨j, v⟩, ⟨l, w⟩] => if j = i ∧ l = k then v * w else 0
  | _ => 0

/-- A coordinate has no constant term. -/
theorem coord_nil {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : coord d i [] = 0 := rfl

/-- A bilinear function has no constant term. -/
theorem ordered_nil {n : ℕ} (d : Fin n → ℤ) (i k : Fin n) : ordered d i k [] = 0 := rfl

theorem koszulSign_eq (a b : ℤ) : koszulSign ℝ a b = if Odd (a * b) then -1 else 1 := by
  rcases Int.even_or_odd (a * b) with h | h
  · simp [koszulSign, Int.negOnePow_even _ h, Int.not_odd_iff_even.2 h]
  · simp [koszulSign, Int.negOnePow_odd _ h, h]

/-- A coordinate is a formal function. -/
theorem coord_mem {n : ℕ} (d : Fin n → ℤ) (i : Fin n) :
    coord d i ∈ formalFunctions (lines d) ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post j v v'
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [coord, ite_add_zero]
  · intro pre post j c v
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;> simp [coord]
  · intro pre post x y
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> simp [coord]

/-- Half the square of an even coordinate is a formal function. -/
theorem halfSquare_mem : ordered ![0] 0 0 ∈ formalFunctions (lines ![0]) ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post j v v'
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [ordered, add_mul, mul_add, ite_add_zero]
  · intro pre post j c v
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [ordered, mul_assoc, mul_left_comm]
  · intro pre post x y
    obtain ⟨j, v⟩ := x
    obtain ⟨l, w⟩ := y
    fin_cases j; fin_cases l
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [ordered, koszulSign, mul_comm]

/-- A bilinear function that is not symmetric is no formal function of even coordinates. -/
theorem notMem_of_not_symmetric :
    ordered ![0, 0] 0 1 ∉ formalFunctions (lines ![0, 0]) ℝ := by
  intro h
  have h' := h.2.2 [] [] (unit ![0, 0] 0) (unit ![0, 0] 1)
  simp [ordered, unit, koszulSign] at h'

/-- An odd coordinate has no square among the formal functions. -/
theorem notMem_odd_square : ordered ![1] 0 0 ∉ formalFunctions (lines ![1]) ℝ := by
  intro h
  have h' := h.2.2 [] [] (unit ![1] 0) (unit ![1] 0)
  norm_num [ordered, unit, koszulSign_eq] at h'

/-- A coordinate is homogeneous of its degree. -/
theorem coord_hasDegree {n : ℕ} (d : Fin n → ℤ) (i : Fin n) :
    HasDegree (d i) (coord d i) := by
  intro l hl
  rcases l with _ | ⟨⟨j, v⟩, _ | ⟨y, l⟩⟩
  · rfl
  · simp only [coord]
    split_ifs with h
    · subst h
      simp [GradedSpace.listDegree] at hl
    · rfl
  · simp [coord]

/-- Odd coordinates anticommute. -/
theorem mul_coord_odd :
    mul (coord ![1, 1] 0) (coord ![1, 1] 1) [unit ![1, 1] 0, unit ![1, 1] 1] = 1 ∧
    mul (coord ![1, 1] 0) (coord ![1, 1] 1) [unit ![1, 1] 1, unit ![1, 1] 0] = -1 ∧
    mul (coord ![1, 1] 1) (coord ![1, 1] 0) [unit ![1, 1] 0, unit ![1, 1] 1] = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree]

/-- Even coordinates commute, and an even coordinate commutes with an odd one. -/
theorem mul_coord_even :
    mul (coord ![2, 1] 0) (coord ![2, 1] 1) [unit ![2, 1] 1, unit ![2, 1] 0] = 1 ∧
    mul (coord ![0, 0] 0) (coord ![0, 0] 1) [unit ![0, 0] 1, unit ![0, 0] 0] = 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree]

/-- An odd coordinate squares to zero, an even one does not. -/
theorem mul_self :
    mul (coord ![1] 0) (coord ![1] 0) [unit ![1] 0, unit ![1] 0] = 0 ∧
    mul (coord ![0] 0) (coord ![0] 0) [unit ![0] 0, unit ![0] 0] = 2 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree]

/-- The constant `1` is a unit for the product, on every graded space. -/
theorem one_mul {W : GradedSpace.{0}} (f : List W.Point → ℝ) (l : List W.Point) :
    mul one f l = f l := by
  induction l generalizing f with
  | nil => simp [mul, splits, one]
  | cons x l ih =>
    have h := ih fun m => f (x :: m)
    simp only [mul] at h ⊢
    rw [← h]
    simp only [splits]
    induction splits ℝ l with
    | nil => rfl
    | cons a t iht =>
      obtain ⟨s₁, s₂, c⟩ := a
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        iht]
      rcases s₁ with _ | ⟨y, s₁⟩ <;> simp [one, GradedSpace.listDegree, koszulSign]

/-- Under their other name too the formal functions contain the constant `1` and all products, but
not every bilinear function. -/
theorem formalFunctionals_closed :
    (∀ W : GradedSpace.{0}, one ∈ formalFunctionals W ℝ ∧
      ∀ f ∈ formalFunctionals W ℝ, ∀ g ∈ formalFunctionals W ℝ, mul f g ∈ formalFunctionals W ℝ) ∧
    ordered ![0, 0] 0 1 ∉ formalFunctionals (lines ![0, 0]) ℝ :=
  ⟨fun _ => ⟨one_mem, fun _ hf _ hg => mul_mem hf hg⟩, notMem_of_not_symmetric⟩

/-- Three odd coordinates multiply in either bracketing to the alternating function. -/
theorem mul_coord_three :
    let θ := coord ![1, 1, 1]
    let e := unit ![1, 1, 1]
    mul (mul (θ 0) (θ 1)) (θ 2) [e 0, e 1, e 2] = 1 ∧
      mul (θ 0) (mul (θ 1) (θ 2)) [e 0, e 1, e 2] = 1 ∧
      mul (θ 2) (mul (θ 0) (θ 1)) [e 0, e 1, e 2] = 1 ∧
      mul (mul (θ 0) (θ 1)) (θ 2) [e 2, e 1, e 0] = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree]

/-- All derivatives of `exp x` at zero are one; shown up to the third. -/
theorem exp_coord :
    exp (coord ![0] 0) [] = 1 ∧ exp (coord ![0] 0) [unit ![0] 0] = 1 ∧
    exp (coord ![0] 0) [unit ![0] 0, unit ![0] 0] = 1 ∧
    exp (coord ![0] 0) [unit ![0] 0, unit ![0] 0, unit ![0] 0] = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [exp, pow, mul, one, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree,
      Finset.sum_range_succ, Nat.factorial, List.cons_ne_nil]

/-- The fourth derivative of `exp (x ^ 2 / 2)` at zero is three. -/
theorem exp_halfSquare :
    exp (ordered ![0] 0 0) [unit ![0] 0, unit ![0] 0, unit ![0] 0, unit ![0] 0] = 3 := by
  norm_num [exp, pow, mul, one, splits, ordered, unit, koszulSign_eq, GradedSpace.listDegree,
    Finset.sum_range_succ, Nat.factorial, List.cons_ne_nil]

/-- The exponential of `1 + x ^ 2 / 2`, with its constant factor `e` written outside, has the value
`e` and the second derivative `e` at zero. -/
theorem exp_one_add :
    let E := Real.exp 1 • exp (one + ordered ![0] 0 0 : List (lines ![0]).Point → ℝ)
    E [] = Real.exp 1 ∧ E [unit ![0] 0, unit ![0] 0] = Real.exp 1 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [exp, pow, mul, one, splits, ordered, unit, koszulSign, GradedSpace.listDegree,
      Finset.sum_range_succ, Nat.factorial, List.cons_ne_nil]

/-- All derivatives of `exp x` at zero are one; shown up to the third. -/
theorem exponential_coord :
    let E := exponential (coord ![0] 0) (coord_nil _ _)
    let e := unit ![0] 0
    E [] = 1 ∧ E [e] = 1 ∧ E [e, e] = 1 ∧ E [e, e, e] = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [exponential, pow, mul, one, splits, coord, unit, koszulSign_eq,
      GradedSpace.listDegree, Finset.sum_range_succ, Nat.factorial, List.cons_ne_nil]

/-- The fourth derivative of `exp (x ^ 2 / 2)` at zero is three. -/
theorem exponential_halfSquare :
    let e := unit ![0] 0
    exponential (ordered ![0] 0 0) (ordered_nil _ _ _) [e, e, e, e] = 3 := by
  norm_num [exponential, pow, mul, one, splits, ordered, unit, koszulSign_eq,
    GradedSpace.listDegree, Finset.sum_range_succ, Nat.factorial, List.cons_ne_nil]

/-- Doubling of the lines. -/
def double {n : ℕ} (d : Fin n → ℤ) : GradedMap (lines d) (lines d) 0 where
  components i := [⟨i, (2 : ℝ) • LinearMap.id⟩]
  degree_eq i c hc := by simp at hc; simp [hc]

/-- A substitution `x ↦ 2 x` multiplies the coefficient of order two by four. -/
theorem comap_double :
    comap (double ![0]) (ordered ![0] 0 0) [unit ![0] 0, unit ![0] 0] = 4 := by
  norm_num [comap, GradedMap.choices, GradedMap.apply, double, ordered, unit]

/-- A map of degree zero has no component from an odd line to an even one. -/
theorem no_map (L : GradedMap (lines ![1]) (lines ![0]) 0) : L.components 0 = [] := by
  rcases h : L.components 0 with _ | ⟨c, t⟩
  · rfl
  · have h' := L.degree_eq 0 c (by rw [h]; exact List.mem_cons_self)
    obtain ⟨j, f⟩ := c
    fin_cases j
    simp at h'

/-- A map that raises the degrees of coordinates by one sends an even line to an odd one. -/
theorem exists_map : ∃ L : GradedMap (lines ![0]) (lines ![1]) 1, L.components 0 ≠ [] := by
  refine ⟨⟨fun _ => [⟨0, LinearMap.id⟩], fun i c hc => ?_⟩, by simp⟩
  obtain rfl := List.mem_singleton.1 hc
  fin_cases i
  simp

/-- The vector field sending the coordinate on the second line, of degree zero, to the one on
the first, of degree one. -/
def shift : GradedMap (lines ![1, 0, 1]) (lines ![1, 0, 1]) (-1) where
  components i := if i = 0 then [⟨1, LinearMap.id⟩] else []
  degree_eq i c hc := by
    fin_cases i <;> simp at hc
    simp [hc]

/-- The derivation of an odd vector field `D` with `D x = θ` gives `D (x ξ) = θ ξ` and
`D (ξ x) = - ξ θ`: moving it past an odd entry costs a sign. -/
theorem derivation_mul :
    derivation shift (mul (coord ![1, 0, 1] 1) (coord ![1, 0, 1] 2))
      [unit ![1, 0, 1] 0, unit ![1, 0, 1] 2] = 1 ∧
    derivation shift (mul (coord ![1, 0, 1] 2) (coord ![1, 0, 1] 1))
      [unit ![1, 0, 1] 2, unit ![1, 0, 1] 0] = -1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [derivation, derivationAux, GradedMap.apply, shift, mul, splits, coord, unit,
      koszulSign_eq, GradedSpace.listDegree]

/-! ### Graded spaces -/

/-- The graded space of a family `V` of vector spaces, the vectors of `V k` having degree `k`: the
coordinate on `V k` has degree `-k`. -/
@[reducible] def family (V : ℤ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] :
    GradedSpace.{0} where
  Index := ℤ
  space := V
  degree k := -k

/-- The shift `W[s]`: the same vector spaces, the degree of a coordinate raised by `s`. -/
@[reducible] def shifted (W : GradedSpace.{0}) (s : ℤ) : GradedSpace.{0} where
  Index := W.Index
  space := W.space
  degree i := W.degree i + s

/-- **The shift of a family is the family of the shifted spaces** `V[s]ᵏ = V^(k + s)`: the vectors
are the same, and so are their degrees. -/
theorem exists_equiv_shifted (V : ℤ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (s : ℤ) : ∃ e : (family fun k => V (k + s)).Point ≃ (shifted (family V) s).Point,
      (∀ k v, e ⟨k, v⟩ = ⟨k + s, v⟩) ∧
        ∀ x, (shifted (family V) s).degree (e x).1 = (family fun k => V (k + s)).degree x.1 := by
  refine ⟨Equiv.ofBijective (fun x => ⟨x.1 + s, x.2⟩) ⟨?_, ?_⟩, fun _ _ => rfl, fun x => ?_⟩
  · rintro ⟨k, v⟩ ⟨l, w⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : k = l := by simpa using h1
    exact congrArg _ (eq_of_heq h2)
  · rintro ⟨k, v⟩
    obtain ⟨l, rfl⟩ : ∃ l, k = l + s := ⟨k - s, by simp⟩
    exact ⟨⟨l, v⟩, rfl⟩
  · change -(x.1 + s) + s = -x.1
    ring

/-- In `Ω[1]` the coordinate on the forms of degree `q` has degree `1 - q`. -/
theorem degree_shifted_family (Ω : ℤ → Type) [∀ q, AddCommGroup (Ω q)] [∀ q, Module ℝ (Ω q)]
    (q : ℤ) : (shifted (family Ω) 1).degree q = 1 - q := by
  change -q + 1 = 1 - q
  ring

/-- In a shift by `s` a word of `m` letters gains the degree `m s`. -/
theorem listDegree_shifted (W : GradedSpace.{0}) (s : ℤ) (l : List W.Point) :
    (shifted W s).listDegree l = W.listDegree l + l.length * s := by
  induction l with
  | nil => simp [GradedSpace.listDegree]
  | cons x l ih =>
    simp only [GradedSpace.listDegree, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- A graded space may have non-zero parts in all degrees, and parts of infinite dimension. -/
theorem exists_unbounded : ∃ W : GradedSpace.{0},
    (∀ m : ℤ, ∃ i, W.degree i = m ∧ Nontrivial (W.space i)) ∧
      ∃ i, ¬ Module.Finite ℝ (W.space i) := by
  refine ⟨family fun _ => ℕ →₀ ℝ, fun m => ⟨-m, by simp, inferInstance⟩, 0, fun h => ?_⟩
  have : Module.Finite ℝ (ℕ →₀ ℝ) := h
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)))

/-! ### Homogeneous vectors -/

/-- **The points are the homogeneous elements of the direct sum** of the parts, and a non-zero
homogeneous element is a point in one way only. -/
theorem isHomogeneousElem_iff (W : GradedSpace.{0}) [DecidableEq W.Index] (x : ⨁ i, W.space i) :
    (SetLike.IsHomogeneousElem
        (fun i => LinearMap.range (DirectSum.lof ℝ W.Index W.space i)) x ↔
      ∃ p : W.Point, DirectSum.lof ℝ W.Index W.space p.1 p.2 = x) ∧
    ∀ p q : W.Point, x ≠ 0 → DirectSum.lof ℝ W.Index W.space p.1 p.2 = x →
      DirectSum.lof ℝ W.Index W.space q.1 q.2 = x → p = q := by
  refine ⟨⟨fun ⟨i, v, h⟩ => ⟨⟨i, v⟩, h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩, ?_⟩
  rintro ⟨i, v⟩ ⟨j, w⟩ hx rfl h
  have hij : j = i := by
    by_contra hne
    refine hx (DFinsupp.ext fun k => ?_)
    by_cases hk : k = i
    · subst hk
      have := DFunLike.congr_fun h k
      rw [← this]
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hk]
  subst hij
  have : w = v := DirectSum.of_injective j (by simpa [DirectSum.lof_eq_of] using h)
  rw [this]

/-- **The homogeneous vectors of degree `k` are the vectors of `V k`**, and formal functions are
linear in them. -/
theorem exists_equiv_degree (V : ℤ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (k : ℤ) : ∃ e : V k ≃ {p : (family V).Point // (family V).listDegree [p] = -k},
      ∀ f ∈ formalFunctions (family V) ℝ, IsLinearMap ℝ fun v => f [(e v).1] := by
  refine ⟨Equiv.ofBijective (fun v => ⟨⟨k, v⟩, by simp [GradedSpace.listDegree]⟩)
    ⟨fun v w h => ?_, fun ⟨⟨l, v⟩, h⟩ => ?_⟩, fun f hf => ⟨hf.1 [] [] k, hf.2.1 [] [] k⟩⟩
  · simpa using h
  · obtain rfl : l = k := by simpa [GradedSpace.listDegree] using h
    exact ⟨v, rfl⟩

/-- The degree of a word is the sum of the degrees of its letters, each with its sign. -/
theorem listDegree_lines :
    (lines ![2, -1]).listDegree [] = 0 ∧
      (lines ![2, -1]).listDegree [unit ![2, -1] 0, unit ![2, -1] 0, unit ![2, -1] 1] = 3 ∧
      (lines ![2, -1]).listDegree [unit ![2, -1] 1, unit ![2, -1] 1, unit ![2, -1] 0] = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [GradedSpace.listDegree, unit]

/-! ### Formal functions on one vector space -/

/-- The graded space with one part `V`, whose coordinates have degree `d`. -/
@[reducible] def onePart (V : Type) [AddCommGroup V] [Module ℝ V] (d : ℤ) : GradedSpace.{0} where
  Index := PUnit
  space _ := V
  degree _ := d

/-- **Formal functions of even coordinates are the sequences of symmetric multilinear forms, those
of odd coordinates the sequences of alternating forms.** -/
theorem mem_formalFunctions_onePart_iff {V : Type} [AddCommGroup V] [Module ℝ V] {d : ℤ}
    (f : List (onePart V d).Point → ℝ) :
    (Even d → (f ∈ formalFunctions (onePart V d) ℝ ↔
      ∃ φ : ∀ n, MultilinearMap ℝ (fun _ : Fin n => V) ℝ,
        (∀ n v (σ : Equiv.Perm (Fin n)), φ n (v ∘ σ) = φ n v) ∧
          ∀ n v, f (List.ofFn fun k => ⟨.unit, v k⟩) = φ n v)) ∧
    (Odd d → (f ∈ formalFunctions (onePart V d) ℝ ↔
      ∃ φ : ∀ n, V [⋀^Fin n]→ₗ[ℝ] ℝ, ∀ n v, f (List.ofFn fun k => ⟨.unit, v k⟩) = φ n v)) :=
  ⟨fun hd => FurtherNotions.OnePart.mem_formalFunctionals_iff_symmetric hd f,
    fun hd => FurtherNotions.OnePart.mem_formalFunctionals_iff_alternating hd f⟩

/-! ### The algebra of formal functions -/

variable {W W' : GradedSpace.{0}} {m k s : ℤ} {f g h : List W.Point → ℝ}

/-- **The formal functions are a graded commutative algebra**: they are closed under the product,
which is associative and bilinear, and functions of degrees `m` and `k` commute up to
`(-1) ^ (m k)`. -/
theorem mul_laws (hf : f ∈ formalFunctions W ℝ) (hg : g ∈ formalFunctions W ℝ) :
    mul f g ∈ formalFunctions W ℝ ∧ mul (mul f g) h = mul f (mul g h) ∧
      mul f (g + h) = mul f g + mul f h ∧ mul f one = f ∧
      (HasDegree m f → HasDegree k g →
        mul f g = koszulSign ℝ m k • mul g f ∧ HasDegree (m + k) (mul f g)) := by
  refine ⟨mul_mem hf hg, mul_assoc' f g h, mul_add' f g h, mul_one' f, fun hm hk => ⟨?_, ?_⟩⟩
  · rw [mul_comm_of_twist (twist_of_hasDegree hm) g, twist_of_hasDegree hk m, smul_mul']
  · intro l hl
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    have hd := (length_and_degree_of_mem_splits ht).2
    by_cases h1 : W.listDegree t.1 = m
    · rw [hk t.2.1 (fun h2 => hl (by rw [← hd, h1, h2])), mul_zero, mul_zero]
    · rw [hm t.1 h1, zero_mul, mul_zero]

/-- **A derivative is a graded derivation of the product.** -/
theorem derivative_mul (hm : HasDegree m f) (x : W.Point) (l : List W.Point) :
    mul f g (x :: l) = mul (fun r => f (x :: r)) g l +
      koszulSign ℝ (W.degree x.1) m * mul f (fun r => g (x :: r)) l := by
  rw [mul_cons, twist_of_hasDegree hm, smul_mul']
  rfl

/-! ### The exponential -/

/-- A function of degree zero is not changed by a twist. -/
theorem twist_of_hasDegree_zero (hf : HasDegree 0 f) (b : ℤ) : twist b f = f := by
  rw [twist_of_hasDegree hf, koszulSign_zero_right, one_smul]

/-- **The exponential of functions of degree zero**: it is a formal function, turns sums into
products, and its derivative is that of the exponent times itself. -/
theorem exp_laws (hf : HasDegree 0 f) (hg : HasDegree 0 g) :
    (f ∈ formalFunctions W ℝ → exp f ∈ formalFunctions W ℝ) ∧
      exp (f + g) = mul (exp f) (exp g) ∧
      ∀ x l, exp f (x :: l) = mul (fun r => f (x :: r)) (exp f) l :=
  ⟨fun h => exp_mem h, exp_add (twist_of_hasDegree_zero hf) (twist_of_hasDegree_zero hg),
    exp_cons (twist_of_hasDegree_zero hf)⟩

/-- **The exponential of a function with a constant term**: the solution of `E' = f' E` that has the
value `e ^ f(0)` at zero is `e ^ f(0)` times `exp f`. -/
theorem eq_smul_exp_iff (hf : HasDegree 0 f) (E : List W.Point → ℝ) :
    E [] = Real.exp (f []) ∧ (∀ x l, E (x :: l) = mul (fun r => f (x :: r)) E l) ↔
      E = Real.exp (f []) • exp f := by
  refine ⟨fun ⟨h0, h⟩ => ?_, ?_⟩
  · have h1 : (Real.exp (f []))⁻¹ • E = exp f :=
      eq_exp (twist_of_hasDegree_zero hf) (by simp [h0]) fun x l => by
        rw [Pi.smul_apply, h, mul_smul']
        rfl
    rw [← h1, smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]
  · rintro rfl
    refine ⟨by simp, fun x l => ?_⟩
    rw [Pi.smul_apply, (exp_laws hf hf).2.2, mul_smul']
    rfl

/-- The exponential through the tools of the proofs. -/
theorem exponential_eq_exp (h0 : f [] = 0) : exponential f h0 = exp f := by
  have h : (fun k => if k.length = 0 then 0 else f k) = f := by
    funext k
    rcases k with _ | ⟨y, k⟩ <;> simp [h0]
  unfold exp
  rw [h]
  rfl

/-- **The exponential of functions of degree zero**: it is a formal function, turns sums into
products, and its derivative is that of the exponent times itself. -/
theorem exponential_laws (hf : HasDegree 0 f) (hg : HasDegree 0 g) (f0 : f [] = 0) (g0 : g [] = 0) :
    (f ∈ formalFunctions W ℝ → exponential f f0 ∈ formalFunctions W ℝ) ∧
      exponential (f + g) (by simp [f0, g0]) = mul (exponential f f0) (exponential g g0) ∧
      ∀ x l, exponential f f0 (x :: l) = mul (fun r => f (x :: r)) (exponential f f0) l := by
  simp only [exponential_eq_exp]
  exact exp_laws hf hg

/-- **The exponential of `c + f`** for a constant `c`: the solution of `E' = f' E` with the value
`e ^ c` at zero is `e ^ c` times the exponential of `f`. -/
theorem eq_smul_exponential_iff (hf : HasDegree 0 f) (f0 : f [] = 0) (c : ℝ)
    (E : List W.Point → ℝ) :
    E [] = Real.exp c ∧ (∀ x l, E (x :: l) = mul (fun r => f (x :: r)) E l) ↔
      E = Real.exp c • exponential f f0 := by
  rw [exponential_eq_exp]
  refine ⟨fun ⟨h0, h⟩ => ?_, ?_⟩
  · have h1 : (Real.exp c)⁻¹ • E = exp f :=
      eq_exp (twist_of_hasDegree_zero hf) (by simp [h0]) fun x l => by
        rw [Pi.smul_apply, h, mul_smul']
        rfl
    rw [← h1, smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]
  · rintro rfl
    refine ⟨by simp, fun x l => ?_⟩
    rw [Pi.smul_apply, (exp_laws hf hf).2.2, mul_smul']
    rfl

/-- The product with a coordinate, on a power of the basis vector of an even line. -/
theorem mul_coord_replicate (g : List (lines ![0]).Point → ℝ) (n : ℕ) :
    mul (coord ![0] 0) g (List.replicate (n + 1) (unit ![0] 0)) =
      (n + 1) * g (List.replicate n (unit ![0] 0)) := by
  have h1 : insertion (unit ![0] 0) (coord ![0] 0) = one := by
    funext l
    rcases l with _ | ⟨y, l⟩ <;> simp [insertion, coord, one]
  induction n generalizing g with
  | zero => simp [mul_cons, h1, one, coord]
  | succ n ih =>
    have h2 : twist ((lines ![0]).degree (unit ![0] 0).1) (coord ![0] 0) = coord ![0] 0 :=
      twist_zero _
    rw [List.replicate_succ, mul_cons, h1, one_mul', h2, ih]
    simp only [insertion, List.replicate_succ]
    push_cast
    ring

/-- **All derivatives of `exp x` at zero are one.** -/
theorem exp_coord_replicate (n : ℕ) :
    exp (coord ![0] 0) (List.replicate n (unit ![0] 0)) = 1 := by
  have h0 : HasDegree 0 (coord ![0] 0) := by
    intro l hl
    exact absurd (by simp [GradedSpace.listDegree]) hl
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (fun r => coord ![0] 0 (unit ![0] 0 :: r)) = one := by
      funext l
      rcases l with _ | ⟨y, l⟩ <;> simp [coord, one]
    rw [List.replicate_succ, (exp_laws h0 h0).2.2, h1, one_mul', ih]

open scoped Nat in
/-- **The Gaussian moments**: the derivative of order `2 n` of `exp (x ^ 2 / 2)` at zero is
`(2 n - 1)!!`, and those of odd order are zero. -/
theorem exp_halfSquare_replicate (n : ℕ) :
    exp (ordered ![0] 0 0) (List.replicate (2 * n) (unit ![0] 0)) = (2 * n - 1)‼ ∧
      exp (ordered ![0] 0 0) (List.replicate (2 * n + 1) (unit ![0] 0)) = 0 := by
  have h0 : HasDegree 0 (ordered ![0] 0 0) := by
    intro l hl
    exact absurd (by simp [GradedSpace.listDegree]) hl
  have h1 : (fun r => ordered ![0] 0 0 (unit ![0] 0 :: r)) = coord ![0] 0 := by
    funext l
    rcases l with _ | ⟨⟨j, y⟩, _ | ⟨z, l⟩⟩ <;> simp [coord, ordered]
  have h2 : ∀ m, exp (ordered ![0] 0 0) (List.replicate (m + 2) (unit ![0] 0)) =
      (m + 1) * exp (ordered ![0] 0 0) (List.replicate m (unit ![0] 0)) := fun m => by
    rw [List.replicate_succ, (exp_laws h0 h0).2.2, h1, mul_coord_replicate]
  induction n with
  | zero => simp [exp_cons (twist_of_hasDegree_zero h0), insertion, ordered]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring, h2, ih.1]
      rcases n with _ | n
      · simp
      · rw [show 2 * (n + 1) + 2 - 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        push_cast
        ring
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, h2, ih.2, mul_zero]

open scoped Nat in
/-- **All derivatives of `exp x` at zero are one, and those of `exp (x ^ 2 / 2)` are the Gaussian
moments**: `(2 n - 1)!!` in the order `2 n` and zero in odd orders. -/
theorem exponential_replicate (n : ℕ) :
    let G := exponential (ordered ![0] 0 0) (ordered_nil _ _ _)
    let e := unit ![0] 0
    exponential (coord ![0] 0) (coord_nil _ _) (List.replicate n e) = 1 ∧
      G (List.replicate (2 * n) e) = (2 * n - 1)‼ ∧ G (List.replicate (2 * n + 1) e) = 0 := by
  intro G e
  simp only [G, exponential_eq_exp]
  exact ⟨exp_coord_replicate n, exp_halfSquare_replicate n⟩

/-! ### Power series and exterior algebras -/

open FurtherNotions in
/-- **Formal functions of even coordinates are power series**: the coordinates are the variables,
the product is that of power series and the exponential is that of Mathlib. -/
theorem exists_equiv_mvPowerSeries (n : ℕ) :
    ∃ Φ : formalFunctions (lines fun _ : Fin n => 0) ℝ ≃ₗ[ℝ] MvPowerSeries (Fin n) ℝ,
      (∀ i, Φ ⟨coord _ i, coord_mem _ i⟩ = MvPowerSeries.X i) ∧
      (∀ f g, Φ ⟨mul f.1 g.1, mul_mem f.2 g.2⟩ = Φ f * Φ g) ∧
      ∀ f (h0 : f.1 [] = 0), ∃ h : exponential f.1 h0 ∈ formalFunctions _ ℝ,
        Φ ⟨_, h⟩ = (PowerSeries.exp ℝ).subst (Φ f) := by
  have hW : ∀ i, Even ((lines fun _ : Fin n => 0).degree i) := fun _ => Even.zero
  let c (i : Fin n) : (lines fun _ : Fin n => 0).space i ≃ₗ[ℝ] ℝ := LinearEquiv.refl ℝ ℝ
  obtain ⟨Φ, hΦ⟩ := EvenLines.exists_linearEquiv c hW
  refine ⟨Φ, fun i => (hΦ _).trans ?_, fun f g => ?_, fun f h0 => ?_⟩
  · refine MvPowerSeries.pderiv.ext (fun j => ?_) ?_
    · rw [EvenLines.pderiv_series c hW (coord_mem _ i), MvPowerSeries.pderiv_X]
      have h : insertion (EvenLines.unit c j) (coord (fun _ : Fin n => 0) i) =
          if j = i then pow (coord (fun _ : Fin n => 0) i) 0 else 0 := by
        funext l
        rcases l with _ | ⟨y, l⟩ <;> split_ifs with h <;>
          simp [insertion, coord, pow, one, EvenLines.unit, c, h]
      rw [h]
      split_ifs with h
      · rw [EvenLines.series_pow c hW (coord_mem _ i), pow_zero, h, Pi.single_eq_same]
      · rw [map_zero, Pi.single_eq_of_ne' h]
    · rw [EvenLines.constantCoeff_series, MvPowerSeries.constantCoeff_X]
      rfl
  · rw [hΦ, hΦ, hΦ, EvenLines.series_mul c hW f.2 g.2]
  · have h := exponential_eq_exp h0
    refine ⟨h ▸ exp_mem f.2, ?_⟩
    rw [hΦ, hΦ, ← EvenLines.series_exp c hW f.2 h0]
    simp only [h]

open FurtherNotions in
/-- **Formal functions of odd coordinates are an exterior algebra**: the coordinates are the basis
vectors and the product is that of the exterior algebra. -/
theorem exists_equiv_exteriorAlgebra (n : ℕ) :
    ∃ Φ : formalFunctions (lines fun _ : Fin n => 1) ℝ ≃ₗ[ℝ] ExteriorAlgebra ℝ (Fin n → ℝ),
      (∀ i, Φ ⟨coord _ i, coord_mem _ i⟩ = ExteriorAlgebra.ι ℝ (Pi.single i 1)) ∧
      ∀ f g, Φ ⟨mul f.1 g.1, mul_mem f.2 g.2⟩ = Φ f * Φ g := by
  have hW : ∀ i, Odd ((lines fun _ : Fin n => 1).degree i) := fun _ => odd_one
  let c (i : Fin n) : (lines fun _ : Fin n => 1).space i ≃ₗ[ℝ] ℝ := LinearEquiv.refl ℝ ℝ
  have key : ∃ Ψ : ExteriorAlgebra ℝ (Fin n → ℝ) ≃ₗ[ℝ] formalFunctions (lines fun _ => 1) ℝ,
      ∀ a, (Ψ a).1 = OddLines.function c hW a := by
    obtain ⟨Ψ, hΨ⟩ := OddLines.exists_linearEquiv (W := lines fun _ : Fin n => 1) c hW
    exact ⟨Ψ, hΨ⟩
  obtain ⟨Ψ, hΨ⟩ := key
  refine ⟨Ψ.symm, fun i => ?_, fun f g => ?_⟩
  · rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext (Eq.trans (funext fun l => ?_) (hΨ _).symm)
    rw [OddLines.function_ι (W := lines fun _ : Fin n => 1) c hW (Pi.single i 1)]
    rcases l with _ | ⟨⟨j, v⟩, _ | ⟨y, l⟩⟩
    · rfl
    · by_cases h : j = i
      · simp [OddLines.linear, coord, c, h]
      · simp [OddLines.linear, coord, h]
    · rfl
  · have h := (hΨ _).trans
      (OddLines.function_mul (W := lines fun _ : Fin n => 1) c hW (Ψ.symm f) (Ψ.symm g))
    rw [← hΨ, ← hΨ, Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    exact Ψ.symm_apply_eq.2 (Subtype.ext h.symm)

open FurtherNotions FreeAlgebra in
/-- **The functions of finite order on a finite dimensional space are the graded symmetric
algebra**: the coordinates generate them, and all relations come from `x y = (-1) ^ (|x| |y|) y x`.
-/
theorem exists_gradedSymmetricAlgebra {n : ℕ} (d : Fin n → ℤ) :
    ∃ Φ : RingQuot (fun a b : FreeAlgebra ℝ (Fin n) => ∃ i k, a = ι ℝ i * ι ℝ k ∧
        b = koszulSign ℝ (d i) (d k) • (ι ℝ k * ι ℝ i)) →ₗ[ℝ] formalFunctions (lines d) ℝ,
      Function.Injective Φ ∧
      (∀ f, f ∈ LinearMap.range Φ ↔ ∃ m, ∀ l, m < l.length → f.1 l = 0) ∧
      (∀ i, (Φ (RingQuot.mkAlgHom ℝ _ (ι ℝ i))).1 = coord d i) ∧
      ∀ a b, (Φ (a * b)).1 = mul (Φ a).1 (Φ b).1 := by
  let c (i : Fin n) : (lines d).space i ≃ₗ[ℝ] ℝ := LinearEquiv.refl ℝ ℝ
  let Φ : RingQuot (GradedSymmetric.Exchange d) →ₗ[ℝ] formalFunctions (lines d) ℝ :=
    (GradedSymmetric.function (W := lines d) c).codRestrict _
      (GradedSymmetric.function_mem (W := lines d) c)
  refine ⟨Φ, fun a b h => ?_, fun f => ?_, fun i => ?_, fun a b => ?_⟩
  · exact GradedSymmetric.function_injective (W := lines d) c (congrArg Subtype.val h)
  · have h := GradedSymmetric.mem_range_function_iff (W := lines d) c f.1
    rw [and_iff_right f.2] at h
    rw [← h]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  · refine (GradedSymmetric.function_var (W := lines d) c i).trans (funext fun l => ?_)
    rcases l with _ | ⟨⟨j, v⟩, _ | ⟨y, l⟩⟩
    · rfl
    · by_cases h : j = i
      · simp [GradedSymmetric.coordinate, OddLines.linear, coord, c, h]
      · simp [GradedSymmetric.coordinate, OddLines.linear, coord, h]
    · rfl
  · exact GradedSymmetric.function_mul (W := lines d) c a b

/-- **The parts of every order may be prescribed**, so the formal functions are the completion of
those of finite order. -/
theorem existsUnique_parts {W : GradedSpace.{0}} (F : ℕ → formalFunctions W ℝ) :
    ∃! f : formalFunctions W ℝ, ∀ l, f.1 l = (F l.length).1 l := by
  refine ⟨⟨fun l => (F l.length).1 l, fun pre post i v v' => ?_, fun pre post i a v => ?_,
    fun pre post x y => ?_⟩, fun l => rfl, fun g hg => Subtype.ext (funext hg)⟩
  · simpa using (F (pre.length + (post.length + 1))).2.1 pre post i v v'
  · simpa using (F (pre.length + (post.length + 1))).2.2.1 pre post i a v
  · simpa using (F (pre.length + (post.length + 1 + 1))).2.2.2 pre post x y

/-- The combinations of products of `m` coordinates: the symmetric power of the dual space. -/
def symmetricPower {n : ℕ} (d : Fin n → ℤ) (m : ℕ) : Submodule ℝ (List (lines d).Point → ℝ) :=
  Submodule.span ℝ {g | ∃ w : List (Fin n), w.length = m ∧
    g = w.foldr (fun i => mul (coord d i)) one}

open FurtherNotions in
/-- **The functions vanishing at zero on a space of finite dimension** are the product, over the
orders from one on, of the symmetric powers of the dual space. -/
theorem mem_and_vanishes_iff {n : ℕ} (d : Fin n → ℤ) (f : List (lines d).Point → ℝ) :
    f ∈ formalFunctions (lines d) ℝ ∧ f [] = 0 ↔
      f [] = 0 ∧ ∀ m, ∃ p ∈ symmetricPower d (m + 1), ∀ l, l.length = m + 1 → f l = p l := by
  let c (i : Fin n) : (lines d).space i ≃ₗ[ℝ] ℝ := LinearEquiv.refl ℝ ℝ
  have hc (i : Fin n) : GradedSymmetric.coordinate (W := lines d) c i = coord d i := by
    funext l
    rcases l with _ | ⟨⟨j, v⟩, _ | ⟨y, l⟩⟩
    · rfl
    · by_cases h : j = i
      · simp [GradedSymmetric.coordinate, OddLines.linear, coord, c, h]
      · simp [GradedSymmetric.coordinate, OddLines.linear, coord, h]
    · rfl
  let μ (i : Fin n) : (List (lines d).Point → ℝ) →ₗ[ℝ] (List (lines d).Point → ℝ) :=
    { toFun := mul (coord d i), map_add' := mul_add' _, map_smul' := fun r => mul_smul' r _ }
  have hμ (m : ℕ) (i : Fin n) : symmetricPower d m ≤ (symmetricPower d (m + 1)).comap (μ i) := by
    rw [symmetricPower, Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    exact Submodule.subset_span ⟨i :: w, rfl, rfl⟩
  have hw (m : ℕ) (g : List (lines d).Point → ℝ) :
      GradedSymmetric.function c (GradedSymmetric.words (W := lines d) c m g) ∈
        symmetricPower d m := by
    induction m generalizing g with
    | zero =>
      rw [GradedSymmetric.words, GradedSymmetric.function_algebraMap]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl, rfl⟩)
    | succ m ih =>
      rw [GradedSymmetric.words_succ, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [GradedSymmetric.function_mul, GradedSymmetric.function_var, hc]
      exact hμ m i (ih _)
  have hle (m : ℕ) : symmetricPower d m ≤ formalFunctions (lines d) ℝ := by
    rw [symmetricPower, Submodule.span_le]
    rintro _ ⟨w, -, rfl⟩
    induction w with
    | nil => exact one_mem
    | cons i w ih => exact mul_mem (coord_mem d i) ih
  constructor
  · rintro ⟨hf, h0⟩
    refine ⟨h0, fun m => ⟨(((m + 1).factorial : ℝ))⁻¹ • GradedSymmetric.function c
      (GradedSymmetric.words (W := lines d) c (m + 1) f), Submodule.smul_mem _ _ (hw _ f),
      fun l hl => ?_⟩⟩
    rw [Pi.smul_apply, GradedSymmetric.function_words c hf, if_pos hl, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]
  · rintro ⟨h0, h⟩
    choose p hp hfp using h
    obtain ⟨g, hg, -⟩ := existsUnique_parts (W := lines d) fun m =>
      m.casesOn 0 fun m => ⟨p m, hle _ (hp m)⟩
    have : f = g.1 := funext fun l => by
      rw [hg]
      rcases l with _ | ⟨x, l⟩
      · exact h0
      · exact hfp _ _ rfl
    exact ⟨this ▸ g.2, h0⟩

/-- In finite dimensions a formal function is continuous in every entry. -/
theorem continuous_entry {W : GradedSpace.{0}} {f : List W.Point → ℝ}
    (hf : f ∈ formalFunctions W ℝ) (i : W.Index) [TopologicalSpace (W.space i)]
    [IsTopologicalAddGroup (W.space i)] [ContinuousSMul ℝ (W.space i)] [T2Space (W.space i)]
    [FiniteDimensional ℝ (W.space i)] (pre post : List W.Point) :
    Continuous fun v : W.space i => f (pre ++ ⟨i, v⟩ :: post) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := fun v : W.space i => f (pre ++ ⟨i, v⟩ :: post)
      map_add' := hf.1 pre post i
      map_smul' := hf.2.1 pre post i }

/-! ### Linear vector fields -/

/-- **A derivation obeys the graded Leibniz rule** and the chain rule for the exponential, keeps
formal functions and lowers degrees by `s`. -/
theorem derivation_laws (L : GradedMap W W s) (hm : HasDegree m f) :
    derivation L (mul f g) =
        mul (derivation L f) g + koszulSign ℝ s m • mul f (derivation L g) ∧
      HasDegree (m - s) (derivation L f) ∧
      (m = 0 → derivation L (exp f) = mul (derivation L f) (exp f)) ∧
      (f ∈ formalFunctions W ℝ → derivation L f ∈ formalFunctions W ℝ) := by
  refine ⟨?_, hasDegree_derivation L hm, ?_, fun h => derivation_mem L h⟩
  · rw [BVBFV.derivation_mul, twist_of_hasDegree hm, smul_mul']
  · rintro rfl
    exact derivation_exp L (twist_of_hasDegree_zero hm)

/-- The Euler field, which sends every vector to itself. -/
def euler (W : GradedSpace.{0}) : GradedMap W W 0 where
  components i := [⟨i, LinearMap.id⟩]
  degree_eq i c hc := by simp at hc; simp [hc]

/-- **Euler's identity**: the derivation of the Euler field counts the letters, whatever their
parity. -/
theorem derivation_euler (f : List W.Point → ℝ) (l : List W.Point) :
    derivation (euler W) f l = l.length * f l := by
  induction l generalizing f with
  | nil => simp [derivation_nil]
  | cons x l ih =>
    rw [derivation_cons, ih]
    simp [GradedMap.apply, euler, insertion]
    ring

/-- The composite of two linear vector fields, the first applied first. -/
def composite {s' : ℤ} (L : GradedMap W W s) (L' : GradedMap W W s') :
    GradedMap W W (s + s') where
  components i := (L.components i).flatMap fun c =>
    (L'.components c.1).map fun c' => ⟨c'.1, c'.2 ∘ₗ c.2⟩
  degree_eq i e he := by
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 he
    exact (L'.degree_eq _ c' hc').trans (by rw [L.degree_eq _ c hc, add_assoc])

/-- **The derivations are closed under the graded commutator**, which is the derivation of the
graded commutator of the vector fields; so an odd derivation squares to that of the square. -/
theorem derivation_commutator {s' : ℤ} (L : GradedMap W W s) (L' : GradedMap W W s')
    (f : List W.Point → ℝ) :
    derivation L (derivation L' f) - koszulSign ℝ s s' • derivation L' (derivation L f) =
        derivation (composite L L') f - koszulSign ℝ s s' • derivation (composite L' L) f ∧
      (Odd s → derivation L (derivation L f) = derivation (composite L L) f) := by
  have key {a b : ℤ} (A : GradedMap W W a) (B : GradedMap W W b) (x : W.Point) :
      (composite A B).apply x = (A.apply x).flatMap B.apply := by
    simp only [GradedMap.apply, composite, List.flatMap_map, List.map_flatMap, List.map_map]
    rfl
  refine ⟨FurtherNotions.BVBFV.derivation_derivation_sub L L' _ _ (key L L') (key L' L) f,
    fun hs => ?_⟩
  have h := FurtherNotions.BVBFV.derivation_derivation_sub L L _ _ (key L L) (key L L) f
  rw [koszulSign_eq, if_pos (hs.mul hs)] at h
  funext l
  have h' := congrFun h l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h'
  linarith

/-- The linear map of a graded map on a homogeneous part: the sum of its components. -/
def total (L : GradedMap W' W s) (i : W'.Index) [DecidableEq W.Index] :
    W'.space i →ₗ[ℝ] ⨁ j, W.space j :=
  ((L.components i).map fun c => DirectSum.lof ℝ W.Index W.space c.1 ∘ₗ c.2).sum

/-- A formal function takes the sum over the images of a vector to its value on the total
image. -/
theorem sum_apply_eq [DecidableEq W.Index] (hf : f ∈ formalFunctions W ℝ) (L : GradedMap W' W s)
    (x : W'.Point) (pre post : List W.Point) :
    ((L.apply x).map fun y => f (pre ++ y :: post)).sum =
      DirectSum.toModule ℝ W.Index ℝ
        (fun j => IsLinearMap.mk' (fun v => f (pre ++ ⟨j, v⟩ :: post))
          ⟨hf.1 pre post j, hf.2.1 pre post j⟩) (total L x.1 x.2) := by
  rw [GradedMap.apply, total]
  induction L.components x.1 with
  | nil => simp
  | cons c t ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      LinearMap.add_apply, map_add]
    simp

/-- **Only the sum of the components matters**: two graded maps with the same total map give the
same derivation and the same substitution of formal functions. -/
theorem derivation_eq_of_total_eq [DecidableEq W.Index] {L L' : GradedMap W W s}
    (h : ∀ i, total L i = total L' i) (hf : f ∈ formalFunctions W ℝ) :
    derivation L f = derivation L' f := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have h1 := sum_apply_eq hf L x [] l
    rw [h, ← sum_apply_eq hf L' x [] l] at h1
    rw [derivation_cons, derivation_cons, ih (insertion_mem hf x)]
    exact congrArg (· + _) h1

/-- **Only the sum of the components matters** for a substitution too. -/
theorem comap_eq_of_total_eq [DecidableEq W.Index] {L L' : GradedMap W' W 0}
    (h : ∀ i, total L i = total L' i) (hf : f ∈ formalFunctions W ℝ) :
    comap L f = comap L' f := by
  have swap : ∀ (A B : List (List W.Point)) (F : List W.Point → List W.Point → ℝ),
      (A.map fun a => (B.map (F a)).sum).sum = (B.map fun b => (A.map fun a => F a b).sum).sum :=
    fun A B F => by
      induction A with
      | nil => simp
      | cons a A ih => simp [ih, List.sum_map_add]
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have key : ∀ K : GradedMap W' W 0, ((K.apply x).map fun y => comap L' (insertion y f) l).sum =
        ((L'.choices l).map fun r => ((K.apply x).map fun y => f (y :: r)).sum).sum := fun K => by
      have h1 := swap ((K.apply x).map fun y => [y]) (L'.choices l) fun a r => f (a ++ r)
      simp only [List.map_map, Function.comp_def] at h1
      exact h1
    rw [comap_cons, comap_cons, List.map_congr_left fun y _ => ih (insertion_mem hf y), key, key]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    have h1 := sum_apply_eq hf L x [] r
    rw [h, ← sum_apply_eq hf L' x [] r] at h1
    exact h1

/-- **Graded maps of families are families of linear maps**: up to their total maps, the graded
maps from `V'` to `V` that raise the degrees of coordinates by `s` are the families of linear maps
`φ k : V' k → V (k - s)`. -/
theorem total_family {V' V : ℤ → Type} [∀ k, AddCommGroup (V' k)] [∀ k, Module ℝ (V' k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] :
    (∀ L : GradedMap (family V') (family V) s, ∃! φ : ∀ k, V' k →ₗ[ℝ] V (k - s),
        ∀ k, total L k = DirectSum.lof ℝ ℤ V (k - s) ∘ₗ φ k) ∧
      ∀ φ : ∀ k, V' k →ₗ[ℝ] V (k - s), ∃ L : GradedMap (family V') (family V) s,
        ∀ k, total L k = DirectSum.lof ℝ ℤ V (k - s) ∘ₗ φ k := by
  refine ⟨fun L => ?_, fun φ => ⟨⟨fun k => [⟨k - s, φ k⟩], fun k c hc => ?_⟩, fun k => ?_⟩⟩
  · have h : ∀ k, ∃ ψ : V' k →ₗ[ℝ] V (k - s), total L k = DirectSum.lof ℝ ℤ V (k - s) ∘ₗ ψ := by
      intro k
      have hc := L.degree_eq k
      rw [total]
      generalize L.components k = cs at hc
      induction cs with
      | nil => exact ⟨0, by simp⟩
      | cons c t ih =>
        obtain ⟨ψ, hψ⟩ := ih fun d hd => hc d (List.mem_cons_of_mem _ hd)
        have h1 := hc c List.mem_cons_self
        obtain ⟨j, χ⟩ := c
        obtain rfl : j = k - s := by
          have h2 : -j = -k + s := h1
          linarith
        exact ⟨χ + ψ, by rw [List.map_cons, List.sum_cons, hψ, LinearMap.comp_add]⟩
    choose φ hφ using h
    refine ⟨φ, hφ, fun φ' hφ' => funext fun k => LinearMap.ext fun v => ?_⟩
    have h2 := LinearMap.congr_fun ((hφ' k).symm.trans (hφ k)) v
    exact DirectSum.of_injective (β := V) (k - s) h2
  · obtain rfl := List.mem_singleton.1 hc
    change -(k - s) = -k + s
    ring
  · simp [total]

/-- Two lists of components present the same map when their sums agree. -/
def sameMap (W' W : GradedSpace.{0}) (s : ℤ) [DecidableEq W.Index] : Setoid (GradedMap W' W s) :=
  Setoid.ker fun (L : GradedMap W' W s) i => total L i

/-- **The source's morphisms**: with lists of equal sums identified, the graded maps from the family
`V'` to the family `V` correspond to the families of linear maps `φ k : V' k → V (k - s)`. -/
theorem exists_equiv_family {V' V : ℤ → Type} [∀ k, AddCommGroup (V' k)] [∀ k, Module ℝ (V' k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] :
    ∃ e : Quotient (sameMap (family V') (family V) s) ≃ ∀ k, V' k →ₗ[ℝ] V (k - s),
      ∀ (L : GradedMap (family V') (family V) s) (k : ℤ),
        total L k = DirectSum.lof ℝ ℤ V (k - s) ∘ₗ e (Quotient.mk _ L) k := by
  choose F hF hF' using fun L : GradedMap (family V') (family V) s => total_family.1 L
  beta_reduce at hF hF'
  have h : ∀ L L', F L = F L' ↔ ∀ k, total L k = total L' k := fun L L' =>
    ⟨fun h k => by rw [hF L, hF L', h], fun h => hF' L' _ fun k => by rw [← h, hF L]⟩
  refine ⟨Equiv.ofBijective (Quotient.lift F fun L L' hL => (h L L').2 (congrFun hL))
    ⟨?_, fun φ => ?_⟩, hF⟩
  · rintro ⟨L⟩ ⟨L'⟩ hL
    exact Quotient.sound (funext ((h L L').1 hL))
  · obtain ⟨L, hL⟩ := total_family.2 φ
    exact ⟨Quotient.mk _ L, (hF' L φ hL).symm⟩

/-- **The source's morphisms as graded maps**: the families of linear maps `φ k : V' k → V (k - s)`
are the graded maps from `V'` to `V` with exactly one component on each part. -/
theorem exists_equiv_single {V' V : ℤ → Type} [∀ k, AddCommGroup (V' k)] [∀ k, Module ℝ (V' k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] :
    ∃ e : (∀ k, V' k →ₗ[ℝ] V (k - s)) ≃
        {L : GradedMap (family V') (family V) s // ∀ k, (L.components k).length = 1},
      ∀ φ k, (e φ).1.components k = [⟨k - s, φ k⟩] := by
  let F (φ : ∀ k, V' k →ₗ[ℝ] V (k - s)) :
      {L : GradedMap (family V') (family V) s // ∀ k, (L.components k).length = 1} :=
    ⟨⟨fun k => [⟨k - s, φ k⟩], fun k c hc => by
      obtain rfl := List.mem_singleton.1 hc
      change -(k - s) = -k + s
      ring⟩, fun _ => rfl⟩
  refine ⟨Equiv.ofBijective F ⟨fun φ φ' h => funext fun k => ?_, fun L => ?_⟩, fun _ _ => rfl⟩
  · have h1 := List.singleton_injective (congrFun (congrArg (fun L => L.1.components) h) k)
    exact eq_of_heq (Sigma.mk.inj h1).2
  · have h (k : ℤ) : ∃ φ : V' k →ₗ[ℝ] V (k - s), L.1.components k = [⟨k - s, φ⟩] := by
      obtain ⟨⟨j, φ⟩, hc⟩ := List.length_eq_one_iff.1 (L.2 k)
      obtain rfl : j = k - s := by
        have h1 : -j = -k + s := L.1.degree_eq k _ (hc ▸ List.mem_singleton_self _)
        linarith
      exact ⟨φ, hc⟩
    choose φ hφ using h
    refine ⟨φ, Subtype.ext ?_⟩
    obtain ⟨⟨c, hd⟩, hL⟩ := L
    obtain rfl : c = fun k => [⟨k - s, φ k⟩] := funext hφ
    rfl

end BVBFV.FormalFunctionalSanity

end
