/-
The terminal type A module of the marked global minimum.
-/
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.FurtherTheory.BorderedKnot.EmptyLine
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The terminal module

The marked global minimum gets a right differential module over the algebra of the line above it,
free over `F[v]` and with zero differential, on which the upward point acts by zero and the other
one multiplies by `v` for each half weight.

## Main definitions

* `BorderedKnot.DifferentialModule`: right differential modules over a slice algebra, free over
  `F[v]`, with their laws.
* `BorderedKnot.DifferentialModule.IsAdapted`: modules adapted to a one-manifold.
* `BorderedKnot.terminalModule`: the module of the marked minimum.
-/

namespace BorderedKnot

open SliceAlgebra SliceState Polynomial

set_option maxSynthPendingDepth 3

/-- A bigraded, strictly unital right differential module over the slice algebra `B(m, k, S)`
that is free over `F[v]`, `v` of Maslov degree zero and Alexander degree one half: a basis with
idempotents and gradings, the differential and the action of pure elements, with the laws.

See more: ozsvath-szabo-kauffman-states-bordered p.10
See more: ozsvath-szabo-kauffman-states-bordered p.11
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the base is `F[v]` of p.106, the module free on vectors at single idempotents; the Alexander grading set is `ℚ`, the algebra acting by its grading evaluated on the orientation; each bidegree is finite over `F`. -/
structure DifferentialModule (m k : ℕ) (S : Finset ℕ) : Type 1 where
  /-- The basis. -/
  Gen : Type
  /-- The idempotent of a basis vector. -/
  state : Gen → IdemState m k
  /-- The Maslov grading. -/
  maslov : Gen → ℤ
  /-- The Alexander grading. -/
  alexander : Gen → ℚ
  /-- The differential of a basis vector. -/
  diff : Gen → Gen →₀ Polynomial (ZMod 2)
  /-- The product of a basis vector with a pure element. -/
  act : Gen → PureElement m k S → Gen →₀ Polynomial (ZMod 2)
  idempotents : ∀ x a y, act x a y ≠ 0 → a.left = state x ∧ a.right = state y
  diff_idempotents : ∀ x y, diff x y ≠ 0 → state x = state y
  unit : ∀ x, act x (PureElement.idem (state x)) = Finsupp.single x 1
  assoc : ∀ x a b, ((act x a).sum fun y r => r • act y b) =
    extend (act x) (basisElem a * basisElem b)
  diff_sq : ∀ x, ((diff x).sum fun y r => r • diff y) = 0
  leibniz : ∀ x a, ((diff x).sum fun y r => r • act y a) +
    extend (act x) (differential (basisElem a)) = (act x a).sum fun y r => r • diff y
  graded : ∀ x a y n, (act x a y).coeff n ≠ 0 →
    maslov y = maslov x + a.maslov ∧ alexander y + (n : ℚ) / 2 = alexander x + a.alexander
  diff_graded : ∀ x y n, (diff x y).coeff n ≠ 0 →
    maslov y = maslov x - 1 ∧ alexander y + (n : ℚ) / 2 = alexander x
  finite_pieces : ∀ d s,
    {p : Gen × ℕ | maslov p.1 = d ∧ alexander p.1 + (p.2 : ℚ) / 2 = s}.Finite

namespace DifferentialModule

variable {m k : ℕ} {S : Finset ℕ}

/-- The action, extended linearly to the algebra. -/
noncomputable def actOn (T : DifferentialModule m k S) (x : T.Gen) :
    SliceAlgebra m k S →ₗ[SliceField] T.Gen →₀ Polynomial (ZMod 2) :=
  extend (T.act x)

/-- The operations of the type A module: the differential without inputs, the action with one
input, and zero with more inputs. -/
noncomputable def op (T : DifferentialModule m k S) (x : T.Gen) :
    List (PureElement m k S) → T.Gen →₀ Polynomial (ZMod 2)
  | [] => T.diff x
  | [a] => T.act x a
  | _ :: _ :: _ => 0

/-- The Alexander grading lifts to a grading by `H¹(W, ∂W; ℚ)`, for a one-manifold `W` that is
bounded by the points of the line and oriented by the upward ones.  A class is given by its values
on the arcs, each of which has one upward end `j` and one other end `i`.  The values of a basis
vector `x` add up to its Alexander grading, inputs add the difference of their weights at `i` and
at `j`, and `v` counts one half on a single arc, the marked one. -/
def IsMultigraded (T : DifferentialModule m k S) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  DAOperations.IsOrientedMatching 0 ∅ m S W ∧
    ∃ marked ∈ S ∩ Finset.Icc 1 m, ∃ gr : T.Gen → ℕ → ℚ,
      (∀ x, ∑ j ∈ S ∩ Finset.Icc 1 m, gr x j = T.alexander x) ∧
      ∀ x as y n, (T.op x as y).coeff n ≠ 0 →
        ∀ j ∈ S ∩ Finset.Icc 1 m, ∀ i, W (Sum.inr j) = Sum.inr i →
          gr y j + (if j = marked then (n : ℚ) / 2 else 0) =
            gr x j + ((DAOperations.inputWeight as i : ℚ) - DAOperations.inputWeight as j) / 2

/-- Every module over a line of two points, one of them upward, is graded by the interval that
joins the two. -/
@[simp]
theorem isMultigraded_minimumArcs (T : DifferentialModule 2 k S) :
    T.IsMultigraded (minimumArcs 1) ↔ (1 ∈ S ↔ 2 ∉ S) := by
  refine ⟨fun h => by simpa using h.1, fun hS => ?_⟩
  obtain ⟨j, i, hj, hW, hi⟩ : ∃ j i, S ∩ Finset.Icc 1 2 = {j} ∧
      minimumArcs 1 (Sum.inr j) = Sum.inr i ∧
      ∀ a : PureElement 2 k S, a.alexander = ((a.totalWeight i : ℚ) - a.totalWeight j) / 2 := by
    have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
    by_cases h : 1 ∈ S
    · refine ⟨1, 2, by ext t; simp [h12]; grind, by simp [minimumArcs], fun a => ?_⟩
      rw [PureElement.alexander, h12, Finset.sum_pair (by decide), if_pos h, if_neg (hS.1 h)]
      ring
    · refine ⟨2, 1, by ext t; simp [h12]; grind, by simp [minimumArcs], fun a => ?_⟩
      rw [PureElement.alexander, h12, Finset.sum_pair (by decide), if_neg h, if_pos (by tauto)]
      ring
  refine ⟨by simpa using hS, j, by simp [hj], fun x _ => T.alexander x, fun x => by simp [hj],
    fun x as y n h j' hj' i' hi' => ?_⟩
  obtain rfl : j' = j := by simpa [hj] using hj'
  obtain rfl : i' = i := Sum.inr_injective (hi'.symm.trans hW)
  match as, h with
  | [], h => simp [DAOperations.inputWeight, T.diff_graded x y n h]
  | [a], h => simp [DAOperations.inputWeight, T.graded x a y n h, hi a]
  | _ :: _ :: _, h => exact absurd (coeff_zero n) h

/-- The module is adapted to the one-manifold `W`, which is the interval of the marked minimum
unless another one is given: its basis is finite, its Alexander grading lifts to a grading by
`H¹(W, ∂W; ℚ)`, and the differential and the action respect the Maslov and the Alexander grading,
as they do in every differential module.

See more: ozsvath-szabo-kauffman-states-bordered p.46
See more: ozsvath-szabo-kauffman-states-bordered p.96
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: without outgoing strands a type DA bimodule is a type A module (p.96), here a differential module free over polynomials in `v` (p.106), `v` being 1/2 on one marked arc; finite dimensional means finite over them; a class is a function on the arcs, upward points negative; `W` defaults to one minimum. -/
def IsAdapted (T : DifferentialModule m k S) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ := minimumArcs 1) : Prop :=
  Finite T.Gen ∧ T.IsMultigraded W ∧
    (∀ x y n, (T.diff x y).coeff n ≠ 0 →
      T.maslov y = T.maslov x - 1 ∧ T.alexander y + (n : ℚ) / 2 = T.alexander x) ∧
    ∀ x a y n, (T.act x a y).coeff n ≠ 0 →
      T.maslov y = T.maslov x + a.maslov ∧
        T.alexander y + (n : ℚ) / 2 = T.alexander x + a.alexander

end DifferentialModule

/-- The upward point of the line above the marked minimum. -/
def terminalUp (S : Finset ℕ) : ℕ :=
  if 2 ∈ S then 2 else 1

/-- The downward point of the line above the marked minimum. -/
def terminalDown (S : Finset ℕ) : ℕ :=
  if 2 ∈ S then 1 else 2

/-- A state of the terminal module: the middle interval, or the outer one next to the downward
point. -/
def IsTerminalState (S : Finset ℕ) (x : IdemState 2 1) : Prop :=
  x.1 = {1} ∨ x.1 = {if 2 ∈ S then 0 else 2}

instance decidableIsTerminalState (S : Finset ℕ) (x : IdemState 2 1) :
    Decidable (IsTerminalState S x) :=
  inferInstanceAs (Decidable (_ ∨ _))

open Classical in
/-- The product of a generator with a pure element: zero if the element has an exterior generator
or weight at the upward point, and otherwise `v` to the power of twice the weight at the downward
point times the generator at its right state. -/
noncomputable def terminalAct (S : Finset ℕ) (x : {x : IdemState 2 1 // IsTerminalState S x})
    (a : PureElement 2 1 S) :
    {x : IdemState 2 1 // IsTerminalState S x} →₀ Polynomial (ZMod 2) :=
  if h : a.left = x.1 ∧ IsTerminalState S a.right ∧ a.gens = ∅ ∧ a.weight (terminalUp S) = 0 then
    Finsupp.single ⟨a.right, h.2.1⟩ (X ^ a.weight (terminalDown S))
  else 0

/-- Close runs between the states of the terminal module pass the upward point. -/
theorem not_vanishes_terminal {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) {x z : IdemState 2 1}
    (hx : IsTerminalState S x) (hz : IsTerminalState S z) {W : ℕ → ℕ}
    (hW : W (terminalUp S) = 0) : ¬ Vanishes 2 x.1 z.1 W := by
  unfold IsTerminalState at hx hz
  unfold terminalUp at hW
  rintro (hc | ⟨i, j, hij, hj, hi, hjm, hrun⟩)
  · refine hc fun a => ?_
    rcases hS with rfl | rfl <;> rcases hx with hx | hx <;> rcases hz with hz | hz <;>
      simp only [hx, hz, countFrom, Finset.filter_singleton] <;> split_ifs <;> simp <;>
      simp at * <;> omega
  · rcases hS with rfl | rfl <;> simp only [Finset.mem_singleton] at hW hx hz <;>
      simp only [OfNat.ofNat_ne_one, if_false, if_true] at hW hx hz
    · have hi1 : 1 ≤ i := by
        by_contra h'
        have := (hrun 1 (by omega) (by omega)).2
        omega
      obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 2 := by omega
      have := (hrun 2 (by omega) le_rfl).1
      rcases hx with hx | hx <;> rcases hz with hz | hz <;>
        simp_all [countFrom, Finset.filter_singleton]
    · have hj1 : j ≤ 1 := by
        by_contra h'
        have := (hrun 2 (by omega) (by omega)).2
        omega
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      have := (hrun 1 (by omega) le_rfl).1
      rcases hx with hx | hx <;> rcases hz with hz | hz <;>
        simp_all [countFrom, Finset.filter_singleton]

/-- A state outside the terminal module is a step away across the upward point. -/
theorem one_le_weight_up {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (p : PureElement 2 1 S)
    (hl : IsTerminalState S p.left) (hr : ¬ IsTerminalState S p.right) :
    1 ≤ p.weight (terminalUp S) := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 p.right.card
  have he2 : e ≤ 2 := p.right.le e (by simp [he])
  have := p.min_le (terminalUp S)
  unfold IsTerminalState at hl hr
  unfold terminalUp at this ⊢
  rw [he] at hr this
  simp only [Finset.singleton_inj] at hr
  rcases hS with rfl | rfl <;> rcases hl with hl | hl <;> rw [hl] at this <;>
    interval_cases e <;> simp_all [countFrom, Finset.filter_singleton]

/-- The gradings of a pure element that acts on the terminal module. -/
theorem terminal_gradings {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) {a : PureElement 2 1 S}
    (hg : a.gens = ∅) (hw : a.weight (terminalUp S) = 0) :
    a.maslov = 0 ∧ a.alexander = (a.weight (terminalDown S) : ℚ) / 2 := by
  rcases hS with rfl | rfl <;>
    simp_all [terminalUp, terminalDown, PureElement.maslov, PureElement.alexander,
      PureElement.totalWeight, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]

/-- The action is associative. -/
theorem terminalAct_assoc {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (x : {x : IdemState 2 1 // IsTerminalState S x}) (a b : PureElement 2 1 S) :
    ((terminalAct S x a).sum fun y r => r • terminalAct S y b) =
      extend (terminalAct S x) (basisElem a * basisElem b) := by
  rw [mul_def, mulHom_basisElem]
  by_cases ha : a.left = x.1 ∧ IsTerminalState S a.right ∧ a.gens = ∅ ∧
      a.weight (terminalUp S) = 0
  · obtain ⟨h1, h2, h3, h4⟩ := ha
    rw [terminalAct, dif_pos ⟨h1, h2, h3, h4⟩, Finsupp.sum_single_index (by simp)]
    by_cases hb : b.left = a.right ∧ IsTerminalState S b.right ∧ b.gens = ∅ ∧
        b.weight (terminalUp S) = 0
    · obtain ⟨g1, g2, g3, g4⟩ := hb
      rw [terminalAct, dif_pos ⟨g1, g2, g3, g4⟩, Finsupp.smul_single, smul_eq_mul, ← pow_add]
      have hv := not_vanishes_terminal hS (h1 ▸ x.2 : IsTerminalState S a.left) g2
        (W := fun t => a.weight t + b.weight t) (by simp [h4, g4])
      have he := PureElement.map_mul a b
      rw [SlicePure.mul, SlicePure.keep,
        if_pos ⟨congrArg Subtype.val g1.symm, by simp [PureElement.toPure, h3]⟩] at he
      cases hab : PureElement.mul a b with
      | none =>
        rw [hab] at he
        simp only [Option.map_none, eq_comm (a := none), ite_eq_left_iff, reduceCtorEq,
          imp_false, not_not] at he
        exact absurd he hv
      | some r =>
        rw [hab, if_neg (show ¬ Vanishes 2 a.toPure.left b.toPure.right
          (fun t => a.toPure.weight t + b.toPure.weight t) from hv), Option.map_some,
          Option.some_inj] at he
        have hl : r.left = a.left := Subtype.ext (congrArg SlicePure.left he)
        have hr : r.right = b.right := Subtype.ext (congrArg SlicePure.right he)
        have hw : r.weight = fun t => a.weight t + b.weight t := congrArg SlicePure.weight he
        have hg : r.gens = a.gens ∪ b.gens := congrArg SlicePure.gens he
        rw [ofOption, extend_basisElem, terminalAct, dif_pos ⟨hl.trans h1, hr ▸ g2,
          by simp [hg, h3, g3], by simp [hw, h4, g4]⟩]
        simp only [hr, hw]
    · rw [terminalAct, dif_neg hb, smul_zero]
      cases hab : PureElement.mul a b with
      | none => simp [ofOption]
      | some r =>
        obtain ⟨hmid, hl, hr, hw, hg⟩ := of_mul_some hab
        rw [ofOption, extend_basisElem, terminalAct, dif_neg]
        rintro ⟨-, e2, e3, e4⟩
        rw [hg, Finset.union_eq_empty] at e3
        simp only [hw, add_eq_zero] at e4
        exact hb ⟨hmid.symm, hr ▸ e2, e3.2, e4.2⟩
  · rw [terminalAct, dif_neg ha, Finsupp.sum_zero_index]
    cases hab : PureElement.mul a b with
    | none => simp [ofOption]
    | some r =>
      obtain ⟨-, hl, hr, hw, hg⟩ := of_mul_some hab
      rw [ofOption, extend_basisElem, terminalAct, dif_neg]
      rintro ⟨e1, e2, e3, e4⟩
      rw [hg, Finset.union_eq_empty] at e3
      simp only [hw, add_eq_zero] at e4
      refine ha ⟨hl ▸ e1, ?_, e3.1, e4.1⟩
      by_contra hn
      have := one_le_weight_up hS a (by rw [← hl, e1]; exact x.2) hn
      omega
where
  of_mul_some {a b r : PureElement 2 1 S} (h : PureElement.mul a b = some r) :
      a.right = b.left ∧ r.left = a.left ∧ r.right = b.right ∧
        (r.weight = fun t => a.weight t + b.weight t) ∧ r.gens = a.gens ∪ b.gens := by
    unfold PureElement.mul PureElement.ofData at h
    split at h
    · rename_i hc
      split at h <;> cases h
      exact ⟨hc.1, rfl, rfl, rfl, rfl⟩
    · cases h

/-- A derivative acts by zero. -/
theorem terminalAct_differential {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (x : {x : IdemState 2 1 // IsTerminalState S x}) (a : PureElement 2 1 S) :
    extend (terminalAct S x) (differential (basisElem a)) = 0 := by
  rw [differential, extend_basisElem, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  cases hd : PureElement.deriv j a with
  | none => simp [ofOption]
  | some u =>
    have hju : j = terminalUp S := by
      have hjS := (Finset.mem_inter.1 (a.gens_subset hj)).1
      rcases hS with rfl | rfl <;> simpa [terminalUp] using hjS
    have hu2 : u.weight (terminalUp S) ≠ 0 := by
      unfold PureElement.deriv PureElement.ofData at hd
      rw [if_pos hj] at hd
      split at hd <;> cases hd
      simp [SlicePure.raise, hju]
    rw [ofOption, extend_basisElem, terminalAct, dif_neg fun e => hu2 e.2.2.2]

open Classical in
/-- The terminal type A module over `B(2, 1, {2})` or `B(2, 1, {1})`, free over `F[v]` on `X` at
the state `{1}` and `Y` at the outer interval next to the downward point, both of bidegree zero,
with zero differential: `X L_1 = v Y` and `Y R_1 = v X` for `S = {2}`, so that the variable of the
downward point multiplies by `v ^ 2`, while the exterior generator and the variable of the upward
point act by zero.

See more: ozsvath-szabo-kauffman-states-bordered p.96
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the Alexander graded module of p.106; `v = 1` gives the formulas of p.96 and `v = 0` those of the associated graded module. -/
noncomputable abbrev terminalModule (S : Finset ℕ) (hS : S = {1} ∨ S = {2}) :
    DifferentialModule 2 1 S where
  Gen := {x : IdemState 2 1 // IsTerminalState S x}
  state x := x.1
  maslov _ := 0
  alexander _ := 0
  diff _ := 0
  act := terminalAct S
  idempotents x a y h := by
    unfold terminalAct at h
    split at h
    · rename_i hc
      obtain rfl : ⟨a.right, hc.2.1⟩ = y := by
        by_contra hne
        exact h (Finsupp.single_eq_of_ne (Ne.symm hne))
      exact ⟨hc.1, rfl⟩
    · exact absurd rfl h
  diff_idempotents _ _ h := absurd rfl h
  unit x := by
    rw [terminalAct, dif_pos ⟨rfl, x.2, rfl, rfl⟩]
    exact congrArg _ (pow_zero _)
  assoc := terminalAct_assoc hS
  diff_sq _ := Finsupp.sum_zero_index
  leibniz x a := by
    rw [Finsupp.sum_zero_index, zero_add, terminalAct_differential hS]
    simp
  graded x a y n h := by
    unfold terminalAct at h
    split at h
    · rename_i hc
      rw [Finsupp.single_apply] at h
      split at h
      · rw [coeff_X_pow] at h
        obtain rfl : n = a.weight (terminalDown S) := by
          by_contra hne
          exact h (if_neg hne)
        rw [(terminal_gradings hS hc.2.2.1 hc.2.2.2).1,
          (terminal_gradings hS hc.2.2.1 hc.2.2.2).2]
        simp
      · exact absurd (coeff_zero n) h
    · exact absurd (coeff_zero n) h
  diff_graded _ _ n h := absurd (coeff_zero n) h
  finite_pieces d s := by
    refine (Set.finite_univ.prod (Set.finite_Iic ⌈2 * s⌉₊)).subset fun p hp => ⟨trivial, ?_⟩
    obtain ⟨-, hp⟩ := hp
    have h1 := Nat.le_ceil (2 * s)
    simp only [Set.mem_Iic]
    exact_mod_cast (show (p.2 : ℚ) ≤ ⌈2 * s⌉₊ by linarith)

noncomputable instance terminalModule.genFintype (S : Finset ℕ) (hS : S = {1} ∨ S = {2}) :
    Fintype (terminalModule S hS).Gen :=
  Fintype.ofFinite {x : IdemState 2 1 // IsTerminalState S x}

end BorderedKnot
