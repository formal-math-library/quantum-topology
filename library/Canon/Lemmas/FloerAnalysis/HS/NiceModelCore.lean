/-
The seven small regions of the nice pants model and their non-negative domains of index one.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The core of the nice model of a handleslide

In a pair of pants with inner circles `A`, `B` let `G` be a round circle that leaves out the
outer caps of `A` and of `B`, and `K` one inside `G` about `A` that cuts the inner cap of `B` and
leaves out a larger cap of `A`.  The families are `(A, B)` and `(G, K)`.  They meet at
`p± = A ∩ G`, `q± = B ∩ G`, `e± = A ∩ K`, `f± = B ∩ K`.  The picture is drawn with the plane
oriented clockwise: the sign `true` and the name `upper` tell what lies below the axis in the
standard orientation of the plane.  A generator is a pair `(p, f)` or a pair `(q, e)`.

Seven regions have no basepoint: the bigons `capA` (inside `A`, outside `G`), `capB` (inside `B`,
outside `G`), `capK` (inside `B` and `K`), and the squares `stripA` (inside `A`, between `G` and
`K`), `stripK` (inside `K`, outside `A` and `B`), `upper` and `lower` (the two halves of the
pants inside `G`, outside `K`).  A domain without basepoints is a choice of seven integers
subject to the corner equations at the eight crossings; four times its index is a linear form.

This file is finite bookkeeping: it lists the non-negative domains of index one and draws the
consequences for the parities of their numbers.

## Main results

* `FloerAnalysis.NiceModel.index_pos`: a non-zero non-negative domain has positive index.
* `FloerAnalysis.NiceModel.ncard_indexOne`: the parities of the numbers of those of index one.
-/

namespace FloerAnalysis.NiceModel

/-- A generator of the core: the first entry chooses between `(p, f)` (true) and `(q, e)`
(false), the other two are the signs of the two points. -/
abbrev Gen : Type := Bool × Bool × Bool

/-- A pair `(p, f)` of the given signs. -/
abbrev genPF (i j : Bool) : Gen := (true, i, j)

/-- A pair `(q, e)` of the given signs. -/
abbrev genQE (i j : Bool) : Gen := (false, i, j)

/-- Coefficients on the seven regions without basepoints. -/
@[ext]
structure Coeff where
  /-- The bigon inside `A` and outside `G`. -/
  capA : ℤ
  /-- The bigon inside `B` and outside `G`. -/
  capB : ℤ
  /-- The bigon inside `B` and inside `K`. -/
  capK : ℤ
  /-- The square inside `A` between `G` and `K`. -/
  stripA : ℤ
  /-- The square inside `K` outside `A` and `B`. -/
  stripK : ℤ
  /-- The upper square inside `G`, outside `K`, `A` and `B`. -/
  upper : ℤ
  /-- The lower square inside `G`, outside `K`, `A` and `B`. -/
  lower : ℤ
  deriving DecidableEq

/-- The number of times the generator passes through `p` of the given sign. -/
def atP (x : Gen) (s : Bool) : ℤ := if x.1 ∧ x.2.1 = s then 1 else 0

/-- The number of times the generator passes through `f` of the given sign. -/
def atF (x : Gen) (s : Bool) : ℤ := if x.1 ∧ x.2.2 = s then 1 else 0

/-- The number of times the generator passes through `q` of the given sign. -/
def atQ (x : Gen) (s : Bool) : ℤ := if ¬x.1 ∧ x.2.1 = s then 1 else 0

/-- The number of times the generator passes through `e` of the given sign. -/
def atE (x : Gen) (s : Bool) : ℤ := if ¬x.1 ∧ x.2.2 = s then 1 else 0

/-- The corner equations of a domain from `x` to `y` at the eight crossings. -/
def IsCoreDomain (x y : Gen) (c : Coeff) : Prop :=
  c.stripA - c.capA - c.upper = -(atP x true - atP y true) ∧
  c.stripA - c.capA - c.lower = atP x false - atP y false ∧
  -c.capB - c.upper = atQ x true - atQ y true ∧
  -c.capB - c.lower = -(atQ x false - atQ y false) ∧
  c.upper - c.stripA - c.stripK = -(atE x true - atE y true) ∧
  c.lower - c.stripA - c.stripK = atE x false - atE y false ∧
  c.capK + c.upper - c.stripK = atF x true - atF y true ∧
  c.capK + c.lower - c.stripK = -(atF x false - atF y false)

instance (x y : Gen) (c : Coeff) : Decidable (IsCoreDomain x y c) := by
  unfold IsCoreDomain; infer_instance

/-- Four times the sum of the means of the coefficients at the points of a generator. -/
def pointSum (x : Gen) (c : Coeff) : ℤ :=
  let side : Bool → ℤ := fun s => if s then c.upper else c.lower
  if x.1 then (c.capA + c.stripA + side x.2.1) + (c.capK + c.stripK + side x.2.2)
  else (c.capB + side x.2.1) + (c.stripA + c.stripK + side x.2.2)

/-- Four times the index of a domain: the three bigons have Euler measure one half. -/
def indexFour (x y : Gen) (c : Coeff) : ℤ :=
  2 * c.capA + 2 * c.capB + 2 * c.capK + pointSum x c + pointSum y c

/-- All coefficients are non-negative. -/
def IsNonneg (c : Coeff) : Prop :=
  0 ≤ c.capA ∧ 0 ≤ c.capB ∧ 0 ≤ c.capK ∧ 0 ≤ c.stripA ∧ 0 ≤ c.stripK ∧ 0 ≤ c.upper ∧ 0 ≤ c.lower

instance (c : Coeff) : Decidable (IsNonneg c) := by
  unfold IsNonneg; infer_instance

/-- The solution of the corner equations with given coefficients on `capB` and `stripA`. -/
def ofParam (x y : Gen) (b s : ℤ) : Coeff where
  capB := b
  stripA := s
  upper := -b - (atQ x true - atQ y true)
  lower := -b + (atQ x false - atQ y false)
  capA := s - (-b - (atQ x true - atQ y true)) + (atP x true - atP y true)
  stripK := (-b - (atQ x true - atQ y true)) - s + (atE x true - atE y true)
  capK := -s + (atE x true - atE y true) + (atF x true - atF y true)

/-- The candidates: the solutions with small parameters. -/
def candidates (x y : Gen) : List Coeff :=
  ([0, 1] : List ℤ).flatMap fun b => ([0, 1, 2] : List ℤ).map (ofParam x y b)

/-- A non-negative domain is one of the candidates. -/
theorem mem_candidates {x y : Gen} {c : Coeff} (h : IsCoreDomain x y c) (hc : IsNonneg c) :
    c ∈ candidates x y := by
  obtain ⟨hp, hp', hq, hq', he, he', hf, hf'⟩ := h
  obtain ⟨hA, hB, hK, hS, hT, hU, hL⟩ := hc
  have h01 : ∀ (g : Gen) (s : Bool), (0 ≤ atP g s ∧ atP g s ≤ 1) ∧ (0 ≤ atQ g s ∧ atQ g s ≤ 1) ∧
      (0 ≤ atE g s ∧ atE g s ≤ 1) ∧ (0 ≤ atF g s ∧ atF g s ≤ 1) := by decide
  obtain ⟨xp, xq, xe, xf⟩ := h01 x true
  obtain ⟨yp, yq, ye, yf⟩ := h01 y true
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  refine ⟨c.capB, by omega, c.stripA, by omega, ?_⟩
  ext <;> simp only [ofParam] <;> omega

/-- The non-negative domains of index one from `x` to `y`. -/
def indexOne (x y : Gen) : Finset Coeff :=
  ((candidates x y).filter fun c => IsNonneg c ∧ indexFour x y c = 4 ∧ IsCoreDomain x y c).toFinset

/-- `indexOne` holds exactly the non-negative domains of index one. -/
theorem mem_indexOne {x y : Gen} {c : Coeff} :
    c ∈ indexOne x y ↔ IsCoreDomain x y c ∧ IsNonneg c ∧ indexFour x y c = 4 := by
  simp only [indexOne, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩, fun h => ⟨mem_candidates h.1 h.2.1, h.2.1, h.2.2, h.1⟩⟩

set_option maxRecDepth 100000 in
/-- **Positive index.**  A non-negative domain is zero, from a generator to itself, or has index
at least one. -/
theorem index_pos {x y : Gen} {c : Coeff} (h : IsCoreDomain x y c) (hc : IsNonneg c) :
    c = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ x = y ∨ 4 ≤ indexFour x y c := by
  have key : ∀ x y : Gen, ∀ c ∈ candidates x y, IsNonneg c → IsCoreDomain x y c →
      4 ≤ indexFour x y c ∨ c = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ x = y := by decide +kernel
  exact (key x y c (mem_candidates h hc) hc h).symm

/-- The parity of the number of non-negative index one domains. -/
def matrix (x y : Gen) : ZMod 2 := (indexOne x y).card

set_option maxRecDepth 100000 in
/-- **The parities.**  The non-negative domains of index one are, mod two, the entries listed in
the definition of the differential of the model. -/
theorem ncard_indexOne (x y : Gen) :
    matrix x y =
      if (x, y) ∈ ([(genPF true true, genPF false true), (genPF true true, genPF true false),
        (genPF true true, genQE true true), (genPF false true, genPF false false),
        (genPF false true, genQE true false), (genPF true false, genPF false false),
        (genPF true false, genQE true false), (genQE false true, genQE true true),
        (genQE false true, genPF true false), (genQE false true, genPF false true),
        (genQE false false, genQE true false), (genQE false false, genPF false false)] :
          List (Gen × Gen)) then 1 else 0 := by
  revert x y
  decide +kernel

end FloerAnalysis.NiceModel
