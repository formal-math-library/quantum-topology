/-
Paths of planar Frobenius pieces and their colour kernels.
-/
import Canon.Lemmas.DefectTQFT.FRS.PlanarForest
import Canon.Lemmas.DefectTQFT.FRS.Slicing.SignedRow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Paths of pieces between rows

A path of pieces between two rows has a morphism and a kernel: the count it gives on the colouring
of the upper row from the count that is one at a single colouring of the lower row.  Its count of
any start is the sum over the lower colourings of the start times the kernel.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.Path`: paths, with `eval`, `count`, `cons` and `kernel`.
* `DefectTQFT.FrobeniusNetwork.Path.cup`, `DefectTQFT.FrobeniusNetwork.Path.cap`,
  `DefectTQFT.FrobeniusNetwork.Path.vertex`: the pieces of events.

## Main results

* `DefectTQFT.FrobeniusNetwork.Word.count_append`: the count of a word continued by a path.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FrobeniusNetwork

instance instFintypeCol : ∀ n, Fintype (Col n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => haveI := instFintypeCol n; inferInstanceAs (Fintype (Bool × Col n))

instance instDecidableEqCol : ∀ n, DecidableEq (Col n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => haveI := instDecidableEqCol n; inferInstanceAs (DecidableEq (Bool × Col n))

/-- Paths of pieces from a row of `p` to a row of `q` points. -/
inductive Path (p : ℕ) : ℕ → Type
  | nil : Path p p
  | snoc {q r : ℕ} (π : Path p q) (s : Step q r) : Path p r

/-- The action of a path on counts of colourings. -/
def Path.count {p : ℕ} : ∀ {q : ℕ}, Path p q → (Col p → ℕ) → Col q → ℕ
  | _, .nil, F => F
  | _, .snoc π s, F => s.count (π.count F)

/-- A word continued by a path. -/
def Word.append {p : ℕ} (w : Word p) : ∀ {q : ℕ}, Path p q → Word q
  | _, .nil => w
  | _, .snoc π s => .snoc (Word.append w π) s

/-- The path behind one further strand. -/
def Path.cons {p : ℕ} : ∀ {q : ℕ}, Path p q → Path (p + 1) (q + 1)
  | _, .nil => .nil
  | _, .snoc π s => .snoc π.cons s.cons

theorem Word.count_append {p : ℕ} (w : Word p) : ∀ {q : ℕ} (π : Path p q),
    (w.append π).count = π.count w.count
  | _, .nil => rfl
  | _, .snoc π s => by
    show s.count (w.append π).count = s.count (π.count w.count)
    rw [Word.count_append w π]

/-- A path is linear on counts. -/
theorem Path.count_sum {α : Type*} {p : ℕ} : ∀ {q : ℕ} (π : Path p q) (S : Finset α)
    (F : α → Col p → ℕ) (t : Col q),
    π.count (fun u => ∑ i ∈ S, F i u) t = ∑ i ∈ S, π.count (F i) t
  | _, .nil, _, _, _ => rfl
  | _, .snoc π s, S, F, t => by
    show s.count (π.count fun u => ∑ i ∈ S, F i u) t = ∑ i ∈ S, s.count (π.count (F i)) t
    rw [funext fun u => Path.count_sum π S F u]
    classical
    induction S using Finset.induction_on with
    | empty => simp [Step.count_zero]
    | insert i S hi ih => simp [Finset.sum_insert hi, Step.count_add, ih]

/-- A piece commutes with scaling of counts. -/
theorem Step.count_mul : ∀ {p q : ℕ} (s : Step p q) (a : ℕ) (F : Col p → ℕ) (t : Col q),
    s.count (fun u => a * F u) t = a * s.count F t
  | _, _, .create _, _, _, _ => rfl
  | _, _, .delete _, _, _, _ => by simp [Step.count, Nat.mul_add]
  | _, _, .split _, _, _, (_, _, _) => by simp [Step.count]
  | _, _, .merge _, _, _, _ => rfl
  | _, _, .cons s, a, _, (_, t) => Step.count_mul s a _ t

/-- A path commutes with scaling of counts. -/
theorem Path.count_mul {p : ℕ} : ∀ {q : ℕ} (π : Path p q) (a : ℕ) (F : Col p → ℕ) (t : Col q),
    π.count (fun u => a * F u) t = a * π.count F t
  | _, .nil, _, _, _ => rfl
  | _, .snoc π s, a, F, t => by
    show s.count (π.count fun u => a * F u) t = a * s.count (π.count F) t
    rw [funext fun u => Path.count_mul π a F u, Step.count_mul]

/-- The count of a path on one colouring of the lower row. -/
def Path.kernel {p q : ℕ} (π : Path p q) (h : Col p) (t : Col q) : ℕ :=
  π.count (fun u => if u = h then 1 else 0) t

/-- The count of a path through its kernel. -/
theorem Path.count_eq_sum {p q : ℕ} (π : Path p q) (F : Col p → ℕ) (t : Col q) :
    π.count F t = ∑ h, F h * π.kernel h t := by
  have hF : F = fun u => ∑ h, F h * if u = h then 1 else 0 := funext fun u => by
    simp
  conv_lhs => rw [hF, Path.count_sum]
  exact Finset.sum_congr rfl fun h _ => Path.count_mul π (F h) _ t

/-- The path behind a strand, on counts. -/
theorem Path.count_cons {p : ℕ} : ∀ {q : ℕ} (π : Path p q) (F : Col (p + 1) → ℕ) (a : Bool) (t : Col q),
    π.cons.count F (a, t) = π.count (fun u => F (a, u)) t
  | _, .nil, _, _, _ => rfl
  | _, .snoc π s, F, a, t => by
    show s.count (fun u => π.cons.count F (a, u)) t = s.count (π.count fun u => F (a, u)) t
    rw [funext fun u => Path.count_cons π F a u]

/-- The kernel behind a strand. -/
theorem Path.kernel_cons {p q : ℕ} (π : Path p q) (a b : Bool) (h : Col p) (t : Col q) :
    π.cons.kernel (a, h) (b, t) = if b = a then π.kernel h t else 0 := by
  refine (Path.count_cons π _ b t).trans ?_
  split
  · next e =>
    subst e
    refine congrArg (π.count · t) (funext fun u => ?_)
    by_cases hu : u = h
    · exact (if_pos (congrArg (Prod.mk b) hu)).trans (if_pos hu).symm
    · exact (if_neg fun hbu => hu (congrArg Prod.snd hbu :)).trans (if_neg hu).symm
  · next e =>
    refine (congrArg (π.count · t) (funext fun u => ?_)).trans
      ((Path.count_mul π 0 (fun _ => 0) t).trans (Nat.zero_mul _))
    exact (if_neg fun hu => e (congrArg Prod.fst hu :)).trans (Nat.zero_mul _).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The morphism of a path. -/
def Path.eval {p : ℕ} : ∀ {q : ℕ}, Path p q → (pow A p ⟶ pow A q)
  | _, .nil => 𝟙 (pow A p)
  | _, .snoc π s => π.eval ≫ s.eval A

theorem Word.eval_append {p : ℕ} (w : Word p) : ∀ {q : ℕ} (π : Path p q),
    (w.append π).eval A = w.eval A ≫ π.eval A
  | _, .nil => (Category.comp_id _).symm
  | _, .snoc π s => by
    show (w.append π).eval A ≫ s.eval A = w.eval A ≫ π.eval A ≫ s.eval A
    rw [Word.eval_append w π, Category.assoc]

theorem Path.eval_cons {p : ℕ} : ∀ {q : ℕ} (π : Path p q), π.cons.eval A = A ◁ π.eval A
  | _, .nil => (MonoidalCategory.whiskerLeft_id A (pow A p)).symm
  | _, .snoc π s => by
    show π.cons.eval A ≫ A ◁ s.eval A = A ◁ (π.eval A ≫ s.eval A)
    rw [Path.eval_cons π, MonoidalCategory.whiskerLeft_comp]
    rfl

/-- A copairing put before a row. -/
def Path.cup (n : ℕ) : Path n (n + 1 + 1) := .snoc (.snoc .nil (.create n)) (.split n)

/-- A pairing closing the first two points of a row. -/
def Path.cap (n : ℕ) : Path (n + 1 + 1) n := .snoc (.snoc .nil (.merge n)) (.delete n)

/-- A vertex put before a row. -/
def Path.vertex (n : ℕ) : Path n (n + 1 + 1 + 1) := .snoc (Path.cup n) (.cons (.split n))

theorem Path.eval_cup (n : ℕ) :
    (Path.cup n).eval A = (λ_ (pow A n)).inv ≫ copairing A ▷ pow A n ≫ (α_ _ _ _).hom := by
  show (𝟙 _ ≫ (λ_ (pow A n)).inv ≫ η[A] ▷ pow A n) ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom = _
  rw [copairing, comp_whiskerRight]
  simp only [Category.id_comp, Category.assoc]

theorem Path.eval_cap (n : ℕ) :
    (Path.cap n).eval A = (α_ _ _ _).inv ≫ pairing A ▷ pow A n ≫ (λ_ (pow A n)).hom := by
  show (𝟙 _ ≫ (α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n) ≫ ε[A] ▷ pow A n ≫ (λ_ (pow A n)).hom = _
  rw [pairing, comp_whiskerRight]
  simp only [Category.id_comp, Category.assoc]

theorem Path.kernel_cup (n : ℕ) (h t : Col n) (a b : Bool) :
    (Path.cup n).kernel h (a, b, t) = if a = b ∧ t = h then 1 else 0 := by
  show (if a = b then (if t = h then 1 else 0) else 0) = _
  split <;> simp [*]

theorem Path.kernel_cap (n : ℕ) (h t : Col n) (a b : Bool) :
    (Path.cap n).kernel (a, b, h) t = if a = b ∧ t = h then 1 else 0 := by
  show (if @Eq (Bool × Bool × Col n) (true, true, t) (a, b, h) then 1 else 0) +
    (if @Eq (Bool × Bool × Col n) (false, false, t) (a, b, h) then 1 else 0) = _
  cases a <;> cases b <;> simp [Prod.ext_iff]

end DefectTQFT.FrobeniusNetwork
