/-
The structure relation of a box product of two bimodules given by their coefficients.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Abel

/-!
# The relation of a box product

Over the field with two elements, a differential algebra with a chosen basis is given by the
coefficients `mul` and `d` of its product and differential, and the operations of a bimodule of
type DA by a function that takes a generator and a list of basis elements to a combination of
pairs of an output basis element and a generator.  Lists of basis elements span the bar
construction, whose differential is `BorderedKnot.Coefficients.barD`.

The main result says that the box product of two such bimodules satisfies the structure relation,
provided the sums defining it are finite.  A type D structure is the case with no inputs, so the
same result gives the square zero of the box product of a module with a type D structure.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Coefficients.relation_box`: the relation of a box product.
* `BorderedKnot.Coefficients.iterate_barD`: iterated operations commute with the bar differential.
* `BorderedKnot.Coefficients.iterate_split`: iterated operations respect cutting of lists.
-/

open Finsupp Filter Finset

namespace BorderedKnot.Coefficients

variable {X Y Z W α β γ G H : Type*}

/-- The linear extension to combinations of a function on basis elements. -/
noncomputable def spread (f : X → Y →₀ ZMod 2) : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) f

/-- The value of a linear extension, as a sum. -/
theorem spread_apply (f : X → Y →₀ ZMod 2) (v : X →₀ ZMod 2) :
    spread f v = v.sum fun a c => c • f a :=
  Finsupp.linearCombination_apply _ _

/-- A linear extension on a basis element. -/
@[simp]
theorem spread_single (f : X → Y →₀ ZMod 2) (a : X) : spread f (single a 1) = f a := by
  simp [spread]

/-- A linear extension after a linear extension. -/
theorem spread_spread (g : Y → Z →₀ ZMod 2) (f : X → Y →₀ ZMod 2) (v : X →₀ ZMod 2) :
    spread g (spread f v) = spread (fun a => spread g (f a)) v := by
  induction v using Finsupp.induction_linear <;> simp_all [spread]

/-- A linear extension after a change of basis elements. -/
@[simp]
theorem spread_mapDomain (g : Y → Z →₀ ZMod 2) (e : X → Y) (v : X →₀ ZMod 2) :
    spread g (mapDomain e v) = spread (fun a => g (e a)) v :=
  Finsupp.linearCombination_mapDomain _ _ _

/-- A change of basis elements after a linear extension. -/
@[simp]
theorem mapDomain_spread (e : Y → Z) (f : X → Y →₀ ZMod 2) (v : X →₀ ZMod 2) :
    mapDomain e (spread f v) = spread (fun a => mapDomain e (f a)) v := by
  induction v using Finsupp.induction_linear <;> simp_all [spread, mapDomain_add, mapDomain_smul]

/-- Linear extensions of a sum. -/
theorem spread_add (f g : X → Y →₀ ZMod 2) (v : X →₀ ZMod 2) :
    spread (fun a => f a + g a) v = spread f v + spread g v := by
  simp only [spread_apply, smul_add, Finsupp.sum_add]

/-- The linear extension of zero. -/
@[simp]
theorem spread_zero (v : X →₀ ZMod 2) : spread (fun _ => (0 : Y →₀ ZMod 2)) v = 0 := by
  simp [spread_apply]

/-- Linear extensions agree when the functions do on the support. -/
theorem spread_congr {f g : X → Y →₀ ZMod 2} {v : X →₀ ZMod 2}
    (h : ∀ a ∈ v.support, f a = g a) : spread f v = spread g v := by
  simp only [spread_apply]
  exact Finsupp.sum_congr fun a ha => by rw [h a ha]

/-- A linear extension vanishes when the function does on the support. -/
theorem spread_eq_zero {f : X → Y →₀ ZMod 2} {v : X →₀ ZMod 2}
    (h : ∀ a ∈ v.support, f a = 0) : spread f v = 0 :=
  (spread_congr h).trans (spread_zero v)

/-- Linear extensions in two independent variables commute. -/
theorem spread_comm (k : X → W → Y →₀ ZMod 2) (v : X →₀ ZMod 2) (w : W →₀ ZMod 2) :
    spread (fun a => spread (k a) w) v = spread (fun b => spread (fun a => k a b) v) w := by
  simp only [spread_apply, Finsupp.smul_sum, smul_smul]
  rw [Finsupp.sum_comm]
  exact Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => by rw [mul_comm]

/-- A finite sum of linear extensions. -/
theorem sum_spread {ι : Type*} (s : Finset ι) (f : ι → X → Y →₀ ZMod 2) (v : X →₀ ZMod 2) :
    spread (fun a => ∑ i ∈ s, f i a) v = ∑ i ∈ s, spread (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, spread_add, ih]

/-- A function on the first of two coordinates, the second being carried along. -/
noncomputable def onFst (f : X → Y →₀ ZMod 2) (p : X × W) : Y × W →₀ ZMod 2 :=
  mapDomain (fun a => (a, p.2)) (f p.1)

/-- The sum over the ways of cutting a list into a first and a second part. -/
def splitSum {M : Type*} [AddCommMonoid M] : (List α → List α → M) → List α → M
  | f, [] => f [] []
  | f, a :: r => f [] (a :: r) + splitSum (fun u v => f (a :: u) v) r

section Split

variable {M : Type*} [AddCommMonoid M]

/-- Cutting sums agree when the summands do. -/
theorem splitSum_congr {f g : List α → List α → M} (as : List α)
    (h : ∀ u v, f u v = g u v) : splitSum f as = splitSum g as := by
  rw [funext fun u => funext (h u)]

/-- Cutting sums are additive. -/
theorem splitSum_add (f g : List α → List α → M) (as : List α) :
    splitSum (fun u v => f u v + g u v) as = splitSum f as + splitSum g as := by
  induction as generalizing f g with
  | nil => rfl
  | cons a r ih => simp only [splitSum, ih]; abel

/-- The cutting sum of zero. -/
@[simp]
theorem splitSum_zero (as : List α) : splitSum (fun _ _ => (0 : M)) as = 0 := by
  induction as with
  | nil => rfl
  | cons a r ih => simp [splitSum, ih]

/-- Finite sums commute with cutting sums. -/
theorem splitSum_sum {ι : Type*} (s : Finset ι) (f : ι → List α → List α → M) (as : List α) :
    splitSum (fun u v => ∑ i ∈ s, f i u v) as = ∑ i ∈ s, splitSum (f i) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih => simp only [splitSum, ih, Finset.sum_add_distrib]

/-- Additive maps commute with cutting sums. -/
theorem map_splitSum {N : Type*} [AddCommMonoid N] (L : M →+ N) (f : List α → List α → M)
    (as : List α) : L (splitSum f as) = splitSum (fun u v => L (f u v)) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih => simp only [splitSum, map_add, ih]

/-- A cutting sum whose summands vanish unless the second part is empty. -/
theorem splitSum_of_snd (f : List α → List α → M) (as : List α)
    (h : ∀ u a v, f u (a :: v) = 0) : splitSum f as = f as [] := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih => simp only [splitSum, h, zero_add, ih _ fun u b v => h (a :: u) b v]

/-- A cutting sum whose summands vanish unless the first part is empty. -/
theorem splitSum_of_fst (f : List α → List α → M) (as : List α)
    (h : ∀ a u v, f (a :: u) v = 0) : splitSum f as = f [] as := by
  cases as with
  | nil => rfl
  | cons a r => simp [splitSum, h]

/-- Cutting into three parts does not depend on the order of cutting. -/
theorem splitSum_assoc (f : List α → List α → List α → M) (as : List α) :
    splitSum (fun u v => splitSum (f u) v) as =
      splitSum (fun w v => splitSum (fun u t => f u t v) w) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih =>
    simp only [splitSum, ih fun u => f (a :: u), splitSum_add]
    abel

end Split

/-- A linear extension commutes with cutting sums. -/
theorem spread_splitSum (g : Y → Z →₀ ZMod 2) (f : List α → List α → Y →₀ ZMod 2)
    (as : List α) : spread g (splitSum f as) = splitSum (fun u v => spread g (f u v)) as :=
  map_splitSum (spread g).toAddMonoidHom f as

/-- A linear extension of a cutting sum. -/
theorem spread_fun_splitSum (f : X → List α → List α → Y →₀ ZMod 2) (as : List α)
    (v : X →₀ ZMod 2) :
    spread (fun a => splitSum (f a) as) v = splitSum (fun p q => spread (fun a => f a p q) v) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a r ih => simp only [splitSum, spread_add, ih]

section Bar

variable (mul : α → α → α →₀ ZMod 2) (d : α → α →₀ ZMod 2)

/-- The sum over the entries of a list of their differentials. -/
noncomputable def dList : List α → List α →₀ ZMod 2
  | [] => 0
  | a :: r => mapDomain (· :: r) (d a) + mapDomain (a :: ·) (dList r)

/-- The sum over adjacent entries of a list of their products. -/
noncomputable def pList : List α → List α →₀ ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: r => mapDomain (· :: r) (mul a b) + mapDomain (a :: ·) (pList (b :: r))

/-- The differential of the bar construction. -/
noncomputable def barD (as : List α) : List α →₀ ZMod 2 :=
  dList d as + pList mul as

/-- The differential of a list is made of lists that are not empty. -/
theorem spread_barD_eq_zero (g : List α → Y →₀ ZMod 2) (hg : ∀ a r, g (a :: r) = 0) :
    ∀ as, spread g (barD mul d as) = 0
  | [] => by simp [barD, dList, pList]
  | [a] => by simp [barD, dList, pList, hg]
  | a :: b :: r => by simp [barD, dList, pList, hg]

/-- The differentials of entries respect cutting. -/
theorem spread_splitSum_dList (f : List α → List α → Y →₀ ZMod 2) (as : List α) :
    spread (splitSum f) (dList d as) = splitSum
      (fun u v => spread (fun u' => f u' v) (dList d u) + spread (f u) (dList d v)) as := by
  induction as generalizing f with
  | nil => simp [dList, splitSum]
  | cons a r ih =>
    simp only [dList, map_add, spread_mapDomain, splitSum, spread_add, map_zero, zero_add,
      spread_fun_splitSum, ih fun u => f (a :: u), splitSum_add]
    abel

/-- The products of adjacent entries respect cutting. -/
theorem spread_splitSum_pList (f : List α → List α → Y →₀ ZMod 2) (as : List α) :
    spread (splitSum f) (pList mul as) = splitSum
      (fun u v => spread (fun u' => f u' v) (pList mul u) + spread (f u) (pList mul v)) as := by
  induction as generalizing f with
  | nil => simp [pList, splitSum]
  | cons a r ih =>
    cases r with
    | nil => simp [pList, splitSum]
    | cons b r =>
      simp only [pList, map_add, spread_mapDomain, spread_add, splitSum, map_zero, zero_add,
        spread_fun_splitSum]
      have h := ih fun u => f (a :: u)
      simp only [splitSum, splitSum_add] at h
      simp only [splitSum_add]
      rw [h, show pList mul ([] : List α) = 0 from rfl, map_zero, zero_add]
      abel

/-- The differential of the bar construction respects cutting. -/
theorem spread_splitSum_barD (f : List α → List α → Y →₀ ZMod 2) (as : List α) :
    spread (splitSum f) (barD mul d as) = splitSum
      (fun u v => spread (fun u' => f u' v) (barD mul d u) + spread (f u) (barD mul d v)) as := by
  simp only [barD, map_add, spread_splitSum_dList, spread_splitSum_pList, splitSum_add]
  abel

end Bar

section Relation

variable (mulA : α → α → α →₀ ZMod 2) (dA : α → α →₀ ZMod 2)
  (mulB : β → β → β →₀ ZMod 2) (dB : β → β →₀ ZMod 2)

/-- An operation followed by another, with the two outputs multiplied. -/
noncomputable def pairing (y : H → List α → β × H →₀ ZMod 2) (h : H) (u v : List α) :
    β × H →₀ ZMod 2 :=
  spread (fun p => spread (fun q => mapDomain (fun e => (e, q.2)) (mulB p.1 q.1)) (y p.2 v))
    (y h u)

/-- The left hand side of the structure relation at a generator and a list of inputs. -/
noncomputable def relation (y : H → List α → β × H →₀ ZMod 2) (h : H) (as : List α) :
    β × H →₀ ZMod 2 :=
  spread (onFst dB) (y h as) + spread (y h) (barD mulA dA as) + splitSum (pairing mulB y h) as

/-- Prepends an entry to the first coordinate. -/
def consFst (b : β) (p : List β × H) : List β × H := (b :: p.1, p.2)

variable (y : H → List α → β × H →₀ ZMod 2)

open Classical in
/-- The operations applied repeatedly, `n` times, the outputs being listed. -/
noncomputable def iterate : ℕ → H → List α → List β × H →₀ ZMod 2
  | 0, h, as => if as = [] then single ([], h) 1 else 0
  | n + 1, h, as =>
    splitSum (fun u v => spread (fun p => mapDomain (consFst p.1) (iterate n p.2 v)) (y h u)) as

/-- One application of the operations. -/
theorem iterate_one (h : H) (as : List α) :
    iterate y 1 h as = mapDomain (fun p => ([p.1], p.2)) (y h as) := by
  rw [iterate, splitSum_of_snd _ as fun u a v => by simp [iterate]]
  simp [iterate, consFst, spread, Finsupp.linearCombination_apply, mapDomain]

/-- The combination that prepends an output to an iterate of the remaining inputs. -/
noncomputable def prepend (n : ℕ) (v : List α) (p : β × H) : List β × H →₀ ZMod 2 :=
  mapDomain (consFst p.1) (iterate y n p.2 v)

/-- One more application of the operations. -/
theorem iterate_succ (n : ℕ) (h : H) :
    iterate y (n + 1) h = splitSum fun u v => spread (prepend y n v) (y h u) := rfl

/-- A change of basis elements as a linear extension. -/
theorem mapDomain_eq_spread (e : X → Y) (v : X →₀ ZMod 2) :
    mapDomain e v = spread (fun a => single (e a) 1) v := by
  simp [spread_apply, mapDomain]

/-- A change of basis elements commutes with cutting sums. -/
theorem mapDomain_splitSum (e : Y → Z) (f : List α → List α → Y →₀ ZMod 2) (as : List α) :
    mapDomain e (splitSum f as) = splitSum (fun u v => mapDomain e (f u v)) as :=
  map_splitSum (mapDomain.addMonoidHom e) f as

/-- A change of basis elements in two variables, read in either order. -/
theorem spread_mapDomain_comm (e : X → W → Z) (r : W →₀ ZMod 2) (s : X →₀ ZMod 2) :
    spread (fun a => mapDomain (fun b => e b a) s) r =
      spread (fun b => mapDomain (e b) r) s := by
  simp only [mapDomain_eq_spread]
  exact spread_comm _ _ _

/-- The list differential of a list with an entry prepended. -/
theorem onFst_dList_consFst (b : β) (q : List β × H) :
    onFst (dList dB) (consFst b q) =
      mapDomain (fun e => consFst e q) (dB b) + mapDomain (consFst b) (onFst (dList dB) q) := by
  simp only [onFst, consFst, dList, mapDomain_add, ← mapDomain_comp, Function.comp_def]

/-- The products of a list with two entries prepended. -/
theorem onFst_pList_consFst (b c : β) (q : List β × H) :
    onFst (pList mulB) (consFst b (consFst c q)) =
      mapDomain (fun e => consFst e q) (mulB b c) +
        mapDomain (consFst b) (onFst (pList mulB) (consFst c q)) := by
  simp only [onFst, consFst, pList, mapDomain_add, ← mapDomain_comp, Function.comp_def]

/-- The list differential of a prepended iterate. -/
theorem spread_dList_prepend (n : ℕ) (v : List α) (p : β × H) :
    spread (onFst (dList dB)) (prepend y n v p) =
      spread (prepend y n v) (onFst dB p) +
        mapDomain (consFst p.1) (spread (onFst (dList dB)) (iterate y n p.2 v)) := by
  simp only [prepend, spread_mapDomain, onFst_dList_consFst, spread_add, mapDomain_spread]
  congr 1
  rw [spread_mapDomain_comm]
  simp only [onFst, spread_mapDomain, prepend]

/-- The products of a prepended iterate. -/
theorem spread_pList_prepend (n : ℕ) (v : List α) (p : β × H) :
    spread (onFst (pList mulB)) (prepend y (n + 1) v p) =
      splitSum (fun s t => spread (fun q => spread (fun e => prepend y n t (e, q.2))
        (mulB p.1 q.1)) (y p.2 s)) v +
        mapDomain (consFst p.1) (spread (onFst (pList mulB)) (iterate y (n + 1) p.2 v)) := by
  rw [prepend, iterate_succ]
  simp only [spread_splitSum, mapDomain_splitSum, mapDomain_spread,
    ← splitSum_add]
  refine splitSum_congr _ fun s t => ?_
  simp only [spread_spread, ← spread_add]
  refine spread_congr fun q _ => ?_
  simp only [prepend, spread_mapDomain, onFst_pList_consFst, spread_add]
  congr 1
  rw [spread_mapDomain_comm]

/-- A linear extension applied to an operation followed by another. -/
theorem spread_pairing (g : β × H → Z →₀ ZMod 2) (h : H) (u v : List α) :
    spread g (pairing mulB y h u v) =
      spread (fun p => spread (fun q => spread (fun e => g (e, q.2)) (mulB p.1 q.1)) (y p.2 v))
        (y h u) := by
  simp only [pairing, spread_spread, spread_mapDomain]

/-- Iterated operations commute with the bar differential: their list differential, with the
products of the next iterate, is their value on the differential of the inputs. -/
theorem iterate_barD (hy : ∀ h as, relation mulA dA mulB dB y h as = 0) (n : ℕ) (h : H)
    (as : List α) :
    spread (onFst (dList dB)) (iterate y n h as) +
        spread (onFst (pList mulB)) (iterate y (n + 1) h as) =
      spread (iterate y n h) (barD mulA dA as) := by
  induction n generalizing h as with
  | zero =>
    rw [spread_barD_eq_zero _ _ _ (fun a r => by simp [iterate]), iterate_one, spread_mapDomain]
    by_cases has : as = [] <;> simp [iterate, has, onFst, dList, pList]
  | succ n ih =>
    have hrel : ∀ u, spread (onFst dB) (y h u) + splitSum (pairing mulB y h) u =
        spread (y h) (barD mulA dA u) := fun u => by
      have := hy h u
      rw [relation, add_right_comm, ← ZModModule.sub_eq_add, sub_eq_zero] at this
      exact this
    have hassoc : splitSum (fun w v => spread (prepend y n v) (splitSum (pairing mulB y h) w)) as =
        splitSum (fun u v => spread (fun p => splitSum (fun s t => spread (fun q =>
          spread (fun e => prepend y n t (e, q.2)) (mulB p.1 q.1)) (y p.2 s)) v) (y h u)) as := by
      simp only [spread_splitSum]
      rw [← splitSum_assoc fun u s t => spread (prepend y n t) (pairing mulB y h u s)]
      refine splitSum_congr as fun u v => ?_
      rw [spread_fun_splitSum]
      exact splitSum_congr v fun s t => spread_pairing mulB y _ h u s
    rw [iterate_succ y n h, spread_splitSum_barD, iterate_succ y (n + 1) h]
    simp only [spread_splitSum, spread_spread, spread_dList_prepend, spread_pList_prepend,
      spread_add, splitSum_add]
    rw [← hassoc, add_add_add_comm, ← splitSum_add, ← splitSum_add]
    congr 1
    · refine splitSum_congr _ fun u v => ?_
      rw [← spread_spread, ← map_add, hrel, spread_spread]
    · refine splitSum_congr _ fun u v => ?_
      rw [← spread_add]
      rw [spread_comm]
      refine spread_congr fun p _ => ?_
      rw [← mapDomain_add, ih, mapDomain_spread]
      rfl

end Relation

section Coproduct

variable (y : H → List α → β × H →₀ ZMod 2)

/-- Iterated operations respect cutting: cutting the outputs is cutting the inputs and iterating
on both sides. -/
theorem iterate_split (n : ℕ) (h : H) (as : List α) (F : List β → List β → H → Z →₀ ZMod 2) :
    spread (fun p => splitSum (fun a b => F a b p.2) p.1) (iterate y n h as) =
      ∑ ij ∈ antidiagonal n, splitSum (fun u v => spread (fun p => spread (fun q => F p.1 q.1 q.2)
        (iterate y ij.2 p.2 v)) (iterate y ij.1 h u)) as := by
  induction n generalizing h as F with
  | zero =>
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [splitSum_of_fst _ as fun a u v => by simp [iterate]]
    by_cases has : as = [] <;> simp [iterate, has, splitSum]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    have h0 : splitSum (fun u v => spread (fun p => spread (fun q => F p.1 q.1 q.2)
          (iterate y (n + 1) p.2 v)) (iterate y 0 h u)) as =
        spread (fun q => F [] q.1 q.2) (iterate y (n + 1) h as) := by
      rw [splitSum_of_fst _ as fun a u v => by simp [iterate]]
      simp [iterate]
    have hsucc : ∀ i j, splitSum (fun u v => spread (fun p => spread (fun q => F p.1 q.1 q.2)
          (iterate y j p.2 v)) (iterate y (i + 1) h u)) as =
        splitSum (fun u v => spread (fun b => splitSum (fun s t => spread (fun p => spread
          (fun q => F (b.1 :: p.1) q.1 q.2) (iterate y j p.2 t)) (iterate y i b.2 s)) v)
            (y h u)) as := fun i j => by
      simp only [iterate_succ y i h, spread_splitSum, spread_fun_splitSum]
      rw [← splitSum_assoc fun u s t => spread (fun p => spread (fun q => F p.1 q.1 q.2)
        (iterate y j p.2 t)) (spread (prepend y i s) (y h u))]
      refine splitSum_congr as fun u v => splitSum_congr v fun s t => ?_
      simp only [prepend, spread_spread, spread_mapDomain, consFst]
    rw [h0]
    simp only [hsucc]
    simp only [iterate_succ y n h, spread_splitSum, spread_spread, prepend, spread_mapDomain,
      consFst, splitSum, spread_add, splitSum_add]
    rw [← splitSum_sum]
    congr 1
    refine splitSum_congr as fun u v => ?_
    rw [← sum_spread]
    exact spread_congr fun b _ => ih b.2 v fun p q r => F (b.1 :: p) q r

end Coproduct

section Box

variable (mulA : α → α → α →₀ ZMod 2) (dA : α → α →₀ ZMod 2)
  (mulB : β → β → β →₀ ZMod 2) (dB : β → β →₀ ZMod 2)
  (mulC : γ → γ → γ →₀ ZMod 2) (dC : γ → γ →₀ ZMod 2)
  (x : G → List β → γ × G →₀ ZMod 2) (y : H → List α → β × H →₀ ZMod 2)

/-- An operation of the outer bimodule on listed outputs of the inner one. -/
noncomputable def thenOp (g : G) (p : List β × H) : γ × (G × H) →₀ ZMod 2 :=
  mapDomain (fun q => (q.1, (q.2, p.2))) (x g p.1)

/-- The part of the box product in which the inner bimodule acts `n` times. -/
noncomputable def term (n : ℕ) (gh : G × H) (as : List α) : γ × (G × H) →₀ ZMod 2 :=
  spread (thenOp x gh.1) (iterate y n gh.2 as)

/-- The outer bimodule is finite on the inner one: from each generator and each list of inputs,
long lists of outputs of the inner one, and their products of adjacent entries, act by zero. -/
def FiniteOn : Prop :=
  ∀ g h as, ∀ᶠ n in atTop, ∀ p ∈ (iterate y n h as).support,
    x g p.1 = 0 ∧ ∀ q ∈ (pList mulB p.1).support, x g q = 0

variable {mulB x y}

/-- Under the finiteness hypothesis the parts with many inner steps vanish. -/
theorem FiniteOn.eventually_term (hf : FiniteOn mulB x y) (gh : G × H) (as : List α) :
    ∀ᶠ n in atTop, term x y n gh as = 0 :=
  (hf gh.1 gh.2 as).mono fun _ hn => spread_eq_zero fun p hp => by
    simp [thenOp, (hn p hp).1]

/-- Cutting sums of eventually equal summands are eventually equal. -/
theorem eventually_splitSum {M : Type*} [AddCommMonoid M] (F : ℕ → List α → List α → M)
    (F' : List α → List α → M) (h : ∀ u v, ∀ᶠ N in atTop, F N u v = F' u v) (as : List α) :
    ∀ᶠ N in atTop, splitSum (F N) as = splitSum F' as := by
  induction as generalizing F F' with
  | nil => exact h [] []
  | cons a r ih =>
    filter_upwards [h [] (a :: r), ih (fun N u => F N (a :: u)) (fun u => F' (a :: u))
      fun u v => h (a :: u) v] with N h1 h2
    simp [splitSum, h1, h2]

/-- A sum over pairs with bounded total is eventually the product of the two sums, when the
entries vanish for large first and, for each first, for large second argument. -/
theorem eventually_sum_antidiagonal {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (h1 : ∀ᶠ i in atTop, ∀ j, f i j = 0) (h2 : ∀ i, ∀ᶠ j in atTop, f i j = 0) :
    ∀ᶠ K in atTop, ∀ᶠ N in atTop,
      ∑ n ∈ range N, ∑ ij ∈ antidiagonal n, f ij.1 ij.2 = ∑ i ∈ range K, ∑ j ∈ range K, f i j := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 h1
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((range A).eventually_all.2 fun i _ => h2 i)
  refine eventually_atTop.2 ⟨A + B, fun K hK => eventually_atTop.2 ⟨K + K, fun N hN => ?_⟩⟩
  rw [← Finset.sum_product', ← Finset.sum_biUnion]
  · symm
    apply Finset.sum_subset
    · intro ij hij
      simp only [Finset.mem_product, Finset.mem_range] at hij
      exact Finset.mem_biUnion.2 ⟨ij.1 + ij.2, by simp; omega, by simp⟩
    · intro ij _ hij
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hij
      by_cases hi : A ≤ ij.1
      · exact hA _ hi _
      · exact hB _ (by omega) _ (Finset.mem_range.2 (by omega))
  · intro n _ n' _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_antidiagonal]
    omega

/-- The relation of the outer bimodule, summed over lists of outputs of the inner one. -/
theorem term_relation (hx : ∀ g bs, relation mulB dB mulC dC x g bs = 0) (n : ℕ) (gh : G × H)
    (as : List α) :
    spread (onFst dC) (term x y n gh as) +
        (spread (fun p => spread (fun bs => thenOp x gh.1 (bs, p.2)) (dList dB p.1))
          (iterate y n gh.2 as) +
        spread (fun p => spread (fun bs => thenOp x gh.1 (bs, p.2)) (pList mulB p.1))
          (iterate y n gh.2 as)) +
      ∑ ij ∈ antidiagonal n, splitSum (fun u v => spread (fun P => spread (fun Q =>
        mapDomain (fun e => (e, Q.2)) (mulC P.1 Q.1)) (term x y ij.2 P.2 v))
          (term x y ij.1 gh u)) as = 0 := by
  have hsplit : ∑ ij ∈ antidiagonal n, splitSum (fun u v => spread (fun P => spread (fun Q =>
        mapDomain (fun e => (e, Q.2)) (mulC P.1 Q.1)) (term x y ij.2 P.2 v))
          (term x y ij.1 gh u)) as =
      spread (fun p => splitSum (fun a b => mapDomain (fun q => (q.1, (q.2, p.2)))
        (pairing mulC x gh.1 a b)) p.1) (iterate y n gh.2 as) := by
    rw [iterate_split y n gh.2 as fun a b h' => mapDomain (fun q => (q.1, (q.2, h')))
      (pairing mulC x gh.1 a b)]
    refine Finset.sum_congr rfl fun ij _ => splitSum_congr as fun u v => ?_
    simp only [term, thenOp, pairing, spread_spread, spread_mapDomain, mapDomain_spread,
      ← mapDomain_comp, Function.comp_def]
    refine spread_congr fun p _ => ?_
    exact spread_comm _ _ _
  rw [hsplit, term, spread_spread, ← spread_add, ← spread_add, ← spread_add]
  refine spread_eq_zero fun p _ => ?_
  have := congrArg (mapDomain fun q => (q.1, (q.2, p.2))) (hx gh.1 p.1)
  simp only [relation, barD, map_add, mapDomain_add, mapDomain_zero, mapDomain_spread,
    mapDomain_splitSum] at this
  convert this using 4
  · simp only [thenOp, spread_mapDomain, onFst, ← mapDomain_comp, Function.comp_def]
  all_goals rfl

/-- The box product of two bimodules satisfies the structure relation, when the outer one is
finite on the inner one and the box product has as operations the eventual values of the sums
over the number of inner steps. -/
theorem relation_box (hx : ∀ g bs, relation mulB dB mulC dC x g bs = 0)
    (hy : ∀ h as, relation mulA dA mulB dB y h as = 0) (hf : FiniteOn mulB x y)
    (z : G × H → List α → γ × (G × H) →₀ ZMod 2)
    (hz : ∀ gh as, ∀ᶠ N in atTop, z gh as = ∑ n ∈ range N, term x y n gh as) (gh : G × H)
    (as : List α) : relation mulA dA mulC dC z gh as = 0 := by
  set ξ : ℕ → List α → List α → γ × (G × H) →₀ ZMod 2 := fun n u v =>
    ∑ ij ∈ antidiagonal n, spread (fun P => spread (fun Q =>
      mapDomain (fun e => (e, Q.2)) (mulC P.1 Q.1)) (term x y ij.2 P.2 v))
        (term x y ij.1 gh u) with hξ
  -- products of two values are eventually the sums with bounded total
  have hzz : ∀ u v, ∀ᶠ N in atTop, ∑ n ∈ range N, ξ n u v = pairing mulC z gh u v := by
    intro u v
    have hK := eventually_sum_antidiagonal (fun i j => spread (fun P => spread (fun Q =>
      mapDomain (fun e => (e, Q.2)) (mulC P.1 Q.1)) (term x y j P.2 v)) (term x y i gh u))
      ((hf.eventually_term gh u).mono fun i hi j => by simp [hi])
      (fun i => ((term x y i gh u).support.eventually_all.2
        fun P _ => hf.eventually_term P.2 v).mono fun j hj =>
          spread_eq_zero fun P hP => by simp [hj P hP])
    obtain ⟨K, hK, hzu, hzv⟩ := (hK.and ((hz gh u).and
      ((z gh u).support.eventually_all.2 fun P _ => hz P.2 v))).exists
    filter_upwards [hK] with N hN
    rw [hξ, hN, pairing,
      spread_congr (g := fun P => spread (fun Q => mapDomain (fun e => (e, Q.2)) (mulC P.1 Q.1))
        (∑ j ∈ range K, term x y j P.2 v)) fun P hP => by rw [hzv P hP]]
    simp only [map_sum, sum_spread]
    rw [hzu, Finset.sum_comm]
    simp only [map_sum]
  have hzD : ∀ᶠ N in atTop, spread (z gh) (barD mulA dA as) =
      ∑ n ∈ range N, spread (term x y n gh) (barD mulA dA as) := by
    filter_upwards [(barD mulA dA as).support.eventually_all.2 fun bs _ => hz gh bs] with N hN
    rw [← sum_spread]
    exact spread_congr hN
  have hP : ∀ᶠ n in atTop, spread (fun p => spread (fun bs => thenOp x gh.1 (bs, p.2))
      (pList mulB p.1)) (iterate y n gh.2 as) = 0 :=
    (hf gh.1 gh.2 as).mono fun n hn => spread_eq_zero fun p hp => spread_eq_zero fun q hq => by
      simp [thenOp, (hn p hp).2 q hq]
  obtain ⟨N, h1, h2, h3, h4⟩ := ((hz gh as).and (hzD.and ((eventually_splitSum
    (fun N u v => ∑ n ∈ range N, ξ n u v) (pairing mulC z gh) hzz as).and hP))).exists
  rw [relation, h1, h2, ← h3, splitSum_sum, map_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  -- shift the products of adjacent outputs by one step
  set Pt : ℕ → γ × (G × H) →₀ ZMod 2 := fun n => spread (fun p => spread (fun bs =>
    thenOp x gh.1 (bs, p.2)) (pList mulB p.1)) (iterate y n gh.2 as) with hPt
  have hP0 : Pt 0 = 0 := by
    rw [hPt]
    simp only [iterate]
    split_ifs <;> simp [pList]
  have hD : ∀ n, spread (term x y n gh) (barD mulA dA as) =
      spread (fun p => spread (fun bs => thenOp x gh.1 (bs, p.2)) (dList dB p.1))
        (iterate y n gh.2 as) + Pt (n + 1) := fun n => by
    have := congrArg (spread (thenOp x gh.1)) (iterate_barD mulA dA mulB dB y hy n gh.2 as)
    simp only [map_add, spread_spread, onFst, spread_mapDomain] at this
    rw [hPt]
    exact this.symm
  have hshift : ∑ n ∈ range N, Pt (n + 1) = ∑ n ∈ range N, Pt n := by
    have := Finset.sum_range_succ' Pt N
    rw [Finset.sum_range_succ, show Pt N = 0 from h4, hP0, add_zero, add_zero] at this
    exact this.symm
  simp only [hD, Finset.sum_add_distrib, hshift]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [hξ]
  simp only [splitSum_sum]
  exact term_relation dB mulC dC hx n gh as

end Box

end BorderedKnot.Coefficients
