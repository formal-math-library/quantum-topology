/-
The differential graded algebra of a horizontal slice of a knot diagram.
-/
import Canon.Lemmas.BorderedKnot.SliceProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Abel

/-!
# The algebra of a slice

A horizontal line meets a knot diagram in `m` points, which cut it into the intervals `0, …, m`.
The algebra `SliceAlgebra m k S` of Ozsváth and Szabó is a differential graded algebra over the
field with two elements.  Its idempotents are the sets of `k` intervals, the exterior generators
`C_j` sit at the positions `j` of a set `S`, the upward points, and it has the basis of pure
elements: two states, a monomial in the variables `U_t` that is not killed by a generating
interval, and a set of exterior generators.

Weights are kept doubled, so that they are natural numbers.

## Main definitions

* `BorderedKnot.IdemState`: idempotent states.
* `BorderedKnot.PureElement`: pure elements.
* `BorderedKnot.SliceAlgebra`: the algebra, with its ring structure.
* `BorderedKnot.SliceAlgebra.differential`: the differential.
* `BorderedKnot.PureElement.maslov`, `BorderedKnot.PureElement.alexander`: the gradings.
-/

namespace BorderedKnot

open SliceState

/-- An idempotent state of a slice with `m` points: `k` of the intervals `0, …, m`. Such states are
the increasing sequences `0 ≤ x_1 < ⋯ < x_k ≤ m` of the source, by
`ComparisonTheorems.SliceAlgebra.exists_equiv_strictMono`, and their elements of the algebra are
orthogonal idempotents with sum one (`BorderedKnot.idem_orthogonal`).

See more: ozsvath-szabo-kauffman-states-bordered p.29 -/
abbrev IdemState (m k : ℕ) : Type :=
  {x : Finset ℕ // x ∈ (Finset.range (m + 1)).powersetCard k}

theorem IdemState.le {m k : ℕ} (x : IdemState m k) : ∀ a ∈ x.1, a ≤ m := fun a ha => by
  have := (Finset.mem_powersetCard.1 x.2).1 ha
  simpa [Nat.lt_succ_iff] using this

theorem IdemState.card {m k : ℕ} (x : IdemState m k) : x.1.card = k :=
  (Finset.mem_powersetCard.1 x.2).2

/-- A pure element of the algebra of a slice: two states that are close enough, the doubled
weight of its monomial part, which is at least the minimal relative weight of the two states and
congruent to it modulo two and is not killed by a generating interval, and the set of the
exterior generators `C_j` that divide it. The pure elements correspond one to one to the basis
vectors `φ^{x,y}(p) ∏_{j ∈ J} C_j` of the source
(`ComparisonTheorems.SliceAlgebra.exists_equiv_pureElement`).

See more: ozsvath-szabo-kauffman-states-bordered p.33
Convention: the monomial `φ^{x,y}(p)` is recorded by twice its weight, `|v^x_t - v^y_t|` plus twice the exponent of `U_t`; only the positions of `S` between `1` and `m` carry exterior generators. -/
@[ext]
structure PureElement (m k : ℕ) (S : Finset ℕ) : Type where
  /-- The initial state. -/
  left : IdemState m k
  /-- The terminal state. -/
  right : IdemState m k
  /-- The doubled weight of the monomial part. -/
  weight : ℕ → ℕ
  /-- The exterior generators dividing the element. -/
  gens : Finset ℕ
  min_le : ∀ t, |countFrom left.1 t - countFrom right.1 t| ≤ weight t
  parity : ∀ t, Even ((weight t : ℤ) - (countFrom left.1 t - countFrom right.1 t))
  support : ∀ t, t = 0 ∨ m < t → weight t = 0
  gens_subset : gens ⊆ S ∩ Finset.Icc 1 m
  not_vanishes : ¬ Vanishes m left.1 right.1 weight

namespace PureElement

variable {m k : ℕ} {S : Finset ℕ}

/-- The underlying data of a pure element. -/
def toPure (p : PureElement m k S) : SlicePure :=
  ⟨p.left.1, p.right.1, p.weight, p.gens⟩

theorem toPure_injective : Function.Injective (toPure (m := m) (k := k) (S := S)) := by
  intro p q h
  simp only [toPure, SlicePure.mk.injEq] at h
  ext1 <;> first | exact Subtype.ext h.1 | exact Subtype.ext h.2.1 | exact h.2.2.1 | exact h.2.2.2

theorem isPure (p : PureElement m k S) : SlicePure.IsPure m p.toPure where
  left_le := p.left.le
  right_le := p.right.le
  card_eq := p.left.card.trans p.right.card.symm
  min_le := p.min_le

/-- The conditions on the data of a pure element that are not already part of its type. -/
def IsAllowed (m : ℕ) (S : Finset ℕ) (x y : Finset ℕ) (W : ℕ → ℕ) (J : Finset ℕ) : Prop :=
  (∀ t, |countFrom x t - countFrom y t| ≤ W t) ∧
    (∀ t, Even ((W t : ℤ) - (countFrom x t - countFrom y t))) ∧
    (∀ t, t = 0 ∨ m < t → W t = 0) ∧ J ⊆ S ∩ Finset.Icc 1 m ∧ ¬ Vanishes m x y W

open Classical in
/-- The pure element with the given data, if there is one. -/
noncomputable def ofData (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) :
    Option (PureElement m k S) :=
  if h : IsAllowed m S x.1 y.1 W J then
    some ⟨x, y, W, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else none

theorem ofData_self (p : PureElement m k S) :
    ofData p.left p.right p.weight p.gens = some p := by
  unfold ofData
  exact dif_pos ⟨p.min_le, p.parity, p.support, p.gens_subset, p.not_vanishes⟩

/-- The idempotent of a state. -/
def idem (x : IdemState m k) : PureElement m k S where
  left := x
  right := x
  weight _ := 0
  gens := ∅
  min_le t := by simp
  parity t := by simp
  support _ _ := rfl
  gens_subset := Finset.empty_subset _
  not_vanishes := not_vanishes_zero m x.1

/-- The product of two pure elements: zero unless they are composable and share no exterior
generator; otherwise weights add. -/
noncomputable def mul (p q : PureElement m k S) : Option (PureElement m k S) :=
  if p.right = q.left ∧ Disjoint p.gens q.gens then
    ofData p.left q.right (fun t => p.weight t + q.weight t) (p.gens ∪ q.gens)
  else none

/-- The derivative in the exterior generator `C_j`. -/
noncomputable def deriv (j : ℕ) (p : PureElement m k S) : Option (PureElement m k S) :=
  if j ∈ p.gens then
    ofData p.left p.right (SlicePure.raise j p.weight) (p.gens.erase j)
  else none

open Classical in
theorem map_mul (p q : PureElement m k S) :
    (mul p q).map toPure = SlicePure.mul m p.toPure q.toPure := by
  unfold mul SlicePure.mul SlicePure.keep ofData
  by_cases h : p.right = q.left ∧ Disjoint p.gens q.gens
  · have h' : p.toPure.right = q.toPure.left ∧ Disjoint p.toPure.gens q.toPure.gens :=
      ⟨congrArg Subtype.val h.1, h.2⟩
    rw [if_pos h, if_pos h']
    simp only [toPure]
    by_cases v : Vanishes m p.left.1 q.right.1 (fun t => p.weight t + q.weight t)
    · rw [dif_neg fun a => a.2.2.2.2 v]
      exact (if_pos v).symm
    · have hc := p.isPure.comp q.isPure h'.1 ∅
      have ha : IsAllowed m S p.left.1 q.right.1 (fun t => p.weight t + q.weight t)
          (p.gens ∪ q.gens) := by
        refine ⟨hc.min_le, fun t => ?_, fun t ht => ?_,
          Finset.union_subset p.gens_subset q.gens_subset, v⟩
        · have e := (p.parity t).add (q.parity t)
          rw [h.1] at e
          rw [Int.even_iff] at e ⊢
          push_cast
          omega
        · simp [p.support t ht, q.support t ht]
      rw [dif_pos ha]
      exact (if_neg v).symm
  · have h' : ¬ (p.toPure.right = q.toPure.left ∧ Disjoint p.toPure.gens q.toPure.gens) :=
      fun a => h ⟨Subtype.ext a.1, a.2⟩
    rw [if_neg h, if_neg h']
    rfl

open Classical in
theorem map_deriv (j : ℕ) (p : PureElement m k S) :
    (deriv j p).map toPure = SlicePure.deriv m j p.toPure := by
  unfold deriv SlicePure.deriv SlicePure.keep ofData
  by_cases h : j ∈ p.gens
  · rw [if_pos h, if_pos (show j ∈ p.toPure.gens from h)]
    simp only [toPure]
    by_cases v : Vanishes m p.left.1 p.right.1 (SlicePure.raise j p.weight)
    · rw [dif_neg fun a => a.2.2.2.2 v]
      exact (if_pos v).symm
    · have ha : IsAllowed m S p.left.1 p.right.1 (SlicePure.raise j p.weight) (p.gens.erase j) := by
        refine ⟨(p.isPure.raise j p.gens).min_le, fun t => ?_, fun t ht => ?_,
          (Finset.erase_subset _ _).trans p.gens_subset, v⟩
        · have e := p.parity t
          unfold SlicePure.raise
          split
          · rw [Int.even_iff] at e ⊢
            push_cast
            omega
          · simpa using e
        · have hj := Finset.mem_Icc.1 (Finset.mem_inter.1 (p.gens_subset h)).2
          have : t ≠ j := by omega
          simp [SlicePure.raise, p.support t ht, this]
      rw [dif_pos ha]
      exact (if_neg v).symm
  · rw [if_neg h, if_neg (show j ∉ p.toPure.gens from h)]
    rfl

/-- Options of pure elements are equal when their data are. -/
theorem option_ext {o o' : Option (PureElement m k S)} (h : o.map toPure = o'.map toPure) :
    o = o' :=
  Option.map_injective toPure_injective h

/-- The data of a derivative of an optional pure element. -/
theorem map_bind_deriv (o : Option (PureElement m k S)) (j : ℕ) :
    (o.bind (deriv j)).map toPure = (o.map toPure).bind (SlicePure.deriv m j) := by
  cases o <;> simp [map_deriv]

/-- The data of a product. -/
theorem of_mul_eq_some {p q r : PureElement m k S} (h : mul p q = some r) :
    p.right = q.left ∧ Disjoint p.gens q.gens ∧ r.left = p.left ∧ r.right = q.right ∧
      r.weight = (fun t => p.weight t + q.weight t) ∧ r.gens = p.gens ∪ q.gens := by
  unfold mul ofData at h
  split_ifs at h with h1 h2
  cases h
  exact ⟨h1.1, h1.2, rfl, rfl, rfl, rfl⟩

/-- The same pure element read from right to left: the two states change places. -/
def opposite (p : PureElement m k S) : PureElement m k S where
  left := p.right
  right := p.left
  weight := p.weight
  gens := p.gens
  min_le t := by rw [abs_sub_comm]; exact p.min_le t
  parity t := by
    have e := p.parity t
    rw [Int.even_iff] at e ⊢
    omega
  support := p.support
  gens_subset := p.gens_subset
  not_vanishes h := p.not_vanishes h.symm

/-- Twice the weight at `t`: the monomial part and two for an exterior generator there. -/
def totalWeight (p : PureElement m k S) (t : ℕ) : ℕ :=
  p.weight t + if t ∈ p.gens then 2 else 0

/-- The Maslov grading: the number of exterior generators minus twice the weight at the upward
points. On the basis vectors of the source it is the source's function of the weights, by
`ComparisonTheorems.SliceAlgebra.exists_equiv_pureElement`. An element of the quotient of the source has
Maslov degree `n` exactly if all pure elements in its image have it
(`ComparisonTheorems.SliceAlgebra.mem_maslovPart_iff`).

See more: ozsvath-szabo-kauffman-states-bordered p.34 -/
def maslov (p : PureElement m k S) : ℤ :=
  p.gens.card - ∑ t ∈ S ∩ Finset.Icc 1 m, (p.totalWeight t : ℤ)

/-- The Alexander grading: the weight at the downward points minus the weight at the upward
points. On the basis vectors of the source it is the source's function of the weights, by
`ComparisonTheorems.SliceAlgebra.exists_equiv_pureElement`.

See more: ozsvath-szabo-kauffman-states-bordered p.34 -/
def alexander (p : PureElement m k S) : ℚ :=
  ∑ t ∈ Finset.Icc 1 m, (if t ∈ S then -1 else 1) * ((p.totalWeight t : ℚ) / 2)

end PureElement

/-- The field `F` with two elements, over which the algebras of slices are defined. -/
abbrev SliceField : Type := ZMod 2

/-- The combinations over the field with two elements of the pure elements of a slice, on which
the product and the differential of its algebra are defined. -/
def SliceChains (m k : ℕ) (S : Finset ℕ) : Type :=
  PureElement m k S →₀ SliceField

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

noncomputable instance : AddCommGroup (SliceChains m k S) :=
  inferInstanceAs (AddCommGroup (PureElement m k S →₀ SliceField))

noncomputable instance : Module SliceField (SliceChains m k S) :=
  inferInstanceAs (Module SliceField (PureElement m k S →₀ SliceField))

/-- The element of the basis at a pure element. -/
noncomputable def basisElem (p : PureElement m k S) : SliceChains m k S :=
  Finsupp.single p 1

/-- A pure element or zero. -/
noncomputable def ofOption : Option (PureElement m k S) → SliceChains m k S
  | some p => basisElem p
  | none => 0

/-- The coefficient of a pure element. -/
def coeff (a : SliceChains m k S) (p : PureElement m k S) : SliceField :=
  (show PureElement m k S →₀ SliceField from a) p

/-- The linear extension of a map on pure elements. -/
noncomputable def extend {V : Type*} [AddCommGroup V] [Module SliceField V]
    (f : PureElement m k S → V) : SliceChains m k S →ₗ[SliceField] V :=
  (Finsupp.linearCombination SliceField f : (PureElement m k S →₀ SliceField) →ₗ[SliceField] V)

@[simp]
theorem extend_basisElem {V : Type*} [AddCommGroup V] [Module SliceField V]
    (f : PureElement m k S → V) (p : PureElement m k S) : extend f (basisElem p) = f p := by
  simp only [extend, basisElem]
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- Linear maps out of the algebra agree when they agree on pure elements. -/
theorem ext_basisElem {V : Type*} [AddCommGroup V] [Module SliceField V]
    {f g : SliceChains m k S →ₗ[SliceField] V} (h : ∀ p, f (basisElem p) = g (basisElem p)) :
    f = g :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p)

/-- Induction on the terms of an element. -/
theorem induction_linear {motive : SliceChains m k S → Prop} (a : SliceChains m k S)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (single : ∀ p (r : SliceField), motive (r • basisElem p)) : motive a :=
  Finsupp.induction_linear (motive := motive) a zero add fun p r => by
    have e : (Finsupp.single p r : PureElement m k S →₀ SliceField) =
        r • Finsupp.single p (1 : SliceField) := by simp
    exact e ▸ single p r

/-- The product, bilinearly extended. -/
noncomputable def mulHom :
    SliceChains m k S →ₗ[SliceField] SliceChains m k S →ₗ[SliceField] SliceChains m k S :=
  extend fun p => extend fun q => ofOption (PureElement.mul p q)

theorem mulHom_basisElem (p q : PureElement m k S) :
    mulHom (basisElem p) (basisElem q) = ofOption (PureElement.mul p q) := by
  simp [mulHom]

theorem mulHom_assoc (a b c : SliceChains m k S) :
    mulHom (mulHom a b) c = mulHom a (mulHom b c) := by
  have key : ∀ p q r : PureElement m k S,
      mulHom (ofOption (PureElement.mul p q)) (basisElem r) =
        mulHom (basisElem p) (ofOption (PureElement.mul q r)) := by
    intro p q r
    have h := SlicePure.mulOption_assoc p.isPure q.isPure r.isPure
    rw [← PureElement.map_mul, ← PureElement.map_mul] at h
    cases hpq : PureElement.mul p q <;> cases hqr : PureElement.mul q r <;>
      simp only [hpq, hqr, Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
        ← PureElement.map_mul] at h <;>
      simp only [ofOption, map_zero, LinearMap.zero_apply, mulHom_basisElem]
    · rw [eq_comm, Option.map_eq_none_iff] at h
      simp [h]
    · rw [Option.map_eq_none_iff] at h
      simp [h]
    · exact congrArg ofOption (Option.map_injective PureElement.toPure_injective h)
  have h1 : ∀ p q : PureElement m k S,
      mulHom (mulHom (basisElem p) (basisElem q)) c =
        mulHom (basisElem p) (mulHom (basisElem q) c) := fun p q =>
    LinearMap.congr_fun (f := mulHom (mulHom (basisElem p) (basisElem q)))
      (g := (mulHom (basisElem p)).comp (mulHom (basisElem q)))
      (ext_basisElem fun r => by
        rw [LinearMap.comp_apply, mulHom_basisElem, mulHom_basisElem q r, key]) c
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single p r =>
    induction b using induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      rw [map_add, map_add, LinearMap.add_apply, hb, hb', map_add, LinearMap.add_apply, map_add]
    | single q r' => simp [map_smul, h1]

noncomputable instance : Mul (SliceChains m k S) := ⟨fun a b => mulHom a b⟩

theorem mul_def (a b : SliceChains m k S) : a * b = mulHom a b := rfl

noncomputable instance : One (SliceChains m k S) :=
  ⟨∑ x : IdemState m k, basisElem (PureElement.idem x)⟩

theorem one_def : (1 : SliceChains m k S) = ∑ x, basisElem (PureElement.idem x) := rfl

open Classical in
theorem mul_idem (p : PureElement m k S) (x : IdemState m k) :
    PureElement.mul p (PureElement.idem x) = if p.right = x then some p else none := by
  by_cases h : p.right = x
  · subst h
    rw [if_pos rfl, PureElement.mul, if_pos ⟨rfl, Finset.disjoint_empty_right _⟩]
    convert PureElement.ofData_self p using 2 <;> simp [PureElement.idem]
  · rw [if_neg h, PureElement.mul, if_neg (by simp [PureElement.idem, h])]

open Classical in
theorem idem_mul (p : PureElement m k S) (x : IdemState m k) :
    PureElement.mul (PureElement.idem x) p = if x = p.left then some p else none := by
  by_cases h : x = p.left
  · subst h
    rw [if_pos rfl, PureElement.mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
    convert PureElement.ofData_self p using 2 <;> simp [PureElement.idem]
  · rw [if_neg h, PureElement.mul, if_neg (by simp [PureElement.idem, h])]

theorem one_mul' (a : SliceChains m k S) : mulHom 1 a = a := by
  suffices mulHom (1 : SliceChains m k S) = LinearMap.id from LinearMap.congr_fun this a
  refine ext_basisElem fun p => ?_
  simp only [one_def, map_sum, LinearMap.sum_apply, mulHom_basisElem, idem_mul,
    LinearMap.id_apply]
  rw [Finset.sum_eq_single p.left (fun x _ h => by simp [h, ofOption]) (by simp)]
  simp [ofOption]

theorem mul_one' (a : SliceChains m k S) : mulHom a 1 = a := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [map_add, LinearMap.add_apply, ha, ha']
  | single p r =>
    rw [map_smul, LinearMap.smul_apply, one_def, map_sum]
    simp only [mulHom_basisElem, mul_idem]
    rw [Finset.sum_eq_single p.right (fun x _ h => by simp [Ne.symm h, ofOption]) (by simp)]
    simp [ofOption]

noncomputable instance : Ring (SliceChains m k S) :=
  { (inferInstance : AddCommGroup (SliceChains m k S)), (inferInstance : Mul (SliceChains m k S)),
    (inferInstance : One (SliceChains m k S)) with
    left_distrib := fun a b c => (mulHom a).map_add b c
    right_distrib := fun a b c => by simp [mul_def]
    zero_mul := fun a => by simp [mul_def]
    mul_zero := fun a => by simp [mul_def]
    mul_assoc := mulHom_assoc
    one_mul := one_mul'
    mul_one := mul_one' }

/-- The differential: `C_j` goes to `U_j`, and the rest of the algebra is closed. With it the
algebra is the quotient of the source, as a differential algebra
(`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_quotient`).

See more: ozsvath-szabo-kauffman-states-bordered p.33 -/
noncomputable def differential : SliceChains m k S →ₗ[ZMod 2] SliceChains m k S :=
  extend fun p => ∑ j ∈ p.gens, ofOption (PureElement.deriv j p)

/-- The product of two pure elements or zeros. -/
theorem ofOption_mul_ofOption (o o' : Option (PureElement m k S)) :
    ofOption o * ofOption o' = ofOption (o.bind fun u => o'.bind fun v => PureElement.mul u v) := by
  cases o <;> cases o' <;> simp [ofOption, mul_def, mulHom_basisElem]

/-- The differential of a pure element or zero, over a set holding its generators. -/
theorem differential_ofOption (o : Option (PureElement m k S)) (J : Finset ℕ)
    (hJ : ∀ p ∈ o, p.gens ⊆ J) :
    differential (ofOption o) = ∑ j ∈ J, ofOption (o.bind (PureElement.deriv j)) := by
  cases o with
  | none => simp [ofOption]
  | some p =>
    simp only [ofOption, differential, extend_basisElem, Option.bind_some]
    refine Finset.sum_subset (hJ p rfl) fun j _ hj => ?_
    simp [PureElement.deriv, hj]

/-- The differential of a basis element as a sum over its exterior generators. -/
theorem differential_basisElem (p : PureElement m k S) :
    differential (basisElem p) = ∑ j ∈ p.gens, ofOption (PureElement.deriv j p) := by
  simp [differential]

/-- The differential squares to zero. -/
theorem differential_differential (a : SliceChains m k S) :
    differential (differential a) = 0 := by
  suffices (differential : SliceChains m k S →ₗ[ZMod 2] _) ∘ₗ differential = 0 from
    LinearMap.congr_fun this a
  refine ext_basisElem fun p => ?_
  rw [LinearMap.comp_apply, differential_basisElem, map_sum, LinearMap.zero_apply]
  have hterm : ∀ j ∈ p.gens, differential (ofOption (PureElement.deriv j p)) =
      ∑ i ∈ p.gens.erase j, ofOption ((PureElement.deriv j p).bind (PureElement.deriv i)) := by
    intro j hj
    refine differential_ofOption _ _ fun u hu => ?_
    simp only [Option.mem_def, PureElement.deriv, hj, if_true, PureElement.ofData] at hu
    split at hu <;> cases hu
    exact subset_rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hx
    have : (PureElement.deriv j p).bind (PureElement.deriv i) =
        (PureElement.deriv i p).bind (PureElement.deriv j) := by
      refine PureElement.option_ext ?_
      rw [PureElement.map_bind_deriv, PureElement.map_bind_deriv, PureElement.map_deriv,
        PureElement.map_deriv, SlicePure.deriv_comm p.isPure]
    simp only [this]
    exact ZModModule.add_self _
  · rintro ⟨j, i⟩ hx _ e
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only [Sigma.mk.injEq] at e
    exact hx.2.1 e.1
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨j, i⟩ _
    rfl

/-- The differential is a derivation. -/
theorem differential_mul (a b : SliceChains m k S) :
    differential (a * b) = differential a * b + a * differential b := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | single p r =>
    induction b using induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
    | single q r' =>
      suffices h : differential (basisElem p * basisElem q) =
          differential (basisElem p) * basisElem q + basisElem p * differential (basisElem q) by
        have hl : ∀ (c : ZMod 2) (x y : SliceChains m k S), c • x * y = c • (x * y) :=
          fun c x y => by simp only [mul_def, map_smul, LinearMap.smul_apply]
        have hr : ∀ (c : ZMod 2) (x y : SliceChains m k S), x * c • y = c • (x * y) :=
          fun c x y => by simp only [mul_def, map_smul]
        simp only [hl, hr, map_smul, h, smul_add]
      rw [show basisElem p * basisElem q = ofOption (PureElement.mul p q) by
          rw [mul_def, mulHom_basisElem],
        differential_ofOption _ (p.gens ∪ q.gens) (fun u hu => by
          rw [(PureElement.of_mul_eq_some hu).2.2.2.2.2]),
        differential_basisElem, differential_basisElem, Finset.sum_mul, Finset.mul_sum]
      have el : ∀ j, ofOption (PureElement.deriv j p) * basisElem q =
          ofOption ((PureElement.deriv j p).bind fun u => PureElement.mul u q) := fun j => by
        rw [show basisElem q = ofOption (some q) from rfl, ofOption_mul_ofOption]
        cases PureElement.deriv j p <;> rfl
      have er : ∀ j, basisElem p * ofOption (PureElement.deriv j q) =
          ofOption ((PureElement.deriv j q).bind fun u => PureElement.mul p u) := fun j => by
        rw [show basisElem p = ofOption (some p) from rfl, ofOption_mul_ofOption]
        rfl
      simp only [el, er]
      have map_bl : ∀ j, ((PureElement.deriv j p).bind fun u => PureElement.mul u q).map
          PureElement.toPure = (SlicePure.deriv m j p.toPure).bind fun u =>
            SlicePure.mul m u q.toPure := fun j => by
        rw [← PureElement.map_deriv]
        cases PureElement.deriv j p <;> simp [PureElement.map_mul]
      have map_br : ∀ j, ((PureElement.deriv j q).bind fun u => PureElement.mul p u).map
          PureElement.toPure = (SlicePure.deriv m j q.toPure).bind fun u =>
            SlicePure.mul m p.toPure u := fun j => by
        rw [← PureElement.map_deriv]
        cases PureElement.deriv j q <;> simp [PureElement.map_mul]
      have h1 : ∀ j ∈ p.gens, j ∉ q.gens →
          (PureElement.mul p q).bind (PureElement.deriv j) =
            (PureElement.deriv j p).bind fun u => PureElement.mul u q := fun j hj hj' => by
        refine PureElement.option_ext ?_
        rw [PureElement.map_bind_deriv, PureElement.map_mul, map_bl,
          SlicePure.deriv_mul_left p.isPure q.isPure hj hj']
      have h2 : ∀ j ∈ q.gens, j ∉ p.gens →
          (PureElement.mul p q).bind (PureElement.deriv j) =
            (PureElement.deriv j q).bind fun u => PureElement.mul p u := fun j hj hj' => by
        refine PureElement.option_ext ?_
        rw [PureElement.map_bind_deriv, PureElement.map_mul, map_br,
          SlicePure.deriv_mul_right p.isPure q.isPure hj' hj]
      have h3 : ∀ j ∈ p.gens ∩ q.gens,
          ((PureElement.deriv j p).bind fun u => PureElement.mul u q) =
            ((PureElement.deriv j q).bind fun u => PureElement.mul p u) ∧
          (PureElement.mul p q).bind (PureElement.deriv j) = none := fun j hj => by
        obtain ⟨hp, hq⟩ := Finset.mem_inter.1 hj
        obtain ⟨e1, e2⟩ := SlicePure.deriv_mul_both (m := m) (p := p.toPure) (q := q.toPure)
          hp hq p.isPure q.isPure
        refine ⟨PureElement.option_ext (by rw [map_bl, map_br, e2]), ?_⟩
        rw [show PureElement.mul p q = none from Option.map_eq_none_iff.1
          ((PureElement.map_mul p q).trans e1), Option.bind_none]
      have d1 : Disjoint (p.gens \ q.gens) q.gens := Finset.sdiff_disjoint
      have e : p.gens ∪ q.gens = p.gens \ q.gens ∪ q.gens := (Finset.sdiff_union_self_eq_union).symm
      rw [e, Finset.sum_union d1, ← Finset.sum_sdiff (show p.gens ∩ q.gens ⊆ q.gens from
          Finset.inter_subset_right),
        ← Finset.sum_sdiff (show p.gens ∩ q.gens ⊆ p.gens from Finset.inter_subset_left),
        ← Finset.sum_sdiff (show p.gens ∩ q.gens ⊆ q.gens from Finset.inter_subset_right)]
      rw [show q.gens \ (p.gens ∩ q.gens) = q.gens \ p.gens by grind,
        show p.gens \ (p.gens ∩ q.gens) = p.gens \ q.gens by grind,
        Finset.sum_congr rfl fun j hj => congrArg ofOption
          (h1 j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2),
        Finset.sum_congr rfl fun j hj => congrArg ofOption
          (h2 j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2),
        Finset.sum_eq_zero fun j hj => congrArg ofOption (h3 j hj).2,
        ← Finset.sum_congr rfl fun j hj => congrArg ofOption (h3 j hj).1]
      have z : ∀ x : SliceChains m k S, x + x = 0 := ZModModule.add_self
      abel_nf
      simp [two_mul, z]

end SliceAlgebra

/-- The underlying type of a differential algebra: a ring with an additive map that squares to
zero and is a derivation. -/
abbrev carrierOfDGA (A : Type) [Ring A] (d : A →+ A) (_hd : ∀ a, d (d a) = 0)
    (_hmul : ∀ a b, d (a * b) = d a * b + a * d b) : Type :=
  A

/-- The algebra `B(m, k, S)` of a slice with `m` points, `k` occupied intervals and upward points
`S`: the differential graded algebra over the field with two elements with the basis of pure
elements.  It is the quotient of `F[U_1, …, U_m]`-modules on pairs of states by the monomials of
the generating intervals, with one square-zero central generator `C_j`, `dC_j = U_j`, adjoined at
each upward point.

Ozsváth and Szabó define it as a quotient: `B(m, k)` is `B_0(m, k)` modulo the ideal `J`, and the
`C_j` are adjoined to `B(m, k)`.  This algebra has the universal property of their generators and
relations, which `ComparisonTheorems.SliceAlgebra.existsUnique_ringHom_iff_relations` writes out, and by
`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_quotient` it is isomorphic to their quotient as a
differential algebra.

See more: ozsvath-szabo-kauffman-states-bordered p.33
See more: ozsvath-szabo-kauffman-states-bordered p.31 -/
abbrev SliceAlgebra (m k : ℕ) (S : Finset ℕ) : Type :=
  carrierOfDGA (SliceChains m k S) SliceAlgebra.differential.toAddMonoidHom
    SliceAlgebra.differential_differential SliceAlgebra.differential_mul

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The identification of the algebra with its opposite, which turns every pure element round. It is
the only homomorphism to the opposite algebra that fixes `I_x`, `U_i` and `C_j` and exchanges `L_i`
and `R_i` (`BorderedKnot.SliceAlgebra.exists_ringEquiv_opposite`).

See more: ozsvath-szabo-kauffman-states-bordered p.35 -/
noncomputable def opposite : SliceAlgebra m k S →ₗ[SliceField] SliceAlgebra m k S :=
  extend fun p => basisElem p.opposite

/-- The element `φ^{x,y}(U^e) · ∏_{j ∈ J} C_j` whose doubled weights, exterior generators
included, are `T`; zero when there is no such pure element. -/
noncomputable def pureOf (x y : IdemState m k) (T : ℕ → ℤ) (J : Finset ℕ) :
    SliceAlgebra m k S :=
  haveI := Classical.dec (∀ t, (if t ∈ J then (2 : ℤ) else 0) ≤ T t)
  if ∀ t, (if t ∈ J then (2 : ℤ) else 0) ≤ T t then
    ofOption (PureElement.ofData x y (fun t => (T t - if t ∈ J then 2 else 0).toNat) J)
  else 0

/-- The idempotent `I_x` of a state `x`. The isomorphism of the algebra with the quotient of the
source takes the idempotent of that quotient to it
(`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_generators`).

See more: ozsvath-szabo-kauffman-states-bordered p.29 -/
noncomputable def idempotent (x : IdemState m k) : SliceAlgebra m k S :=
  basisElem (PureElement.idem x)

/-- The variable `U_i`. The isomorphism of the algebra with the quotient of the source takes the
variable of that quotient to it (`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_generators`).

See more: ozsvath-szabo-kauffman-states-bordered p.30
Convention: for `i` outside `1, …, m`, where the source has no variable `U_i`, the value is zero. -/
noncomputable def varU (i : ℕ) : SliceAlgebra m k S :=
  ∑ x, pureOf x x (Pi.single i 2) ∅

/-- The exterior generator `C_i`. The isomorphism of the algebra with the quotient of the source
takes the exterior generator of that quotient to it
(`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_generators`).

See more: ozsvath-szabo-kauffman-states-bordered p.33
Convention: for `i` outside `S` or outside `1, …, m`, where the source has no generator `C_i`, the value is zero. -/
noncomputable def genC (i : ℕ) : SliceAlgebra m k S :=
  ∑ x, pureOf x x (Pi.single i 2) {i}

open Classical in
/-- The right shift `R_i`, which moves an occupied interval `i - 1` to the free interval `i`. The
isomorphism of the algebra with the quotient of the source takes the right shift of that quotient to
it (`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_generators`).

See more: ozsvath-szabo-kauffman-states-bordered p.30 -/
noncomputable def rightShift (i : ℕ) : SliceAlgebra m k S :=
  ∑ x : IdemState m k, ∑ y : IdemState m k,
    if 1 ≤ i ∧ i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1)) then
      pureOf x y (Pi.single i 1) ∅
    else 0

open Classical in
/-- The left shift `L_i`, which moves an occupied interval `i` to the free interval `i - 1`. The
isomorphism of the algebra with the quotient of the source takes the left shift of that quotient to
it (`ComparisonTheorems.SliceAlgebra.exists_ringEquiv_generators`).

See more: ozsvath-szabo-kauffman-states-bordered p.30 -/
noncomputable def leftShift (i : ℕ) : SliceAlgebra m k S :=
  ∑ x : IdemState m k, ∑ y : IdemState m k,
    if 1 ≤ i ∧ i - 1 ∈ y.1 ∧ i ∉ y.1 ∧ x.1 = insert i (y.1.erase (i - 1)) then
      pureOf x y (Pi.single i 1) ∅
    else 0

end SliceAlgebra

end BorderedKnot
