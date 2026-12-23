/-
The strands algebras of Lipshitz, Ozsváth and Thurston on partial upward injections.
-/
import Canon.Lemmas.BorderedFloer.Inversions
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Semigrp.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The strands algebra

A strand diagram on `n` points is a partial injection `φ` of `Fin n` with `i ≤ φ i`.  The algebra
`A(n) = ⊕ₖ A(n, k)` over the field with two elements has them as a basis; the product is
composition when the numbers of inversions add and zero otherwise, and the differential is the sum
over the ways of undoing one inversion that lower their number by exactly one.

## Main definitions

* `BorderedFloer.Strand n`: strand diagrams.
* `BorderedFloer.Strand.inv`: the number of inversions.
* `BorderedFloer.StrandsAlgebra n`: the algebra, a ring.
* `BorderedFloer.StrandsAlgebra.differential`: the differential, a derivation of square zero.
* `BorderedFloer.StrandsAlgebra.chordSum`: the element of a set of Reeb chords.
-/

namespace BorderedFloer

open Finset

/-- A *strand diagram* on `n` points: a bijection between two subsets of `Fin n` that moves no
point down, given as a partial map.

See more: lot-bordered-heegaard-floer p.26
Convention: all numbers of strands together; the points are `0, …, n - 1`. -/
def Strand (n : ℕ) : Type :=
  {f : Fin n → Option (Fin n) //
    (∀ i j, f i = some j → i ≤ j) ∧ ∀ i i' j, f i = some j → f i' = some j → i = i'}

namespace Strand

variable {n : ℕ}

instance : Fintype (Strand n) := Subtype.fintype _

instance : DecidableEq (Strand n) := Subtype.instDecidableEq

@[ext]
theorem ext {f g : Strand n} (h : ∀ i, f.1 i = g.1 i) : f = g :=
  Subtype.ext (funext h)

theorem le (f : Strand n) {i j : Fin n} (h : f.1 i = some j) : i ≤ j :=
  f.2.1 i j h

theorem inj (f : Strand n) {i i' j : Fin n} (h : f.1 i = some j) (h' : f.1 i' = some j) : i = i' :=
  f.2.2 i i' j h h'

/-- The set of initial points. -/
def source (f : Strand n) : Finset (Fin n) :=
  univ.filter fun i => (f.1 i).isSome

/-- The set of final points. -/
def target (f : Strand n) : Finset (Fin n) :=
  univ.filter fun j => ∃ i, f.1 i = some j

theorem mem_source {f : Strand n} {i : Fin n} : i ∈ f.source ↔ ∃ j, f.1 i = some j := by
  simp [source, Option.isSome_iff_exists]

theorem mem_target {f : Strand n} {j : Fin n} : j ∈ f.target ↔ ∃ i, f.1 i = some j := by
  simp [target]

/-- The values of a strand diagram, shifted by one, with `0` off the initial points. -/
def value (f : Strand n) (i : Fin n) : ℕ :=
  (f.1 i).elim 0 fun j => (j : ℕ) + 1

theorem value_injOn (f : Strand n) : Set.InjOn f.value {m | 0 < f.value m} := by
  intro a ha b hb h
  simp only [Set.mem_ofPred_eq, value] at ha hb h
  rcases h₁ : f.1 a with _ | x <;> rcases h₂ : f.1 b with _ | y <;>
    simp_all only [Option.elim] <;> try omega
  exact f.inj h₁ (h₂.trans (congrArg _ (Fin.ext (by omega))))

theorem value_injective : Function.Injective (value (n := n)) := fun f g h => by
  ext i : 1
  have := congrFun h i
  simp only [value] at this
  rcases h₁ : f.1 i with _ | x <;> rcases h₂ : g.1 i with _ | y <;>
    simp_all [Fin.ext_iff]

/-- The number of inversions: the least number of crossings of the strands.

See more: lot-bordered-heegaard-floer p.27 -/
def inv (f : Strand n) : ℕ :=
  (inversions f.value).card

/-- The composite of two strand diagrams, first `f` then `g`. -/
def comp (f g : Strand n) : Strand n :=
  ⟨fun i => (f.1 i).bind g.1, fun i j h => by
    obtain ⟨m, hm, hj⟩ := Option.bind_eq_some_iff.1 h
    exact (f.le hm).trans (g.le hj), fun i i' j h h' => by
    obtain ⟨m, hm, hj⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m', hm', hj'⟩ := Option.bind_eq_some_iff.1 h'
    exact f.inj hm (hm'.trans (congrArg _ (g.inj hj' hj)))⟩

theorem comp_apply (f g : Strand n) (i : Fin n) : (f.comp g).1 i = (f.1 i).bind g.1 :=
  rfl

/-- The product of `f` and `g` is not zero: `g` starts where `f` ends and inversions add. -/
def Composable (f g : Strand n) : Prop :=
  f.target = g.source ∧ (f.comp g).inv = f.inv + g.inv

instance (f g : Strand n) : Decidable (Composable f g) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem comp_assoc (f g l : Strand n) : (f.comp g).comp l = f.comp (g.comp l) := by
  ext i : 1
  simp [comp, Option.bind_assoc]

theorem inv_comp_le (f g : Strand n) : (f.comp g).inv ≤ f.inv + g.inv := by
  have h : (f.comp g).value = fun i => (f.1 i).elim 0 g.value := by
    funext i
    simp only [value, comp]
    rcases f.1 i <;> rfl
  rw [inv, h]
  exact card_inversions_comp_le f.1 (fun _ _ _ => f.inj) g.value

theorem target_comp {f g : Strand n} (h : f.target = g.source) :
    (f.comp g).target = g.target ∧ (f.comp g).source = f.source := by
  constructor
  · ext j
    simp only [mem_target, comp_apply, Option.bind_eq_some_iff]
    refine ⟨fun ⟨i, m, _, hj⟩ => ⟨m, hj⟩, fun ⟨m, hj⟩ => ?_⟩
    obtain ⟨i, hi⟩ := mem_target.1 (h ▸ mem_source.2 ⟨j, hj⟩)
    exact ⟨i, m, hi, hj⟩
  · ext i
    simp only [mem_source, comp_apply, Option.bind_eq_some_iff]
    refine ⟨fun ⟨j, m, hm, _⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨j, hj⟩ := mem_source.1 (h ▸ mem_target.2 ⟨i, hm⟩)
    exact ⟨j, m, hm, hj⟩

theorem composable_assoc (f g l : Strand n) :
    Composable f g ∧ Composable (f.comp g) l ↔ Composable g l ∧ Composable f (g.comp l) := by
  have a1 := inv_comp_le f g
  have a2 := inv_comp_le (f.comp g) l
  have a3 := inv_comp_le g l
  have a4 := inv_comp_le f (g.comp l)
  simp only [Composable, comp_assoc] at a2 ⊢
  constructor
  · rintro ⟨⟨h, e⟩, h', e'⟩
    rw [(target_comp h).1] at h'
    exact ⟨⟨h', by omega⟩, h.trans (target_comp h').2.symm, by omega⟩
  · rintro ⟨⟨h', e'⟩, h, e⟩
    rw [(target_comp h').2] at h
    exact ⟨⟨h, by omega⟩, (target_comp h).1.trans h', by omega⟩

/-- The identity strand diagram on a set of points. -/
def idStrand (S : Finset (Fin n)) : Strand n :=
  ⟨fun i => if i ∈ S then some i else none, by grind, by grind⟩

theorem idStrand_apply (S : Finset (Fin n)) (i : Fin n) :
    (idStrand S).1 i = if i ∈ S then some i else none :=
  rfl

/-- All strands are horizontal. -/
def IsHorizontal (f : Strand n) : Prop :=
  ∀ i j, f.1 i = some j → i = j

instance (f : Strand n) : Decidable (IsHorizontal f) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem idStrand_isHorizontal (S : Finset (Fin n)) : (idStrand S).IsHorizontal := fun i j h => by
  simp only [idStrand] at h
  grind

theorem IsHorizontal.eq_idStrand {f : Strand n} (h : f.IsHorizontal) :
    f = idStrand f.source := by
  ext i : 1
  rcases hi : f.1 i with _ | j
  · simp [idStrand_apply, mem_source, hi]
  · obtain rfl := h i j hi
    simp [idStrand_apply, mem_source, hi]

theorem target_idStrand (S : Finset (Fin n)) :
    (idStrand S).target = S ∧ (idStrand S).source = S ∧ (idStrand S).inv = 0 := by
  refine ⟨?_, ?_, Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_)⟩
  · ext j; simp [mem_target, idStrand_apply]
  · ext j; simp [mem_source, idStrand_apply]
  · simp only [mem_inversions, value, idStrand] at hp
    split_ifs at hp <;> simp only [Option.elim] at hp <;> omega

theorem idStrand_comp (f : Strand n) :
    (idStrand f.source).comp f = f ∧ f.comp (idStrand f.target) = f := by
  constructor <;> ext i : 1
  · simp only [comp, idStrand, mem_source]
    rcases h : f.1 i with _ | j <;> simp [h]
  · simp only [comp, idStrand, mem_target]
    rcases h : f.1 i with _ | j
    · simp
    · have : ∃ i, f.1 i = some j := ⟨i, h⟩
      simp [this]

/-- The moving strands, as pairs of their two ends. -/
def moving (f : Strand n) : Finset (Fin n × Fin n) :=
  univ.filter fun p => f.1 p.1 = some p.2 ∧ p.1 ≠ p.2

/-- The strand diagram with the inversion `σ` undone. -/
def smooth (f : Strand n) (σ : Fin n × Fin n) (h : σ ∈ inversions f.value) : Strand n :=
  ⟨fun m => f.1 (Equiv.swap σ.1 σ.2 m), fun i j hij => by
    obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 h
    rcases h₁ : f.1 σ.1 with _ | a <;> rcases h₂ : f.1 σ.2 with _ | b <;>
      simp_all only [value, Option.elim] <;> try omega
    have := f.le h₁
    have := f.le h₂
    simp only [Equiv.swap_apply_def] at hij
    split_ifs at hij with e1 e2
    · rw [h₂] at hij; cases hij; omega
    · rw [h₁] at hij; cases hij; omega
    · exact f.le hij, fun i i' j hi hi' => (Equiv.swap σ.1 σ.2).injective (f.inj hi hi')⟩

theorem value_smooth {f : Strand n} {σ : Fin n × Fin n} (h : σ ∈ inversions f.value) :
    (f.smooth σ h).value = swapValues f.value σ :=
  rfl

end Strand

/-- The formal sums of strand diagrams, with the product that composes two composable diagrams and
is zero on any others. -/
def Strand.sums (n : ℕ) : MagmaCat where
  carrier := Strand n → ZMod 2
  str := ⟨fun a b h => ∑ f, ∑ g, if f.Composable g ∧ f.comp g = h then a f * b g else 0⟩

/-- The *strands algebra* `A(n) = ⊕ₖ A(n, k)` over the field with two elements: the vector space
on the strand diagrams on `n` points, with the composition of diagrams as its product.

See more: lot-bordered-heegaard-floer p.26 ; lot-bordered-heegaard-floer p.27
Convention: the direct sum over the numbers `k` of strands, products between different summands being zero; an element is the function of its coefficients; the product `a * b` is first `a`, then `b`, read left to right. -/
def StrandsAlgebra (n : ℕ) : Type :=
  Strand.sums n

namespace StrandsAlgebra

open Strand

variable {n : ℕ}

instance : AddCommGroup (StrandsAlgebra n) := inferInstanceAs (AddCommGroup (Strand n → ZMod 2))

instance : Module (ZMod 2) (StrandsAlgebra n) :=
  inferInstanceAs (Module (ZMod 2) (Strand n → ZMod 2))

instance : DecidableEq (StrandsAlgebra n) := inferInstanceAs (DecidableEq (Strand n → ZMod 2))

@[ext]
theorem ext {a b : StrandsAlgebra n} (h : ∀ f, a f = b f) : a = b :=
  funext h

@[simp]
theorem add_apply (a b : StrandsAlgebra n) (f : Strand n) : (a + b) f = a f + b f :=
  rfl

@[simp]
theorem zero_apply (f : Strand n) : (0 : StrandsAlgebra n) f = 0 :=
  rfl

@[simp]
theorem smul_apply (c : ZMod 2) (a : StrandsAlgebra n) (f : Strand n) : (c • a) f = c * a f :=
  rfl

/-- The element of the basis given by a strand diagram. -/
def single (f : Strand n) : StrandsAlgebra n :=
  fun g => if g = f then 1 else 0

instance : Mul (StrandsAlgebra n) :=
  (Strand.sums n).str

instance : One (StrandsAlgebra n) :=
  ⟨fun f => if f.IsHorizontal then 1 else 0⟩

theorem mul_apply (a b : StrandsAlgebra n) (h : Strand n) :
    (a * b) h = ∑ f, ∑ g, if Composable f g ∧ f.comp g = h then a f * b g else 0 :=
  rfl

theorem one_apply (f : Strand n) :
    (1 : StrandsAlgebra n) f = if f.IsHorizontal then 1 else 0 :=
  rfl

protected theorem mul_assoc (a b c : StrandsAlgebra n) : a * b * c = a * (b * c) := by
  ext h
  have L : (a * b * c) h = ∑ f, ∑ g, ∑ l,
      if Composable f g ∧ Composable (f.comp g) l ∧ (f.comp g).comp l = h
      then a f * b g * c l else 0 := by
    simp only [mul_apply, Finset.sum_mul, ite_mul, zero_mul]
    calc _ = ∑ p, ∑ l, ∑ f, ∑ g, if Composable p l ∧ p.comp l = h then
          (if Composable f g ∧ f.comp g = p then a f * b g * c l else 0) else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp
      _ = ∑ f, ∑ g, ∑ l, ∑ p, if f.comp g = p then
          (if Composable f g ∧ Composable p l ∧ p.comp l = h then a f * b g * c l else 0)
          else 0 := by
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
          grind
      _ = _ := by simp
  have R : (a * (b * c)) h = ∑ f, ∑ g, ∑ l,
      if Composable g l ∧ Composable f (g.comp l) ∧ f.comp (g.comp l) = h
      then a f * b g * c l else 0 := by
    simp only [mul_apply, Finset.mul_sum, mul_ite, mul_zero]
    calc _ = ∑ f, ∑ g, ∑ l, ∑ q, if g.comp l = q then
          (if Composable g l ∧ Composable f q ∧ f.comp q = h then a f * b g * c l else 0)
          else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          calc _ = ∑ q, ∑ g, ∑ l, if Composable f q ∧ f.comp q = h then
                (if Composable g l ∧ g.comp l = q then a f * (b g * c l) else 0) else 0 :=
              Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
            _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
              grind
      _ = _ := by simp
  rw [L, R]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
  rw [← and_assoc, composable_assoc, comp_assoc, and_assoc]

protected theorem one_mul (a : StrandsAlgebra n) : 1 * a = a := by
  ext h
  rw [mul_apply, Finset.sum_eq_single (idStrand h.source), Finset.sum_eq_single h]
  · have hc : Composable (idStrand h.source) h :=
      ⟨(target_idStrand _).1, by rw [(idStrand_comp h).1, (target_idStrand _).2.2, zero_add]⟩
    simp [hc, (idStrand_comp h).1, one_apply, idStrand_isHorizontal]
  · intro g _ hg
    refine if_neg fun ⟨hc, e⟩ => hg ?_
    have hs : h.source = g.source := (target_idStrand _).1.symm.trans hc.1
    rw [← e, hs, (idStrand_comp g).1]
  · simp
  · intro f _ hf
    refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hc
    · rw [one_apply, if_neg fun hor => hf ?_, zero_mul]
      rw [hor.eq_idStrand, ← hc.2, (target_comp hc.1.1).2]
    · rfl
  · simp

protected theorem mul_one (a : StrandsAlgebra n) : a * 1 = a := by
  ext h
  rw [mul_apply, Finset.sum_eq_single h, Finset.sum_eq_single (idStrand h.target)]
  · have hc : Composable h (idStrand h.target) :=
      ⟨(target_idStrand _).2.1.symm, by rw [(idStrand_comp h).2, (target_idStrand _).2.2, add_zero]⟩
    simp [hc, (idStrand_comp h).2, one_apply, idStrand_isHorizontal]
  · intro g _ hg
    split_ifs with hc
    · rw [one_apply, if_neg fun hor => hg ?_, mul_zero]
      rw [hor.eq_idStrand, ← hc.1.1]
    · rfl
  · simp
  · intro f _ hf
    refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hc
    · rw [one_apply, if_neg fun hor => hf ?_, mul_zero]
      have hg := hor.eq_idStrand
      rw [← hc.1.1] at hg
      rw [← hc.2, hg, (idStrand_comp f).2]
    · rfl
  · simp

protected theorem left_distrib (a b c : StrandsAlgebra n) : a * (b + c) = a * b + a * c := by
  ext h
  simp only [mul_apply, add_apply, ← Finset.sum_add_distrib, mul_add]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

protected theorem right_distrib (a b c : StrandsAlgebra n) : (a + b) * c = a * c + b * c := by
  ext h
  simp only [mul_apply, add_apply, ← Finset.sum_add_distrib, add_mul]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

instance : Ring (StrandsAlgebra n) where
  left_distrib := StrandsAlgebra.left_distrib
  right_distrib := StrandsAlgebra.right_distrib
  zero_mul a := by ext; simp [mul_apply]
  mul_zero a := by ext; simp [mul_apply]
  mul_assoc := StrandsAlgebra.mul_assoc
  one_mul := StrandsAlgebra.one_mul
  mul_one := StrandsAlgebra.mul_one
  neg_add_cancel := neg_add_cancel

instance : Algebra (ZMod 2) (StrandsAlgebra n) :=
  Algebra.ofModule
    (fun c a b => by
      ext h
      simp only [mul_apply, smul_apply, Finset.mul_sum, mul_ite, mul_zero, mul_assoc])
    fun c a b => by
      ext h
      simp only [mul_apply, smul_apply, Finset.mul_sum, mul_ite, mul_zero, mul_left_comm]

/-- The coefficients of the differential of an element. -/
def differentialFun (a : StrandsAlgebra n) : StrandsAlgebra n :=
  fun h => ∑ f : Strand n, ∑ σ ∈ inversions f.value,
    if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1 ∧ h.inv + 1 = f.inv then a f else 0

theorem differentialFun_apply (a : StrandsAlgebra n) (h : Strand n) :
    differentialFun a h = ∑ f : Strand n, ∑ σ ∈ inversions f.value,
      if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1 ∧ h.inv + 1 = f.inv then a f else 0 :=
  rfl

/-- The differential of the strands algebra: a diagram goes to the sum of those obtained by
undoing one inversion so that the number of inversions drops by exactly one.

See more: lot-bordered-heegaard-floer p.27 -/
def differential : StrandsAlgebra n →ₗ[ZMod 2] StrandsAlgebra n where
  toFun := differentialFun
  map_add' a b := by
    ext h
    simp only [add_apply, differentialFun_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  map_smul' c a := by
    ext h
    simp only [smul_apply, differentialFun_apply, RingHom.id_apply, Finset.mul_sum, mul_ite,
      mul_zero]

theorem differential_apply (a : StrandsAlgebra n) (h : Strand n) :
    differential a h = ∑ f : Strand n, ∑ σ ∈ inversions f.value,
      if (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1 ∧ h.inv + 1 = f.inv then a f else 0 :=
  rfl

/-- The element `a₀(ρ)` of a set `ρ` of Reeb chords, given by their two ends: the sum of the
diagrams whose moving strands are exactly these chords.

See more: lot-bordered-heegaard-floer p.28
Convention: all numbers of strands together; it is zero unless the chords go up and no two share an initial or a final point. -/
def chordSum (ρ : Finset (Fin n × Fin n)) : StrandsAlgebra n :=
  fun f => if f.moving = ρ then 1 else 0

end StrandsAlgebra

end BorderedFloer
