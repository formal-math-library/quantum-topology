import Canon.Garside.Basic
import Mathlib.GroupTheory.Coxeter.Inversion

/-!
# Reflection length and intervals below a Coxeter element

The reflection length of an element of a Coxeter group is the least number of reflections in a
product equal to it. The interval `[1, w]` consists of the elements that lie on a shortest such
product for `w`, and a Coxeter element is a product of all simple reflections in some order.

## Main definitions

* `GarsideBaxter.reflectionLength`: the reflection length.
* `GarsideBaxter.reflectionInterval`: the interval `[1, w]`.
* `GarsideBaxter.IsCoxeterElement`: Coxeter elements.
-/

namespace GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **reflection length** of an element of a Coxeter group: the least number of reflections,
that is of conjugates of simple reflections, in a product equal to it.

See more: paolini-salvetti-proof-k-i p.11 ; paolini-salvetti-proof-k-i p.14
Convention: each reflection has weight one, so the length is a natural number. -/
noncomputable def reflectionLength (u : W) : ℕ :=
  Garside.positiveLength {t : W | cs.IsReflection t} u

/-- The **interval** `[1, w]` of the absolute order: the elements `u` whose reflection length and
that of `u⁻¹ * w` add up to the reflection length of `w`.

See more: paolini-salvetti-proof-k-i p.11 ; paolini-salvetti-proof-k-i p.14
Convention: the interval is given as its set of elements, for any `w`. -/
def reflectionInterval (w : W) : Set W :=
  {u | reflectionLength cs u + reflectionLength cs (u⁻¹ * w) = reflectionLength cs w}

/-- A **Coxeter element**: the product of all the simple reflections, each taken once, in some
order.

See more: paolini-salvetti-proof-k-i p.6 ; paolini-salvetti-proof-k-i p.14
Convention: relative to the simple reflections of `cs`; another set of simple reflections is that of another Coxeter system on the same group, and is passed as such. -/
def IsCoxeterElement (w : W) : Prop :=
  ∃ l : List B, l.Nodup ∧ (∀ i, i ∈ l) ∧ cs.wordProd l = w

theorem mem_reflectionInterval {w u : W} :
    u ∈ reflectionInterval cs w ↔
      reflectionLength cs u + reflectionLength cs (u⁻¹ * w) = reflectionLength cs w :=
  Iff.rfl

/-- Every element is a product of reflections. -/
theorem exists_reflection_word (u : W) :
    ∃ l : List W, (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = u := by
  obtain ⟨ω, -, hω⟩ := cs.exists_isReduced u
  refine ⟨ω.map cs.simple, fun t ht => ?_, hω.symm⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
  exact cs.isReflection_simple i

/-- Some word of reflections has the reflection length as its number of letters. -/
theorem exists_minimal_reflection_word (u : W) :
    ∃ l : List W, l.length = reflectionLength cs u ∧ (∀ t ∈ l, cs.IsReflection t) ∧
      l.prod = u := by
  obtain ⟨l, hl, hu⟩ := exists_reflection_word cs u
  exact Nat.sInf_mem (s := {k : ℕ | ∃ l : List W, l.length = k ∧
    (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = u}) ⟨l.length, l, rfl, hl, hu⟩

/-- The reflection length of a product of reflections is at most the number of factors. -/
theorem reflectionLength_prod_le {l : List W} (hl : ∀ t ∈ l, cs.IsReflection t) :
    reflectionLength cs l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, rfl⟩

/-- The identity has reflection length zero. -/
@[simp]
theorem reflectionLength_one : reflectionLength cs 1 = 0 :=
  Nat.le_zero.1 (reflectionLength_prod_le cs (l := []) (by simp))

/-- Only the identity has reflection length zero. -/
theorem eq_one_of_reflectionLength_eq_zero {u : W} (h : reflectionLength cs u = 0) : u = 1 := by
  obtain ⟨l, hl, -, hu⟩ := exists_minimal_reflection_word cs u
  rw [← hu, List.length_eq_zero_iff.1 (hl.trans h), List.prod_nil]

/-- The reflection length is subadditive. -/
theorem reflectionLength_mul_le (u v : W) :
    reflectionLength cs (u * v) ≤ reflectionLength cs u + reflectionLength cs v := by
  obtain ⟨l, hl, hlr, rfl⟩ := exists_minimal_reflection_word cs u
  obtain ⟨l', hl', hlr', rfl⟩ := exists_minimal_reflection_word cs v
  rw [← List.prod_append, ← hl, ← hl', ← List.length_append]
  exact reflectionLength_prod_le cs fun t ht => (List.mem_append.1 ht).elim (hlr t) (hlr' t)

/-- The reflection length is invariant under conjugation. -/
theorem reflectionLength_conj (g u : W) :
    reflectionLength cs (g * u * g⁻¹) = reflectionLength cs u := by
  have key : ∀ g u : W, reflectionLength cs (g * u * g⁻¹) ≤ reflectionLength cs u := fun g u => by
    obtain ⟨l, hl, hlr, rfl⟩ := exists_minimal_reflection_word cs u
    rw [← hl, ← List.length_map (f := MulAut.conj g), ← MulAut.conj_apply, map_list_prod]
    refine reflectionLength_prod_le cs fun t ht => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    simpa using (hlr r hr).conj g
  refine le_antisymm (key g u) ?_
  simpa [mul_assoc] using key g⁻¹ (g * u * g⁻¹)

/-- The identity lies in every interval. -/
theorem one_mem_reflectionInterval (w : W) : (1 : W) ∈ reflectionInterval cs w := by
  simp [mem_reflectionInterval]

/-- The top element lies in its interval. -/
theorem self_mem_reflectionInterval (w : W) : w ∈ reflectionInterval cs w := by
  simp [mem_reflectionInterval]

/-- A factor of an element of the interval, in a factorisation of additive reflection length,
lies in the interval. -/
theorem mem_reflectionInterval_of_mul {w a b c : W}
    (h : a * b * c ∈ reflectionInterval cs w)
    (hlen : reflectionLength cs a + reflectionLength cs b + reflectionLength cs c ≤
      reflectionLength cs (a * b * c)) :
    b ∈ reflectionInterval cs w := by
  rw [mem_reflectionInterval] at h ⊢
  refine le_antisymm ?_ (by simpa using reflectionLength_mul_le cs b (b⁻¹ * w))
  have hb : reflectionLength cs (b⁻¹ * w) ≤
      reflectionLength cs a + reflectionLength cs c + reflectionLength cs ((a * b * c)⁻¹ * w) := by
    have e : b⁻¹ * w = b⁻¹ * a * b * c * ((a * b * c)⁻¹ * w) := by group
    rw [e]
    calc reflectionLength cs (b⁻¹ * a * b * c * ((a * b * c)⁻¹ * w))
        ≤ reflectionLength cs (b⁻¹ * a * b * c) + reflectionLength cs ((a * b * c)⁻¹ * w) :=
          reflectionLength_mul_le cs _ _
      _ ≤ _ := by
          gcongr
          exact (reflectionLength_mul_le cs _ _).trans_eq
            (by simpa using congrArg (· + reflectionLength cs c) (reflectionLength_conj cs b⁻¹ a))
  omega

end GarsideBaxter
