/-
Functionals of series that carry few marked entries in front of every list.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LeafBound

/-!
# Short lists of marked entries

At each order and in front of every given list only short lists of marked entries count.  This is
what makes formal Gaussian averages finite sums; sums, multiples, derivatives, products and
substitutions keep it.

## Main definitions

* `FieldTheoryResults.BVBFV.HasShortLists`: the property.

## Main results

* `FieldTheoryResults.BVBFV.HasShortLists.insertion`, `FieldTheoryResults.BVBFV.HasShortLists.mul`,
  `FieldTheoryResults.BVBFV.HasShortLists.comap`

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {V V' : GradedSpace.{0}} {p : V.Point → Prop} {f g : List V.Point → StateRing}

/-- At each order and in front of every list only short lists of marked entries count. -/
def HasShortLists (p : V.Point → Prop) (f : List V.Point → StateRing) : Prop :=
  ∀ (K : ℕ) (l : List V.Point), ∃ B : ℕ, ∀ res : List V.Point, (∀ x ∈ res, p x) →
    B < res.length → PowerSeries.coeff K (f (res ++ l)) = 0

theorem hasShortLists_of_length (c : ℕ) (hf : ∀ l : List V.Point, c < l.length → f l = 0) :
    HasShortLists p f := fun K l => ⟨c, fun res _ hres => by
  rw [hf _ (by rw [List.length_append]; omega), map_zero]⟩

theorem _root_.QuantisationTheory.BVBFV.HasLeafBound.hasShortLists {w : V.Point → ℕ}
    (hf : HasLeafBound w p f) : HasShortLists p f := fun K l => by
  obtain ⟨B, hB⟩ := hf K (l.map w).sum
  exact ⟨B, fun res hres h => hB res l hres le_rfl h⟩

theorem HasShortLists.mono {p' : V.Point → Prop} (hf : HasShortLists p f) (h : ∀ x, p' x → p x) :
    HasShortLists p' f := fun K l => by
  obtain ⟨B, hB⟩ := hf K l
  exact ⟨B, fun res hres => hB res fun x hx => h x (hres x hx)⟩

theorem HasShortLists.add (hf : HasShortLists p f) (hg : HasShortLists p g) :
    HasShortLists p (f + g) := fun K l => by
  obtain ⟨B, hB⟩ := hf K l
  obtain ⟨B', hB'⟩ := hg K l
  exact ⟨max B B', fun res hres h => by
    rw [Pi.add_apply, map_add, hB res hres (lt_of_le_of_lt (le_max_left _ _) h),
      hB' res hres (lt_of_le_of_lt (le_max_right _ _) h), add_zero]⟩

/-- An entry moves to the front of a list up to sign. -/
theorem exists_unit_append_cons {R : Type*} [CommRing R] [Algebra ℝ R] {f : List V.Point → R}
    (hf : f ∈ formalFunctions V R) (x : V.Point) (a b : List V.Point) :
    ∃ u : ℤ, f (x :: (a ++ b)) = (u : R) * f (a ++ x :: b) := by
  induction a generalizing f with
  | nil => exact ⟨1, by simp⟩
  | cons y a ih =>
    obtain ⟨u, hu⟩ := ih (insertion_mem hf y)
    refine ⟨((V.degree x.1 * V.degree y.1).negOnePow : ℤˣ) * u, ?_⟩
    refine (hf.2.2 [] (a ++ b) x y).trans ((congrArg _ hu).trans ?_)
    rw [Int.cast_mul, mul_assoc]
    rfl

/-- A derivative along any vector. -/
theorem HasShortLists.insertion (hf : HasShortLists p f) (hmem : f ∈ formalFunctions V StateRing)
    (x : V.Point) : HasShortLists p (BVBFV.insertion x f) := fun K l => by
  obtain ⟨B, hB⟩ := hf K (x :: l)
  refine ⟨B, fun res hres h => ?_⟩
  obtain ⟨u, hu⟩ := exists_unit_append_cons hmem x res l
  rw [show BVBFV.insertion x f (res ++ l) = _ from hu, ← zsmul_eq_mul, map_zsmul, hB res hres h,
    smul_zero]

/-- A product. -/
theorem HasShortLists.mul (hf : HasShortLists p f) (hg : HasShortLists p g) :
    HasShortLists p (BVBFV.mul f g) := fun K l => by
  choose B hB using hf
  choose B' hB' using hg
  let b : List V.Point × List V.Point × StateRing → ℕ := fun t =>
    ∑ i ∈ Finset.range (K + 1), (B i t.1 + B' i t.2.1)
  refine ⟨((splits StateRing l).map b).sum, fun res hres h => ?_⟩
  rw [BVBFV.mul, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  obtain ⟨r₁, r₂, t, ht, h₁, h₂, hlen, e₁, e₂⟩ := exists_of_mem_splits_append hres hs
  have hb : b t ≤ ((splits StateRing l).map b).sum := List.le_sum_of_mem (List.mem_map_of_mem ht)
  show PowerSeries.coeff K (s.2.2 * (f s.1 * g s.2.1)) = 0
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hK := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
  have h3 : B y.1 t.1 + B' y.2 t.2.1 ≤ b t := by
    simp only [b]
    rw [Finset.sum_add_distrib]
    exact add_le_add (Finset.single_le_sum (f := fun i => B i t.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))) (Finset.single_le_sum (f := fun i => B' i t.2.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))
  by_cases hc : B y.1 t.1 < r₁.length
  · rw [e₁, hB y.1 t.1 r₁ h₁ hc, zero_mul]
  · rw [e₂, hB' y.2 t.2.1 r₂ h₂ (by omega), mul_zero]

/-- A substitution that keeps marked entries. -/
theorem HasShortLists.comap {L : GradedMap V' V 0} {p' : V'.Point → Prop}
    (hf : HasShortLists p f) (hL : ∀ x, p' x → ∀ y ∈ L.apply x, p y) :
    HasShortLists p' (BVBFV.comap L f) := fun K l => by
  choose B hB using hf K
  refine ⟨((L.choices l).map B).sum, fun res hres h => ?_⟩
  rw [BVBFV.comap, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := exists_of_mem_choices_append L hk
  obtain ⟨hlen, hp⟩ := marked_of_mem_choices L hL hres h₁
  refine hB k₂ k₁ hp (lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map_of_mem h₂)) ?_)
  rwa [hlen]

end FieldTheoryResults.BVBFV
