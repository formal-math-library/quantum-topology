import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Total
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv

/-!
# Contracting whiskers

The cone on a point is a whisker. A space with a sequence of cones is homotopy equivalent to the
part of some of the cones if all other cones are whiskers.

## Main definitions

* `ComplementaryLemmas.ConeSequence.homotopyEquiv`: the homotopy equivalence.
-/

noncomputable section

open Set Topology unitInterval

namespace ComplementaryLemmas.ConeSequence

variable {B : Type} [TopologicalSpace B] {b : B} {M : ℕ → Type} [∀ k, TopologicalSpace (M k)]
  {S : Set ℕ}

variable (b M S) in
/-- The part of the cones with an index in `S`. -/
def part : Set (Total b M) := {z | ∀ k ∉ S, height k z = 1}

open Classical in
/-- The cones with an index outside `S` are contracted along their heights. -/
def contraction (hS : ∀ k ∉ S, Subsingleton (M k)) : C(Total b M, C(I, Total b M)) :=
  desc (.curry ((base b M).comp ⟨Prod.fst, continuous_fst⟩))
    (fun k => .curry ((cyl b M k).comp
      ⟨fun p => (p.1.1, if k ∈ S then p.1.2 else p.1.2 ⊔ p.2), by split_ifs <;> fun_prop⟩))
    (fun k m => ContinuousMap.ext fun s => by
      change cyl b M k (m, _) = base b M b
      rw [show (if k ∈ S then (1 : I) else 1 ⊔ s) = 1 by
        split_ifs
        exacts [rfl, max_eq_left s.2.2], cyl_one])
    fun k m m' => ContinuousMap.ext fun s => by
      change cyl b M k (m, _) = cyl b M k (m', _)
      by_cases hk : k ∈ S
      · simp only [if_pos hk]
        exact cyl_zero k m m'
      · have := hS k hk
        rw [Subsingleton.elim m m']

variable (hS : ∀ k ∉ S, Subsingleton (M k))

open Classical in
theorem contraction_cyl (k : ℕ) (p : M k × I) (s : I) : contraction hS (cyl b M k p) s =
    cyl b M k (p.1, if k ∈ S then p.2 else p.2 ⊔ s) := rfl

theorem contraction_zero (z : Total b M) : contraction hS z 0 = z := by
  obtain ⟨x, rfl⟩ | ⟨k, m, t, -, rfl⟩ := cases z
  · rfl
  · rw [contraction_cyl, max_eq_left (show 0 ≤ (m, t).2 from nonneg'), ite_self]

theorem contraction_one_mem (z : Total b M) : contraction hS z 1 ∈ part b M S := fun k hk => by
  obtain ⟨x, rfl⟩ | ⟨j, m, t, -, rfl⟩ := cases z
  · rfl
  · rw [contraction_cyl]
    by_cases hj : j = k
    · subst hj
      rw [if_neg hk, height_cyl, max_eq_right (show (m, t).2 ≤ 1 from le_one')]
    · exact height_cyl_of_ne hj _

theorem contraction_of_mem {z : Total b M} (hz : z ∈ part b M S) (s : I) :
    contraction hS z s = z := by
  obtain ⟨x, rfl⟩ | ⟨k, m, t, ht, rfl⟩ := cases z
  · rfl
  · rw [contraction_cyl, if_pos (by_contra fun hk => ht ((height_cyl k m t).symm.trans (hz k hk)))]

/-- The space is homotopy equivalent to the part of some cones if the other cones are whiskers. -/
def homotopyEquiv : ContinuousMap.HomotopyEquiv (Total b M) (part b M S) where
  toFun := ⟨fun z => ⟨contraction hS z 1, contraction_one_mem hS z⟩, by fun_prop⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => contraction hS p.2 p.1
    continuous_toFun := by fun_prop
    map_zero_left := contraction_zero hS
    map_one_left := fun _ => rfl }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl _ using 1
    ext z
    exact (contraction_of_mem hS z.2 1).symm

end ComplementaryLemmas.ConeSequence

end
