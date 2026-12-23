/-
The degrees of the classes of two opposite slopes, compared class by class.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.KilledCount
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryEuler

/-!
# The equation of two corresponding classes

When the cones of `P / q` and `-P / q'` correspond and the towers start as those of the unknot, an
isomorphism moves the degrees of the class of the minus side to those of the plus side by one less
than twice the label of the class.  At the label `s` of `i + P n` the plus side has the reduced
degrees of the hook raised by the shift `σ` of the plus cone, the minus side, so moved, has them
raised by `1 - 2 s - σ`.  So these two multisets agree.

## Main definitions

* `FarFloer.Cosmetic.degreeMultiset`: a multiset of integers with given multiplicities.

## Main results

* `FarFloer.Cosmetic.coneShift_reverse`: the shift of the minus cone through that of the plus cone.
* `FarFloer.Cosmetic.degrees_eq_of_counts`: the multisets of two corresponding classes agree.
-/

noncomputable section

open Finsupp HeegaardFloer KnotFloer
open scoped Polynomial

namespace FarFloer.Cosmetic

open KnotFloer.SurgeryFormula KnotFloer.PlusCone

/-- The multiset of the integers in `D`, each `k` taken `f k` times. -/
def degreeMultiset (f : ℤ → ℕ) (D : Finset ℤ) : Multiset ℤ :=
  ∑ k ∈ D, Multiset.replicate (f k) k

/-- Its multiplicities, when `f` vanishes outside `D`. -/
theorem count_degreeMultiset {f : ℤ → ℕ} {D : Finset ℤ} (hf : ∀ k ∉ D, f k = 0) (x : ℤ) :
    (degreeMultiset f D).count x = f x := by
  rw [degreeMultiset, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq' D x]
  exact ite_eq_left_iff.2 fun h => (hf x h).symm

/-- The multiplicities after adding `e`. -/
theorem count_map_add (M : Multiset ℤ) (e x : ℤ) :
    (M.map (· + e)).count x = M.count (x - e) := by
  conv_lhs => rw [← sub_add_cancel x e]
  exact Multiset.count_map_eq_count' (· + e) M (add_left_injective e) (x - e)

/-- **The minus cone read from the plus cone**: at the same residue `N = j + P m` the shift less
one less than twice the label of the class is one less twice the label less the shift. -/
theorem coneShift_reverse (P q j m : ℤ) :
    coneShift (fun n => (j + -P * n) / q) 1 (-m) =
      2 * (j / q) - 1 + (1 - 2 * ((j + P * m) / q) - coneShift (fun n => (j + P * n) / q) 1 m) := by
  induction m with
  | zero => simp [coneShift]
  | succ k ih =>
    have h1 := coneShift_succ (s := fun n => (j + -P * n) / q) (n := -((k : ℤ) + 1))
    have h2 := coneShift_succ (s := fun n => (j + P * n) / q) (n := (k : ℤ))
    simp only [show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring,
      show j + -P * -((k : ℤ) + 1) = j + P * ((k : ℤ) + 1) by ring] at h1
    linarith
  | pred k ih =>
    have h1 := coneShift_succ (s := fun n => (j + -P * n) / q) (n := (k : ℤ))
    have h2 := coneShift_succ (s := fun n => (j + P * n) / q) (n := -(k : ℤ) - 1)
    simp only [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h2
    simp only [neg_neg, show j + -P * (k : ℤ) = j + P * -(k : ℤ) by ring] at h1 ih
    rw [show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring, h1]
    linarith

/-- An isomorphism of cones whose bottoms are `0` and `b` has shift `b`. -/
theorem shift_eq_of_bottoms {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V]
    [AddCommGroup W] [Module (ZMod 2)[X] W] {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (φ : V ≃ₗ[(ZMod 2)[X]] W) {c : ℤ} (hφ : ∀ k v, v ∈ P k ↔ φ v ∈ Q (k + c)) {b : ℤ}
    (hP : IsLeast (towerDegrees (ZMod 2) P) 0) (hQ : IsLeast (towerDegrees (ZMod 2) Q) b) :
    c = b := by
  have hle := hQ.2 ((mem_towerDegrees_of_equiv φ hφ 0).1 hP.1)
  have hge := hP.2 ((mem_towerDegrees_of_equiv φ hφ (b - c)).2 (by rw [sub_add_cancel]; exact hQ.1))
  omega

/-- **The equation of two corresponding classes.**  If the killed counts of the classes of `P / q`
and of `-P / q` are those of the reduced multiplicities `r` of the hooks at the labels in `I`,
besides one class at the bottom, then the degrees of the two classes agree after the shift. -/
theorem degrees_eq_of_counts {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V]
    [AddCommGroup W] [Module (ZMod 2)[X] W] {A : ℤ → AddSubgroup V} {B : ℤ → AddSubgroup W}
    (hequiv : HasRelativelyGradedEquiv (R := ZMod 2) A B) {P q i j : ℤ} {r : ℤ → ℤ → ℕ}
    {D : ℤ → Finset ℤ} {I J : Finset ℤ} (hD : ∀ s, ∀ k ∉ D s, r s k = 0)
    (hA : IsLeast (towerDegrees (ZMod 2) A) 0)
    (hB : IsLeast (towerDegrees (ZMod 2) B) (2 * (j / q) - 1))
    (hcA : ∀ x, killedCount A x = 2 ^ ((if x = 0 then 1 else 0) +
      ∑ n ∈ I, r ((i + P * n) / q) (x - coneShift (fun m => (i + P * m) / q) 1 n)))
    (hcB : ∀ x, killedCount B x = 2 ^ ((if x = 2 * (j / q) - 1 then 1 else 0) +
      ∑ n ∈ J, r ((j + -P * -n) / q) (x - coneShift (fun m => (j + -P * m) / q) 1 (-n)))) :
    (∑ n ∈ I, (degreeMultiset (r ((i + P * n) / q)) (D ((i + P * n) / q))).map
        (· + coneShift (fun m => (i + P * m) / q) 1 n)) =
      ∑ n ∈ J, (degreeMultiset (r ((j + P * n) / q)) (D ((j + P * n) / q))).map
        (· + (1 - 2 * ((j + P * n) / q) - coneShift (fun m => (j + P * m) / q) 1 n)) := by
  obtain ⟨φ, c, hφ⟩ := hequiv
  obtain rfl := shift_eq_of_bottoms φ hφ hA hB
  refine Multiset.ext.2 fun x => ?_
  simp only [Multiset.count_sum', count_map_add, count_degreeMultiset (hD _)]
  have h := killedCount_add_of_equiv φ hφ x
  rw [hcA, hcB] at h
  have h' := Nat.pow_right_injective le_rfl h
  rw [if_congr (by omega : x + (2 * (j / q) - 1) = 2 * (j / q) - 1 ↔ x = 0) rfl rfl,
    add_right_inj] at h'
  refine h'.symm.trans (Finset.sum_congr rfl fun n _ => ?_)
  rw [coneShift_reverse, neg_mul_neg]
  congr 1
  ring

end FarFloer.Cosmetic

end
