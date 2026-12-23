/-
The pairing of the degree shifts of the bent cylinder.
-/
import Canon.Lemmas.CGP.Keychain.DegreeGluing
import Canon.Lemmas.CGP.Keychain.Nontrivial

/-!
# The pairing of the degree shifts of a bent cylinder

The linear form of the gluings of the shifted bent cylinder, read through the maps of the degree
action on `V`: it takes the value `η λ r³ q^{-2 r m (x - y)}` on the image of the vector of the
bent cylinder under the map of the class with the values `x` and `y`.

## Main results

* `CGP.Keychain.exists_linearMap_degreeShift`: the linear form.
-/

open Set

noncomputable section

namespace CGP.Keychain

variable {r : ℕ} [NeZero r]

/-- **The degree shifts of the bent cylinder.**  For `m ≠ 0` there is a linear form on the vector
space of the mirror of `Ŝ_{-m}` and `Ŝ_{-m}` which takes the value `η λ r³ q ^ (-2 r m (x - y))`
on the degree shift by `(x, y)` of the vector of the bent cylinder, for all `x`, `y` whose
difference is not an integer; this factor is not zero. -/
theorem exists_linearMap_degreeShift (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) :
    ∃ (w : StateSpace r (surface hr (-m))) (f : StateSpace r (surface hr (-m)) →ₗ[ℂ] ℂ) (c : ℂ),
      c ≠ 0 ∧ c = eta r * lambda r * (r : ℂ) ^ 3 ∧
      ∀ x y : ℂ, (∀ n : ℤ, x - y ≠ n) →
        f (StateSpace.degreeMap (surface hr (-m)) (twoValues hr (-m) x y) w) =
          c * qPow r (2 * r * (-m : ℤ) * (x - y)) := by
  obtain ⟨g, hg⟩ := exists_linearMap_of_degreeShift hr hr2 hm
  refine ⟨StateSpace.of (inCobordism hr (neg_ne_zero.2 hm)), g,
    eta r * lambda r * (r : ℂ) ^ 3, ?_, rfl, fun x y hxy => ?_⟩
  · have h4 : ¬ 4 ∣ r := fun h4 => (Nat.not_even_iff_odd.2 hr)
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h4))
    have h := value_ne_zero (r := r) h4 0
      (pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne r)))
    rw [zpow_zero, one_mul] at h
    exact h
  · rw [StateSpace.degreeMap_of]
    exact hg x y hxy

end CGP.Keychain
