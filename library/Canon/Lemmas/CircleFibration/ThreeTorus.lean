/-
A unimodular change of coordinates of the three-torus that straightens a character.
-/
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Characters of the three-torus

A character `(z₁, z₂, z₃) ↦ z₁ ^ a * z₂ ^ b * z₃ ^ c` of the three-torus, with `(a, b, c)` not
zero, is a power of a coordinate function after a change of coordinates: with `d` the greatest
common divisor of `a`, `b`, `c`, the triple `(a, b, c) / d` is the first row of an integer
matrix of determinant one, and such a matrix acts on the torus by a homeomorphism.  So the
character is the projection of the product `S¹ × T²` onto its first factor, followed by the
`d`-th power map of the circle.

## Main results

* `Int.exists_unimodular_of_gcd`: two integers are the multiples by their greatest common
  divisor of the first row of an integer matrix of determinant one.
* `Circle.exists_homeomorph_torusCharacter`: the change of coordinates of the three-torus.
-/

/-- Two integers `a`, `b` are the multiples by their greatest common divisor of the entries of
the first row `(p, q)` of an integer matrix of determinant `p * s - q * r = 1`. -/
theorem Int.exists_unimodular_of_gcd (a b : ℤ) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ a = (Int.gcd a b : ℤ) * p ∧ b = (Int.gcd a b : ℤ) * q := by
  by_cases hg : Int.gcd a b = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 hg
    exact ⟨1, 0, 0, 1, by norm_num, by simp, by simp⟩
  · obtain ⟨p, hp⟩ := Int.gcd_dvd_left a b
    obtain ⟨q, hq⟩ := Int.gcd_dvd_right a b
    have hg' : (Int.gcd a b : ℤ) ≠ 0 := by exact_mod_cast hg
    have hbez := Int.gcd_eq_gcd_ab a b
    refine ⟨p, q, -Int.gcdB a b, Int.gcdA a b, ?_, hp, hq⟩
    have h1 : (Int.gcd a b : ℤ) * (p * Int.gcdA a b - q * -Int.gcdB a b) =
        (Int.gcd a b : ℤ) * 1 := by
      calc (Int.gcd a b : ℤ) * (p * Int.gcdA a b - q * -Int.gcdB a b)
          = (Int.gcd a b : ℤ) * p * Int.gcdA a b + (Int.gcd a b : ℤ) * q * Int.gcdB a b := by
            ring
        _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← hp, ← hq]
        _ = (Int.gcd a b : ℤ) * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hg' h1

namespace Circle

/-- **Straightening a character of the three-torus.**  For integers `a`, `b`, `c`, not all zero,
there are a nonzero integer `d` and a homeomorphism `A` of the three-torus whose first coordinate
`A₁` satisfies `A₁ z ^ d = z₁ ^ a * z₂ ^ b * z₃ ^ c`: in the coordinates given by `A` the
character is the `d`-th power of the first coordinate. -/
theorem exists_homeomorph_torusCharacter {a b c : ℤ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ (d : ℤ) (A : Circle × Circle × Circle ≃ₜ Circle × Circle × Circle), d ≠ 0 ∧
      ∀ z, (A z).1 ^ d = z.1 ^ a * (z.2.1 ^ b * z.2.2 ^ c) := by
  obtain ⟨p, q, r, s, hdet, ha, hb⟩ := Int.exists_unimodular_of_gcd a b
  obtain ⟨p', q', r', s', hdet', hg, hc⟩ := Int.exists_unimodular_of_gcd (Int.gcd a b : ℤ) c
  obtain ⟨N₁, hN₁⟩ := exists_homeomorph_torus_of_det_eq_one p q r s hdet
  obtain ⟨N₂, hN₂⟩ := exists_homeomorph_torus_of_det_eq_one p' q' r' s' hdet'
  set d : ℤ := (Int.gcd (Int.gcd a b : ℤ) c : ℤ) with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have h1 : Int.gcd (Int.gcd a b : ℤ) c = 0 := by
      rw [hd] at h0
      exact_mod_cast h0
    obtain ⟨h2, h3⟩ := Int.gcd_eq_zero_iff.1 h1
    have h4 : Int.gcd a b = 0 := by exact_mod_cast h2
    obtain ⟨h5, h6⟩ := Int.gcd_eq_zero_iff.1 h4
    rcases h with h | h | h
    · exact h h5
    · exact h h6
    · exact h h3
  let A : Circle × Circle × Circle ≃ₜ Circle × Circle × Circle :=
    { toFun := fun z =>
        ((N₂ ((N₁ (z.1, z.2.1)).1, z.2.2)).1,
          ((N₁ (z.1, z.2.1)).2, (N₂ ((N₁ (z.1, z.2.1)).1, z.2.2)).2))
      invFun := fun x =>
        ((N₁.symm ((N₂.symm (x.1, x.2.2)).1, x.2.1)).1,
          ((N₁.symm ((N₂.symm (x.1, x.2.2)).1, x.2.1)).2, (N₂.symm (x.1, x.2.2)).2))
      left_inv := fun z => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨d, A, hd0, fun z => ?_⟩
  change (N₂ ((N₁ (z.1, z.2.1)).1, z.2.2)).1 ^ d = _
  rw [hN₂, hN₁]
  change ((z.1 ^ p * z.2.1 ^ q) ^ p' * z.2.2 ^ q') ^ d = _
  have e1 : d * p' = (Int.gcd a b : ℤ) := by rw [mul_comm]; rw [mul_comm] at hg; exact hg.symm
  rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm p' d, mul_comm q' d, e1, ← hc, mul_zpow,
    ← zpow_mul, ← zpow_mul, mul_comm p, mul_comm q, ← ha, ← hb, mul_assoc]

end Circle
