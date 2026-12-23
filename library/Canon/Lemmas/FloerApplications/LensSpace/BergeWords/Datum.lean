/-
A datum of a simple knot for every parameter on the Berge list.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Curve
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Main

/-!
# Simple knots for the Berge list

## Main results

* `FarFloer.LensBerge.exists_datum_killsBoth`: for a pair `(p, k)` on the Berge list and
  `q k² ≡ -1` some simple knot in `L(p, q)`, of the class `i = ± k` with `q i² ≡ -1`, has words
  that kill both letters.
-/

namespace FarFloer.LensBerge

open BergeWords

/-- A simple knot of `L(p, q)` for a Berge parameter, with words killing both letters. -/
theorem exists_datum_killsBoth {p : ℕ} {q k : ℤ} (hp : 2 ≤ p)
    (hk : Greene.IsBergeParameter p k) (hq : (p : ℤ) ∣ q * k ^ 2 + 1) :
    ∃ (d : Datum) (m : Bool), d.p = p ∧ d.q = q ∧ (p : ℤ) ∣ q * d.i ^ 2 + 1 ∧
      ((p : ℤ) ∣ d.i - k ∨ (p : ℤ) ∣ d.i + k) ∧
      KillsBoth p (q % p).toNat d.i.toNat d.a.toNat m := by
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg q (show (p : ℤ) ≠ 0 by omega))
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ q - r := hr ▸ Int.dvd_self_sub_emod
  have hqr : (p : ℤ) ∣ r * k ^ 2 + 1 := by
    obtain ⟨b, hb⟩ := hq
    exact ⟨b - c * k ^ 2, by linear_combination hb - k ^ 2 * hc⟩
  obtain ⟨h, a, m, hh, hhp, ha, hap, hhk, ⟨e, he⟩, ⟨b, hb⟩, hkills⟩ := exists_killsBoth hp hk hqr
  have hsq : (p : ℤ) ∣ q * (h : ℤ) ^ 2 + 1 :=
    ⟨b - (h : ℤ) * e + c * (h : ℤ) ^ 2, by linear_combination hb - (h : ℤ) * he + (h : ℤ) ^ 2 * hc⟩
  obtain ⟨t, ht⟩ := hsq
  refine ⟨⟨p, q, h, a, e - c * h, by omega, by omega, by omega, by omega,
    by linear_combination he - (h : ℤ) * hc, ⟨t, -(h : ℤ) ^ 2, by linear_combination -ht⟩⟩,
    m, rfl, rfl, ⟨t, ht⟩, hhk, ?_⟩
  simpa [hr] using hkills

end FarFloer.LensBerge
