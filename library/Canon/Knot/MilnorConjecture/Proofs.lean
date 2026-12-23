/-
The slice genus of torus knots: proof.
-/
import Canon.Knot.MilnorConjecture.Statements
import Canon.Khovanov.SliceGenus.Proofs
import Canon.Lemmas.Knot.MilnorFibreType
import Canon.Lemmas.Knot.SeifertSlice
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Lee.Positive

open scoped Manifold

namespace Knot

/-- **Milnor conjecture.**  For coprime positive integers `p` and `q` the slice genus of the
torus knot `T(p, q)` is `(p - 1)(q - 1) / 2`.

Route: the source states the result as a corollary of its Theorem 4 on positive knots: the
torus knot is a positive knot of genus `(p - 1)(q - 1) / 2`.  Departure: Theorem 4 is not used as
a whole; its two halves are proved for the torus knot.  Upper bound: the closed Milnor fibre of
`z₁ ^ p = z₂ ^ q` is a Seifert surface of the torus knot of genus `(p - 1)(q - 1) / 2`
(`Knot.exists_isSeifertSurface_torusKnot`), and a Seifert surface pushed into the ball is a slice
surface of the same genus (`Knot.sliceGenus_le_of_isSeifertSurface`).  Lower bound: the closure
of the positive braid word `(σ₁ ⋯ σ_{q-1}) ^ p` is a positive diagram of the torus knot with
`(q - 1) p` crossings and `q` Seifert circles
(`Knot.exists_isDiagramOfSphere_torusKnot_isPositive`), so that Rasmussen's invariant is
`(q - 1) p - q + 1 = (p - 1)(q - 1)` by the first step of the source's proof of Theorem 4
(`KhovanovB.rasmussenS_of_isPositive`), and it is at most twice the slice genus by Theorem 1
(`KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved`).  The number `(p - 1)(q - 1)` is even
since `p` and `q` are coprime. -/
theorem sliceGenus_torusKnot_proved (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd p q = 1) :
    (sliceGenus (torusKnot p q h) : ℚ) = ((p : ℚ) - 1) * ((q : ℚ) - 1) / 2 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  have ha : 0 < a := by exact_mod_cast hp
  have hb : 0 < b := by exact_mod_cast hq
  -- the upper bound: the Milnor fibre, pushed into the ball
  obtain ⟨F, hF, hg⟩ := exists_isSeifertSurface_torusKnot ha hb h
  have hle : sliceGenus (torusKnot (a : ℤ) (b : ℤ) h) ≤ (a - 1) * (b - 1) / 2 :=
    sliceGenus_le_of_isSeifertSurface hF hg
  -- the lower bound: Rasmussen's invariant of the positive diagram
  have hge : (a - 1) * (b - 1) ≤ 2 * sliceGenus (torusKnot (a : ℤ) (b : ℤ) h) := by
    rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · have : b - 1 = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨P, o, hd, hpl, hc, hpos, hn, hO⟩ :=
        exists_isDiagramOfSphere_torusKnot_isPositive ha hb2 h
      have hs := KhovanovB.rasmussenS_of_isPositive o hpl hc hpos
      have hbound := KhovanovB.abs_rasmussenS_le_two_mul_sliceGenus_proved _ P o hd
      rw [hs, hn, hO] at hbound
      have h1 : ((((b - 1) * a : ℕ) : ℤ) - (b : ℤ) + 1) = (((a - 1) * (b - 1) : ℕ) : ℤ) := by
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        push_cast
        ring
      rw [h1] at hbound
      have h2 := (le_abs_self _).trans hbound
      exact_mod_cast h2
  -- the product is even
  have hdvd : 2 ∣ (a - 1) * (b - 1) := by
    have hcop : Nat.Coprime a b := by simpa [Int.gcd_natCast_natCast] using h
    rcases Nat.even_or_odd a with hae | hao
    · have hbo : Odd b := by
        rcases Nat.even_or_odd b with hbe | hbo
        · exact absurd (Nat.dvd_gcd hae.two_dvd hbe.two_dvd) (by rw [hcop]; norm_num)
        · exact hbo
      exact Dvd.dvd.mul_left (Nat.Odd.sub_odd hbo odd_one).two_dvd _
    · exact Dvd.dvd.mul_right (Nat.Odd.sub_odd hao odd_one).two_dvd _
  obtain ⟨c, hc⟩ := hdvd
  have heq : sliceGenus (torusKnot (a : ℤ) (b : ℤ) h) = c := by
    rw [hc, Nat.mul_div_cancel_left c two_pos] at hle
    rw [hc] at hge
    omega
  rw [heq]
  have hcast : ((a : ℤ) : ℚ) - 1 = ((a - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub ha]; push_cast; ring
  have hcast' : ((b : ℤ) : ℚ) - 1 = ((b - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hb]; push_cast; ring
  rw [hcast, hcast', ← Nat.cast_mul, hc]
  push_cast
  ring

end Knot
