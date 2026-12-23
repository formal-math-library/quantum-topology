/-
The perturbative invariants are characterised by infinitely many primes.
-/
import Canon.Lemmas.WRT.RationalOhtsukiCongruence
import Canon.WRT.PerturbativeInvariant

/-!
# Infinitely many primes

The list of problems edited by Ohtsuki characterises the perturbative invariant of a rational
homology sphere by congruences at infinitely many primes for every degree, while
`WRT.IsPerturbativePSUSeries` asks for them at all large primes.  This makes no difference: where
there is a series in the sense of the library, it is the only one that has, for every degree, the
congruences at infinitely many primes
(`Checks.KirbyColours.forall_infinitely_many_iff`).
-/

open scoped Manifold ContDiff

namespace Checks.KirbyColours

open WRT

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {x : PowerSeries ℚ}

/-- Let `x` be a perturbative `PSU(n)` series of the manifold.  A series `y` has, for every `k`,
the congruence of its sum up to the degree `k` at infinitely many odd primes exactly when it is
`x`. -/
theorem forall_infinitely_many_iff (hx : IsPerturbativePSUSeries n M o x) (y : PowerSeries ℚ) :
    (∀ k P : ℕ, ∃ p, P < p ∧ p.Prime ∧ Odd p ∧ IsCongruentAtPrime n p M o y (k + 1)) ↔ y = x := by
  constructor
  · intro hy
    refine PowerSeries.ext (congrFun (CyclotomicAdic.ratSeq_ext
      (a := fun i => PowerSeries.coeff i y) (b := fun i => PowerSeries.coeff i x) fun k N => ?_))
    obtain ⟨P, hP⟩ := hx.2 k
    obtain ⟨p, hlt, hp, ho, t, ht, -, h1⟩ := hy k (max P N)
    obtain ⟨s, hs, -, h2⟩ := hP p hp ho (lt_of_le_of_lt (le_max_left P N) hlt)
    obtain rfl : s = t := (ht s).1 ((hs s).2 rfl)
    exact ⟨p, lt_of_le_of_lt (le_max_right P N) hlt, hp, _, _,
      Complex.isPrimitiveRoot_exp p hp.ne_zero, h1, h2⟩
  · rintro rfl k P
    obtain ⟨Q, hQ⟩ := hx.2 k
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P Q) 2 + 1)
    have ho := hp.odd_of_ne_two (by omega)
    exact ⟨p, by omega, hp, ho, hQ p hp ho (by omega)⟩

end Checks.KirbyColours
