/-
The cases of torus knots, and the invariant of Rasmussen of the left-handed ones.
-/
import Canon.Knot.Torus.Witnesses.Mirror
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.RasmussenInvariantSum
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Torus knots by cases

Up to isotopy every torus knot is the unknot or `T(p, ±q)` with `p, q ≥ 2`: the two indices may
be exchanged, and changing both signs reverses the knot, which is invertible.  Rasmussen's
invariant of `T(p, -q)` is minus that of `T(p, q)`.

## Main results

* `Knot.torusKnot_induction`
* `Knot.rasmussenInvariant_torusKnot_natCast`, `Knot.rasmussenInvariant_torusKnot_neg`
-/

open scoped Manifold

namespace Knot

/-- A property of knots of the sphere that is invariant under isotopy holds for every torus knot
once it holds for the unknot and for `T(p, q)` and `T(p, -q)` with `p, q ≥ 2`. -/
theorem torusKnot_induction
    {P : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → Prop}
    (hP : ∀ K K', K.IsotopicB K' → P K → P K') (h₀ : P unknot.toSphere)
    (hpos : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ∀ h : Int.gcd (p : ℤ) q = 1, P (torusKnot p q h))
    (hneg : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ∀ h : Int.gcd (p : ℤ) (-q) = 1, P (torusKnot p (-q) h))
    (p q : ℤ) (h : Int.gcd p q = 1) : P (torusKnot p q h) := by
  by_cases hd : p ∣ q ∨ q ∣ p
  · exact hP _ _ (torusKnot_isotopic_unknot_of_dvd p q h hd).symm h₀
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg p <;>
    obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg q
  all_goals
    have ha : 2 ≤ a := by
      by_contra hlt
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact hd (Or.inr (by simp))
      · exact hd (Or.inl (by simp))
    have hb : 2 ≤ b := by
      by_contra hlt
      obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · exact hd (Or.inl (by simp))
      · exact hd (Or.inr (by simp))
    have h₁ : Int.gcd (a : ℤ) b = 1 := by simpa using h
    have h₂ : Int.gcd (a : ℤ) (-b) = 1 := by simpa using h
  · exact hpos a b ha hb h
  · exact hneg a b ha hb h
  · have e : torusKnot (-(a : ℤ)) b h = (torusKnot (a : ℤ) (-b) h₂).reverse := by
      rw [← torusKnot_neg_neg (a : ℤ) (-b) h₂ (by simpa using h)]
      congr 1
      exact (neg_neg _).symm
    rw [e]
    exact hP _ _ (torusKnot_isotopic_reverse _ _ h₂) (hneg a b ha hb h₂)
  · rw [torusKnot_neg_neg (a : ℤ) b h₁ h]
    exact hP _ _ (torusKnot_isotopic_reverse _ _ h₁) (hpos a b ha hb h₁)

/-- Rasmussen's invariant of the torus knot `T(p, q)` is `(p - 1)(q - 1)`. -/
theorem rasmussenInvariant_torusKnot_natCast {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) q = 1) :
    rasmussenInvariant (torusKnot p q h) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
  obtain ⟨D, o, hd, hpl, hc, hpos, hn, hO⟩ :=
    exists_isDiagramOfSphere_torusKnot_isPositive hp hq h
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hd,
    KhovanovB.rasmussenS_of_isPositive o hpl hc hpos, hn, hO]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
  ring

/-- Rasmussen's invariant of the torus knot `T(p, -q)` is minus that of `T(p, q)`. -/
theorem rasmussenInvariant_torusKnot_neg {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (-q) = 1) :
    rasmussenInvariant (torusKnot p (-q) h) = -(((p : ℤ) - 1) * ((q : ℤ) - 1)) := by
  have h₁ : Int.gcd (p : ℤ) q = 1 := by simpa using h
  obtain ⟨K, hK⟩ := Link.exists_isotopic_toSphere (torusKnot (p : ℤ) q h₁)
  have hrev : K.mirror.reverse.toSphere.IsotopicB (torusKnot p (-q) h) := by
    rw [Link.toSphere_reverse]
    exact (mirror_toSphere_isotopic_torusKnot_neg _ _ h₁ h K hK.symm).reverse.trans
      (torusKnot_isotopic_reverse _ _ h).symm
  obtain ⟨J, hJ⟩ := exists_isConnectedSum K K.mirror.reverse
  have hs : IsSphereConnectedSum K.toSphere K.mirror.reverse.toSphere J.toSphere :=
    ⟨K, K.mirror.reverse, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, hJ⟩
  have h₀ := hJ.concordant_unknot_of_mirror_reverse.toSphere.rasmussenInvariant_eq
  rw [hs.rasmussenInvariant_eq, rasmussenInvariant_toSphere_unknot,
    ← hK.concordant.rasmussenInvariant_eq, hrev.concordant.rasmussenInvariant_eq,
    rasmussenInvariant_torusKnot_natCast hp hq h₁] at h₀
  linarith

end Knot
