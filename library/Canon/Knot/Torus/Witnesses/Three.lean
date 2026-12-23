/-
Two components of the torus link `T(3, 3)` are linked once.
-/
import Canon.Knot.Torus.Witnesses.Linking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The torus link `T(3, 3)`: three fibres that are linked in pairs

The first two components of `T(3, 3)` are the circles `(e^{it}, e^{it}) / √2` and
`(e^{i(t + a)}, e^{i(t - a)}) / √2` with `a = π / 3`.  For `a` from `π / 3` to `π / 2` these two
circles stay disjoint and end at the torus link `T(2, 2)`, so their linking number is `1`.

## Main results

* `Knot.exists_sphereLinkingNumber_torusLink_three_three`: `T(3, 3)`, numbered by `Fin 3`, has two
  components of linking number `1`.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace TorusThree

/-- Half the difference of the angles of the second circle at the time `u`. -/
def offset (u : ℝ) : ℝ := π / 3 + u * (π / 6)

/-- The two circles of the time `u`. -/
def fibrePair (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (1 / √2) (1 / √2) (t + (i : ℕ) * offset u) (t - (i : ℕ) * offset u)

/-- The circles have period `2π`. -/
theorem periodic_fibrePair (u : ℝ) (i : Fin 2) :
    Function.Periodic (fibrePair u i) (2 * π) := fun t => by
  have h := torusPoint.add_int_mul_two_pi (1 / √2) (1 / √2) (t + (i : ℕ) * offset u)
    (t - (i : ℕ) * offset u) 1 1
  simp only [Int.cast_one, one_mul] at h
  show torusPoint _ _ (t + 2 * π + _) (t + 2 * π - _) = _
  rw [show t + 2 * π + (i : ℕ) * offset u = t + (i : ℕ) * offset u + 2 * π by ring,
    show t + 2 * π - (i : ℕ) * offset u = t - (i : ℕ) * offset u + 2 * π by ring]
  exact h

/-- The two circles are simple and disjoint. -/
theorem fibrePair_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) (s t : ℝ)
    (h : fibrePair u i s = fibrePair u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hr : (1 / √2 : ℝ) ≠ 0 := by positivity
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := And.intro ((torusPoint.eq_iff.1 h).1.resolve_left hr)
    ((torusPoint.eq_iff.1 h).2.resolve_left hr)
  have hne : ∀ m : ℤ, 2 * offset u ≠ m * (2 * π) := by
    intro m hm
    have h0 : 0 < m := by
      by_contra h0
      have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h0
      unfold offset at hm
      nlinarith [pi_pos, hu.1]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
    unfold offset at hm
    nlinarith [pi_pos, hu.2]
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, k, by simpa using hk⟩
  · refine absurd ?_ (hne (l - k))
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
      sub_zero] at hk hl
    push_cast
    linear_combination hl - hk
  · refine absurd ?_ (hne (k - l))
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
      sub_zero] at hk hl
    push_cast
    linear_combination hk - hl
  · exact ⟨rfl, k, by rw [← hk]; ring⟩

/-- The first two components of `T(3, 3)`. -/
def firstPair : Fin 2 ↪ Fin (Int.gcd 3 3) :=
  ⟨fun i => ⟨i.val, by have := i.isLt; norm_num; omega⟩, fun _ _ h =>
    Fin.ext (by simpa using h)⟩

/-- The first two components of `T(3, 3)` are isotopic to `T(2, 2)`. -/
theorem isotopic_sublink_torusLink :
    ((torusLink 3 3).sublink firstPair).IsotopicB
      ((torusLink 2 2).sublink (finCongr (by decide)).toEmbedding) := by
  refine Link.isotopic_of_sphereCurveFamily _ _ fibrePair (fun i => ?_)
    (fun u _ i t => torusPoint.mem_sphere _ _ (by rw [div_pow, Real.sq_sqrt] <;> norm_num))
    (fun u _ i => periodic_fibrePair u i) (fun u _ i t => ?_)
    (fun u hu => fibrePair_injective hu) (fun i t => ?_) fun i t => ?_
  · exact torusPoint.contDiff contDiff_const contDiff_const
      (by simp only [offset]; fun_prop) (by simp only [offset]; fun_prop)
  · exact torusPoint.deriv_ne_zero ((hasDerivAt_id t).add_const _) ((hasDerivAt_id t).sub_const _)
      (Or.inl (by simp))
  · show fibrePair 0 i t = torusCurve 3 3 i t
    have hg : Int.gcd 3 3 = 3 := by decide
    unfold torusCurve fibrePair
    rw [hg]
    congr 1 <;> norm_num [offset] <;> ring_nf
  · show fibrePair 1 i t = torusCurve 2 2 i t
    rw [TorusHopf.torusCurve_two_two, fibrePair]
    congr 1 <;> norm_num [offset] <;> ring_nf <;> simp

/-- The first two components of `T(3, 3)` have linking number `1`. -/
theorem sphereLinkingNumber_torusLink_three_three :
    (torusLink 3 3).sphereLinkingNumber (firstPair 0) (firstPair 1) = 1 := by
  have h := isotopic_sublink_torusLink.sphereLinkingNumber_eq 0 1
  rw [Link.sphereLinkingNumber_sublink, Link.sphereLinkingNumber_sublink] at h
  rw [h]
  exact TorusHopf.sphereLinkingNumber_torusLink_two_two

end TorusThree

/-- The torus link `T(3, 3)`, with its components numbered by `Fin 3`, has two components with
linking number `1`. -/
theorem exists_sphereLinkingNumber_torusLink_three_three :
    ∃ i j, i ≠ j ∧ ((torusLink 3 3).sublink
      (finCongr (show 3 = Int.gcd 3 3 by decide)).toEmbedding).sphereLinkingNumber i j = 1 := by
  refine ⟨0, 1, by decide, ?_⟩
  rw [Link.sphereLinkingNumber_sublink]
  exact TorusThree.sphereLinkingNumber_torusLink_three_three

end Knot
