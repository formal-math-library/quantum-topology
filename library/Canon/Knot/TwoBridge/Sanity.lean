/-
Tests for two-bridge knots.
-/
import Canon.Knot.TwoBridge
import Canon.Knot.Standard
import Canon.Lemmas.ComplementaryLemmas.TwoBridge.Exists
import Canon.Lemmas.Knot.TwoBridgeTrefoilCover
import Canon.Manifold3.BranchedCover.Sanity
import Canon.Manifold3.LensSpace.Sanity
import Canon.Lemmas.Knot.BranchedCoverOdd
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TrefoilMirror

/-!
# Tests for `Knot.IsTwoBridge`

* The left trefoil is the two-bridge knot `b(3, 1)`, and so are its mirror image, the right
  trefoil, and the torus knot `T(-3, 2)` of the Clifford torus: the lens space `L(3, 1)` is a
  double covering of the 3-sphere branched along each of them.
* The two trefoils have one name although they are not isotopic.  The names that keep mirror images
  apart are those of `Knot.IsTwoBridgeLink`: for odd `p > 1` a knot is `b(p, m)` here exactly if it
  is `b(p, m)` or `b(p, -m)` there (`Links5.TwoBridge.isTwoBridge_iff`).
* The trivial knot is not a two-bridge knot, for any `p` and `m`; a two-bridge knot is knotted
  and every knot of `ℝ³` that represents it has bridge number two.
* The relation is invariant under isotopy of the knot.
* The name `b(p, m)` depends on `m` only through the lens space `L(p, m)` as a topological
  space: `m` may be changed modulo `p`, replaced by `-m`, and replaced by an inverse modulo `p`.
  So `b(5, 2)` is `b(5, 3)` and `b(3, 1)` is `b(3, 2)`, and the trefoil is also `b(3, 2)`,
  `b(3, -1)` and `b(3, 4)`.  For odd `p` not dividing `m` the name can be brought to the normal
  form of the sources, with `m` odd and `1 ≤ m < p`.
* The numbers `p` and `m` in the name of a two-bridge knot are coprime, and `p` is odd when
  `p ≥ 1`; so every name with `p ≥ 2` has the normal form of the sources, and no knot is
  `b(2, 1)`, `b(4, 1)`, `b(9, 3)` or `b(6, 2)`.
* The mirror image of `b(p, m)` is again named `b(p, m)`; so `b(p, m)` is `b(p, m')` also when
  `m m'` is congruent to `-1` modulo `p`, and the pairs `b(27, 17)`, `b(27, 19)` and `b(33, 5)`,
  `b(33, 13)` of the sources name the same knots here.
* The lens space in the name is determined by the knot, and so is `p` when `p ≥ 1`: the left
  trefoil is `b(p, m)` exactly when `p` and `m` are coprime and `L(p, m)` is homeomorphic to
  `L(3, 1)`, that is, for `p ≥ 1`, when `p = 3` and `3` does not divide `m`; it is not
  `b(5, 2)`, nor `b(1, 0)`.
* The second number of the name matters: for a prime `p`, a knot that is `b(p, m)` and also
  `b(p, m')` has `m ≡ ± k² m'` modulo `p` for an integer `k`; so no knot is both `b(5, 1)` and
  `b(5, 2)`.
* For `p > 1` there is a knot `b(p, m)` exactly when `p` is odd and `m` is coprime to `p`.  The
  torus knot `T(p, 2)` is `b(p, 1)`; so `T(5, 2)` is not `b(5, 2)`, and another knot is.
* Outside the range of the sources, `p = 0` with `m = ±1` gives the same knots as `p = 1`: both
  lens spaces are the 3-sphere, and the trefoil has no such name.
* The covering space `L(p, m)` of a two-bridge knot is a closed 3-manifold.
-/

namespace Knot

namespace TwoBridgeSanity

open scoped Manifold
open Metric

/-- Example. The left trefoil is the two-bridge knot `b(3, 1)`: its bridge number is two, and
the lens space `L(3, 1)` is a double covering of the 3-sphere branched along it. -/
theorem isTwoBridge_three_one_leftTrefoil : IsTwoBridge 3 1 leftTrefoil.toSphere := by
  obtain ⟨K₀, hiso, hb, hπ⟩ := TwoBridgeTrefoil.exists_isDoubleBranchedCover_leftTrefoil
  exact ⟨isCoprime_one_right, K₀, Link.isotopic_toSphere_iff.2 hiso, hb, _, hπ⟩

/-- Example. The right trefoil, the mirror image of the left trefoil, is the two-bridge knot
`b(3, 1)` as well: the covering space is taken without orientation. -/
theorem isTwoBridge_three_one_rightTrefoil : IsTwoBridge 3 1 rightTrefoil.toSphere := by
  obtain ⟨K₀, hiso, hb, hπ⟩ := TwoBridgeTrefoil.exists_isDoubleBranchedCover_rightTrefoil
  exact ⟨isCoprime_one_right, K₀, Link.isotopic_toSphere_iff.2 hiso, hb, _, hπ⟩

/-- Value. One name for two knots: the left and the right trefoil are both `b(3, 1)`, and they are
not isotopic in the 3-sphere. -/
theorem isTwoBridge_three_one_trefoils :
    IsTwoBridge 3 1 leftTrefoil.toSphere ∧ IsTwoBridge 3 1 rightTrefoil.toSphere ∧
      ¬ leftTrefoil.toSphere.IsotopicB rightTrefoil.toSphere :=
  ⟨isTwoBridge_three_one_leftTrefoil, isTwoBridge_three_one_rightTrefoil,
    not_isotopic_toSphere_leftTrefoil_rightTrefoil⟩

/-- Example. The torus knot `T(-3, 2)`, the curve `t ↦ (e^{2it}, e^{-3it}) / √2` on the Clifford
torus of the 3-sphere, is the two-bridge knot `b(3, 1)`. -/
theorem isTwoBridge_three_one_torusKnot (h : Int.gcd (-3) 2 = 1) :
    IsTwoBridge 3 1 (torusKnot (-3) 2 h) := by
  obtain ⟨K₀, hK₀, -, hb⟩ := TwoBridgeTrefoil.exists_toSphere_eq_torusKnot h
  refine ⟨isCoprime_one_right, K₀, Link.IsotopicB.of_eq hK₀.symm, hb,
    Manifold3.TrefoilCover.lensTrefoilMap, ?_⟩
  rw [hK₀, TwoBridgeTrefoil.carrier_torusKnot_neg_three_two]
  exact Manifold3.TrefoilCover.isDoubleBranchedCover_lensTrefoilMap

/-- Non-example. The trivial knot is not a two-bridge knot, whatever `p` and `m` are: its bridge
number is one. -/
theorem not_isTwoBridge_unknot (p : ℕ) (m : ℤ) : ¬ IsTwoBridge p m unknot.toSphere := by
  rintro ⟨-, K₀, hK, hb, -⟩
  have h1 : bridgeNumber unknot = bridgeNumber K₀ :=
    bridgeNumber_eq_of_isotopic (Link.isotopic_toSphere_iff.1 hK)
  rw [bridgeNumber_unknot, hb] at h1
  exact absurd h1 (by norm_num)

/-- Property. Being the two-bridge knot `b(p, m)` is invariant under isotopy. -/
theorem isTwoBridge_iff_of_isotopic {p : ℕ} {m : ℤ}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    IsTwoBridge p m K ↔ IsTwoBridge p m K' := by
  constructor
  · rintro ⟨hc, K₀, hK, hb, hπ⟩
    exact ⟨hc, K₀, h.symm.trans hK, hb, hπ⟩
  · rintro ⟨hc, K₀, hK, hb, hπ⟩
    exact ⟨hc, K₀, h.trans hK, hb, hπ⟩

/-- Property. A knot of `ℝ³` whose image in the 3-sphere is a two-bridge knot has bridge number
two, whichever knot of `ℝ³` was used to see that it is one. -/
theorem bridgeNumber_eq_two_of_isTwoBridge {p : ℕ} {m : ℤ}
    {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsTwoBridge p m K₁.toSphere) :
    bridgeNumber K₁ = 2 := by
  obtain ⟨-, K₀, hK, hb, -⟩ := h
  rw [bridgeNumber_eq_of_isotopic (Link.isotopic_toSphere_iff.1 hK), hb]

/-- Property. A two-bridge knot is knotted. -/
theorem not_isotopic_unknot_of_isTwoBridge {p : ℕ} {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    ¬ K.IsotopicB unknot.toSphere := fun hK =>
  not_isTwoBridge_unknot p m ((isTwoBridge_iff_of_isotopic hK).1 h)

/-- Property. The name `b(p, m)` depends on `m` only modulo `p`. -/
theorem isTwoBridge_add_mul {p : ℕ} {m : ℤ} (k : ℤ)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    IsTwoBridge p (m + k * p) K := by
  obtain ⟨hc, K₀, hK, hb, π, hπ⟩ := h
  obtain ⟨e, -⟩ := Manifold3.LensSpace.Sanity.exists_homeomorph_add_mul p m k
  exact ⟨hc.add_mul_right_right k, K₀, hK, hb, π ∘ e.symm, hπ.comp_homeomorph e.symm⟩

/-- Property. The knots `b(p, m)` and `b(p, -m)` carry the same names: the lens spaces `L(p, m)`
and `L(p, -m)` are the same topological space, and the covering space is taken without
orientation. -/
theorem isTwoBridge_neg {p : ℕ} {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    IsTwoBridge p (-m) K := by
  obtain ⟨hc, K₀, hK, hb, π, hπ⟩ := h
  obtain ⟨e, -⟩ := Manifold3.LensSpace.Sanity.exists_homeomorph_neg p m
  exact ⟨hc.neg_right, K₀, hK, hb, π ∘ e.symm, hπ.comp_homeomorph e.symm⟩

/-- Property. The knot `b(p, m)` is also `b(p, m')` when `m m'` is congruent to one modulo
`p`. -/
theorem isTwoBridge_of_mul_modEq_one {p : ℕ} {m m' : ℤ} (hm : m * m' ≡ 1 [ZMOD p])
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    IsTwoBridge p m' K := by
  obtain ⟨-, K₀, hK, hb, π, hπ⟩ := h
  obtain ⟨e, -⟩ := Manifold3.LensSpace.Sanity.exists_homeomorph_of_mul_modEq_one p m m' hm
  obtain ⟨c, hc⟩ := hm.dvd
  exact ⟨⟨c, m, by linarith⟩, K₀, hK, hb, π ∘ e.symm, hπ.comp_homeomorph e.symm⟩

/-- Property. For `p ≥ 1` the number `m` may be taken with `0 ≤ m < p`: the knot `b(p, m)` is
`b(p, m')` for the remainder `m'` of `m` modulo `p`. -/
theorem isTwoBridge_emod {p : ℕ} {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    IsTwoBridge p (m % p) K := by
  have h1 := isTwoBridge_add_mul (-(m / (p : ℤ))) h
  have h2 : m + -(m / (p : ℤ)) * p = m % p := by
    rw [Int.emod_def]
    ring
  rwa [h2] at h1

/-- Property. The normal form of the sources, in which `p` and `m` are odd and `p > m ≥ 1`:
when `p` is odd and does not divide `m`, the two-bridge knot `b(p, m)` is `b(p, m')` for an odd
`m'` with `1 ≤ m' < p`.  Exactly one of `m'` and `p - m'` is odd, so this normal form is
reached for every such knot only because `b(p, m)` and `b(p, -m)` are the same name.  That `p`
is odd is a hypothesis here; `odd_of_isTwoBridge` below proves it for every two-bridge knot
`b(p, m)` with `p ≥ 1`. -/
theorem exists_odd_lt_of_isTwoBridge {p : ℕ} {m : ℤ} (hp : Odd p) (hm : ¬ (p : ℤ) ∣ m)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    ∃ m' : ℤ, Odd m' ∧ 1 ≤ m' ∧ m' < p ∧ IsTwoBridge p m' K := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  have hrp : m % (p : ℤ) < p := Int.emod_lt_of_pos _ hp0
  have hr : m % (p : ℤ) ≠ 0 := fun h0 => hm (Int.dvd_of_emod_eq_zero h0)
  have hpz : Odd (p : ℤ) := by exact_mod_cast hp
  rcases Int.even_or_odd (m % (p : ℤ)) with he | ho
  · refine ⟨p - m % (p : ℤ), hpz.sub_even he, by omega, by omega, ?_⟩
    have h1 := isTwoBridge_add_mul 1 (isTwoBridge_neg (isTwoBridge_emod h))
    have h2 : -(m % (p : ℤ)) + 1 * p = p - m % (p : ℤ) := by ring
    rwa [h2] at h1
  · exact ⟨m % (p : ℤ), ho, by omega, hrp, isTwoBridge_emod h⟩

/-- Property. In the name `b(p, m)` of a two-bridge knot the integers `p` and `m` are coprime, as
in every lens space `L(p, m)` of the sources. -/
theorem isCoprime_of_isTwoBridge {p : ℕ} {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    IsCoprime (p : ℤ) m :=
  h.1

/-- Non-example. No knot is the two-bridge knot `b(9, 3)`, although `9` and `3` are odd and
`9 > 3 ≥ 1`: the two numbers are not coprime. -/
theorem not_isTwoBridge_nine_three (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsTwoBridge 9 3 K := fun h => by
  have h1 := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_of_isTwoBridge h)
  exact absurd h1 (by decide)

/-- Non-example. No knot is the two-bridge knot `b(6, 2)`: the two numbers are not coprime. -/
theorem not_isTwoBridge_six_two (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsTwoBridge 6 2 K := fun h => by
  have h1 := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_of_isTwoBridge h)
  exact absurd h1 (by decide)

/-- Property. In the name of a two-bridge knot the number `p` is odd, when `p ≥ 1`: a lens space
of even order is not a double covering of the 3-sphere branched along a knot. -/
theorem odd_of_isTwoBridge {p : ℕ} (hp : 0 < p) {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    Odd p := by
  obtain ⟨hc, K₀, -, -, π, hπ⟩ := h
  exact Link.odd_of_isDoubleBranchedCover_lensSpace K₀.toSphere hp hc hπ

/-- Property. The normal form of the sources holds for every two-bridge knot `b(p, m)` with
`p ≥ 2`: the number `p` is odd, and the knot is `b(p, m')` for an odd `m'` with
`1 ≤ m' < p`. -/
theorem odd_and_exists_odd_lt_of_isTwoBridge {p : ℕ} (hp : 1 < p) {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    Odd p ∧ ∃ m' : ℤ, Odd m' ∧ 1 ≤ m' ∧ m' < p ∧ IsTwoBridge p m' K := by
  have hodd := odd_of_isTwoBridge (by omega) h
  refine ⟨hodd, exists_odd_lt_of_isTwoBridge hodd (fun hdvd => ?_) h⟩
  have hu : IsUnit (p : ℤ) := (isCoprime_of_isTwoBridge h).isUnit_of_dvd' (dvd_refl _) hdvd
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> omega

/-- Non-example. No knot is the two-bridge knot `b(2, 1)`: the real projective space `L(2, 1)`
is not a double covering of the 3-sphere branched along a knot. -/
theorem not_isTwoBridge_two_one (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsTwoBridge 2 1 K := fun h =>
  absurd (odd_of_isTwoBridge (by norm_num) h) (by decide)

/-- Non-example. No knot is the two-bridge knot `b(4, 1)`: the lens space `L(4, 1)` is not a
double covering of the 3-sphere branched along a knot. -/
theorem not_isTwoBridge_four_one (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsTwoBridge 4 1 K := fun h =>
  absurd (odd_of_isTwoBridge (by norm_num) h) (by decide)

/-- Value. The two-bridge knot `b(5, 2)` is the two-bridge knot `b(5, 3)`, as `2 · 3` is
congruent to one modulo `5`. -/
theorem isTwoBridge_five_two_iff_five_three
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsTwoBridge 5 2 K ↔ IsTwoBridge 5 3 K :=
  ⟨isTwoBridge_of_mul_modEq_one (by decide), isTwoBridge_of_mul_modEq_one (by decide)⟩

/-- Value. The two-bridge knot `b(3, 1)` is the two-bridge knot `b(3, 2)`, as `2` is congruent
to `-1` modulo `3`. -/
theorem isTwoBridge_three_one_iff_three_two
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsTwoBridge 3 1 K ↔ IsTwoBridge 3 2 K := by
  constructor
  · intro h
    have h1 := isTwoBridge_add_mul 1 (isTwoBridge_neg h)
    simpa using h1
  · intro h
    have h1 := isTwoBridge_add_mul 1 (isTwoBridge_neg h)
    simpa using h1

/-- Property. The knot `b(p, m)` is also `b(p, m')` when `m m'` is congruent to `-1` modulo
`p`: in the names that tell a knot from its mirror image these two are mirror images of each
other, and here they are the same name. -/
theorem isTwoBridge_of_mul_modEq_neg_one {p : ℕ} {m m' : ℤ} (hm : m * m' ≡ -1 [ZMOD p])
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    IsTwoBridge p m' K := by
  refine isTwoBridge_of_mul_modEq_one ?_ (isTwoBridge_neg h)
  have h1 := hm.neg
  simpa using h1

/-- Value. The sources list both `b(27, 17)` and `b(27, 19)`.  As `17 · 19` is congruent to `-1`
modulo `27`, these are mirror images of each other, and they name the same knots here. -/
theorem isTwoBridge_twentySeven_seventeen_iff_nineteen
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsTwoBridge 27 17 K ↔ IsTwoBridge 27 19 K :=
  ⟨isTwoBridge_of_mul_modEq_neg_one (by decide), isTwoBridge_of_mul_modEq_neg_one (by decide)⟩

/-- Value. The sources list both `b(33, 5)` and `b(33, 13)`.  As `5 · 13` is congruent to `-1`
modulo `33`, these are mirror images of each other, and they name the same knots here. -/
theorem isTwoBridge_thirtyThree_five_iff_thirteen
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsTwoBridge 33 5 K ↔ IsTwoBridge 33 13 K :=
  ⟨isTwoBridge_of_mul_modEq_neg_one (by decide), isTwoBridge_of_mul_modEq_neg_one (by decide)⟩

/-- Value. The left trefoil is also the two-bridge knot `b(3, 2)`. -/
theorem isTwoBridge_three_two_leftTrefoil : IsTwoBridge 3 2 leftTrefoil.toSphere :=
  isTwoBridge_three_one_iff_three_two.1 isTwoBridge_three_one_leftTrefoil

/-- Value. The left trefoil is also the two-bridge knot `b(3, -1)`. -/
theorem isTwoBridge_three_neg_one_leftTrefoil : IsTwoBridge 3 (-1) leftTrefoil.toSphere :=
  isTwoBridge_neg isTwoBridge_three_one_leftTrefoil

/-- Value. The left trefoil is also the two-bridge knot `b(3, 4)`. -/
theorem isTwoBridge_three_four_leftTrefoil : IsTwoBridge 3 4 leftTrefoil.toSphere := by
  have h := isTwoBridge_add_mul 1 isTwoBridge_three_one_leftTrefoil
  simpa using h

/-- Value. The left trefoil is not isotopic to the trivial knot in the 3-sphere: it is a
two-bridge knot. -/
theorem not_isotopic_leftTrefoil_unknot : ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere :=
  not_isotopic_unknot_of_isTwoBridge isTwoBridge_three_one_leftTrefoil

/-- Property. Outside the range of the sources, `p = 0`: the integers coprime to `0` are `1` and
`-1`, and for these `p = 0` and `p = 1` name the same knots, as the lens spaces `L(0, m)` and
`L(1, m')` are both the 3-sphere. -/
theorem isTwoBridge_zero_iff_one {m m' : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsTwoBridge 0 m K ↔ IsUnit m ∧ IsTwoBridge 1 m' K := by
  have e : Manifold3.LensSpace 0 m ≃ₜ Manifold3.LensSpace 1 m' :=
    (Manifold3.LensSpace.Sanity.isHomeomorph_mk_zero m).homeomorph.symm.trans
      (Manifold3.LensSpace.Sanity.isHomeomorph_mk_one m').homeomorph
  have h1 : IsCoprime ((1 : ℕ) : ℤ) m' := by
    rw [Nat.cast_one]
    exact isCoprime_one_left
  constructor
  · rintro ⟨hc, K₀, hK, hb, π, hπ⟩
    rw [Nat.cast_zero, isCoprime_zero_left] at hc
    exact ⟨hc, h1, K₀, hK, hb, π ∘ e.symm, hπ.comp_homeomorph e.symm⟩
  · rintro ⟨hm, -, K₀, hK, hb, π, hπ⟩
    have h0 : IsCoprime ((0 : ℕ) : ℤ) m := by
      rw [Nat.cast_zero, isCoprime_zero_left]
      exact hm
    exact ⟨h0, K₀, hK, hb, π ∘ e, hπ.comp_homeomorph e⟩

/-- Property. The mirror image of the two-bridge knot `b(p, m)` is again named `b(p, m)`: the
covering map is followed by a reflection of the 3-sphere, and the lens space carries no
orientation that could tell the two coverings apart. -/
theorem isTwoBridge_mirror {p : ℕ} {m : ℤ} {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsTwoBridge p m K₁.toSphere) : IsTwoBridge p m K₁.mirror.toSphere := by
  obtain ⟨hc, K₀, hK, hb, π, hπ⟩ := h
  refine ⟨hc, K₀.mirror, Link.isotopic_toSphere_iff.2 (Link.isotopic_toSphere_iff.1 hK).mirror,
    ?_, sphereReflect ∘ π, ?_⟩
  · rw [bridgeNumber_mirror, hb]
  · rw [← TwoBridgeTrefoil.sphereReflect_image_carrier_toSphere]
    exact hπ.homeomorph_comp sphereReflect

/-- Property. The lens space in the name is determined by the knot: if a knot is `b(p, m)` and
also `b(p', m')`, then the lens spaces `L(p, m)` and `L(p', m')` are homeomorphic, because a
knot has only one double branched covering. -/
theorem nonempty_homeomorph_of_isTwoBridge {p p' : ℕ} {m m' : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K)
    (h' : IsTwoBridge p' m' K) :
    Nonempty (Manifold3.LensSpace p m ≃ₜ Manifold3.LensSpace p' m') := by
  obtain ⟨-, K₀, hK, -, π, hπ⟩ := h
  obtain ⟨-, K₀', hK', -, π', hπ'⟩ := h'
  exact Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic (hK.symm.trans hK') hπ hπ'

/-- Property. The number `p` is determined by the knot, among the names with `p ≥ 1`. -/
theorem eq_of_isTwoBridge {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') {m m' : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K)
    (h' : IsTwoBridge p' m' K) : p = p' :=
  TwoBridgeTrefoil.eq_of_homeomorph_lensSpace hp hp' (isCoprime_of_isTwoBridge h)
    (isCoprime_of_isTwoBridge h') (nonempty_homeomorph_of_isTwoBridge h h')

/-- Property. The second number of the name is constrained by the knot: if a knot is `b(p, m)`
and also `b(p, m')`, with `p` a prime, then `m ≡ k² m'` or `-m ≡ k² m'` modulo `p` for an
integer `k`, because the lens spaces `L(p, m)` and `L(p, m')` are then homeomorphic. -/
theorem exists_int_modEq_of_isTwoBridge {p : ℕ} (hp : p.Prime) {m m' : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K)
    (h' : IsTwoBridge p m' K) :
    ∃ k : ℤ, m ≡ k ^ 2 * m' [ZMOD p] ∨ -m ≡ k ^ 2 * m' [ZMOD p] :=
  (nonempty_homeomorph_of_isTwoBridge h h').elim
    (Manifold3.LensSpace.Sanity.exists_int_modEq_of_homeomorph p hp m m'
      (isCoprime_of_isTwoBridge h) (isCoprime_of_isTwoBridge h'))

/-- Non-example. The second number of the name matters: no knot is both `b(5, 1)` and `b(5, 2)`,
because the lens spaces `L(5, 1)` and `L(5, 2)` are not homeomorphic. -/
theorem not_isTwoBridge_five_two_of_isTwoBridge_five_one
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge 5 1 K) :
    ¬ IsTwoBridge 5 2 K := fun h' =>
  (nonempty_homeomorph_of_isTwoBridge h h').elim
    Manifold3.LensSpace.Sanity.isEmpty_homeomorph_five_one_two.false

/-- Value. For `p > 1` there is a two-bridge knot `b(p, m)` exactly when `p` is odd and `m` is
coprime to `p`. -/
theorem exists_isTwoBridge_iff {p : ℕ} (hp : 1 < p) {m : ℤ} :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsTwoBridge p m K) ↔
      Odd p ∧ IsCoprime (p : ℤ) m := by
  refine ⟨fun ⟨K, hK⟩ => ⟨odd_of_isTwoBridge (by omega) hK, isCoprime_of_isTwoBridge hK⟩,
    fun ⟨hodd, hm⟩ => ?_⟩
  obtain ⟨K, hK, hπ⟩ := ComplementaryLemmas.TwoBridge.exists_bridgeNumber_eq_two hp hodd hm
  exact ⟨K.toSphere, hm, K, .of_eq rfl, hK, hπ⟩

/-- Example. For every odd `p > 1` the torus knot `T(p, 2)` is the two-bridge knot `b(p, 1)`. -/
theorem isTwoBridge_torusKnot {p : ℕ} (hp : 1 < p) (h : Int.gcd p 2 = 1) :
    IsTwoBridge p 1 (torusKnot p 2 h) :=
  ⟨isCoprime_one_right, ComplementaryLemmas.TwoBridge.exists_isotopicB_torusKnot hp h⟩

/-- Non-example. The torus knot `T(5, 2)` is not the two-bridge knot `b(5, 2)`. -/
theorem not_isTwoBridge_five_two_torusKnot (h : Int.gcd (5 : ℕ) 2 = 1) :
    ¬ IsTwoBridge 5 2 (torusKnot (5 : ℕ) 2 h) :=
  not_isTwoBridge_five_two_of_isTwoBridge_five_one (isTwoBridge_torusKnot (by norm_num) h)

/-- Example. There is a two-bridge knot `b(5, 2)` that is not `b(5, 1)`. -/
theorem exists_isTwoBridge_five_two :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsTwoBridge 5 2 K ∧ ¬ IsTwoBridge 5 1 K := by
  obtain ⟨K, hK⟩ := (exists_isTwoBridge_iff (p := 5) (m := 2) (by norm_num)).2
    ⟨by decide, by norm_num⟩
  exact ⟨K, hK, fun h => not_isTwoBridge_five_two_of_isTwoBridge_five_one h hK⟩

/-- Value. The names of the left trefoil: it is `b(p, m)` exactly when `p` and `m` are coprime
and the lens space `L(p, m)` is homeomorphic to `L(3, 1)`. -/
theorem isTwoBridge_leftTrefoil_iff {p : ℕ} {m : ℤ} :
    IsTwoBridge p m leftTrefoil.toSphere ↔
      IsCoprime (p : ℤ) m ∧ Nonempty (Manifold3.LensSpace p m ≃ₜ Manifold3.LensSpace 3 1) := by
  constructor
  · rintro ⟨hc, K₀, hK, -, π, hπ⟩
    exact ⟨hc,
      TwoBridgeTrefoil.nonempty_homeomorph_lensSpace_of_isotopic_leftTrefoil hK.symm hπ⟩
  · rintro ⟨hc, ⟨e⟩⟩
    obtain ⟨K₀, hiso, hb, hπ⟩ := TwoBridgeTrefoil.exists_isDoubleBranchedCover_leftTrefoil
    exact ⟨hc, K₀, Link.isotopic_toSphere_iff.2 hiso, hb, _,
      BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e⟩

/-- Value. Among the names with `p ≥ 1`, the left trefoil is `b(p, m)` exactly when `p = 3` and
`m` is not divisible by `3`. -/
theorem isTwoBridge_leftTrefoil_iff_eq_three {p : ℕ} {m : ℤ} (hp : 0 < p) :
    IsTwoBridge p m leftTrefoil.toSphere ↔ p = 3 ∧ ¬ (3 : ℤ) ∣ m := by
  constructor
  · intro h
    have h3 : p = 3 := eq_of_isTwoBridge hp (by norm_num) h isTwoBridge_three_one_leftTrefoil
    subst h3
    refine ⟨rfl, fun hdvd => ?_⟩
    have hu : IsUnit (3 : ℤ) := by
      have := (isCoprime_of_isTwoBridge h).isUnit_of_dvd' (dvd_refl _) (by simpa using hdvd)
      simpa using this
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> omega
  · rintro ⟨rfl, hdvd⟩
    have h0 : m % 3 ≠ 0 := fun h0 => hdvd (Int.dvd_of_emod_eq_zero h0)
    have key : IsTwoBridge 3 (m % 3) leftTrefoil.toSphere := by
      have h3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases h3 with h | h
      · rw [h]
        exact isTwoBridge_three_one_leftTrefoil
      · rw [h]
        exact isTwoBridge_three_two_leftTrefoil
    have h1 := isTwoBridge_add_mul (m / 3) key
    have h2 : m % 3 + m / 3 * ((3 : ℕ) : ℤ) = m := by
      push_cast
      omega
    rwa [h2] at h1

/-- Non-example. The left trefoil is not the two-bridge knot `b(5, 2)`, the name of the
figure-eight knot. -/
theorem not_isTwoBridge_five_two_leftTrefoil : ¬ IsTwoBridge 5 2 leftTrefoil.toSphere := fun h =>
  absurd ((isTwoBridge_leftTrefoil_iff_eq_three (by norm_num)).1 h).1 (by norm_num)

/-- Non-example. The left trefoil is not the two-bridge knot `b(1, 0)`: the 3-sphere `L(1, 0)`
is not a double covering of the 3-sphere branched along the trefoil. -/
theorem not_isTwoBridge_one_zero_leftTrefoil : ¬ IsTwoBridge 1 0 leftTrefoil.toSphere := fun h =>
  absurd ((isTwoBridge_leftTrefoil_iff_eq_three (by norm_num)).1 h).1 (by norm_num)

/-- Non-example. The left trefoil has no name with `p = 0`. -/
theorem not_isTwoBridge_zero_leftTrefoil (m : ℤ) : ¬ IsTwoBridge 0 m leftTrefoil.toSphere :=
  fun h => not_isTwoBridge_one_zero_leftTrefoil (isTwoBridge_zero_iff_one.1 h).2

/-- Property. The covering space of a two-bridge knot is a closed 3-manifold: the lens space
`L(p, m)` is compact, Hausdorff and locally homeomorphic to `ℝ³`. -/
theorem closedManifold_of_isTwoBridge {p : ℕ} {m : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsTwoBridge p m K) :
    CompactSpace (Manifold3.LensSpace p m) ∧ T2Space (Manifold3.LensSpace p m) ∧
      ∀ y : Manifold3.LensSpace p m,
        ∃ e : OpenPartialHomeomorph (Manifold3.LensSpace p m) (EuclideanSpace ℝ (Fin 3)),
          y ∈ e.source := by
  obtain ⟨-, K₀, -, -, π, hπ⟩ := h
  exact hπ.closedManifold_sphere

end TwoBridgeSanity

end Knot
