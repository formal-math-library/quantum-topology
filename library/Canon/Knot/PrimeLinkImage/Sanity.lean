/-
Tests for prime links as subsets of the 3-sphere.
-/
import Canon.Knot.PrimeLinkImage
import Canon.Knot.PrimeLink.Sanity
import Canon.Knot.ConnectedSum.Sanity
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.Knot.TrefoilKnotted

namespace Knot

namespace PrimeLinkImageSanity

open scoped Manifold
open Metric Link Link.PrimeLinkSanity

variable {n : ℕ}

/-! ### The link behind a prime subset -/

/-- **The parametrization does not matter.**  The image of a link of the 3-sphere is a prime link
exactly when that link is prime: any other link with the same image has as many components and is
the same unoriented link, and primeness of a link does not see orientations or numbering. -/
theorem isPrimeLink_carrier_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsPrimeLink L.carrier ↔ L.IsPrime := by
  constructor
  · rintro ⟨n', L', h, hL'⟩
    obtain rfl := Link.eq_of_carrier_eq L' L h
    exact Link.PrimeLinkSanity.isPrime_congr
      (Link.unorientedEquivalent_of_carrier_eq_sphere L' L h) hL'
  · exact fun h => ⟨n, L, rfl, h⟩

/-- A link of `ℝ³` gives a subset of the 3-sphere through the inverse stereographic projection;
this subset is a prime link exactly when the link, seen in the sphere, is prime. -/
theorem isPrimeLink_image_stereoInv_iff (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsPrimeLink (stereoInv '' l.carrier) ↔ l.toSphere.IsPrime := by
  rw [← Link.carrier_toSphere, isPrimeLink_carrier_iff]

/-- **The two conditions, for a subset presented in `ℝ³`.**  The image in the 3-sphere of a link
`l` of `ℝ³` is a prime link exactly when

* `l` is not a trivial link with one or two components, and
* whenever `l` is a connected sum of two links, one of the two is an unknot.

Trivial links are taken up to renumbering and reversal of components. -/
theorem isPrimeLink_image_stereoInv_iff_forall (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsPrimeLink (stereoInv '' l.carrier) ↔
      ¬(1 ≤ n ∧ n ≤ 2 ∧ l.UnorientedEquivalent (trivialLink n)) ∧
        ∀ (n₁ n₂ : ℕ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
          (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂), L₁.IsConnectedSum L₂ l →
            (n₁ = 1 ∧ L₁.UnorientedEquivalent (trivialLink n₁)) ∨
              (n₂ = 1 ∧ L₂.UnorientedEquivalent (trivialLink n₂)) := by
  rw [isPrimeLink_image_stereoInv_iff, isPrime_toSphere_iff]
  simp only [unorientedEquivalent_trivialLink_iff_unlink]

/-- In a decomposition of a prime link as a connected sum, one of the two summands is an unknot:
this holds for every link of `ℝ³` whose image is the given subset. -/
theorem trivial_of_isPrimeLink_of_isConnectedSum {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsPrimeLink (stereoInv '' l.carrier))
    (hs : L₁.IsConnectedSum L₂ l) :
    (n₁ = 1 ∧ L₁.UnorientedEquivalent (trivialLink n₁)) ∨
      (n₂ = 1 ∧ L₂.UnorientedEquivalent (trivialLink n₂)) :=
  ((isPrimeLink_image_stereoInv_iff_forall l).1 h).2 n₁ n₂ L₁ L₂ hs

/-- Isotopic links of the 3-sphere have images that are prime links together. -/
theorem isPrimeLink_carrier_iff_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    IsPrimeLink L.carrier ↔ IsPrimeLink L'.carrier := by
  rw [isPrimeLink_carrier_iff, isPrimeLink_carrier_iff, isPrime_iff_of_isotopic h]

/-! ### Examples -/

/-- **The trefoil is a prime link.**  The image in the 3-sphere of the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is a prime link. -/
theorem isPrimeLink_leftTrefoil : IsPrimeLink (stereoInv '' Set.range trefoilCurve) := by
  rw [← carrier_leftTrefoil_eq_range, isPrimeLink_image_stereoInv_iff]
  exact (isPrime_toSphere_knot_iff _).2
    ⟨ConnectedSum.Sanity.isPrime_trefoil.1.2, ConnectedSum.Sanity.isPrime_trefoil.1.1⟩

/-- The image in the 3-sphere of the right trefoil is a prime link. -/
theorem isPrimeLink_rightTrefoil : IsPrimeLink (stereoInv '' rightTrefoil.carrier) :=
  (isPrimeLink_image_stereoInv_iff _).2 ((isPrime_toSphere_knot_iff _).2
    ⟨ConnectedSum.Sanity.isPrime_trefoil.2.2, ConnectedSum.Sanity.isPrime_trefoil.2.1⟩)

/-- The empty set is a prime link, by convention: it is the image of the link without
components. -/
theorem isPrimeLink_empty : IsPrimeLink ∅ :=
  ⟨0, (trivialLink 0).toSphere, Link.carrier_eq_empty _, isPrime_empty _⟩

/-! ### Subsets that are not prime links -/

/-- **The unknot is not a prime link**: the great circle `x₂ = x₃ = 0` of the 3-sphere, the image
of the round circle of the plane, is not a prime link. -/
theorem not_isPrimeLink_greatCircle : ¬IsPrimeLink Sphere3.greatCircle := by
  rw [← carrier_unknot_toSphere_eq_greatCircle, isPrimeLink_carrier_iff]
  exact not_isPrime_unknot

/-- **No trivial link with a component is a prime link.**  With one or two components it is
excluded by name; with more it is a connected sum of two trivial links, neither an unknot. -/
theorem not_isPrimeLink_trivialLink (n : ℕ) (hn : 1 ≤ n) :
    ¬IsPrimeLink (stereoInv '' (trivialLink n).carrier) := by
  rw [isPrimeLink_image_stereoInv_iff]
  exact not_isPrime_trivialLink n hn

/-- A point is not a prime link: it is not the image of a link at all. -/
theorem not_isPrimeLink_singleton (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬IsPrimeLink {p} := by
  rintro ⟨n, L, h, -⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Link.carrier_eq_empty] at h
    exact Set.singleton_ne_empty p h.symm
  · have h0 : L ⟨0, hn⟩ 0 = p := by
      have := Link.apply_mem_carrier L ⟨0, hn⟩ 0
      rw [h] at this
      exact this
    have h1 : L ⟨0, hn⟩ Real.pi = p := by
      have := Link.apply_mem_carrier L ⟨0, hn⟩ Real.pi
      rw [h] at this
      exact this
    obtain ⟨-, k, hk⟩ := L.injective (h0.trans h1.symm)
    have hpi := Real.pi_pos
    have hk' : (-1 : ℝ) = k * 2 := by
      have : (0 : ℝ) - Real.pi = (k * 2) * Real.pi := by rw [hk]; ring
      have h2 : ((-1 : ℝ) - k * 2) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact absurd h3 hpi.ne'
    have hk'' : (-1 : ℤ) = k * 2 := by exact_mod_cast hk'
    omega

/-! ### Knots -/

/-- **Prime knots.**  The image in the 3-sphere of a knot of `ℝ³` is a prime link exactly when the
knot is knotted and is not a connected sum of two knotted knots. -/
theorem isPrimeLink_knot_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsPrimeLink (stereoInv '' Set.range (K 0)) ↔ ¬K.IsotopicB unknot ∧ Knot.IsPrime K := by
  have h : K.carrier = Set.range (K 0) := by
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  rw [← h, isPrimeLink_image_stereoInv_iff, isPrime_toSphere_knot_iff]

/-- The image of a connected sum of two knotted knots is not a prime link. -/
theorem not_isPrimeLink_of_isConnectedSum {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hs : Knot.IsConnectedSum K₁ K₂ K) (h₁ : ¬K₁.IsotopicB unknot) (h₂ : ¬K₂.IsotopicB unknot) :
    ¬IsPrimeLink (stereoInv '' K.carrier) := by
  rw [isPrimeLink_image_stereoInv_iff]
  exact not_isPrime_of_isConnectedSum hs (fun h => h₁ (unorientedEquivalent_unknot_iff.1 h))
    fun h => h₂ (unorientedEquivalent_unknot_iff.1 h)

/-- **A sum of two trefoils is not a prime link.**  The two left trefoils have a connected sum,
and the image of every such sum in the 3-sphere is not a prime link. -/
theorem exists_sum_leftTrefoil_not_isPrimeLink :
    (∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, Knot.IsConnectedSum leftTrefoil leftTrefoil K) ∧
      ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, Knot.IsConnectedSum leftTrefoil leftTrefoil K →
        ¬IsPrimeLink (stereoInv '' K.carrier) :=
  ⟨Knot.exists_isConnectedSum leftTrefoil leftTrefoil, fun _ hs =>
    not_isPrimeLink_of_isConnectedSum hs not_isotopic_leftTrefoil_unknot
      not_isotopic_leftTrefoil_unknot⟩

/-! ### Links with several components -/

/-- **A split link with a knotted component is not a prime link.**  There is a link of `ℝ³` with
two components, a left trefoil in the half-space `x ≤ 1` and a circle in the half-space `x ≥ 2`,
whose image in the 3-sphere is not a prime link. -/
theorem exists_split_not_isPrimeLink :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, (L.component 0).IsotopicB leftTrefoil ∧
      (∀ t, (L 0 t) 0 ≤ 1) ∧ (∀ t, 2 ≤ (L 1 t) 0) ∧ ¬IsPrimeLink (stereoInv '' L.carrier) := by
  obtain ⟨L, h0, h1, h2, h⟩ := exists_split_not_isPrime
  exact ⟨L, h0, h1, h2, fun hL => h ((isPrimeLink_image_stereoInv_iff L).1 hL)⟩

end PrimeLinkImageSanity

end Knot
