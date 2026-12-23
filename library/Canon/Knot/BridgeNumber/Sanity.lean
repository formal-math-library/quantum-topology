/-
Tests for the bridge number.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.BridgeNumber.Witnesses.GeneratorBound
import Canon.Knot.ConnectedSum
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.BridgeSum.Cap
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.DividingPlane
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StrictMorse
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.TrefoilBridge

/-!
# Tests for `Knot.bridgeNumber`

* The maxima of the height: the vertical circle has the single maximum `(0, 0, 1)`; the trefoil
  turned by a quarter turn has exactly two; on the plane circle, which is not a Morse knot, every
  point is a maximum; every knot has a maximum, a Morse knot finitely many; reversing the knot
  does not move them.
* Values: the bridge number of the unknot is `1`, that of either trefoil is `2`, and the knots of
  bridge number `1` are exactly the trivial knots; with their coordinates, the vertical circle
  (one maximum, bridge number `1`), the trefoil turned by a quarter turn (two maxima, bridge
  number `2`) and the hump (two maxima, bridge number `1`).
* Properties: the minimum in the definition is attained, so the bridge number is at least `1` and
  is at most the number of maxima of any Morse knot of the isotopy class; it is an isotopy
  invariant, it does not depend on the orientation or the parametrization of the knot, on its
  position, nor on the direction taken for the height, and a knot and its mirror image have the
  same; the number of maxima of one Morse knot is not an invariant, so the minimum over the
  isotopy class is needed; a Morse knot has as many minima as maxima, so minima may be counted
  instead; asking that the critical values be distinct does not change the minimum.
* Bridge position: every knot is isotopic to a Morse knot with as many maxima and minima as its
  bridge number and with all the maxima above all the minima; asking for bridge position does not
  change the minimum.
* Connected sums: the bridge number of a connected sum is at most the sum of the bridge numbers
  of the summands less one, with equality when a summand is trivial and when the summands are
  trefoils: the sums of two trefoils have bridge number `3`, the sums of `m` trefoils `m + 1`, so
  every positive integer is a bridge number.
* The 3-sphere: a knot of the 3-sphere `S³ = ℝ³ ∪ {∞}` has a well-defined bridge number, that of
  any knot of `ℝ³` which represents it.
-/

namespace Knot

namespace BridgeNumberSanity

open scoped Manifold ContDiff

/-! ### The maxima of the height -/

/-- Value. On the vertical circle `(cos t, 0, sin t)`, the plane circle turned by a quarter turn
about the first axis, the height has exactly one maximum, the top point `(0, 0, 1)`. -/
theorem heightMaxima_rotX_unknot :
    heightMaxima (unknot.mapEquiv (rotX (Real.pi / 2))) = {!₂[0, 0, 1]} :=
  _root_.Knot.heightMaxima_rotX_unknot

/-- Value. On the plane circle `(cos t, sin t, 0)`, which is not a Morse knot, the height is
constant and every point is a maximum. -/
theorem heightMaxima_unknot : heightMaxima unknot = Set.range (unknot 0) := by
  ext p
  constructor
  · rintro ⟨t, rfl, -⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl, Filter.Eventually.of_forall fun s => le_refl (0 : ℝ)⟩

/-- Value. The left trefoil turned by a quarter turn about the first axis, on which the height is
`(2 + cos 3t) sin 2t`, has exactly two maxima. -/
theorem encard_heightMaxima_rotX_leftTrefoil :
    (heightMaxima (leftTrefoil.mapEquiv (rotX (Real.pi / 2)))).encard = 2 :=
  TrefoilHeight.encard_heightMaxima_mapEquiv_rotX leftTrefoil_apply_one

/-- The height has a maximum on every knot. -/
theorem heightMaxima_nonempty
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (heightMaxima K).Nonempty :=
  _root_.Knot.heightMaxima_nonempty K

/-- The height has finitely many maxima on a Morse knot. -/
theorem finite_heightMaxima
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    (heightMaxima K).Finite :=
  _root_.Knot.finite_heightMaxima K hK

/-- A knot and its reverse have the same maxima: they are points of the knot, and do not depend
on the orientation. -/
theorem heightMaxima_reverse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    heightMaxima K.reverse = heightMaxima K :=
  _root_.Knot.heightMaxima_reverse K

/-! ### Values -/

/-- Value. The bridge number of the unknot is `1`. -/
theorem bridgeNumber_unknot : bridgeNumber unknot = 1 :=
  _root_.Knot.bridgeNumber_unknot

/-- Value. The bridge number of the left trefoil is `2`. -/
theorem bridgeNumber_leftTrefoil : bridgeNumber leftTrefoil = 2 :=
  _root_.Knot.bridgeNumber_leftTrefoil

/-- Value. The bridge number of the right trefoil is `2`. -/
theorem bridgeNumber_rightTrefoil : bridgeNumber rightTrefoil = 2 :=
  _root_.Knot.bridgeNumber_rightTrefoil

/-- Value. The vertical circle `(cos t, 0, sin t)`, a trivial knot, is a Morse knot on which the
height has the single maximum `(0, 0, 1)`; its bridge number is `1`. -/
theorem exists_verticalCircle_bridgeNumber_eq_one :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, C 0 t = !₂[Real.cos t, 0, Real.sin t]) ∧ unknot.IsotopicB C ∧ C.IsMorse ∧
        heightMaxima C = {!₂[0, 0, 1]} ∧ bridgeNumber C = 1 :=
  ⟨unknot.mapEquiv (rotX (Real.pi / 2)), _root_.Knot.mapEquiv_rotX_unknot_apply,
    unknot.isotopic_mapEquiv_rotX _, _root_.Knot.isMorse_rotX_unknot,
    _root_.Knot.heightMaxima_rotX_unknot,
    (_root_.Knot.bridgeNumber_eq_of_isotopic (unknot.isotopic_mapEquiv_rotX _)).symm.trans
      _root_.Knot.bridgeNumber_unknot⟩

/-- Value. The trefoil turned by a quarter turn,
`((2 + cos 3t) cos 2t, -sin 3t, (2 + cos 3t) sin 2t)`, is a Morse knot on which the height has
exactly two maxima, and its bridge number is `2`: no knot isotopic to it has fewer maxima. -/
theorem exists_trefoil_two_maxima_bridgeNumber_eq_two :
    ∃ T : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, T 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), -Real.sin (3 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t)]) ∧
      leftTrefoil.IsotopicB T ∧ T.IsMorse ∧ (heightMaxima T).encard = 2 ∧ bridgeNumber T = 2 := by
  refine ⟨leftTrefoil.mapEquiv (rotX (Real.pi / 2)), fun t => ?_,
    leftTrefoil.isotopic_mapEquiv_rotX _,
    TrefoilHeight.isMorse_mapEquiv_rotX leftTrefoil_apply_one,
    TrefoilHeight.encard_heightMaxima_mapEquiv_rotX leftTrefoil_apply_one,
    (_root_.Knot.bridgeNumber_eq_of_isotopic (leftTrefoil.isotopic_mapEquiv_rotX _)).symm.trans
      _root_.Knot.bridgeNumber_leftTrefoil⟩
  change rotX (Real.pi / 2) (trefoilCurve t) = _
  rw [rotX_apply]
  ext j
  fin_cases j <;> simp [trefoilCurve]

/-- The knots of bridge number `1` are exactly the trivial knots. -/
theorem bridgeNumber_eq_one_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K = 1 ↔ K.IsotopicB unknot :=
  _root_.Knot.bridgeNumber_eq_one_iff K

/-- The knots of bridge number at least `2` are exactly the non-trivial knots. -/
theorem two_le_bridgeNumber_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    2 ≤ bridgeNumber K ↔ ¬ K.IsotopicB unknot :=
  _root_.Knot.two_le_bridgeNumber_iff K

/-! ### Properties -/

/-- The minimum is attained: every knot is isotopic to a Morse knot whose number of maxima is the
bridge number.  In particular the bridge number is never a default value. -/
theorem exists_isMorse_encard_eq_bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = bridgeNumber K :=
  _root_.Knot.exists_isMorse_encard_eq_bridgeNumber K

/-- The bridge number of a knot is at most the number of maxima of any Morse knot isotopic to
it. -/
theorem bridgeNumber_le_of_isMorse
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hKK' : K.IsotopicB K') (hK' : K'.IsMorse) {n : ℕ} (h : (heightMaxima K').encard = n) :
    bridgeNumber K ≤ n :=
  _root_.Knot.bridgeNumber_le_of_isMorse hKK' hK' h

/-- The bridge number of a knot is at most `n` exactly when the knot is isotopic to a Morse knot
with at most `n` maxima. -/
theorem bridgeNumber_le_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    bridgeNumber K ≤ n ↔
      ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard ≤ n := by
  constructor
  · intro h
    obtain ⟨K', h1, h2, h3⟩ := _root_.Knot.exists_isMorse_encard_eq_bridgeNumber K
    exact ⟨K', h1, h2, h3 ▸ Nat.cast_le.2 h⟩
  · rintro ⟨K', h1, h2, h3⟩
    have hfin := _root_.Knot.finite_heightMaxima K' h2
    have h4 := _root_.Knot.bridgeNumber_le_of_isMorse h1 h2 hfin.encard_eq_coe_toFinset_card
    rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at h3
    exact h4.trans h3

/-- The bridge number of a knot is at least `1`. -/
theorem one_le_bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    1 ≤ bridgeNumber K :=
  _root_.Knot.one_le_bridgeNumber K

/-- The bridge number is an isotopy invariant. -/
theorem bridgeNumber_eq_of_isotopic
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : bridgeNumber K = bridgeNumber K' :=
  _root_.Knot.bridgeNumber_eq_of_isotopic h

/-- The bridge number does not depend on the orientation: a knot and its reverse have the same
bridge number. -/
theorem bridgeNumber_reverse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K.reverse = bridgeNumber K :=
  _root_.Knot.bridgeNumber_reverse K

/-- The bridge number does not depend on the parametrization: changing the parameter of a knot by
the lift `φ` of an orientation-preserving diffeomorphism of the circle does not change it. -/
theorem bridgeNumber_reparam
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (φ : Fin 1 → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    bridgeNumber (K.reparam φ hφ hpos hper) = bridgeNumber K :=
  (_root_.Knot.bridgeNumber_eq_of_isotopic (K.isotopic_reparam φ hφ hpos hper)).symm

/-- Translating a knot does not change its bridge number. -/
theorem bridgeNumber_translate
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) : bridgeNumber (K.translate v) = bridgeNumber K :=
  _root_.Knot.bridgeNumber_eq_of_isotopic (K.translate_isotopic v)

/-- Turning a knot about the first axis by any angle, which for a quarter turn makes its former
second coordinate the height, does not change the bridge number. -/
theorem bridgeNumber_mapEquiv_rotX
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (θ : ℝ) :
    bridgeNumber (K.mapEquiv (rotX θ)) = bridgeNumber K :=
  _root_.Knot.bridgeNumber_mapEquiv_rotX K θ

/-- The choice of the third coordinate as the height is harmless: for every unit vector `v` of
`ℝ³`, the bridge number is the least number of local maxima of the function `⟪v, ·⟫` on a knot of
the isotopy class on which this function has only non-degenerate critical points. -/
theorem bridgeNumber_eq_sInf_direction
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧
        (∀ t, deriv (fun s => inner ℝ v (K' 0 s)) t = 0 →
          deriv (deriv fun s => inner ℝ v (K' 0 s)) t ≠ 0) ∧
        {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t}.encard = n} :=
  _root_.Knot.bridgeNumber_eq_sInf_direction K v hv

/-- The bridge number is the least number of local maxima of the projection of a knot onto a
straight line, over all directions `v` of the line and all knots of the isotopy class on which the
projection `⟪v, ·⟫` has only non-degenerate critical points. -/
theorem bridgeNumber_eq_sInf_all_directions
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
        ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' ∧
          (∀ t, deriv (fun s => inner ℝ v (K' 0 s)) t = 0 →
            deriv (deriv fun s => inner ℝ v (K' 0 s)) t ≠ 0) ∧
          {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t}.encard = n} := by
  have hdir := _root_.Knot.bridgeNumber_eq_sInf_direction K
  have hpos := _root_.Knot.one_le_bridgeNumber K
  have hne : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧
        (∀ t, deriv (fun s => inner ℝ v (K' 0 s)) t = 0 →
          deriv (deriv fun s => inner ℝ v (K' 0 s)) t ≠ 0) ∧
        {p | ∃ t, K' 0 t = p ∧
          IsLocalMax (fun s => inner ℝ v (K' 0 s)) t}.encard = n}.Nonempty := by
    intro v hv
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h := hdir v hv
    rw [hempty, Nat.sInf_empty] at h
    omega
  have hv₀ : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ = 1 := by simp
  apply le_antisymm
  · apply le_csInf
    · obtain ⟨n, hn⟩ := hne _ hv₀
      exact ⟨n, _, hv₀, hn⟩
    · rintro n ⟨v, hv, hn⟩
      rw [hdir v hv]
      exact Nat.sInf_le hn
  · rw [hdir _ hv₀]
    have hmem := Nat.sInf_mem (hne _ hv₀)
    exact Nat.sInf_le ⟨_, hv₀, hmem⟩

/-- Asking in addition that no two critical points be at the same height does not change the
minimum: the bridge number is also the least number of maxima of the height on the Morse knots of
the isotopy class on which two critical parameters at the same height are parameters of one point
of the knot. -/
theorem bridgeNumber_eq_sInf_strict
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse ∧
        (∀ s t, deriv (K'.height 0) s = 0 → deriv (K'.height 0) t = 0 →
          K'.height 0 s = K'.height 0 t → K' 0 s = K' 0 t) ∧
        (heightMaxima K').encard = n} :=
  _root_.Knot.bridgeNumber_eq_sInf_distinct_critical_values K

/-- The number of maxima of a single Morse knot is not an invariant, so the minimum over the
isotopy class is needed: the hump `(cos t, 0, sin t + cos² t - 1/2)` is a Morse knot with exactly
two maxima and bridge number `1`. -/
theorem exists_isMorse_two_maxima_bridgeNumber_one :
    ∃ H : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, H 0 t = !₂[Real.cos t, 0, Real.sin t + Real.cos t ^ 2 - 1 / 2]) ∧
        H.IsMorse ∧ (heightMaxima H).encard = 2 ∧ bridgeNumber H = 1 := by
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_hump
  refine ⟨H, h1, fun i t => ?_, h4,
    (_root_.Knot.bridgeNumber_eq_of_isotopic h2).symm.trans _root_.Knot.bridgeNumber_unknot⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact h3 t

/-- On a Morse knot the height has as many minima as maxima: a Morse knot with `n` maxima has
`n` maxima and `n` minima. -/
theorem encard_heightMinima_eq
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    {p | ∃ t, K 0 t = p ∧ IsLocalMin (K.height 0) t}.encard = (heightMaxima K).encard :=
  _root_.Knot.encard_heightMinima_eq hK

/-- On a Morse knot the height has twice as many critical points as maxima: the critical
parameters in a period are twice as many as the maxima. -/
theorem encard_critical_eq_two_mul_encard_heightMaxima
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (K.height 0) t = 0}.encard =
      2 * (heightMaxima K).encard :=
  _root_.Knot.encard_critical_eq_two_mul_encard_heightMaxima hK

/-- Bridge position.  Every knot is isotopic to a Morse knot in bridge position with as many
maxima and as many minima as its bridge number: a horizontal plane, at the height `c`, has all the
maxima of the height above it and all the minima below it. -/
theorem exists_isotopic_bridgePosition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = bridgeNumber K ∧
      {p | ∃ t, K' 0 t = p ∧ IsLocalMin (K'.height 0) t}.encard = bridgeNumber K ∧
      ∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
        ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c :=
  _root_.Knot.exists_isotopic_bridgePosition K

/-- The maxima of a Morse knot can be raised above its minima: every Morse knot is isotopic to a
Morse knot in bridge position with the same number of maxima. -/
theorem exists_isotopic_bridgePosition_of_isMorse
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = (heightMaxima K).encard ∧
      ∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
        ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c :=
  hK.exists_isotopic_bridgePosition

/-- So the bridge number does not depend on whether the knots are required to be in bridge
position: it is also the least number of maxima of the height on the Morse knots of the isotopy
class that are in bridge position. -/
theorem bridgeNumber_eq_sInf_bridgePosition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse ∧
        (∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
          ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c) ∧
        (heightMaxima K').encard = n} :=
  _root_.Knot.bridgeNumber_eq_sInf_bridgePosition K

/-- The bridge number is also the least number of minima of the height on a Morse knot of the
isotopy class. -/
theorem bridgeNumber_eq_sInf_minima
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse ∧
          {p | ∃ t, K' 0 t = p ∧ IsLocalMin (K'.height 0) t}.encard = n} := by
  unfold bridgeNumber
  congr 1
  ext n
  constructor
  · rintro ⟨K', h1, h2, h3⟩
    exact ⟨K', h1, h2, (_root_.Knot.encard_heightMinima_eq h2).trans h3⟩
  · rintro ⟨K', h1, h2, h3⟩
    exact ⟨K', h1, h2, (_root_.Knot.encard_heightMinima_eq h2).symm.trans h3⟩

/-- A knot and its mirror image have the same bridge number. -/
theorem bridgeNumber_mirror
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K.mirror = bridgeNumber K :=
  _root_.Knot.bridgeNumber_mirror K

/-! ### Connected sums -/

/-- The bridge number of a connected sum is at most the sum of the bridge numbers of the summands
less one: if `K` is a connected sum of `K₁` and `K₂`, then `b(K) + 1 ≤ b(K₁) + b(K₂)`.  This is
one of the two inequalities in Schubert's formula `b(K₁ # K₂) = b(K₁) + b(K₂) - 1`. -/
theorem bridgeNumber_add_one_le_of_isConnectedSum
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) : bridgeNumber K + 1 ≤ bridgeNumber K₁ + bridgeNumber K₂ :=
  _root_.Knot.bridgeNumber_add_one_le_of_isConnectedSum h

/-- Schubert's formula holds when a summand is trivial: if `K` is a connected sum of `K₁` and the
unknot, then `b(K) + 1 = b(K₁) + b(unknot)`, since `K` is isotopic to `K₁` and the bridge number
of the unknot is `1`. -/
theorem bridgeNumber_add_one_eq_of_isConnectedSum_unknot
    {K₁ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ unknot K) :
    bridgeNumber K + 1 = bridgeNumber K₁ + bridgeNumber unknot := by
  rw [_root_.Knot.bridgeNumber_unknot,
    _root_.Knot.bridgeNumber_eq_of_isotopic (isConnectedSum_unknot_right_iff.1 h)]

/-- Schubert's formula holds for the sums of two trefoils.  Let each of `T₁` and `T₂` be the left
or the right trefoil.  They have a connected sum (a granny knot or a square knot), and each of
their connected sums has bridge number `3 = 2 + 2 - 1`.  The upper bound is the inequality above;
the lower bound comes from the homomorphisms of the knot group to the symmetric group on three
letters, of which a knot of bridge number `b` has at most `3 ^ b + 3`. -/
theorem bridgeNumber_of_isConnectedSum_trefoils
    {T₁ T₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : T₁ = leftTrefoil ∨ T₁ = rightTrefoil) (h₂ : T₂ = leftTrefoil ∨ T₂ = rightTrefoil) :
    (∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum T₁ T₂ K) ∧
    ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum T₁ T₂ K →
        bridgeNumber K = 3 ∧ bridgeNumber K + 1 = bridgeNumber T₁ + bridgeNumber T₂ := by
  refine ⟨exists_isConnectedSum T₁ T₂, fun K h => ?_⟩
  have h3 : bridgeNumber K = 3 := h.bridgeNumber_of_trefoils h₁ h₂
  have e₁ : bridgeNumber T₁ = 2 := by
    rcases h₁ with rfl | rfl
    · exact _root_.Knot.bridgeNumber_leftTrefoil
    · exact _root_.Knot.bridgeNumber_rightTrefoil
  have e₂ : bridgeNumber T₂ = 2 := by
    rcases h₂ with rfl | rfl
    · exact _root_.Knot.bridgeNumber_leftTrefoil
    · exact _root_.Knot.bridgeNumber_rightTrefoil
  exact ⟨h3, by rw [h3, e₁, e₂]⟩

/-- Schubert's formula holds for the sums of any number of trefoils: a connected sum of `m`
knots, each of them the left or the right trefoil, has bridge number `m + 1 = 2 m - (m - 1)`. -/
theorem bridgeNumber_of_isIteratedConnectedSum_trefoils
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsIteratedConnectedSum Ps K) (hT : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil) :
    bridgeNumber K = Ps.length + 1 :=
  h.bridgeNumber_of_trefoils hT

/-- Every positive integer is the bridge number of a knot: the `n` left trefoils have a
connected sum, of bridge number `n + 1`. -/
theorem exists_bridgeNumber_eq (n : ℕ) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsIteratedConnectedSum (List.replicate n leftTrefoil) K ∧ bridgeNumber K = n + 1 :=
  _root_.Knot.exists_bridgeNumber_eq n

/-! ### Knots of the 3-sphere -/

/-- The bridge number of a knot of the 3-sphere `S³ = ℝ³ ∪ {∞}` is well defined: every knot `L`
of the 3-sphere is isotopic to the image of a knot of `ℝ³`, and all knots of `ℝ³` whose image is
isotopic to `L` have the same bridge number. -/
theorem existsUnique_bridgeNumber_toSphere
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! b : ℕ, ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB K.toSphere ∧ bridgeNumber K = b := by
  obtain ⟨K, hK⟩ := L.exists_isotopic_toSphere
  refine ⟨bridgeNumber K, ⟨K, hK, rfl⟩, ?_⟩
  rintro b ⟨K', hK', rfl⟩
  exact _root_.Knot.bridgeNumber_eq_of_isotopic (Link.isotopic_of_isotopic_toSphere_both hK' hK)

/-- Two knots of `ℝ³` that are isotopic in the 3-sphere have the same bridge number. -/
theorem bridgeNumber_eq_of_isotopic_toSphere
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.toSphere.IsotopicB K'.toSphere) : bridgeNumber K = bridgeNumber K' :=
  _root_.Knot.bridgeNumber_eq_of_isotopic (Link.isotopic_toSphere_iff.1 h)

end BridgeNumberSanity

end Knot
