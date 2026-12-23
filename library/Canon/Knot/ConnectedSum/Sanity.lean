/-
Tests for `Canon.Knot.ConnectedSum`: sum position, connected sums of knots, prime knots, and
connected sums of lists of knots.
-/
import Canon.Knot.ConnectedSum
import Canon.Knot.ConnectedSum.Witnesses.AlexanderPolynomial
import Canon.Knot.ConnectedSum.Witnesses.CircleGraphs
import Canon.Knot.ConnectedSum.Witnesses.TrefoilSums
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.BridgeSum.Cap
import Canon.Lemmas.Knot.PrimeGenus
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.TrefoilKnotted

namespace Knot

namespace ConnectedSum

namespace Sanity

open scoped Manifold ContDiff
open CircleGraph

/-! ### Sum position

The curves `flat`, `leftBump`, `rightBump`, `twoBumps`, `wideLeftBump` are the unit circle of the
plane `z = 0` with a bump in the third coordinate over no part of it, over `x < -1/2`, over
`x > 1/2`, over both, and over all of `x < 0`.  They are curves of knots, and these knots are
trivial. -/

/-- Knots that are graphs over the unit circle, `t ↦ (cos t, sin t, h (cos t))` with `h` smooth,
are trivial, and any three of them form a connected sum, whatever their positions. -/
theorem isConnectedSum_of_circleGraph
    (k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {h₁ h₂ h : ℝ → ℝ} (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂) (hh : ContDiff ℝ ∞ h)
    (e₁ : ∀ t, k₁ 0 t = !₂[Real.cos t, Real.sin t, h₁ (Real.cos t)])
    (e₂ : ∀ t, k₂ 0 t = !₂[Real.cos t, Real.sin t, h₂ (Real.cos t)])
    (e : ∀ t, k 0 t = !₂[Real.cos t, Real.sin t, h (Real.cos t)]) :
    k.IsotopicB unknot ∧ IsConnectedSum k₁ k₂ k := by
  have key : ∀ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h),
      (∀ t, k 0 t = !₂[Real.cos t, Real.sin t, h (Real.cos t)]) → k.IsotopicB unknot := by
    intro k h hh e
    have hk : k = knot h hh := by
      ext i t
      rw [Subsingleton.elim i 0, e t]
      rfl
    rw [hk]
    exact isotopic_unknot hh
  exact ⟨key k hh e, (IsConnectedSum.of_isSumPosition (k₁ := unknot) (k₂ := unknot) (k := unknot)
    isSumPosition_flat).congr (key k₁ hh₁ e₁).symm (key k₂ hh₂ e₂).symm (key k hh e).symm⟩

/-- The flat circle is in sum position with itself, twice: the trivial knot is a connected sum of
two trivial knots. -/
theorem isSumPosition_flat_flat_flat :
    IsSumPosition flat flat flat ∧ IsConnectedSum unknot unknot unknot :=
  ⟨isSumPosition_flat, IsConnectedSum.of_isSumPosition (k₁ := unknot) (k₂ := unknot)
    (k := unknot) isSumPosition_flat⟩

/-- The circle with a bump on the left and the circle with a bump on the right are in sum
position with the circle that has both bumps, and these three curves are the curves of knots that
form a connected sum. -/
theorem isSumPosition_leftBump_rightBump_twoBumps :
    IsSumPosition leftBump rightBump twoBumps ∧
      ∃ k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k₁ 0 = leftBump ∧ k₂ 0 = rightBump ∧ k 0 = twoBumps ∧ IsConnectedSum k₁ k₂ k :=
  ⟨isSumPosition_twoBumps, knot leftHeight contDiff_leftHeight,
    knot rightHeight contDiff_rightHeight,
    knot (fun x => leftHeight x + rightHeight x) (contDiff_leftHeight.add contDiff_rightHeight),
    rfl, rfl, rfl, IsConnectedSum.of_isSumPosition isSumPosition_twoBumps⟩

/-- A bump on the left belongs to the first summand and a bump on the right to the second: each
of the two bumped circles is in sum position with the flat circle on the other side.  So the knot
of the circle with a bump on the left is a connected sum of itself and the trivial knot. -/
theorem isSumPosition_leftBump_flat_leftBump :
    IsSumPosition leftBump flat leftBump ∧ IsSumPosition flat rightBump rightBump ∧
      ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k 0 = leftBump ∧ IsConnectedSum k unknot k :=
  ⟨isSumPosition_leftBump, isSumPosition_rightBump, knot leftHeight contDiff_leftHeight, rfl,
    IsConnectedSum.of_isSumPosition (k₂ := unknot) isSumPosition_leftBump⟩

/-- The first summand has to run along the right half of the circle: the circle with a bump on
the right is not in sum position as a first summand with two flat circles, although it is the
curve of a knot that forms a connected sum with two trivial knots. -/
theorem not_isSumPosition_rightBump_flat_flat :
    ¬IsSumPosition rightBump flat flat ∧
      ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k 0 = rightBump ∧ IsConnectedSum k unknot unknot :=
  ⟨not_isSumPosition_rightBump_left flat flat, knot rightHeight contDiff_rightHeight, rfl,
    (isConnectedSum_of_circleGraph _ unknot unknot contDiff_rightHeight
      (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ))) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)).2⟩

/-- The second summand has to run along the left half of the circle: the circle with a bump on
the left is not in sum position as a second summand with two flat circles. -/
theorem not_isSumPosition_flat_leftBump_flat :
    ¬IsSumPosition flat leftBump flat ∧
      ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k 0 = leftBump ∧ IsConnectedSum unknot k unknot :=
  ⟨not_isSumPosition_leftBump_right flat flat, knot leftHeight contDiff_leftHeight, rfl,
    (isConnectedSum_of_circleGraph unknot _ unknot (contDiff_const (c := (0 : ℝ)))
      contDiff_leftHeight (contDiff_const (c := (0 : ℝ))) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)).2⟩

/-- The sum has to follow the first summand on the left of the plane `x = 0`: the flat circle is
not the sum, in sum position, of the circle with a bump on the left and the flat circle. -/
theorem not_isSumPosition_leftBump_flat_flat' :
    ¬IsSumPosition leftBump flat flat ∧
      ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k 0 = leftBump ∧ IsConnectedSum k unknot unknot :=
  ⟨not_isSumPosition_leftBump_flat_flat, knot leftHeight contDiff_leftHeight, rfl,
    (isConnectedSum_of_circleGraph _ unknot unknot contDiff_leftHeight
      (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ))) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)).2⟩

/-- The sum has to follow the second summand on the right of the plane `x = 0`: the circle with a
bump on the left is not the sum, in sum position, of itself and the circle with a bump on the
right. -/
theorem not_isSumPosition_leftBump_rightBump_leftBump' :
    ¬IsSumPosition leftBump rightBump leftBump ∧
      ∃ k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k₁ 0 = leftBump ∧ k₂ 0 = rightBump ∧ IsConnectedSum k₁ k₂ k₁ :=
  ⟨not_isSumPosition_leftBump_rightBump_leftBump, knot leftHeight contDiff_leftHeight,
    knot rightHeight contDiff_rightHeight, rfl, rfl,
    (isConnectedSum_of_circleGraph _ _ _ contDiff_leftHeight contDiff_rightHeight
      contDiff_leftHeight (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2⟩

/-- A summand has to follow the circle a little beyond its half: the circle with a bump over all
of `x < 0`, which dies out exactly at the plane `x = 0`, is not a first summand in sum position,
whatever the other two curves are, although it is the curve of a trivial knot. -/
theorem not_isSumPosition_wideLeftBump (k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬IsSumPosition wideLeftBump k₂ k ∧
      ∃ k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k₁ 0 = wideLeftBump ∧ IsConnectedSum k₁ unknot unknot :=
  have hw : ContDiff ℝ ∞ fun x : ℝ => expNegInvGlue (-x) := expNegInvGlue.contDiff.comp contDiff_neg
  ⟨fun h => not_isRightCapped_wideLeftBump h.1, knot _ hw, rfl,
    (isConnectedSum_of_circleGraph _ unknot unknot hw (contDiff_const (c := (0 : ℝ)))
      (contDiff_const (c := (0 : ℝ))) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2⟩

/-- Away from its half of the circle a summand has to stay on its own side of the plane `x = 0`:
the circle pushed to the right near the point `(-1, 0, 0)` until it crosses this plane, which
still runs along the unit circle where `cos t > -1/2`, is not a first summand in sum position,
whatever the other two curves are. -/
theorem not_isSumPosition_overshoot (k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∀ t, -(1 / 2) < Real.cos t → overshoot t = !₂[Real.cos t, Real.sin t, 0]) ∧
      ¬IsSumPosition overshoot k₂ k ∧ IsConnectedSum unknot unknot unknot :=
  ⟨fun _ ht => overshoot_eq_circle ht, fun h => not_isRightCapped_overshoot h.1,
    isSumPosition_flat_flat_flat.2⟩

/-- Knots in sum position form a connected sum.  There the sum meets the plane `x = 0` exactly at
the parameters where the unit circle does, and its image is made of the part of the first summand
on the left of this plane and the part of the second summand on its right. -/
theorem isConnectedSum_of_isSumPosition
    (k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    IsConnectedSum k₁ k₂ k ∧ (∀ t, (k 0 t) 0 = 0 ↔ Real.cos t = 0) ∧
      Set.range (k 0) =
        Set.range (k₁ 0) ∩ {p | p 0 ≤ 0} ∪ Set.range (k₂ 0) ∩ {p | 0 ≤ p 0} :=
  ⟨IsConnectedSum.of_isSumPosition h, h.apply_zero_eq_zero_iff, h.range_eq⟩

/-- In a sum position each summand runs along its half of the unit circle, and the sum passes
through the points `(0, 1, 0)` and `(0, -1, 0)` at the parameters `π / 2` and `-π / 2`. -/
theorem eq_circle_of_isSumPosition
    (k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    IsConnectedSum k₁ k₂ k ∧ (∀ t, 0 ≤ Real.cos t → k₁ 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, Real.cos t ≤ 0 → k₂ 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      k 0 (Real.pi / 2) = !₂[0, 1, 0] ∧ k 0 (-(Real.pi / 2)) = !₂[0, -1, 0] := by
  refine ⟨IsConnectedSum.of_isSumPosition h, fun t ht => h.1.eq_circle ht,
    fun t ht => h.2.1.eq_circle ht, ?_, ?_⟩
  · rw [h.eq_circle (Real.cos_pi_div_two), Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rw [h.eq_circle (by rw [Real.cos_neg, Real.cos_pi_div_two]), Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

/-! ### Connected sums -/

section Sum

variable {K₁ K₂ K₃ K K₁' K₂' K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The trivial knot is a unit for the connected sum, on either side, for every knot. -/
theorem isConnectedSum_unit (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsConnectedSum K unknot K ∧ IsConnectedSum unknot K K :=
  ⟨isConnectedSum_unknot_right K, isConnectedSum_unknot_left K⟩

/-- The left trefoil is a connected sum of itself and the trivial knot. -/
theorem isConnectedSum_leftTrefoil_unknot : IsConnectedSum leftTrefoil unknot leftTrefoil :=
  isConnectedSum_unknot_right leftTrefoil

/-- Any two knots have a connected sum. -/
theorem exists_sum (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ K :=
  exists_isConnectedSum K₁ K₂

/-- The relation only depends on the isotopy classes of the three knots. -/
theorem isConnectedSum_iff_of_isotopic (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂')
    (h : K.IsotopicB K') : IsConnectedSum K₁ K₂ K ↔ IsConnectedSum K₁' K₂' K' :=
  isConnectedSum_congr h₁ h₂ h

/-- The connected sum is commutative. -/
theorem isConnectedSum_comm_iff : IsConnectedSum K₁ K₂ K ↔ IsConnectedSum K₂ K₁ K :=
  isConnectedSum_comm

/-- The connected sum is associative: the knots that are a sum of `K₃` and some sum of `K₁` and
`K₂` are the knots that are a sum of `K₁` and some sum of `K₂` and `K₃`. -/
theorem isConnectedSum_assoc_iff :
    (∃ A, IsConnectedSum K₁ K₂ A ∧ IsConnectedSum A K₃ K) ↔
      ∃ B, IsConnectedSum K₂ K₃ B ∧ IsConnectedSum K₁ B K :=
  ⟨fun ⟨_, h₁, h₂⟩ => h₁.assoc h₂, fun ⟨_, h₁, h₂⟩ => h₁.assoc_symm h₂⟩

/-- The reverse of a connected sum is a connected sum of the reversed knots, and conversely. -/
theorem isConnectedSum_reverse :
    IsConnectedSum K₁.reverse K₂.reverse K.reverse ↔ IsConnectedSum K₁ K₂ K :=
  isConnectedSum_reverse_iff

/-- The mirror image of a connected sum is a connected sum of the mirror images, and
conversely. -/
theorem isConnectedSum_mirror :
    IsConnectedSum K₁.mirror K₂.mirror K.mirror ↔ IsConnectedSum K₁ K₂ K :=
  isConnectedSum_mirror_iff

/-- The connected sum is unique up to isotopy: connected sums of isotopic summands are
isotopic. -/
theorem isotopic_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) (h' : IsConnectedSum K₁' K₂' K')
    (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') : K.IsotopicB K' :=
  h.isotopic_of_isotopic h' h₁ h₂

/-- The connected sums of two knots are the knots of one isotopy class. -/
theorem isConnectedSum_iff_isotopic (h : IsConnectedSum K₁ K₂ K) :
    IsConnectedSum K₁ K₂ K' ↔ K.IsotopicB K' :=
  h.iff_isotopic

/-- The connected sums of a knot and the trivial knot, in either order, are exactly the knots
isotopic to that knot. -/
theorem isConnectedSum_unknot_iff :
    (IsConnectedSum K unknot K' ↔ K.IsotopicB K') ∧ (IsConnectedSum unknot K K' ↔ K.IsotopicB K') :=
  ⟨isConnectedSum_unknot_right_iff, isConnectedSum_unknot_left_iff⟩

/-- The left trefoil is not a connected sum of two trivial knots. -/
theorem not_isConnectedSum_leftTrefoil : ¬IsConnectedSum unknot unknot leftTrefoil :=
  not_isConnectedSum_unknot_unknot_leftTrefoil

/-- A summand keeps its knot group: if the fundamental group of the complement of a connected sum
is commutative at every base point, then so are the fundamental groups of the complements of the
two summands. -/
theorem mul_comm_fundamentalGroup_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K)
    (hK : ∀ (x : ↥(Set.range (K 0))ᶜ) (p q : FundamentalGroup ↥(Set.range (K 0))ᶜ x),
      p * q = q * p) :
    (∀ (x : ↥(Set.range (K₁ 0))ᶜ) (p q : FundamentalGroup ↥(Set.range (K₁ 0))ᶜ x),
        p * q = q * p) ∧
      ∀ (x : ↥(Set.range (K₂ 0))ᶜ) (p q : FundamentalGroup ↥(Set.range (K₂ 0))ᶜ x),
        p * q = q * p :=
  ⟨h.mul_comm_fundamentalGroup_compl_range_left hK,
    h.mul_comm_fundamentalGroup_compl_range_right hK⟩

/-- If the trivial knot is a connected sum of two knots, the fundamental groups of the complements
of both are commutative at every base point. -/
theorem mul_comm_fundamentalGroup_of_isConnectedSum_unknot (h : IsConnectedSum K₁ K₂ unknot) :
    (∀ (x : ↥(Set.range (K₁ 0))ᶜ) (p q : FundamentalGroup ↥(Set.range (K₁ 0))ᶜ x),
        p * q = q * p) ∧
      ∀ (x : ↥(Set.range (K₂ 0))ᶜ) (p q : FundamentalGroup ↥(Set.range (K₂ 0))ᶜ x),
        p * q = q * p :=
  h.mul_comm_fundamentalGroup_compl_range_of_unknot

/-- A connected sum of the left trefoil and any knot is knotted. -/
theorem not_isotopic_unknot_of_isConnectedSum_leftTrefoil
    (h : IsConnectedSum leftTrefoil K₂ K) : ¬K.IsotopicB unknot :=
  h.not_isotopic_unknot_of_leftTrefoil

/-- The left trefoil has no inverse: the trivial knot is not a connected sum of the left trefoil
and another knot, in either order. -/
theorem not_isConnectedSum_leftTrefoil_unknot
    (K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬IsConnectedSum leftTrefoil K₂ unknot ∧ ¬IsConnectedSum K₂ leftTrefoil unknot :=
  _root_.Knot.not_isConnectedSum_leftTrefoil_unknot K₂

/-- The genus is additive under connected sum: if `K` is a connected sum of `K₁` and `K₂`, then
`g(K) = g(K₁) + g(K₂)`. -/
theorem genus_eq_add (h : IsConnectedSum K₁ K₂ K) : genus K = genus K₁ + genus K₂ :=
  genus_eq_add_of_isConnectedSum h

/-- The Alexander polynomial is multiplicative under connected sum.  If `Δ₁` and `Δ₂` are
Alexander polynomials of `K₁` and `K₂`, then `Δ₁ Δ₂` is an Alexander polynomial of every
connected sum of `K₁` and `K₂`, and the Alexander polynomials of the sum are the Laurent
polynomials `± T ^ n Δ₁ Δ₂`.  The Alexander polynomials of a knot of `ℝ³` are those of the
complement of its image in the 3-sphere. -/
theorem isAlexanderPolynomial_mul (h : IsConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : LaurentPolynomial ℤ}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.toSphere.complement Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.toSphere.complement Δ₂) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement (Δ₁ * Δ₂) ∧
      ∀ Δ, Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ↔ Associated Δ (Δ₁ * Δ₂) :=
  ⟨h.isAlexanderPolynomial_mul h₁ h₂, h.isAlexanderPolynomial_iff h₁ h₂⟩

/-- The trefoils have the Alexander polynomial `T² - T + 1`, and a connected sum of two trefoils,
each of them left-handed or right-handed, has the Alexander polynomial `(T² - T + 1)²`: its
Alexander polynomials are the Laurent polynomials `± T ^ n (T² - T + 1)²`. -/
theorem isAlexanderPolynomial_of_trefoils (h : IsConnectedSum K₁ K₂ K)
    (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil) (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil)
    (Δ : LaurentPolynomial ℤ) :
    Alexander.IsAlexanderPolynomial ↥K₁.toSphere.complement
        (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1) ∧
      (Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ↔
        Associated Δ ((LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1) ^ 2)) :=
  ⟨isAlexanderPolynomial_of_eq_trefoil h₁, h.isAlexanderPolynomial_of_trefoils h₁ h₂ Δ⟩

/-- The bridge number is subadditive under connected sum, with a defect of one: if `K` is a
connected sum of `K₁` and `K₂`, then `b(K) + 1 ≤ b(K₁) + b(K₂)`. -/
theorem bridgeNumber_add_one_le (h : IsConnectedSum K₁ K₂ K) :
    bridgeNumber K + 1 ≤ bridgeNumber K₁ + bridgeNumber K₂ :=
  bridgeNumber_add_one_le_of_isConnectedSum h

/-- A connected sum of two left trefoils has bridge number `2` or `3`. -/
theorem bridgeNumber_of_isConnectedSum_leftTrefoil
    (h : IsConnectedSum leftTrefoil leftTrefoil K) : bridgeNumber K = 2 ∨ bridgeNumber K = 3 := by
  have h₁ := bridgeNumber_add_one_le_of_isConnectedSum h
  have h₂ := (two_le_bridgeNumber_iff K).2 h.not_isotopic_unknot_of_leftTrefoil
  rw [bridgeNumber_leftTrefoil] at h₁
  omega

/-- **Counting colourings.**  Write `h(K)` for the number of homomorphisms from the group of a
knot `K`, the fundamental group of the complement of its curve at any base point, to the
symmetric group on three letters.  If `K` is a connected sum of `K₁` and `K₂`, then
`3 h(K) + 3 h(K₁) + 3 h(K₂) = h(K₁) h(K₂) + 18`, that is `3 (h(K) - 3) = (h(K₁) - 3) (h(K₂) - 3)`:
a homomorphism on the group of the sum is a pair of homomorphisms on the groups of the summands
that agree on the meridian. -/
theorem card_monoidHom_perm_three_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K)
    (x₁ : ↥(Set.range (K₁ 0))ᶜ) (x₂ : ↥(Set.range (K₂ 0))ᶜ) (x : ↥(Set.range (K 0))ᶜ) :
    3 * Nat.card (FundamentalGroup ↥(Set.range (K 0))ᶜ x →* Equiv.Perm (Fin 3)) +
        3 * Nat.card (FundamentalGroup ↥(Set.range (K₁ 0))ᶜ x₁ →* Equiv.Perm (Fin 3)) +
        3 * Nat.card (FundamentalGroup ↥(Set.range (K₂ 0))ᶜ x₂ →* Equiv.Perm (Fin 3)) =
      Nat.card (FundamentalGroup ↥(Set.range (K₁ 0))ᶜ x₁ →* Equiv.Perm (Fin 3)) *
        Nat.card (FundamentalGroup ↥(Set.range (K₂ 0))ᶜ x₂ →* Equiv.Perm (Fin 3)) + 18 := by
  have := pathConnectedSpace_compl_carrier K₁
  have := pathConnectedSpace_compl_carrier K₂
  have := pathConnectedSpace_compl_carrier K
  obtain ⟨y₁⟩ : Nonempty ↥(K₁.carrierᶜ) := inferInstance
  obtain ⟨y₂⟩ : Nonempty ↥(K₂.carrierᶜ) := inferInstance
  obtain ⟨y⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  have key := h.homCount_perm_three y₁ y₂ y
  rwa [(Link.IsotopicB.refl K₁).homCount_eq_card_compl_range y₁ x₁,
    (Link.IsotopicB.refl K₂).homCount_eq_card_compl_range y₂ x₂,
    (Link.IsotopicB.refl K).homCount_eq_card_compl_range y x] at key

/-- **The granny knot and the square knot.**  If `K` is a connected sum of two trefoils, each of
them left-handed or right-handed, the group of `K` has exactly `30` homomorphisms to the symmetric
group on three letters, whereas the group of a trefoil has `12` and the group of the trivial knot
has `6`. -/
theorem card_monoidHom_perm_three_of_isConnectedSum_trefoils (h : IsConnectedSum K₁ K₂ K)
    (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil) (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil)
    (x₁ : ↥(Set.range (K₁ 0))ᶜ) (x : ↥(Set.range (K 0))ᶜ) (u : ↥(Set.range (unknot 0))ᶜ) :
    Nat.card (FundamentalGroup ↥(Set.range (K 0))ᶜ x →* Equiv.Perm (Fin 3)) = 30 ∧
      Nat.card (FundamentalGroup ↥(Set.range (K₁ 0))ᶜ x₁ →* Equiv.Perm (Fin 3)) = 12 ∧
      Nat.card (FundamentalGroup ↥(Set.range (unknot 0))ᶜ u →* Equiv.Perm (Fin 3)) = 6 := by
  have := pathConnectedSpace_compl_carrier K₁
  have := pathConnectedSpace_compl_carrier K
  have := pathConnectedSpace_compl_carrier unknot
  obtain ⟨y₁⟩ : Nonempty ↥(K₁.carrierᶜ) := inferInstance
  obtain ⟨y⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  obtain ⟨v⟩ : Nonempty ↥(unknot.carrierᶜ) := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · rw [← (Link.IsotopicB.refl K).homCount_eq_card_compl_range y x]
    exact h.homCount_perm_three_of_trefoils h₁ h₂ y
  · rw [← (Link.IsotopicB.refl K₁).homCount_eq_card_compl_range y₁ x₁]
    rcases h₁ with rfl | rfl
    · exact homCount_perm_three_leftTrefoil y₁
    · exact homCount_perm_three_rightTrefoil y₁
  · rw [← (Link.IsotopicB.refl unknot).homCount_eq_card_compl_range v u, homCount_unknot,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl

/-- **No knot absorbs a trefoil.**  A connected sum of a knot `K₁` and a trefoil, left-handed or
right-handed, is never isotopic to `K₁`: the sum of two trefoils is not a trefoil, the sum of
three is not the sum of two, and so on. -/
theorem not_isotopic_of_isConnectedSum_trefoil (h : IsConnectedSum K₁ K₂ K)
    (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil) : ¬K.IsotopicB K₁ :=
  h.not_isotopic_of_trefoil h₂

end Sum

/-! ### Prime knots -/

section Prime

variable {K₁ K₂ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot is prime exactly when it is not a connected sum of two nontrivial knots. -/
theorem isPrime_iff :
    IsPrime K ↔ ¬∃ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ¬K₁.IsotopicB unknot ∧ ¬K₂.IsotopicB unknot ∧ IsConnectedSum K₁ K₂ K :=
  isPrime_iff_not_exists

/-- A connected sum of two nontrivial knots is not prime. -/
theorem not_isPrime_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) (h₁ : ¬K₁.IsotopicB unknot)
    (h₂ : ¬K₂.IsotopicB unknot) : ¬IsPrime K :=
  h.not_isPrime h₁ h₂

/-- Knotted knots that are not prime exist: the left and the right trefoil have a connected sum,
and it is neither trivial nor prime. -/
theorem exists_not_isPrime :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum leftTrefoil rightTrefoil K ∧ ¬K.IsotopicB unknot ∧ ¬IsPrime K :=
  exists_isConnectedSum_trefoil_not_isotopic_unknot_not_isPrime

/-- If a prime knot is a connected sum with the left trefoil as a summand, the other summand is
trivial. -/
theorem isotopic_unknot_of_isPrime (h : IsPrime K) (hs : IsConnectedSum leftTrefoil K₂ K) :
    K₂.IsotopicB unknot :=
  (h leftTrefoil K₂ hs).resolve_left not_isotopic_leftTrefoil_unknot

/-- A knot is prime exactly when its only decompositions are the two obvious ones, into itself
and a trivial knot. -/
theorem isPrime_iff_forall_trivial :
    IsPrime K ↔ ∀ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ K →
        K₁.IsotopicB unknot ∧ K₂.IsotopicB K ∨ K₂.IsotopicB unknot ∧ K₁.IsotopicB K := by
  constructor
  · intro h K₁ K₂ hs
    rcases h K₁ K₂ hs with h₁ | h₂
    · exact Or.inl ⟨h₁, isConnectedSum_unknot_left_iff.1
        (hs.congr h₁ (Link.IsotopicB.refl K₂) (Link.IsotopicB.refl K))⟩
    · exact Or.inr ⟨h₂, isConnectedSum_unknot_right_iff.1
        (hs.congr (Link.IsotopicB.refl K₁) h₂ (Link.IsotopicB.refl K))⟩
  · intro h K₁ K₂ hs
    exact (h K₁ K₂ hs).imp (fun h => h.1) fun h => h.1

/-- The trivial knot is prime exactly when it is not a connected sum of two knots one of which is
nontrivial. -/
theorem isPrime_unknot_iff :
    IsPrime unknot ↔ ∀ K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum K₁ K₂ unknot → K₁.IsotopicB unknot ∧ K₂.IsotopicB unknot := by
  rw [isPrime_iff_forall_trivial]
  refine forall₂_congr fun K₁ K₂ => imp_congr_right fun _ => ?_
  exact ⟨fun h => h.elim id fun h => ⟨h.2, h.1⟩, Or.inl⟩

/-- The trivial knot is prime. -/
theorem isPrime_unknot : IsPrime unknot :=
  Knot.isPrime_unknot

/-- The trivial knot is not a connected sum of two knots one of which is nontrivial: both
summands of a trivial knot are trivial. -/
theorem isotopic_unknot_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) (hK : K.IsotopicB unknot) :
    K₁.IsotopicB unknot ∧ K₂.IsotopicB unknot :=
  h.isotopic_unknot hK

/-- Knots of genus one are prime. -/
theorem isPrime_of_genus_eq_one (h : genus K = 1) : IsPrime K :=
  Knot.isPrime_of_genus_eq_one h

/-- Nontrivial prime knots exist: the two trefoils are prime, and they are knotted. -/
theorem isPrime_trefoil :
    (IsPrime leftTrefoil ∧ ¬leftTrefoil.IsotopicB unknot) ∧
      IsPrime rightTrefoil ∧ ¬rightTrefoil.IsotopicB unknot := by
  have hR : genus rightTrefoil = 1 := by
    rw [← genus_toSphere, genus_eq_of_isotopic_sphere
      (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      TrefoilFibre.genus_torusKnot_three_two]
  have hL : genus leftTrefoil = 1 := (genus_mirror leftTrefoil).symm.trans hR
  exact ⟨⟨isPrime_of_genus_eq_one hL, not_isotopic_leftTrefoil_unknot⟩,
    isPrime_of_genus_eq_one hR, not_isotopic_rightTrefoil_unknot⟩

/-- If the left trefoil is a connected sum of two knots, one of them is trivial and the other
one is the left trefoil. -/
theorem isotopic_of_isConnectedSum_leftTrefoil (h : IsConnectedSum K₁ K₂ leftTrefoil) :
    K₁.IsotopicB unknot ∧ K₂.IsotopicB leftTrefoil ∨
      K₂.IsotopicB unknot ∧ K₁.IsotopicB leftTrefoil :=
  isPrime_iff_forall_trivial.1 isPrime_trefoil.1.1 K₁ K₂ h

/-- Isotopic knots are prime together. -/
theorem isPrime_iff_of_isotopic (h : K.IsotopicB K') : IsPrime K ↔ IsPrime K' :=
  isPrime_congr h

/-- A knot is prime exactly when its reverse is, and exactly when its mirror image is. -/
theorem isPrime_reverse_mirror : (IsPrime K.reverse ↔ IsPrime K) ∧ (IsPrime K.mirror ↔ IsPrime K) :=
  ⟨isPrime_reverse_iff, isPrime_mirror_iff⟩

end Prime

/-! ### Connected sums of lists of knots -/

section Iterated

variable {P Q R K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {Ps Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}

/-- The connected sum of no knots is the trivial knot. -/
theorem isIteratedConnectedSum_nil_iff : IsIteratedConnectedSum [] K ↔ K.IsotopicB unknot :=
  isIteratedConnectedSum_nil

/-- The unknot is the sum of the empty list; the left trefoil is not. -/
theorem isIteratedConnectedSum_nil_unknot :
    IsIteratedConnectedSum [] unknot ∧ ¬IsIteratedConnectedSum [] leftTrefoil :=
  ⟨Link.IsotopicB.refl unknot, not_isotopic_leftTrefoil_unknot⟩

/-- The connected sum of one knot is that knot. -/
theorem isIteratedConnectedSum_singleton_iff : IsIteratedConnectedSum [P] K ↔ K.IsotopicB P :=
  isIteratedConnectedSum_singleton

/-- The left trefoil is the sum of the list made of the left trefoil alone; the unknot is not, and
the left trefoil is not the sum of the list made of the unknot alone. -/
theorem isIteratedConnectedSum_singleton_leftTrefoil :
    IsIteratedConnectedSum [leftTrefoil] leftTrefoil ∧
      ¬IsIteratedConnectedSum [leftTrefoil] unknot ∧
      ¬IsIteratedConnectedSum [unknot] leftTrefoil :=
  ⟨Link.IsotopicB.refl leftTrefoil, fun h => not_isotopic_leftTrefoil_unknot h.symm,
    not_isotopic_leftTrefoil_unknot⟩

/-- The connected sum of a list of two knots is their connected sum. -/
theorem isIteratedConnectedSum_pair_iff :
    IsIteratedConnectedSum [P, Q] K ↔ IsConnectedSum P Q K :=
  isIteratedConnectedSum_pair

/-- The connected sum of a list of three knots is bracketed from the right. -/
theorem isIteratedConnectedSum_triple_iff :
    IsIteratedConnectedSum [P, Q, R] K ↔
      ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsConnectedSum Q R K' ∧ IsConnectedSum P K' K := by
  rw [isIteratedConnectedSum_cons_cons]
  exact exists_congr fun K' => and_congr_left fun _ => isIteratedConnectedSum_pair

/-- Every finite list of knots has a connected sum. -/
theorem exists_iterated
    (Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsIteratedConnectedSum Ps K :=
  exists_isIteratedConnectedSum Ps

/-- Trivial knots may be added to a list without changing its sum: every knot is the sum of the
list made of itself and a trivial knot on either side. -/
theorem isIteratedConnectedSum_unknot_cons
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsIteratedConnectedSum [unknot, K, unknot] K ∧ IsIteratedConnectedSum [K, unknot] K ∧
      IsIteratedConnectedSum [unknot, K] K :=
  ⟨isIteratedConnectedSum_unknot_cons_unknot K,
    isIteratedConnectedSum_pair.2 (isConnectedSum_unknot_right K),
    isIteratedConnectedSum_pair.2 (isConnectedSum_unknot_left K)⟩

/-- The sum of the list made of the two trefoils exists and is not prime. -/
theorem exists_iterated_trefoils :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsIteratedConnectedSum [leftTrefoil, rightTrefoil] K ∧ ¬IsPrime K := by
  obtain ⟨K, hK, hp⟩ := exists_isConnectedSum_trefoil_not_isPrime
  exact ⟨K, isIteratedConnectedSum_pair.2 hK, hp⟩

/-- Isotopic knots are sums of the same lists. -/
theorem isIteratedConnectedSum_iff_of_isotopic (h : K.IsotopicB K') :
    IsIteratedConnectedSum Ps K ↔ IsIteratedConnectedSum Ps K' :=
  isIteratedConnectedSum_congr h

/-- The entries of the list may be replaced by isotopic knots. -/
theorem isIteratedConnectedSum_of_forall₂ (h : IsIteratedConnectedSum Ps K)
    (hPQ : List.Forall₂ Link.IsotopicB Ps Qs) : IsIteratedConnectedSum Qs K :=
  h.congr_list hPQ

/-- The bracketing is immaterial: the sums of a concatenated list are the connected sums of a sum
of its first part and a sum of its second part. -/
theorem isIteratedConnectedSum_append_iff :
    IsIteratedConnectedSum (Ps ++ Qs) K ↔
      ∃ A B, IsIteratedConnectedSum Ps A ∧ IsIteratedConnectedSum Qs B ∧ IsConnectedSum A B K :=
  isIteratedConnectedSum_append

/-- Summing from the left gives the same knots as summing from the right: the sums of a list with
a last entry `P` are the connected sums of a sum of the entries before it and `P`. -/
theorem isIteratedConnectedSum_concat_iff :
    IsIteratedConnectedSum (Ps ++ [P]) K ↔
      ∃ K', IsIteratedConnectedSum Ps K' ∧ IsConnectedSum K' P K :=
  isIteratedConnectedSum_concat

/-- The order of the list is immaterial: a list and a rearrangement of it have the same sums. -/
theorem isIteratedConnectedSum_perm_iff (h : Ps.Perm Qs) :
    IsIteratedConnectedSum Ps K ↔ IsIteratedConnectedSum Qs K :=
  isIteratedConnectedSum_congr_perm h

/-- The sum of a list of knots is unique up to isotopy. -/
theorem isotopic_of_isIteratedConnectedSum (h : IsIteratedConnectedSum Ps K)
    (h' : IsIteratedConnectedSum Ps K') : K.IsotopicB K' :=
  h.isotopic h'

/-- A trivial knot at the head of a list does not change its sums. -/
theorem isIteratedConnectedSum_unknot_cons_iff :
    IsIteratedConnectedSum (unknot :: Ps) K ↔ IsIteratedConnectedSum Ps K := by
  cases Ps with
  | nil => exact isIteratedConnectedSum_singleton.trans isIteratedConnectedSum_nil.symm
  | cons Q Qs =>
    rw [isIteratedConnectedSum_cons_cons]
    exact ⟨fun ⟨K', h, hs⟩ =>
        (isIteratedConnectedSum_congr (isConnectedSum_unknot_left_iff.1 hs)).1 h,
      fun h => ⟨K, h, isConnectedSum_unknot_left K⟩⟩

/-- The sums of a list of trivial knots, of any length, are the trivial knots; the left trefoil is
not one of them. -/
theorem isIteratedConnectedSum_replicate_unknot (n : ℕ) :
    (IsIteratedConnectedSum (List.replicate n unknot) K ↔ K.IsotopicB unknot) ∧
      ¬IsIteratedConnectedSum (List.replicate n unknot) leftTrefoil := by
  have key : ∀ (n : ℕ) (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsIteratedConnectedSum (List.replicate n unknot) K ↔ K.IsotopicB unknot := by
    intro n
    induction n with
    | zero => exact fun K => isIteratedConnectedSum_nil
    | succ n ih =>
      intro K
      rw [List.replicate_succ, isIteratedConnectedSum_unknot_cons_iff]
      exact ih K
  exact ⟨key n K, fun h => not_isotopic_leftTrefoil_unknot ((key n leftTrefoil).1 h)⟩

/-- The trivial knot is not the sum of the list made of the left trefoil and the trivial knot, in
either order. -/
theorem not_isIteratedConnectedSum_leftTrefoil_unknot :
    ¬IsIteratedConnectedSum [leftTrefoil, unknot] unknot ∧
      ¬IsIteratedConnectedSum [unknot, leftTrefoil] unknot :=
  ⟨fun h => not_isotopic_leftTrefoil_unknot
      (isConnectedSum_unknot_right_iff.1 (isIteratedConnectedSum_pair.1 h)),
    fun h => not_isotopic_leftTrefoil_unknot
      (isConnectedSum_unknot_left_iff.1 (isIteratedConnectedSum_pair.1 h))⟩

/-- A sum of a list that has the left trefoil among its entries is knotted: the trivial knot is
not a sum of such a list. -/
theorem not_isotopic_unknot_of_isIteratedConnectedSum (hP : leftTrefoil ∈ Ps)
    (h : IsIteratedConnectedSum Ps K) : ¬K.IsotopicB unknot := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hP
  have h' : IsIteratedConnectedSum (leftTrefoil :: (s ++ t)) K :=
    (isIteratedConnectedSum_congr_perm List.perm_middle).1 h
  cases hst : s ++ t with
  | nil =>
    rw [hst] at h'
    exact fun hK => not_isotopic_leftTrefoil_unknot
      ((isIteratedConnectedSum_singleton.1 h').symm.trans hK)
  | cons Q Qs =>
    rw [hst, isIteratedConnectedSum_cons_cons] at h'
    obtain ⟨K', -, hs⟩ := h'
    exact hs.not_isotopic_unknot_of_leftTrefoil

/-- The bridge number of a connected sum of the knots of a list of length `m`: each summand
contributes its bridge number less one, so `b(K) + m` is at most `b(P₁) + ⋯ + b(Pₘ) + 1`. -/
theorem bridgeNumber_add_length_le (h : IsIteratedConnectedSum Ps K) :
    bridgeNumber K + Ps.length ≤ (Ps.map bridgeNumber).sum + 1 :=
  bridgeNumber_add_length_le_of_isIteratedConnectedSum h

/-- A connected sum of `n` left trefoils has bridge number at most `n + 1`. -/
theorem bridgeNumber_le_of_isIteratedConnectedSum_replicate_leftTrefoil (n : ℕ)
    (h : IsIteratedConnectedSum (List.replicate n leftTrefoil) K) : bridgeNumber K ≤ n + 1 := by
  have h3 := bridgeNumber_add_length_le_of_isIteratedConnectedSum h
  simp only [List.length_replicate, List.map_replicate, List.sum_replicate,
    bridgeNumber_leftTrefoil, smul_eq_mul] at h3
  omega

/-- The two trefoils in coordinates: a knot running through
`((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is the left trefoil, a knot running through
`((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)` is the right trefoil, and the two have a
connected sum; it is the sum of the list made of them, it is knotted and it is not prime. -/
theorem exists_isConnectedSum_of_trefoil_coords
    {T T' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : ∀ t, T 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)])
    (hT' : ∀ t, T' 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), -Real.sin (3 * t)]) :
    T = leftTrefoil ∧ T' = rightTrefoil ∧
      ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsConnectedSum T T' K ∧ IsIteratedConnectedSum [T, T'] K ∧ ¬K.IsotopicB unknot ∧
          ¬IsPrime K := by
  obtain rfl : T = leftTrefoil := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hT t
  obtain rfl : T' = rightTrefoil := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hT' t
  obtain ⟨K, hK, hu, hp⟩ := exists_not_isPrime
  exact ⟨rfl, rfl, K, hK, isIteratedConnectedSum_pair.2 hK, hu, hp⟩

/-- **Counting colourings of a sum of trefoils.**  If `K` is a connected sum of a list of `n`
trefoils, each of them left-handed or right-handed, the group of `K` has exactly `3 ^ (n + 1) + 3`
homomorphisms to the symmetric group on three letters: `6` for the trivial knot, `12` for a
trefoil, `30` for a sum of two, `84` for a sum of three. -/
theorem card_monoidHom_perm_three_of_isIteratedConnectedSum_trefoils
    (h : IsIteratedConnectedSum Ps K) (hT : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil)
    (x : ↥(Set.range (K 0))ᶜ) :
    Nat.card (FundamentalGroup ↥(Set.range (K 0))ᶜ x →* Equiv.Perm (Fin 3)) =
      3 ^ (Ps.length + 1) + 3 := by
  have := pathConnectedSpace_compl_carrier K
  obtain ⟨y⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  rw [← (Link.IsotopicB.refl K).homCount_eq_card_compl_range y x]
  exact h.homCount_perm_three_of_trefoils hT y

/-- **The number of trefoils in a sum is determined by the knot.**  If two isotopic knots are
connected sums of two lists of trefoils, each of them left-handed or right-handed, the two lists
have the same length. -/
theorem length_eq_of_isIteratedConnectedSum_trefoils (hP : IsIteratedConnectedSum Ps K)
    (hQ : IsIteratedConnectedSum Qs K') (hK : K.IsotopicB K')
    (hTP : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil)
    (hTQ : ∀ Q ∈ Qs, Q = leftTrefoil ∨ Q = rightTrefoil) : Ps.length = Qs.length :=
  hP.length_eq_of_trefoils hQ hK hTP hTQ

/-- Among the connected sums of lists of trefoils, only the sums of at most one trefoil are prime:
a sum of two or more trefoils is a connected sum of two knotted knots. -/
theorem length_le_one_of_isPrime_of_trefoils (hK : IsPrime K) (hP : IsIteratedConnectedSum Ps K)
    (hT : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil) : Ps.length ≤ 1 := by
  match Ps, hP, hT with
  | [], _, _ => simp
  | [_], _, _ => simp
  | P :: Q :: Ps, hP, hT =>
    exfalso
    obtain ⟨K', hK', hsum⟩ := isIteratedConnectedSum_cons_cons.1 hP
    rcases hK P K' hsum with hu | hu
    · rcases hT P List.mem_cons_self with rfl | rfl
      · exact not_isotopic_leftTrefoil_unknot hu
      · exact not_isotopic_rightTrefoil_unknot hu
    · have h0 := (isIteratedConnectedSum_nil (K := unknot)).2 (Link.IsotopicB.refl unknot)
      have := hK'.length_eq_of_trefoils h0 hu (fun R hR => hT R (List.mem_cons_of_mem _ hR))
        (fun R hR => absurd hR List.not_mem_nil)
      simp at this

/-- The Alexander polynomial of a connected sum of a list of knots is the product of the
Alexander polynomials of the knots of the list: if `d P` is an Alexander polynomial of each knot
`P` of the list, the product of the polynomials `d P` is an Alexander polynomial of the sum. -/
theorem isAlexanderPolynomial_prod
    (d : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → LaurentPolynomial ℤ)
    (h : IsIteratedConnectedSum Ps K)
    (hd : ∀ P ∈ Ps, Alexander.IsAlexanderPolynomial ↥P.toSphere.complement (d P)) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement (Ps.map d).prod :=
  IsIteratedConnectedSum.isAlexanderPolynomial_prod d h hd

/-- Every knot is a connected sum of a finite list of nontrivial prime knots. -/
theorem exists_isIteratedConnectedSum_isPrime
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ P ∈ Ps, IsPrime P ∧ ¬P.IsotopicB unknot) ∧ IsIteratedConnectedSum Ps K :=
  Knot.exists_isIteratedConnectedSum_isPrime K

/-- The genus of a connected sum of a list of knots is the sum of their genera, and a connected
sum of nontrivial knots has at most as many summands as its genus. -/
theorem genus_eq_sum_of_isIteratedConnectedSum (h : IsIteratedConnectedSum Ps K) :
    genus K = (Ps.map genus).sum ∧ ((∀ P ∈ Ps, ¬P.IsotopicB unknot) → Ps.length ≤ genus K) :=
  ⟨h.genus_eq_sum, h.length_le_genus⟩

end Iterated

end Sanity

end ConnectedSum

end Knot
