/-
Tests for the two-bridge links `b(p, q)`.
-/
import Canon.Knot.TwoBridgeLink
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Rational.Sanity
import Canon.Knot.OrientationPreservingEquivalence.Sanity
import Canon.Knot.SphereMirror.Sanity
import Canon.Knot.Torus.Sanity
import Canon.Knot.TwoBridge.Sanity
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.Diagram.RationalTangleJones
import Canon.Lemmas.FurtherTheory.RationalTangleDeterminant
import Canon.Lemmas.FurtherTheory.ReflectedClosure
import Canon.Lemmas.Knot.PillowLink.Component
import Canon.Lemmas.Knot.PillowLink.Hopf
import Canon.Lemmas.Knot.PillowLink.Linking
import Canon.Lemmas.Knot.PillowLink.Symmetry
import Canon.Lemmas.Knot.PillowLink.Unique
import Canon.LinkPoly.Determinant.Sanity

/-!
# Tests for two-bridge links

The links named by a rational tangle, without directions:

* Values: the left trefoil is `b(3, 1)` and the right one `b(3, -1)`, and not the other way round;
  the figure-eight knot is `b(5, 2)`; `b(1, 0)` is the trivial knot and `b(0, 1)` the trivial link
  of two circles.
* `b(p, q)` has two components for even `p > 0` and one for odd `p`, its determinant is `p`, and
  `b(p, q + p) = b(p, q)`.
* Either closure will do: `b(p, q)` is also the denominator closure for every continued fraction of
  `-p / q`.  The mirror image of `b(p, q)` is `b(p, -q)`.

Schubert's oriented links:

* The pillowcase is the plane modulo the translations by even vectors and the point reflection in
  the origin.  Its two copies lie in the unit sphere, above and below the equator, and meet in the
  four corners.
* An arc beneath the equator passes `p - 1` times beneath the bridges, and the direction of the
  `k`-th passage is given by the sign `(-1) ^ ⌊k q / p⌋`.
* For coprime `p` and `q` with `q` odd there is a link `b(p, q)`, with `gcd(2, p)` components, and
  it is unique: another link is `b(p, q)` if and only if it is equivalent to it as an oriented link.
* Values: `b(p, 1)` is the torus link `T(2, p)`, so `b(3, 1)` is the right trefoil and the two
  components of `b(2, 1)` have linking number `1`.
* For even `p` the linking number of the two components is the sum of the signs
  `(-1) ^ ⌊k q / p⌋` over the odd `k` below `p`: it is `1` for `b(14, 3)` and `-1` for `b(14, 17)`.
* `b(p, q)` depends on `q` modulo `2p` only, and it may be run backwards; so for odd `p` its
  direction is no condition.  With one of two components run backwards it is `b(p, q + p)`.  Its
  mirror image is `b(p, -q)`.
* Directions and mirror images count: the Hopf link of the two axes of `ℂ²` is `b(2, 1)` and not
  `b(2, -1)`; with one component run backwards, which is its mirror image, it is the other way
  round.
-/

namespace Knot

namespace TwoBridgeLinkSanity

open scoped Manifold
open Metric Diagram Diagram.Example

variable {n : ℕ}

/-! ### Links named by a rational tangle -/

/-- The fractions of the bands are read numerator first, and signs count. -/
theorem hasValue_values : HasValue [3] 3 1 ∧ ¬ HasValue [-3] 3 1 ∧ HasValue [2, 3] 7 3 ∧
    ¬ HasValue [2, 3] 3 7 ∧ HasValue [] 1 0 ∧ HasValue [0, 2] 1 2 := by
  simp [HasValue, fraction]

/-- For even `p` the link `b(p, q)` has at least two components. -/
theorem two_le_of_isTwoBridgeLink {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hp : Even p)
    (h : IsTwoBridgeLink p q K) : 2 ≤ n := by
  obtain ⟨hc, a, ha, o, hK⟩ := h
  have hq : Odd q := by
    rcases Int.even_or_odd q with he | he
    · obtain ⟨u, v, huv⟩ := hc
      obtain ⟨r, hr⟩ := hp
      obtain ⟨t, ht⟩ := he
      subst hr ht
      push_cast at huv
      have : (1 : ℤ) = 2 * (u * r + v * t) := by linarith
      omega
    · exact he
  have hx : Even (fraction a).1 := by
    have h' : Even ((fraction a).1 * q) := by
      rw [ha]; exact ((Int.even_coe_nat p).2 hp).mul_left _
    exact (Int.even_mul.1 h').resolve_right fun e => Int.not_odd_iff_even.2 e hq
  have := one_lt_numComponents_numerator_rationalTangle a hx
  rw [hK.numComponents_eq] at this
  exact this

/-- For odd `p` the link `b(p, q)` is a knot. -/
theorem eq_one_of_isTwoBridgeLink {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hp : Odd p)
    (h : IsTwoBridgeLink p q K) : n = 1 := by
  obtain ⟨hc, a, ha, o, hK⟩ := h
  obtain ⟨σ, hσ⟩ := exists_units_fraction_eq (mod_cast hp.pos.ne') hc ha
  have hx : Odd (fraction a).1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hσ, hp]
  rw [← hK.numComponents_eq, numComponents_numerator_rationalTangle_of_odd a hx]

/-- For even `p > 0` the link `b(p, q)` has exactly two components. -/
theorem eq_two_of_isTwoBridgeLink {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hp : 0 < p) (hp2 : Even p)
    (h : IsTwoBridgeLink p q K) : n = 2 := by
  refine le_antisymm ?_ (two_le_of_isTwoBridgeLink hp2 h)
  obtain ⟨hc, a, ha, o, hK⟩ := h
  have hq : q ≠ 0 := by
    rintro rfl
    rw [isCoprime_zero_right, Int.isUnit_iff] at hc
    obtain ⟨r, rfl⟩ := hp2
    omega
  obtain ⟨σ, hσ⟩ := exists_units_fraction_eq (by omega) hc ha
  have hx : (fraction a).1 ≠ 0 := by rw [hσ]; exact mul_ne_zero σ.ne_zero (by omega)
  have hy : (fraction a).2 ≠ 0 := by rw [hσ]; exact mul_ne_zero σ.ne_zero hq
  obtain ⟨g, -⟩ := exists_ends_rationalTangle hx hy
  obtain ⟨χ, -, -, -, -, -, -, hχ⟩ := hasColouring_rationalTangle a
  rw [← hK.numComponents_eq, ← PD.card_component]
  classical
  let f : ZMod 2 → (numerator (rationalTangle a)).Component := fun x =>
    PD.componentOf _ (if h : ∃ d, χ (Sum.inl d) = x then h.choose else g endNW)
  refine (Fintype.card_le_of_surjective f fun y => ?_).trans (ZMod.card 2).le
  rcases PD.exists_eq_componentOf_or_loopComponent _ y with ⟨d, rfl⟩ | ⟨k, rfl⟩
  · have h : ∃ d', χ (Sum.inl d') = χ (Sum.inl d) := ⟨d, rfl⟩
    refine ⟨χ (Sum.inl d), (congrArg (PD.componentOf _) (dif_pos h)).trans
      (componentOf_closeUp_eq _ _ _ ((hχ _ _ h.choose_spec).mono fun x y hxy => ?_))⟩
    exact hxy.imp id fun h => Or.inl (Or.inl h)
  · exact (Fin.cast (loops_numerator_rationalTangle hx hy) k).elim0

/-- The denominator drawing given back: `b(p, q)` is the link `K[aₙ₋₁, …, a₁]` of a continued
fraction `[aₙ₋₁, …, a₁]` with the value `-p / q`, the closures of the two kinds being exchanged by
turning the tangle over and reflecting it. -/
theorem isTwoBridgeLink_iff_twoBridge {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    IsTwoBridgeLink p q K ↔ IsCoprime (p : ℤ) q ∧
      ∃ a : List ℤ, HasValue a p (-q) ∧ ∃ o, (twoBridge a).IsDiagramOfSphere o K := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, o, hK⟩
    obtain ⟨o', -, L, hL, hP⟩ := FurtherTheory.exists_denominator_reverse
      (T' := rationalTangle (0 :: a.map Neg.neg)) (isReflection_rationalAux true a) hK
    obtain ⟨o₁, ho₁⟩ := PD.Orientation.exists_reverse o'
    refine ⟨a.map Neg.neg, ?_, o₁, L.reverse, ?_, hP.reverse ho₁⟩
    · obtain ⟨ε, -, hε⟩ := fraction_map_neg a
      unfold HasValue at ha ⊢
      rw [hε]
      linear_combination -ε * ha
    · rw [Link.toSphere_reverse]
      simpa using hL.reverse
  · rintro ⟨a, ha, o, hK⟩
    obtain ⟨o', -, hJ⟩ :=
      FurtherTheory.exists_numerator_reverse (FurtherTheory.isReflection_map_neg (0 :: a)) o
    obtain ⟨L, hL, hP⟩ := hJ K hK
    obtain ⟨o₁, ho₁⟩ := PD.Orientation.exists_reverse o'
    refine ⟨(0 :: 0 :: a).map Neg.neg, ?_, o₁, L.reverse, ?_, hP.reverse ho₁⟩
    · obtain ⟨ε, -, hε⟩ := fraction_map_neg (0 :: 0 :: a)
      unfold HasValue at ha ⊢
      rw [hε]
      simp only [fraction, zero_mul, zero_add]
      linear_combination -ε * ha
    · rw [Link.toSphere_reverse]
      simpa using hL.reverse

/-- Unwinding the last band: `b(p, q)` is also `b(p, q + p)`, as a twist of the closing arc that
joins the top ends changes nothing. -/
theorem isTwoBridgeLink_add_self {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hp : 0 < p) (hq : q ≠ 0)
    (h : IsTwoBridgeLink p q K) : IsTwoBridgeLink p (q + p) K := by
  obtain ⟨hc, a, ha, o, hK⟩ := h
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨σ, hσ⟩ := exists_units_fraction_eq hp0 hc ha
  obtain ⟨g, hg⟩ := exists_ends_rationalTangle (l := a)
    (by rw [hσ]; exact mul_ne_zero σ.ne_zero hp0) (by rw [hσ]; exact mul_ne_zero σ.ne_zero hq)
  obtain ⟨-, o₁, -, -, hK₁⟩ := exists_isDiagramOfSphere_vTwist true g hg hK
  refine ⟨by simpa using hc.add_mul_left_right 1, 0 :: 1 :: a, ?_, o₁, hK₁⟩
  unfold HasValue at ha ⊢
  simp only [fraction]
  linear_combination ha

/-- Every diagram of `b(p, q)`, `q ≠ 0`, has determinant `p`, the numerator of the fraction. -/
theorem determinant_of_isTwoBridgeLink {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hp : 0 < p) (hq : q ≠ 0)
    (h : IsTwoBridgeLink p q K) (P : PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    LinkPoly.determinant P o = p := by
  obtain ⟨hc, a, ha, o', hK⟩ := h
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨σ, hσ⟩ := exists_units_fraction_eq hp0 hc ha
  rw [LinkPoly.DeterminantSanity.determinant_eq_of_isDiagramOfSphere hP hK (Link.IsotopicB.refl K),
    FurtherTheory.determinant_numerator_rationalTangle
      (by rw [hσ]; exact mul_ne_zero σ.ne_zero hp0) (by rw [hσ]; exact mul_ne_zero σ.ne_zero hq) o',
    hσ]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The notion is kept by isotopy. -/
theorem isTwoBridgeLink_of_isotopic {p : ℕ} {q : ℤ}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hi : K'.IsotopicB K) :
    IsTwoBridgeLink p q K → IsTwoBridgeLink p q K' :=
  fun ⟨hc, a, ha, o, L, hL, hP⟩ => ⟨hc, a, ha, o, L, hi.trans hL, hP⟩

/-- Examples: the left trefoil is `b(3, 1)` and the right one `b(3, -1)`; for the notion read up to
mirror images both are `b(3, 1)`. -/
theorem isTwoBridgeLink_trefoils :
    IsTwoBridgeLink 3 1 leftTrefoil.toSphere ∧ IsTwoBridgeLink 3 (-1) rightTrefoil.toSphere ∧
      IsTwoBridge 3 1 leftTrefoil.toSphere ∧ IsTwoBridge 3 1 rightTrefoil.toSphere := by
  have hv : Example.trefoilLeft.IsIsoVia (numerator (rationalTangle [3]))
      (finCongr (by decide)) (fun _ => 2) := by
    unfold PD.IsIsoVia; decide
  have hw : Example.trefoilRight.IsIsoVia (numerator (rationalTangle [-3]))
      (finCongr (by decide)) (fun _ => 2) := by
    unfold PD.IsIsoVia; decide
  obtain ⟨L, hL, D, hP, hD⟩ := PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
  obtain ⟨L', hL', D', hP', hD'⟩ := PD.PresentsSanity.isDiagramOfSphere_rightTrefoil
  exact ⟨⟨isCoprime_one_right, [3], by simp [HasValue, fraction], _, L, hL, D, hv.presents hP, hD⟩,
    ⟨isCoprime_one_right.neg_right, [-3], by simp [HasValue, fraction], _, L', hL', D',
      hw.presents hP', hD'⟩,
    TwoBridgeSanity.isTwoBridge_three_one_leftTrefoil,
    TwoBridgeSanity.isTwoBridge_three_one_rightTrefoil⟩

/-- The Jones values at `2` in `ℤ/13` of two closed rational tangles that draw one link of the
sphere agree, so their closed forms do. -/
theorem valueAt_eq_of_isDiagramOfSphere {a a' : List ℤ} {x y x' y' : ℤ}
    (ha : fraction a = (x, y)) (ha' : fraction a' = (x', y')) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) {o : (numerator (rationalTangle a)).Orientation}
    {o' : (numerator (rationalTangle a')).Orientation}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : (numerator (rationalTangle a)).IsDiagramOfSphere o K)
    (h' : (numerator (rationalTangle a')).IsDiagramOfSphere o' K) :
    ∃ nw sw nw' sw' : Bool,
      RationalJones.endsFit x y nw (!nw) sw (!sw) = true ∧
      RationalJones.endsFit x' y' nw' (!nw') sw' (!sw') = true ∧
      RationalJones.valueAt x y true nw (!nw) sw =
        RationalJones.valueAt x' y' true nw' (!nw') sw' := by
  obtain ⟨nw, sw, hf, hv, -⟩ := RationalJones.jonesAt_numerator_rationalTangle
    (by rw [ha]; exact hx) (by rw [ha]; exact hy) o
  obtain ⟨nw', sw', hf', hv', -⟩ := RationalJones.jonesAt_numerator_rationalTangle
    (by rw [ha']; exact hx') (by rw [ha']; exact hy') o'
  rw [ha] at hf hv
  rw [ha'] at hf' hv'
  exact ⟨nw, sw, nw', sw', hf, hf',
    hv.symm.trans ((LinkPoly.jonesAt_eq_of_isDiagramOfSphere _ h h').trans hv')⟩

/-- Mirror images are kept apart: the right trefoil is not `b(3, 1)` and the left one is not
`b(3, -1)`. -/
theorem not_isTwoBridgeLink_three_trefoils :
    ¬ IsTwoBridgeLink 3 1 rightTrefoil.toSphere ∧
      ¬ IsTwoBridgeLink 3 (-1) leftTrefoil.toSphere := by
  obtain ⟨⟨-, c, hc, o₂, hL⟩, ⟨-, b, hb, o₁, hR⟩, -⟩ := isTwoBridgeLink_trefoils
  obtain ⟨σ₁, hσ₁⟩ := exists_units_fraction_eq (by decide) isCoprime_one_right.neg_right hb
  obtain ⟨σ₂, hσ₂⟩ := exists_units_fraction_eq (by decide) isCoprime_one_right hc
  refine ⟨fun ⟨hpq, a, ha, o, hK⟩ => ?_, fun ⟨hpq, a, ha, o, hK⟩ => ?_⟩
  all_goals obtain ⟨σ, hσ⟩ := exists_units_fraction_eq (by decide) hpq ha
  · obtain ⟨nw, sw, nw', sw', hf, hf', he⟩ := valueAt_eq_of_isDiagramOfSphere hσ hσ₁
      (by simp) (by simp) (by simp) (by simp) hK hR
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ₁ with rfl | rfl <;>
      revert nw sw nw' sw' <;> decide +kernel
  · obtain ⟨nw, sw, nw', sw', hf, hf', he⟩ := valueAt_eq_of_isDiagramOfSphere hσ hσ₂
      (by simp) (by simp) (by simp) (by simp) hK hL
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ₂ with rfl | rfl <;>
      revert nw sw nw' sw' <;> decide +kernel

/-- Every continued fraction of `3 / 1` draws `b(3, 1)`: the left trefoil is also the numerator
closure for `[2, 1]`. -/
theorem isDiagramOfSphere_two_one_leftTrefoil :
    HasValue [2, 1] 3 1 ∧
      ∃ o, (numerator (rationalTangle [2, 1])).IsDiagramOfSphere o leftTrefoil.toSphere := by
  have hv : Example.trefoilLeft.IsIsoVia (numerator (rationalTangle [2, 1]))
      (finCongr (by decide)) (fun _ => 2) := by
    unfold PD.IsIsoVia; decide
  obtain ⟨L, hL, D, hP, hD⟩ := PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
  exact ⟨by simp [HasValue, fraction], _, L, hL, D, hv.presents hP, hD⟩

/-- Values: `b(1, 0)` is the trivial knot and `b(0, 1)` the trivial link of two components. -/
theorem isTwoBridgeLink_unknot_unlink :
    IsTwoBridgeLink 1 0 unknot.toSphere ∧ IsTwoBridgeLink 0 1 (unlink 2).toSphere := by
  have hv₁ : (Example.unlink 1).IsIsoVia (numerator (rationalTangle []))
      (finCongr (by decide)) (fun _ => 0) := by
    unfold PD.IsIsoVia; decide
  have hv₂ : (Example.unlink 2).IsIsoVia (numerator (rationalTangle [0]))
      (finCongr (by decide)) (fun _ => 0) := by
    unfold PD.IsIsoVia; decide
  let o : ∀ k, (Example.unlink k).Orientation := fun k =>
    Example.unlinkOrientation k fun _ => true
  obtain ⟨L, hL, D, hP, hD⟩ := PD.PresentsSanity.isDiagramOfSphere_unknot (o 1)
  obtain ⟨L', hL', D', hP', hD'⟩ :=
    (PD.PresentsSanity.isDiagramOfSphere_unlink_iff 2 (o 2) (unlink 2).toSphere).2
      (Link.IsotopicB.refl _)
  exact ⟨⟨isCoprime_one_left, [], by simp [HasValue, fraction], _, L, hL, D, hv₁.presents hP, hD⟩,
    ⟨isCoprime_one_right, [0], by simp [HasValue, fraction], _, L', hL', D', hv₂.presents hP', hD'⟩⟩

/-- Value: no link of two components is `b(3, 1)`. -/
theorem not_isTwoBridgeLink_three_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) : ¬ IsTwoBridgeLink 3 1 K :=
  fun h => absurd (eq_one_of_isTwoBridgeLink (by decide) h) (by omega)

/-- Example: the figure-eight knot is `b(5, 2)`, drawn by the fraction `[2, 2]`. -/
theorem isTwoBridgeLink_five_two_figureEight :
    IsTwoBridgeLink 5 2 figureEight.toSphere := by
  have hv : Example.figureEight.IsIsoVia (numerator (rationalTangle [2, 2]))
      (((finCongr (by decide) : Fin Example.figureEight.numCrossings ≃ Fin 4)).trans
        ((Equiv.ofBijective ![(2 : Fin 4), 3, 1, 0] (by decide)).trans (finCongr (by decide))))
      ![0, 2, 0, 2] := by
    unfold PD.IsIsoVia; decide
  obtain ⟨L, hL, D, hP, hD⟩ := PD.PresentsSanity.isDiagramOfSphere_figureEight.1
  exact ⟨Int.isCoprime_iff_gcd_eq_one.2 (by decide), [2, 2], by simp [HasValue, fraction],
    hv.mapOrientation _, L, hL, D, hv.presents hP, hD⟩

/-- Non-example: no knot is `b(2, 1)`. -/
theorem not_isTwoBridgeLink_two_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ¬ IsTwoBridgeLink 2 1 K :=
  fun h => absurd (two_le_of_isTwoBridgeLink even_two h) (by omega)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The mirror image of `b(p, q)` is `b(p, -q)`. -/
theorem isTwoBridgeLink_neg_sphereMirror {p : ℕ} {q : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsTwoBridgeLink p q K) : IsTwoBridgeLink p (-q) K.sphereMirror := by
  obtain ⟨hc, a, ha, o, L, hL, hP⟩ := h
  refine ⟨hc.neg_right, a.map Neg.neg, ?_, ?_⟩
  · obtain ⟨ε, -, hε⟩ := fraction_map_neg a
    unfold HasValue at ha ⊢
    rw [hε]
    linear_combination -ε * ha
  have hm : (numerator (rationalTangle a)).mirror.IsDiagramOfSphere
      ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ K.sphereMirror :=
    ⟨L.mirror, by
      rw [SphereMirrorSanity.toSphere_mirror]
      exact SphereMirrorSanity.sphereMirror_isotopic hL, hP.mirror⟩
  have key : ∀ {P Q : PD} (_ : P = Q) (o₁ : P.Orientation), P.IsDiagramOfSphere o₁ K.sphereMirror →
      ∃ o₂ : Q.Orientation, Q.IsDiagramOfSphere o₂ K.sphereMirror := by
    rintro P _ rfl o₁ h
    exact ⟨o₁, h⟩
  exact key ((numerator_switchCrossings _).symm.trans
    (congrArg numerator (rationalAux_map_neg true a).symm)) _ hm

/-! ### The pillowcase -/

section Pillowcase

open Real Set

/-- On either side of the equator the pillowcase lies in the unit sphere. -/
theorem norm_pillowcase {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ) : ‖pillowcase ε x y‖ = 1 := by
  have hx := sin_sq_add_cos_sq (π * x)
  have hy := sin_sq_add_cos_sq (π * y)
  have h : 0 ≤ 1 - (cos (π * x) * cos (π * y)) ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (sin (π * x)), sq_nonneg (sin (π * y)), sq_nonneg (cos (π * x))]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, pillowcase, norm_smul, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_eq_abs, sq_abs,
    abs_inv, inv_pow, sq_sqrt zero_le_two, mul_pow ε, hε, sq_sqrt h]
  linear_combination (1 / 2 : ℝ) * hx * sin (π * y) ^ 2 + (1 / 2 : ℝ) * hy * (1 - cos (π * x) ^ 2)

/-- A number is an integer if the sine of its multiple by `π` vanishes. -/
theorem exists_intCast_eq_of_sin_eq_zero {x : ℝ} (h : sin (π * x) = 0) : ∃ n : ℤ, (n : ℝ) = x := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  exact ⟨n, mul_right_cancel₀ pi_ne_zero (hn.trans (mul_comm _ _))⟩

/-- Two points of the plane have the same image in the pillowcase exactly when a translation by an
even vector, possibly after the point reflection in the origin, carries the one to the other. -/
theorem pillowcase_eq_iff {ε x y x' y' : ℝ} :
    pillowcase ε x y = pillowcase ε x' y' ↔ ∃ a b : ℤ,
      (x' = 2 * a + x ∧ y' = 2 * b + y) ∨ (x' = 2 * a - x ∧ y' = 2 * b - y) := by
  constructor
  · intro h
    have hc : ∀ {x x' : ℝ}, cos (π * x) = cos (π * x') →
        ∃ a : ℤ, x' = 2 * a + x ∨ x' = 2 * a - x := fun {x x'} h => by
      obtain ⟨a, ha⟩ := cos_eq_cos_iff.1 h
      exact ⟨a, ha.imp (fun h => mul_left_cancel₀ pi_ne_zero (by linarith))
        fun h => mul_left_cancel₀ pi_ne_zero (by linarith)⟩
    have h' : ∀ i, pillowcase ε x y i = pillowcase ε x' y' i := fun i => by rw [h]
    obtain ⟨a, ha⟩ := hc (by simpa [pillowcase] using h' 0)
    obtain ⟨b, hb⟩ := hc (by simpa [pillowcase] using h' 1)
    have h3 : sin (π * x) * sin (π * y) = sin (π * x') * sin (π * y') := by
      simpa [pillowcase] using h' 3
    have hs : ∀ (a : ℤ) (x : ℝ), sin (π * (2 * a + x)) = sin (π * x) ∧
        sin (π * (2 * a - x)) = -sin (π * x) := fun a x => by
      rw [show π * (2 * a + x) = π * x + a * (2 * π) by ring, sin_add_int_mul_two_pi,
        show π * (2 * a - x) = -(π * x) + a * (2 * π) by ring, sin_add_int_mul_two_pi, sin_neg]
      exact ⟨rfl, rfl⟩
    have h0 : sin (π * x) * sin (π * y) = 0 → ∃ a b : ℤ,
        (x' = 2 * a + x ∧ y' = 2 * b + y) ∨ (x' = 2 * a - x ∧ y' = 2 * b - y) := fun h0 => by
      rcases mul_eq_zero.1 h0 with h0 | h0
      · obtain ⟨n, rfl⟩ := exists_intCast_eq_of_sin_eq_zero h0
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨a, b, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨a + n, b, .inr ⟨by push_cast; ring, rfl⟩⟩
        · exact ⟨a - n, b, .inl ⟨by push_cast; ring, rfl⟩⟩
        · exact ⟨a, b, .inr ⟨rfl, rfl⟩⟩
      · obtain ⟨n, rfl⟩ := exists_intCast_eq_of_sin_eq_zero h0
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨a, b, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, b - n, .inl ⟨rfl, by push_cast; ring⟩⟩
        · exact ⟨a, b + n, .inr ⟨rfl, by push_cast; ring⟩⟩
        · exact ⟨a, b, .inr ⟨rfl, rfl⟩⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ⟨a, b, .inl ⟨ha, hb⟩⟩
    · exact h0 (by rw [ha, hb, (hs a x).1, (hs b y).2] at h3; linarith)
    · exact h0 (by rw [ha, hb, (hs a x).2, (hs b y).1] at h3; linarith)
    · exact ⟨a, b, .inr ⟨ha, hb⟩⟩
  · rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have e : ∀ (a : ℤ) (x : ℝ), π * (2 * a + x) = π * x + a * (2 * π) := fun a x => by ring
      rw [pillowcase, pillowcase, e, e, cos_add_int_mul_two_pi, cos_add_int_mul_two_pi,
        sin_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    · have e : ∀ (a : ℤ) (x : ℝ), π * (2 * a - x) = -(π * x) + a * (2 * π) := fun a x => by ring
      rw [pillowcase, pillowcase, e, e, cos_add_int_mul_two_pi, cos_add_int_mul_two_pi,
        sin_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_neg, cos_neg, sin_neg, sin_neg,
        neg_mul_neg]

/-- The copy of the pillowcase for `ε` lies on the side of `ε` of the equator and meets it in the
four corners, the images of the points with integer coordinates. -/
theorem pillowcase_height {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ) :
    0 ≤ ε * pillowcase ε x y 2 ∧
      (pillowcase ε x y 2 = 0 ↔ ∃ a b : ℤ, (a : ℝ) = x ∧ (b : ℝ) = y) := by
  have h2 : pillowcase ε x y 2 = (√2)⁻¹ * (ε * √(1 - (cos (π * x) * cos (π * y)) ^ 2)) := by
    simp [pillowcase]
  have hx := sin_sq_add_cos_sq (π * x)
  have hy := sin_sq_add_cos_sq (π * y)
  have key : 1 - (cos (π * x) * cos (π * y)) ^ 2 =
      sin (π * x) ^ 2 + cos (π * x) ^ 2 * sin (π * y) ^ 2 := by
    linear_combination -hx - cos (π * x) ^ 2 * hy
  have key' : 1 - (cos (π * x) * cos (π * y)) ^ 2 =
      sin (π * y) ^ 2 + cos (π * y) ^ 2 * sin (π * x) ^ 2 := by
    linear_combination -hy - cos (π * y) ^ 2 * hx
  refine ⟨?_, ?_⟩
  · rw [h2, show ε * ((√2)⁻¹ * (ε * √(1 - (cos (π * x) * cos (π * y)) ^ 2))) =
      ε ^ 2 * ((√2)⁻¹ * √(1 - (cos (π * x) * cos (π * y)) ^ 2)) by ring, hε]
    positivity
  rw [h2, mul_eq_zero, or_iff_right (by positivity), mul_eq_zero,
    or_iff_right (by rintro rfl; simp at hε), sqrt_eq_zero (by rw [key]; positivity)]
  constructor
  · intro h
    have hz : ∀ {x : ℝ}, sin (π * x) ^ 2 ≤ 0 → ∃ n : ℤ, (n : ℝ) = x := fun {x} h =>
      exists_intCast_eq_of_sin_eq_zero
        (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
    obtain ⟨a, ha⟩ := hz (x := x) (by
      have : 0 ≤ cos (π * x) ^ 2 * sin (π * y) ^ 2 := by positivity
      linarith)
    obtain ⟨b, hb⟩ := hz (x := y) (by
      have : 0 ≤ cos (π * y) ^ 2 * sin (π * x) ^ 2 := by positivity
      linarith)
    exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, rfl, rfl⟩
    have hz : ∀ n : ℤ, sin (π * n) = 0 := fun n => by rw [mul_comm]; exact sin_int_mul_pi n
    rw [key, hz, hz]
    ring

/-- The arcs of Schubert's normal form above the equator are the two bridges, and those beneath it
the two arcs of direction `(q, p)`. -/
theorem mem_schubertArcs_iff {p : ℕ} {q : ℤ} {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    (0 < z.1 2 → (z ∈ schubertArcs p q ↔
      ∃ t ∈ Icc (0 : ℝ) 1, z.1 = pillowcase 1 t 0 ∨ z.1 = pillowcase 1 t 1)) ∧
    (z.1 2 < 0 → (z ∈ schubertArcs p q ↔ ∃ t ∈ Icc (0 : ℝ) 1,
      z.1 = pillowcase (-1) (q * t) (p * t) ∨ z.1 = pillowcase (-1) (q * t) (p * t + 1))) := by
  have hup : ∀ x y, 0 ≤ pillowcase 1 x y 2 := fun x y => by
    simpa using (pillowcase_height (one_pow 2) x y).1
  have hlo : ∀ x y, pillowcase (-1) x y 2 ≤ 0 := fun x y => by
    simpa using (pillowcase_height neg_one_sq x y).1
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, c, hc, e | e⟩
    · rcases hc with rfl | rfl
      exacts [⟨t, ht, .inl e⟩, ⟨t, ht, .inr e⟩]
    · exact absurd (e ▸ hlo _ _) h.not_ge
  · rintro ⟨t, ht, e | e⟩
    exacts [⟨t, ht, 0, by simp, .inl e⟩, ⟨t, ht, 1, by simp, .inl e⟩]
  · rintro ⟨t, ht, c, hc, e | e⟩
    · exact absurd (e ▸ hup _ _) h.not_ge
    · rcases hc with rfl | rfl
      exacts [⟨t, ht, .inl (by simpa using e)⟩, ⟨t, ht, .inr e⟩]
  · rintro ⟨t, ht, e | e⟩
    exacts [⟨t, ht, 0, by simp, .inr (by simpa using e)⟩, ⟨t, ht, 1, by simp, .inr e⟩]

/-- Passages beneath the bridges: for `0 < k < p` the arc beneath the equator that begins at
`(0, c)` passes at `t = k / p` beneath an inner point `s` of the bridge that begins at
`(0, (k + c) % 2)`.  It runs there in the direction `(q, p)` or `(-q, -p)` as `⌊k q / p⌋` is even or
odd. -/
theorem exists_passage {p : ℕ} {q k : ℤ} (hc : IsCoprime (p : ℤ) q) (hk : 0 < k) (hkp : k < p)
    (c : ℤ) : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ ε u : ℝ,
      pillowcase ε (q * (k / p + u)) (p * (k / p + u) + c) =
        pillowcase ε (s + (-1) ^ (k * q / p) * (q * u))
          (((k + c) % 2 : ℤ) + (-1) ^ (k * q / p) * (p * u)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
  have hpk : (p : ℝ) * (k / p) = k := by field_simp
  set n := k * q / p with hn
  obtain ⟨h0, h1⟩ : (0 : ℝ) < q * (k / p) - n ∧ (q * (k / p) - n : ℝ) < 1 := by
    have h1 : k * q % p + p * n = k * q := Int.emod_add_mul_ediv _ _
    have h2 : 0 < k * q % p := lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) fun h0 => by
      have h3 : (p : ℤ) ∣ k := hc.dvd_of_dvd_mul_right (Int.dvd_of_emod_eq_zero h0.symm)
      exact absurd (Int.le_of_dvd hk h3) (by omega)
    have h3 : k * q % p < p := Int.emod_lt_of_pos _ (by omega)
    have h5 : (q * (k / p) - n : ℝ) = ((k * q % p : ℤ) : ℝ) / p := by
      have h4 : ((k * q % p : ℤ) : ℝ) + p * n = k * q := by exact_mod_cast h1
      field_simp
      linarith
    rw [h5]
    exact ⟨div_pos (Int.cast_pos.2 h2) hp, (div_lt_one hp).2 (by exact_mod_cast h3)⟩
  have hm : (((k + c) % 2 : ℤ) : ℝ) = k + c - 2 * ((k + c) / 2 : ℤ) := by
    rw [Int.emod_def]
    push_cast
    ring
  rcases Int.even_or_odd' n with ⟨a, ha | ha⟩
  · have hσ : (-1 : ℝ) ^ n = 1 := Even.neg_one_zpow ⟨a, by omega⟩
    refine ⟨q * (k / p) - n, ⟨h0, h1⟩, fun ε u => pillowcase_eq_iff.2 ⟨-a, -((k + c) / 2),
      .inl ⟨?_, ?_⟩⟩⟩
    · rw [hσ, ha]; push_cast; ring
    · rw [hσ, hm]; push_cast; linear_combination -hpk
  · have hσ : (-1 : ℝ) ^ n = -1 := Odd.neg_one_zpow ⟨a, ha⟩
    refine ⟨n + 1 - q * (k / p), ⟨by linarith, by linarith⟩, fun ε u => pillowcase_eq_iff.2
      ⟨a + 1, k + c - (k + c) / 2, .inr ⟨?_, ?_⟩⟩⟩
    · rw [hσ, ha]; push_cast; ring
    · rw [hσ, hm]; push_cast; linear_combination hpk

end Pillowcase

/-! ### Schubert's oriented links -/

variable {p : ℕ} {q : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The position of the link `b(p, q)`, for the lemmas on links in a position. -/
theorem inPosition_of_isSchubertTwoBridge (h : IsSchubertTwoBridge p q K) :
    PillowLink.InPosition (PillowLink.arcs p q) (fun c t => PillowLink.pillowPoint 1 t c) K :=
  h.2.2

/-- For coprime `p` and `q` with `q` odd the link `b(p, q)` exists. -/
theorem exists_isSchubertTwoBridge (hc : IsCoprime (p : ℤ) q) (hq : Odd q) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd 2 p),
      IsSchubertTwoBridge p q K :=
  (PillowLink.exists_inPosition hc hq).imp fun _ h => ⟨hc, hq, h⟩

/-- The link `b(p, q)` has two components for even `p` and is a knot for odd `p`. -/
theorem components_of_isSchubertTwoBridge (h : IsSchubertTwoBridge p q K) :
    (Even p → n = 2) ∧ (Odd p → n = 1) := by
  rw [(inPosition_of_isSchubertTwoBridge h).eq_gcd h.1 h.2.1]
  exact ⟨fun hp => Nat.gcd_eq_left hp.two_dvd, fun hp => Nat.coprime_two_left.2 hp⟩

/-- The link `b(p, q)` is unique up to equivalence of oriented links, and every link equivalent to
it is `b(p, q)`. -/
theorem isSchubertTwoBridge_iff_equivalent {n' : ℕ}
    {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'} (h : IsSchubertTwoBridge p q K) :
    IsSchubertTwoBridge p q K' ↔ OrientedLinkEquivalent K' K :=
  ⟨fun h' => PillowLink.InPosition.equivalent_of_arcs h.1 h.2.1 h'.2.2 h.2.2,
    fun h' => ⟨h.1, h.2.1, PillowLink.InPosition.of_equivalent h' h.2.2⟩⟩

/-- The link `b(p, q)` depends on `q` modulo `2p` only. -/
theorem isSchubertTwoBridge_iff_of_modEq {q' : ℤ} (hq : q' ≡ q [ZMOD 2 * p]) :
    IsSchubertTwoBridge p q' K ↔ IsSchubertTwoBridge p q K := by
  have key : ∀ {q q' : ℤ}, q' ≡ q [ZMOD 2 * p] → IsSchubertTwoBridge p q K →
      IsSchubertTwoBridge p q' K := fun {q q'} hq h => by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hq.symm
    obtain rfl : q' = q + p * (2 * k) := by linear_combination hk
    exact ⟨h.1.add_mul_left_right _, h.2.1.add_even (by simp [parity_simps]),
      (inPosition_of_isSchubertTwoBridge h).of_modEq hq⟩
  exact ⟨key hq.symm, key hq⟩

/-- The link `b(p, q)` may be run backwards. -/
theorem isSchubertTwoBridge_reverse (h : IsSchubertTwoBridge p q K) :
    IsSchubertTwoBridge p q K.reverse :=
  ⟨h.1, h.2.1, (inPosition_of_isSchubertTwoBridge h).reverse h.2.1⟩

/-- For odd `p` the directions are no condition: a link is `b(p, q)` as soon as an
orientation-preserving homeomorphism of the sphere carries it onto the four arcs. -/
theorem isSchubertTwoBridge_iff_of_odd (hp : Odd p) :
    IsSchubertTwoBridge p q K ↔ IsCoprime (p : ℤ) q ∧ Odd q ∧
      ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        PreservesSphereOrientation g ∧ g '' K.carrier = schubertArcs p q := by
  refine ⟨fun ⟨hc, hq, g, hg, hA, _⟩ => ⟨hc, hq, g, hg, hA⟩, fun ⟨hc, hq, g, hg, hA⟩ => ?_⟩
  obtain ⟨K₀, h₀⟩ := exists_isSchubertTwoBridge hc hq
  obtain ⟨-, -, g₀, hg₀, hA₀, -⟩ := id h₀
  have hf : PreservesSphereOrientation (g.trans g₀.symm) :=
    Sphere.IsOrientationPreserving.comp isOpen_univ (Sphere.IsOrientationPreserving.symm
      (f := (Homeomorph.Set.univ _).trans (g₀.trans (Homeomorph.Set.univ _).symm))
      isOpen_univ isOpen_univ hg₀) hg
  obtain ⟨σ, ε, θ, hθ, h⟩ := PillowLink.exists_flip_of_image_carrier (K := K) (K' := K₀)
    (g.trans g₀.symm) (by
      rw [show ⇑(g.trans g₀.symm) = g₀.symm ∘ g from rfl, Set.image_comp, hA, ← hA₀,
        ← Set.image_comp, g₀.symm_comp_self, Set.image_id])
  have : Subsingleton (Fin (Int.gcd 2 p)) := by
    rw [show Int.gcd 2 p = 1 from Nat.coprime_two_left.2 hp]
    infer_instance
  by_cases hε : ∀ i, ε i = false
  · exact (isSchubertTwoBridge_iff_equivalent h₀).2
      ⟨_, σ, θ, hf, hθ, fun i t => by rw [h, hε, Link.flip_false]⟩
  · obtain ⟨j, hj⟩ := not_forall.1 hε
    refine (isSchubertTwoBridge_iff_equivalent (isSchubertTwoBridge_reverse h₀)).2
      ⟨_, σ, θ, hf, hθ, fun i t => ?_⟩
    obtain rfl : i = j := σ.injective (Subsingleton.elim _ _)
    rw [h, Link.reverse_apply, Bool.eq_true_of_not_eq_false hj, Link.flip_true]

/-- For even `p`, running one of the two components of `b(p, q)` backwards gives `b(p, q + p)`. -/
theorem isSchubertTwoBridge_add_self_reorient
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} (hp : Even p)
    (h : IsSchubertTwoBridge p q K) {ε : Fin 2 → Bool} (hε : ε 0 ≠ ε 1) :
    IsSchubertTwoBridge p (q + p) (K.reorient ε) :=
  ⟨by simpa using h.1.add_mul_left_right 1, h.2.1.add_even (by exact_mod_cast hp),
    (inPosition_of_isSchubertTwoBridge h).reorient h.1 h.2.1 hp hε⟩

/-- Examples: `b(p, 1)` is the torus link `T(2, p)`. -/
theorem isSchubertTwoBridge_torusLink (p : ℕ) : IsSchubertTwoBridge p 1 (torusLink 2 p) :=
  ⟨isCoprime_one_right, odd_one, PillowLink.inPosition_torusLink p⟩

/-- Example: the right trefoil is Schubert's `b(3, 1)`, and without its direction the `b(3, -1)`
named by a rational tangle. -/
theorem isSchubertTwoBridge_three_one_rightTrefoil :
    IsSchubertTwoBridge 3 1 rightTrefoil.toSphere ∧
      IsTwoBridgeLink 3 (-1) rightTrefoil.toSphere := by
  refine ⟨(isSchubertTwoBridge_iff_equivalent (isSchubertTwoBridge_torusLink 3)).2
    (PillowLink.equivalent_trans (PillowLink.orientedLinkEquivalent_of_isotopicB
      TorusSanity.rightTrefoil_isotopic_torusKnot_two_three)
      ⟨Homeomorph.refl _, finCongr (by decide), fun _ => OrderIso.refl ℝ,
        OrientationPreservingEquivalenceSanity.preservesSphereOrientation_refl, fun _ _ => rfl,
        fun i t => ?_⟩), isTwoBridgeLink_trefoils.2.1⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- Example: the two components of `b(2, 1)`, the torus link `T(2, 2)`, have linking number `1`. -/
theorem sphereLinkingNumber_two_one : IsSchubertTwoBridge 2 1 (torusLink 2 2) ∧
    (torusLink 2 2).sphereLinkingNumber ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 :=
  ⟨isSchubertTwoBridge_torusLink 2,
    TorusSanity.torusLink_two_two_component_and_sphereLinkingNumber.2⟩

/-- Linking numbers: for even `p` one component of `b(p, q)` passes beneath the bridge of the other
one for `k = 1, 3, …, p - 1`, and the linking number is the sum of the signs `(-1) ^ ⌊k q / p⌋` of
these passages. -/
theorem exists_sphereLinkingNumber_eq_sum (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, IsSchubertTwoBridge p q K ∧
      K.sphereLinkingNumber 0 1 =
        ∑ j ∈ Finset.range (p / 2), (((2 * j + 1) * q / p).negOnePow : ℤ) :=
  (PillowLink.exists_inPosition_sphereLinkingNumber hc hq hp).imp fun _ h => ⟨⟨hc, hq, h.1⟩, h.2⟩

/-- Examples: the two components of `b(14, 3)` have linking number `1`, those of `b(14, 17)` have
linking number `-1`. -/
theorem exists_sphereLinkingNumber_fourteen :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      IsSchubertTwoBridge 14 3 K ∧ K.sphereLinkingNumber 0 1 = 1) ∧
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      IsSchubertTwoBridge 14 17 K ∧ K.sphereLinkingNumber 0 1 = -1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨K, h, hK⟩ := exists_sphereLinkingNumber_eq_sum (p := 14) (q := 3)
      (by norm_num) (by decide) (by decide)
    exact ⟨K, h, hK.trans (by decide)⟩
  · obtain ⟨K, h, hK⟩ := exists_sphereLinkingNumber_eq_sum (p := 14) (q := 17)
      (by norm_num) (by decide) (by decide)
    exact ⟨K, h, hK.trans (by decide)⟩

/-- The mirror image of `b(p, q)` is `b(p, -q)`. -/
theorem isSchubertTwoBridge_neg_sphereMirror (h : IsSchubertTwoBridge p q K) :
    IsSchubertTwoBridge p (-q) K.sphereMirror :=
  ⟨h.1.neg_right, h.2.1.neg,
    PillowLink.inPosition_sphereMirror (inPosition_of_isSchubertTwoBridge h)⟩

/-- Directions and mirror images are kept apart: the Hopf link of the two axes of `ℂ²` is `b(2, 1)`
and not `b(2, -1)`, and with one component run backwards it is `b(2, -1)` and not `b(2, 1)`. -/
theorem isSchubertTwoBridge_hopfLink :
    IsSchubertTwoBridge 2 1 (HopfBook.link 1) ∧ ¬ IsSchubertTwoBridge 2 (-1) (HopfBook.link 1) ∧
      IsSchubertTwoBridge 2 (-1) (HopfBook.link (-1)) ∧
        ¬ IsSchubertTwoBridge 2 1 (HopfBook.link (-1)) := by
  have h : IsSchubertTwoBridge 2 1 (HopfBook.link 1) :=
    ⟨isCoprime_one_right, odd_one, PillowLink.inPosition_hopfLink⟩
  have h' : IsSchubertTwoBridge 2 (-1) (HopfBook.link (-1)) :=
    ⟨isCoprime_one_right.neg_right, odd_one.neg, PillowLink.inPosition_hopfLink_neg⟩
  exact ⟨h, fun hn => PillowLink.not_orientedLinkEquivalent_hopfLink_neg
      ((isSchubertTwoBridge_iff_equivalent h').1 hn), h',
    fun hn => PillowLink.not_orientedLinkEquivalent_hopfLink_neg
      (PillowLink.equivalent_symm ((isSchubertTwoBridge_iff_equivalent h).1 hn))⟩

end TwoBridgeLinkSanity

end Knot
