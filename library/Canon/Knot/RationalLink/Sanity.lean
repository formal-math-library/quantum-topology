/-
Tests for rational links.
-/
import Canon.Knot.RationalLink
import Canon.Knot.BridgeNumber.Witnesses.GeneratorBound
import Canon.Knot.Standard
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.TrefoilBridge
import Canon.Lemmas.Knot.TrefoilWithCircle

/-!
# Tests for rational links

* a knot is rational exactly when its bridge number is at most two;
* the unknot, both trefoils and the Hopf link are rational; some knot is not, nor is any link
  of three components or of none;
* rationality depends only on the isotopy class.
-/

namespace Knot.RationalLinkSanity

open scoped Manifold ContDiff

/-- The maxima of a knot, as in the definition and as `heightMaxima`. -/
lemma maxima_eq (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    {p | ∃ i t, K i t = p ∧ IsLocalMax (K.height i) t} = heightMaxima K := by
  ext p
  constructor
  · rintro ⟨i, t, h, hmax⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨t, h, hmax⟩
  · rintro ⟨t, h, hmax⟩
    exact ⟨0, t, h, hmax⟩

/-- A knot is rational exactly when its bridge number is at most two. -/
theorem knot_iff (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsRationalLink K ↔ bridgeNumber K ≤ 2 := by
  constructor
  · rintro ⟨-, K', h1, h2, h3⟩
    rw [maxima_eq] at h3
    have hfin := finite_heightMaxima K' h2
    have h4 := bridgeNumber_le_of_isMorse h1 h2 hfin.encard_eq_coe_toFinset_card
    rw [hfin.encard_eq_coe_toFinset_card, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
      Nat.cast_le] at h3
    exact h4.trans h3
  · intro h
    obtain ⟨K', h1, h2, h3⟩ := exists_isMorse_encard_eq_bridgeNumber K
    refine ⟨Or.inl rfl, K', h1, h2, ?_⟩
    rw [maxima_eq, h3, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
    exact h

/-- The unknot is rational. -/
theorem unknot_rational : IsRationalLink unknot :=
  (knot_iff _).2 (by rw [bridgeNumber_unknot]; exact one_le_two)

/-- Both trefoils are rational. -/
theorem trefoils_rational : IsRationalLink leftTrefoil ∧ IsRationalLink rightTrefoil :=
  ⟨(knot_iff _).2 bridgeNumber_leftTrefoil_le, (knot_iff _).2 bridgeNumber_rightTrefoil_le⟩

/-- The Hopf link is rational: sheared, each component has the height `sin t`. -/
theorem hopfLink_rational : IsRationalLink hopfLink := by
  set L := hopfLink.shear 0 1 with hL
  have hheight : ∀ i : Fin 2, L.height i = Real.sin := fun i => funext fun t => by
    show shearMap 0 1 (hopfCurve i t) 2 = _
    rw [shearMap_apply_two]
    fin_cases i <;> simp [hopfCurve]
  refine ⟨Or.inr rfl, L, hopfLink.isotopic_shear 0 1, fun i t h => ?_, ?_⟩
  · rw [hheight, Real.deriv_sin] at h ⊢
    rw [Real.deriv_cos]
    intro h0
    have := Real.sin_sq_add_cos_sq t
    rw [h, neg_eq_zero.1 h0] at this
    norm_num at this
  · refine le_trans (Set.encard_le_encard (t := {L 0 (Real.pi / 2), L 1 (Real.pi / 2)}) ?_)
      (by refine le_trans (Set.encard_insert_le _ _) ?_; rw [Set.encard_singleton]; rfl)
    rintro p ⟨i, t, rfl, ht⟩
    rw [hheight] at ht
    have hd : deriv Real.sin t = 0 := ht.deriv_eq_zero
    have hz : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
    have hdd := NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hz ht
    rw [Real.deriv_sin] at hd hdd
    rw [Real.deriv_cos] at hdd
    have hsq := Real.sin_sq_add_cos_sq t
    rw [hd] at hsq
    have hsin : Real.sin t = 1 := by nlinarith
    obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
      (a := t) (b := Real.pi / 2) (by rw [hd, Real.cos_pi_div_two])
      (by rw [hsin, Real.sin_pi_div_two])
    have hper : L i t = L i (Real.pi / 2) := by
      rw [show t = Real.pi / 2 + k * (2 * Real.pi) by linarith]
      exact (L.periodic i).int_mul k _
    rw [hper]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Some knot is not rational. -/
theorem exists_not_rational :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, ¬ IsRationalLink K := by
  obtain ⟨K, -, hK⟩ := exists_bridgeNumber_eq 2
  exact ⟨K, fun h => by have := (knot_iff K).1 h; omega⟩

/-- A link of three components is not rational. -/
theorem three_components (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3) :
    ¬ IsRationalLink L := fun h => by
  rcases h.1 with h1 | h1 <;> omega

/-- The empty link, whose height has no maximum at all, is not rational: the closure of a rational
tangle has a component. -/
theorem not_rational_of_no_component
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ IsRationalLink L := fun h => by
  rcases h.1 with h1 | h1 <;> omega

/-- A trefoil with a separated circle is not rational: it needs three maxima. -/
theorem trefoilWithVerticalCircle_not_rational : ¬ IsRationalLink trefoilWithVerticalCircle := by
  rintro ⟨-, L, h, hL, hle⟩
  have h3 := (three_le_encard_maxima_trefoilWithVerticalCircle h hL).trans hle
  exact absurd h3 (by decide)

/-- Rationality depends only on the isotopy class. -/
theorem of_isotopic {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : IsRationalLink K ↔ IsRationalLink K' := by
  rw [knot_iff, knot_iff, bridgeNumber_eq_of_isotopic h]

/-- The negative rational knots are the mirror images of the positive ones: rationality passes to
mirror images. -/
theorem mirror_rational (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsRationalLink K.mirror ↔ IsRationalLink K := by
  rw [knot_iff, knot_iff, bridgeNumber_mirror]

end Knot.RationalLinkSanity
