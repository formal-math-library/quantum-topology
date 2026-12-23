/-
Tests for the self-linking number of a framed knot.
-/
import Canon.Knot.SelfLinking
import Canon.Knot.Standard
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.BlackboardRepresentative

/-!
# Tests for the self-linking number

The self-linking number of a framed knot in `ℝ³` is tested for existence and uniqueness, against
the Gauss integral, against framed isotopy, on the plane circle with the fields that turn around
it, and on the blackboard framings of diagrams, where it is the writhe.
-/

noncomputable section

namespace Knot

namespace FramedLink

namespace SelfLinkingSanity

open scoped Manifold ContDiff

/-! ### Existence, uniqueness and the Gauss integral -/

/-- **The Gauss integral.**  The integer `z` is the self-linking number of a framed knot exactly
when, for all small `ε > 0`, the Gauss linking integral of the knot with its copy shifted by `ε`
along the field is `4π z`. -/
theorem isSelfLinkingNumber_iff_linkingIntegral
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z : ℤ} :
    K.IsSelfLinkingNumber z ↔ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * z := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · rintro ⟨ε₀, hε₀, h⟩
    refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
    obtain ⟨P, hP0, hP1, hz⟩ := h ε h0 h1
    rw [← hP1, ← hP0, ← hz]
    exact P.linkingIntegral_eq_four_pi_mul_linkingNumber h01
  · rintro ⟨ε₀, hε₀, h⟩
    exact K.exists_pos_forall_link_pushoff 0 hε₀ h

/-- **Every framed knot has exactly one self-linking number.** -/
theorem existsUnique_isSelfLinkingNumber (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! z : ℤ, K.IsSelfLinkingNumber z := by
  obtain ⟨k, ε₀, hε₀, h⟩ := K.exists_int_forall_linkingIntegral_pushoff
  refine ⟨k 0, isSelfLinkingNumber_iff_linkingIntegral.2
    ⟨ε₀, hε₀, fun ε h0 h1 => (h ε h0 h1 0).1⟩, fun z hz => ?_⟩
  obtain ⟨ε₁, hε₁, h'⟩ := isSelfLinkingNumber_iff_linkingIntegral.1 hz
  have e1 := (h (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _) 0).1
  have e2 := h' (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have e3 : (4 * Real.pi : ℝ) * z = 4 * Real.pi * k 0 := e2.symm.trans e1
  exact_mod_cast mul_left_cancel₀ hpi e3

/-- A framed knot has at most one self-linking number. -/
theorem isSelfLinkingNumber_unique {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z z' : ℤ}
    (h : K.IsSelfLinkingNumber z) (h' : K.IsSelfLinkingNumber z') : z = z' :=
  (existsUnique_isSelfLinkingNumber K).unique h h'

/-- **Shifting against the field.**  The linking number is the same if the knot is shifted in the
direction opposite to the field: for all small `ε > 0`, the knot and its copy shifted by `ε`
against the field are the two components of a link whose linking number is the self-linking
number. -/
theorem exists_pos_forall_link_sub_of_isSelfLinkingNumber
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z : ℤ} (h : K.IsSelfLinkingNumber z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        P 0 = K.toFun 0 ∧ (P 1 = fun t => K.toFun 0 t - ε • K.framing 0 t) ∧
          P.linkingNumber 0 1 = z := by
  obtain ⟨ε₁, hε₁, h1⟩ := isSelfLinkingNumber_iff_linkingIntegral.1 h
  obtain ⟨ε₂, hε₂, h2⟩ := K.exists_pos_forall_linkingIntegral_pushoff_neg
  have e : ∀ ε : ℝ, K.negFraming.pushoff 0 ε = fun t => K.toFun 0 t - ε • K.framing 0 t := by
    intro ε
    funext t
    simp [pushoff, negFraming_framing, sub_eq_add_neg]
  obtain ⟨ε₃, hε₃, h3⟩ := K.negFraming.exists_pos_forall_link_pushoff 0 (z := z)
    (lt_min hε₁ hε₂) fun ε h0 hle => by
      rw [pushoff_negFraming]
      exact (h2 ε h0 (hle.trans (min_le_right _ _)) 0).trans
        (h1 ε h0 (hle.trans (min_le_left _ _)))
  refine ⟨ε₃, hε₃, fun ε h0 hle => ?_⟩
  obtain ⟨P, hP0, hP1, hz⟩ := h3 ε h0 hle
  exact ⟨P, hP0, hP1.trans (e ε), hz⟩

/-! ### Framed isotopy -/

/-- Two framed knots have a self-linking number in common exactly when the Gauss linking
integrals with their small shifts agree. -/
theorem exists_isSelfLinkingNumber_and_iff {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} :
    (∃ z : ℤ, K.IsSelfLinkingNumber z ∧ K'.IsSelfLinkingNumber z) ↔
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin 1,
        linkingIntegral (K.toFun i) (K.pushoff i ε) =
          linkingIntegral (K'.toFun i) (K'.pushoff i ε) := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨ε₁, hε₁, h⟩ := isSelfLinkingNumber_iff_linkingIntegral.1 hz
    obtain ⟨ε₂, hε₂, h'⟩ := isSelfLinkingNumber_iff_linkingIntegral.1 hz'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 h1 i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact (h ε h0 (h1.trans (min_le_left _ _))).trans
      (h' ε h0 (h1.trans (min_le_right _ _))).symm
  · rintro ⟨ε₃, hε₃, h3⟩
    obtain ⟨z, hz, -⟩ := existsUnique_isSelfLinkingNumber K
    obtain ⟨ε₁, hε₁, h⟩ := isSelfLinkingNumber_iff_linkingIntegral.1 hz
    refine ⟨z, hz, isSelfLinkingNumber_iff_linkingIntegral.2
      ⟨min ε₁ ε₃, lt_min hε₁ hε₃, fun ε h0 h1 => ?_⟩⟩
    exact (h3 ε h0 (h1.trans (min_le_right _ _)) 0).symm.trans
      (h ε h0 (h1.trans (min_le_left _ _)))

/-- **The self-linking number is an invariant of framed knots**: framed knots that are isotopic as
framed knots have the same self-linking number. -/
theorem isSelfLinkingNumber_of_isotopic {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') {z : ℤ} (hz : K.IsSelfLinkingNumber z) : K'.IsSelfLinkingNumber z := by
  obtain ⟨z', h1, h2⟩ := exists_isSelfLinkingNumber_and_iff.2
    h.exists_pos_forall_linkingIntegral_pushoff_eq
  rwa [isSelfLinkingNumber_unique hz h1]

/-- **Framed knots are classified by the knot and the self-linking number**: two framed knots in
`ℝ³` are isotopic as framed knots exactly when their knots are isotopic and they have the same
self-linking number. -/
theorem isotopic_iff_isSelfLinkingNumber {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} :
    K.IsotopicB K' ↔ K.toLink.IsotopicB K'.toLink ∧
      ∃ z : ℤ, K.IsSelfLinkingNumber z ∧ K'.IsSelfLinkingNumber z := by
  rw [isotopic_iff_toLink_and_linkingIntegral_eq, exists_isSelfLinkingNumber_and_iff]

/-- **A framing is determined up to deformation by its self-linking number**: two fields on one
and the same knot give isotopic framed knots exactly when they have the same self-linking
number. -/
theorem isotopic_iff_of_toLink_eq {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.toLink = K'.toLink) :
    K.IsotopicB K' ↔ ∃ z : ℤ, K.IsSelfLinkingNumber z ∧ K'.IsSelfLinkingNumber z := by
  rw [isotopic_iff_isSelfLinkingNumber]
  exact and_iff_right (Link.IsotopicB.of_eq h)

/-- The self-linking number only depends on the direction of the field across the knot: adding to
the field a multiple of the velocity of the knot does not change it.  In particular a field has
the self-linking number of its part normal to the knot. -/
theorem isSelfLinkingNumber_of_framing_eq_add_tangent
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : K.toLink = K'.toLink) (g : ℝ → ℝ)
    (hv : ∀ t, K'.framing 0 t = K.framing 0 t + g t • deriv (K.toFun 0) t) {z : ℤ}
    (hz : K.IsSelfLinkingNumber z) : K'.IsSelfLinkingNumber z := by
  refine isSelfLinkingNumber_of_isotopic
    (isotopic_add_tangent K K' (fun i t => ?_) (fun _ => g) fun i t => ?_) hz
  · show K.toLink.toFun i t = K'.toLink.toFun i t
    rw [hL]
  · rw [Subsingleton.elim i 0]
    exact hv t

/-- The self-linking number does not change if the field is multiplied by a positive function. -/
theorem isSelfLinkingNumber_of_framing_eq_smul
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : K.toLink = K'.toLink) (c : ℝ → ℝ)
    (hc : ∀ t, 0 < c t) (hv : ∀ t, K'.framing 0 t = c t • K.framing 0 t) {z : ℤ}
    (hz : K.IsSelfLinkingNumber z) : K'.IsSelfLinkingNumber z := by
  refine isSelfLinkingNumber_of_isotopic (isotopic_of_framing_segment K K' (fun i t => ?_)
    fun u hu i t a ha => ?_) hz
  · show K.toLink.toFun i t = K'.toLink.toFun i t
    rw [hL]
  · rw [Subsingleton.elim i 0, hv t, smul_smul, ← add_smul] at ha
    have hpos : 0 < 1 - u + u * c t := by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 (hc t)
        linarith [hu.2]
    refine K.not_tangent 0 t ((1 - u + u * c t)⁻¹ * a) ?_
    rw [← smul_smul, ← ha, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The framed knot with the opposite field has the same self-linking number. -/
theorem isSelfLinkingNumber_of_framing_eq_neg {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : K.toLink = K'.toLink) (hv : ∀ t, K'.framing 0 t = -K.framing 0 t) {z : ℤ}
    (hz : K.IsSelfLinkingNumber z) : K'.IsSelfLinkingNumber z := by
  have e : K' = K.negFraming := by
    refine ext' (fun i t => ?_) fun i t => ?_
    · show K'.toLink.toFun i t = K.toLink.toFun i t
      rw [hL]
    · rw [Subsingleton.elim i 0, hv t, negFraming_framing]
  rw [e]
  exact isSelfLinkingNumber_of_isotopic K.isotopic_negFraming.symm hz

/-! ### Twists: every integer is a self-linking number -/

/-- **Each full twist of the field adds one.**  Turning the field of a framed knot by `k` more
full twists about the knot raises the self-linking number by `k`. -/
theorem isSelfLinkingNumber_twist {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z : ℤ}
    (hz : K.IsSelfLinkingNumber z) (k : Fin 1 → ℤ) :
    (K.twist k).IsSelfLinkingNumber (z + k 0) := by
  obtain ⟨ε₁, hε₁, h⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist k
  obtain ⟨ε₂, hε₂, h'⟩ := isSelfLinkingNumber_iff_linkingIntegral.1 hz
  refine isSelfLinkingNumber_iff_linkingIntegral.2
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 h1 => ?_⟩
  have e1 : linkingIntegral (K.toFun 0) ((K.twist k).pushoff 0 ε) =
      linkingIntegral (K.toFun 0) (K.pushoff 0 ε) + 4 * Real.pi * k 0 :=
    h ε h0 (h1.trans (min_le_left _ _)) 0
  have e2 : linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * z :=
    h' ε h0 (h1.trans (min_le_right _ _))
  have e3 : linkingIntegral ((K.twist k).toFun 0)
      (fun t => (K.twist k).toFun 0 t + ε • (K.twist k).framing 0 t) =
      linkingIntegral (K.toFun 0) ((K.twist k).pushoff 0 ε) := rfl
  rw [e3, e1, e2]
  push_cast
  ring

/-- **The self-linking number can be arbitrary**: on the knot of a framed knot there is, for every
integer `z`, a field with self-linking number `z`. -/
theorem exists_isSelfLinkingNumber (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (z : ℤ) :
    ∃ K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K'.toLink = K.toLink ∧ K'.IsSelfLinkingNumber z := by
  obtain ⟨z₀, hz₀, -⟩ := existsUnique_isSelfLinkingNumber K
  refine ⟨K.twist fun _ => z - z₀, rfl, ?_⟩
  have h := isSelfLinkingNumber_twist hz₀ fun _ => z - z₀
  rwa [add_sub_cancel] at h

/-! ### The plane circle -/

/-- A framed knot in the plane `z = 0` whose field lies in that plane has self-linking number `0`:
the knot and its shifted copy lie in one plane. -/
theorem isSelfLinkingNumber_zero_of_flat {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K.toFun 0 t 2 = 0) (hv : ∀ t, K.framing 0 t 2 = 0) : K.IsSelfLinkingNumber 0 :=
  isSelfLinkingNumber_iff_linkingIntegral.2 ⟨1, one_pos, fun ε _ _ => by
    rw [Int.cast_zero, mul_zero]
    exact K.linkingIntegral_pushoff_eq_zero_of_flat 0 hK hv ε⟩

/-- **The plane circle with a field that turns `k` times around it has self-linking number `-k`.**
The field at the point `(cos t, sin t, 0)` of the circle is
`cos (k t) (cos t, sin t, 0) + sin (k t) (0, 0, 1)`; for `k = 0` it is the field of position
vectors, with self-linking number `0`. -/
theorem isSelfLinkingNumber_unknot_twisted (k : ℤ)
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.toLink = unknot)
    (hv : ∀ t : ℝ, K.framing 0 t =
      !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)]) :
    K.IsSelfLinkingNumber (-k) :=
  isSelfLinkingNumber_iff_linkingIntegral.2
    (exists_pos_forall_linkingIntegral_pushoff_unknot k hK hv)

/-- For every integer `k` the plane circle does carry the field that turns `k` times around it,
and this framed knot has self-linking number `-k`. -/
theorem exists_unknot_twisted_isSelfLinkingNumber (k : ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = unknot ∧
      (∀ t : ℝ, K.framing 0 t =
        !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)]) ∧
      K.IsSelfLinkingNumber (-k) := by
  obtain ⟨K, hK, hv⟩ := exists_unknot_twisted k
  exact ⟨K, hK, hv, isSelfLinkingNumber_unknot_twisted k hK hv⟩

/-- Fields on the plane circle that turn different numbers of times around it give framed knots
that are not isotopic: the circle with the field that turns once is a framed knot different from
the circle with the field of position vectors. -/
theorem not_isotopic_unknot_twisted {k k' : ℤ} (hk : k ≠ k')
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.toLink = unknot)
    (hv : ∀ t : ℝ, K.framing 0 t =
      !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)])
    (hK' : K'.toLink = unknot)
    (hv' : ∀ t : ℝ, K'.framing 0 t =
      !₂[Real.cos (k' * t) * Real.cos t, Real.cos (k' * t) * Real.sin t, Real.sin (k' * t)]) :
    ¬ K.IsotopicB K' := fun h =>
  hk (neg_injective (isSelfLinkingNumber_unique
    (isSelfLinkingNumber_of_isotopic h (isSelfLinkingNumber_unknot_twisted k hK hv))
    (isSelfLinkingNumber_unknot_twisted k' hK' hv')))

/-! ### The blackboard framing: the writhe -/

/-- **The self-linking number of the blackboard framing of a knot diagram is the writhe of the
diagram.**  Here the framed knot has the constant vertical field and the diagram is the vertical
projection of its knot. -/
theorem isSelfLinkingNumber_writhe {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsBlackboard) {D : Diagram.PlaneDiagram 1} (hD : D.IsProjectionOf K.toLink) :
    K.IsSelfLinkingNumber D.writhe := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_linkingIntegral_pushoff_of_isBlackboard hK hD
  exact isSelfLinkingNumber_iff_linkingIntegral.2 ⟨ε₀ / 2, half_pos hε₀, fun ε h0 h1 =>
    h ε h0 (h1.trans_lt (half_lt_self hε₀))⟩

/-- **Every framed knot is drawn by a diagram whose writhe is its self-linking number**: it is
isotopic, as a framed knot, to a knot with the blackboard framing of a diagram, and the writhe of
such a diagram is the self-linking number. -/
theorem exists_isBlackboard_writhe_eq_of_isSelfLinkingNumber
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z : ℤ} (hz : K.IsSelfLinkingNumber z) :
    ∃ (D : Diagram.PlaneDiagram 1) (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsProjectionOf K'.toLink ∧ K'.IsBlackboard ∧ K.IsotopicB K' ∧ D.writhe = z := by
  obtain ⟨D, K', hD, hK', h⟩ := K.exists_isProjectionOf_isBlackboard_isotopic
  exact ⟨D, K', hD, hK', h, isSelfLinkingNumber_unique (isSelfLinkingNumber_writhe hK' hD)
    (isSelfLinkingNumber_of_isotopic h hz)⟩

/-- The left trefoil with the blackboard framing has self-linking number `-3`: its diagram has
three negative crossings. -/
theorem isSelfLinkingNumber_leftTrefoil {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsBlackboard) (hL : K.toLink = leftTrefoil) : K.IsSelfLinkingNumber (-3) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_linkingIntegral_pushoff_leftTrefoil_of_isBlackboard hK hL
  refine isSelfLinkingNumber_iff_linkingIntegral.2 ⟨ε₀ / 2, half_pos hε₀, fun ε h0 h1 => ?_⟩
  rw [h ε h0 (h1.trans_lt (half_lt_self hε₀))]
  norm_num

/-- The right trefoil with the blackboard framing has self-linking number `3`. -/
theorem isSelfLinkingNumber_rightTrefoil {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsBlackboard) (hL : K.toLink = rightTrefoil) : K.IsSelfLinkingNumber 3 := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_linkingIntegral_pushoff_rightTrefoil_of_isBlackboard hK hL
  refine isSelfLinkingNumber_iff_linkingIntegral.2 ⟨ε₀ / 2, half_pos hε₀, fun ε h0 h1 => ?_⟩
  rw [h ε h0 (h1.trans_lt (half_lt_self hε₀))]
  norm_num

/-- The two trefoils do carry the blackboard framing, with self-linking numbers `-3` and `3`; the
number `3` is not the self-linking number of the left trefoil with the blackboard framing. -/
theorem exists_isBlackboard_trefoil_isSelfLinkingNumber :
    (∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsBlackboard ∧ K.toLink = leftTrefoil ∧ K.IsSelfLinkingNumber (-3) ∧
        ¬ K.IsSelfLinkingNumber 3) ∧
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsBlackboard ∧ K.toLink = rightTrefoil ∧ K.IsSelfLinkingNumber 3 := by
  obtain ⟨K, hK, hL⟩ := exists_isBlackboard_leftTrefoil
  obtain ⟨K', hK', hL'⟩ := exists_isBlackboard_rightTrefoil
  have h := isSelfLinkingNumber_leftTrefoil hK hL
  exact ⟨⟨K, hK, hL, h, fun h3 => by have := isSelfLinkingNumber_unique h h3; omega⟩,
    ⟨K', hK', hL', isSelfLinkingNumber_rightTrefoil hK' hL'⟩⟩

end SelfLinkingSanity

end FramedLink

end Knot

end
