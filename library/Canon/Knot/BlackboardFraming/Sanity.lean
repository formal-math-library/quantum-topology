/-
Tests for `Canon.Knot.BlackboardFraming`: the blackboard framing of a knot with respect to a
plane.
-/
import Canon.Knot.BlackboardFraming
import Canon.Diagram.Blackboard
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Knot.BlackboardRepresentative
import Canon.Lemmas.Knot.BlackboardSelfLinking
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PlaneFraming

noncomputable section

namespace Knot

namespace FramedLink

namespace PlaneBlackboard

open scoped Manifold ContDiff InnerProductSpace

/-! ### The condition in terms of a normal vector of the plane -/

/-- For a plane whose direction is the orthogonal complement of the line spanned by `n ≠ 0`, the
blackboard framing is the field normal to the knot and to `n`, and the condition on the
projection says that no velocity of the knot is a multiple of `n`. -/
theorem isBlackboardIn_iff_of_direction_eq (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (hP : P.direction = (ℝ ∙ n)ᗮ) :
    K.IsBlackboardIn P ↔
      ∀ t, (∀ c : ℝ, deriv (K.toFun 0) t ≠ c • n) ∧
        ⟪K.framing 0 t, deriv (K.toFun 0) t⟫_ℝ = 0 ∧ ⟪K.framing 0 t, n⟫_ℝ = 0 := by
  have h2 : Module.finrank ℝ P.direction = 2 := by
    rw [← direction_planeThrough 0 n] at hP
    rw [hP]
    exact finrank_direction_planeThrough 0 hn
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 3), w ∉ P.directionᗮ ↔ ∀ c : ℝ, w ≠ c • n := by
    intro w
    rw [hP, ← direction_planeThrough 0 n, mem_orthogonal_direction_planeThrough, not_exists]
  have h3 : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ P.direction ↔ ⟪w, n⟫_ℝ = 0 := by
    intro w
    rw [hP]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left
  constructor
  · intro h t
    exact ⟨(h1 _).1 (h.2 t).1, (h.2 t).2.1, (h3 _).1 (h.2 t).2.2⟩
  · intro h
    exact ⟨h2, fun t => ⟨(h1 _).2 (h t).1, (h t).2.1, (h3 _).2 (h t).2.2⟩⟩

/-- The blackboard framing with respect to the plane through `p` with normal vector `n ≠ 0`: no
velocity of the knot is a multiple of `n`, and the field is perpendicular to the knot and
to `n`. -/
theorem isBlackboardIn_planeThrough_iff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (p : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0) :
    K.IsBlackboardIn (planeThrough p n) ↔
      ∀ t, (∀ c : ℝ, deriv (K.toFun 0) t ≠ c • n) ∧
        ⟪K.framing 0 t, deriv (K.toFun 0) t⟫_ℝ = 0 ∧ ⟪K.framing 0 t, n⟫_ℝ = 0 :=
  isBlackboardIn_iff_of_direction_eq K hn (direction_planeThrough p n)

/-- The blackboard framing with respect to a horizontal plane `z = a`: the knot has no vertical
tangent line, and the field is horizontal and perpendicular to the knot. -/
theorem isBlackboardIn_horizontalPlane_iff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (a : ℝ) :
    K.IsBlackboardIn (horizontalPlane a) ↔
      ∀ t, (∀ c : ℝ, deriv (K.toFun 0) t ≠ c • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) ∧
        ⟪K.framing 0 t, deriv (K.toFun 0) t⟫_ℝ = 0 ∧ K.framing 0 t 2 = 0 := by
  have hn : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
  rw [horizontalPlane, isBlackboardIn_planeThrough_iff K _ hn]
  simp only [inner_right_single_two]

/-- Every plane is the plane through any of its points with some nonzero normal vector, so that
the two preceding descriptions cover all blackboard framings. -/
theorem exists_normal_of_isBlackboardIn {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (h : K.IsBlackboardIn P) :
    ∃ n : EuclideanSpace ℝ (Fin 3), n ≠ 0 ∧ P.direction = (ℝ ∙ n)ᗮ :=
  exists_direction_eq_orthogonal_span h.1

/-- Only the direction of the plane matters: parallel planes give the same blackboard
framings. -/
theorem isBlackboardIn_iff_of_direction_eq_direction
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    {P P' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (h : P.direction = P'.direction) :
    K.IsBlackboardIn P ↔ K.IsBlackboardIn P' := by
  unfold IsBlackboardIn
  rw [h]

/-- The whole space is not a plane: no framed knot carries a blackboard framing with respect
to it. -/
theorem not_isBlackboardIn_top (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ K.IsBlackboardIn ⊤ := by
  intro h
  have h2 := h.1
  rw [AffineSubspace.direction_top, finrank_top] at h2
  simp at h2

/-- A line is not a plane: no framed knot carries a blackboard framing with respect to the line
through `p` in the direction `n`. -/
theorem not_isBlackboardIn_line (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (p n : EuclideanSpace ℝ (Fin 3)) : ¬ K.IsBlackboardIn (AffineSubspace.mk' p (ℝ ∙ n)) := by
  intro h
  have h2 := h.1
  rw [AffineSubspace.direction_mk'] at h2
  have h1 : Module.finrank ℝ (ℝ ∙ n) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({n} : Set (EuclideanSpace ℝ (Fin 3)))
  omega

/-! ### Existence and uniqueness -/

/-- **Existence.**  A knot has a blackboard framing with respect to the plane `P` exactly when
`P` is a plane and no velocity of the knot is perpendicular to `P`, that is, when the orthogonal
projection of the knot to `P` has nowhere vanishing velocity. -/
theorem exists_isBlackboardIn_iff
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    (∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = L ∧ K.IsBlackboardIn P) ↔
      Module.finrank ℝ P.direction = 2 ∧ ∀ t, deriv (L 0) t ∉ P.directionᗮ := by
  constructor
  · rintro ⟨K, rfl, h⟩
    exact ⟨h.1, fun t => (h.2 t).1⟩
  · rintro ⟨h2, hreg⟩
    obtain ⟨n, hn, hP⟩ := exists_direction_eq_orthogonal_span h2
    have hreg' : ∀ i t (c : ℝ), deriv (L i) t ≠ c • n := by
      intro i t c hc
      rw [Subsingleton.elim i 0] at hc
      apply hreg t
      rw [hP, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
      exact ⟨c, hc.symm⟩
    refine ⟨crossFramed L n hn hreg', rfl,
      (isBlackboardIn_iff_of_direction_eq _ hn hP).2 fun t => ⟨hreg' 0 t, ?_, ?_⟩⟩
    · exact inner_cross_right n _
    · exact inner_cross_left n _

/-- **Uniqueness of the line field.**  Two blackboard framings of one knot with respect to one
plane are proportional at every point, by a nonzero factor: the conditions fix the line spanned
by the vector of the field. -/
theorem exists_framing_eq_smul_of_isBlackboardIn
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (h : K.IsBlackboardIn P)
    (h' : K'.IsBlackboardIn P) (hL : K.toLink = K'.toLink) (t : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ K'.framing 0 t = c • K.framing 0 t := by
  obtain ⟨n, hn, hP⟩ := exists_direction_eq_orthogonal_span h.1
  have hd : deriv (K'.toFun 0) t = deriv (K.toFun 0) t := by
    show deriv (K'.toLink.toFun 0) t = deriv (K.toLink.toFun 0) t
    rw [hL]
  obtain ⟨h1, h2, h3⟩ := (isBlackboardIn_iff_of_direction_eq K hn hP).1 h t
  obtain ⟨-, h2', h3'⟩ := (isBlackboardIn_iff_of_direction_eq K' hn hP).1 h' t
  rw [hd] at h2'
  obtain ⟨a, ha⟩ := exists_eq_smul_cross hn h1 h2 h3
  obtain ⟨b, hb⟩ := exists_eq_smul_cross hn h1 h2' h3'
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact K.framing_ne_zero 0 t (by simpa using ha)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact K'.framing_ne_zero 0 t (by simpa using hb)
  refine ⟨b / a, div_ne_zero hb0 ha0, ?_⟩
  rw [hb, ha, smul_smul, div_mul_cancel₀ _ ha0]

/-- A blackboard framing with respect to a plane with normal vector `n` is isotopic to the
constant field `n`: the field that lies flat in the plane of the drawing and the field that
points out of it frame the knot in the same way. -/
theorem isotopic_blackboard_of_isBlackboardIn {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (hP : P.direction = (ℝ ∙ n)ᗮ) (h : K.IsBlackboardIn P) :
    ∃ hn' : ∀ i t (c : ℝ), n ≠ c • deriv (K.toLink i) t,
      K.IsotopicB (blackboard K.toLink n hn') := by
  have hK := (isBlackboardIn_iff_of_direction_eq K hn hP).1 h
  have e1 : ∀ i t (c : ℝ), n ≠ c • deriv (K.toLink i) t := fun i t c => by
    rw [Subsingleton.elim i 0]
    exact ne_smul_of_ne_smul hn (hK t).1 c
  refine ⟨e1, K.isotopic_blackboard_of_inner_eq_zero n e1 (fun i t => ?_) fun i t => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact (hK t).2.1
  · rw [Subsingleton.elim i 0]
    exact (hK t).2.2

/-- **Uniqueness up to isotopy.**  Two blackboard framings of one knot with respect to one plane
give isotopic framed knots, so that the blackboard framing of a projection is one framing of the
knot. -/
theorem isotopic_of_isBlackboardIn {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (h : K.IsBlackboardIn P)
    (h' : K'.IsBlackboardIn P) (hL : K.toLink = K'.toLink) : K.IsotopicB K' := by
  obtain ⟨n, hn, hP⟩ := exists_direction_eq_orthogonal_span h.1
  obtain ⟨e1, iso1⟩ := isotopic_blackboard_of_isBlackboardIn hn hP h
  obtain ⟨e2, iso2⟩ := isotopic_blackboard_of_isBlackboardIn hn hP h'
  have e : blackboard K.toLink n e1 = blackboard K'.toLink n e2 :=
    ext' (fun i t => by
      show K.toLink.toFun i t = K'.toLink.toFun i t
      rw [hL]) fun _ _ => rfl
  exact iso1.trans ((IsotopicB.of_eq e).trans iso2.symm)

/-- **The band lies flat on the plane.**  For a blackboard framing with respect to `P`, the
orthogonal projections to the direction of `P` of the velocity of the knot and of the vector of
the field are linearly independent at every point: the projection to the plane does not crush
the band spanned by the field. -/
theorem linearIndependent_starProjection_of_isBlackboardIn
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (h : K.IsBlackboardIn P) (t : ℝ) :
    LinearIndependent ℝ ![P.direction.starProjection (deriv (K.toFun 0) t),
      P.direction.starProjection (K.framing 0 t)] := by
  have e1 : P.direction.starProjection (K.framing 0 t) = K.framing 0 t :=
    Submodule.starProjection_eq_self_iff.2 (h.2 t).2.2
  have e2 : P.direction.starProjection (deriv (K.toFun 0) t) ≠ 0 := fun h0 =>
    (h.2 t).1 ((Submodule.starProjection_apply_eq_zero_iff _).1 h0)
  have e3 : ⟪P.direction.starProjection (deriv (K.toFun 0) t), K.framing 0 t⟫_ℝ = 0 := by
    rw [Submodule.inner_starProjection_left_eq_right, e1, real_inner_comm]
    exact (h.2 t).2.1
  rw [LinearIndependent.pair_iff, e1]
  intro a b hab
  have ha : a = 0 := by
    have h1 := congrArg
      (fun w => ⟪P.direction.starProjection (deriv (K.toFun 0) t), w⟫_ℝ) hab
    simp only [inner_add_right, inner_smul_right, e3, mul_zero, add_zero, inner_zero_right]
      at h1
    exact (mul_eq_zero.1 h1).resolve_right fun h0 => e2 (inner_self_eq_zero.1 h0)
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add] at hab
  exact (smul_eq_zero.1 hab).resolve_right (K.framing_ne_zero 0 t)

/-! ### The horizontal planes: the vertical field, the self-linking number and the writhe -/

/-- A blackboard framing with respect to a horizontal plane is a horizontal field perpendicular
to the knot. -/
theorem horizontal_of_isBlackboardIn {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a : ℝ}
    (h : K.IsBlackboardIn (horizontalPlane a)) (i : Fin 1) (t : ℝ) :
    K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0 := by
  rw [Subsingleton.elim i 0]
  exact ⟨((isBlackboardIn_horizontalPlane_iff K a).1 h t).2.2,
    ((isBlackboardIn_horizontalPlane_iff K a).1 h t).2.1⟩

/-- Under a blackboard framing with respect to a horizontal plane, the knot has no vertical
tangent line. -/
theorem vertical_ne_smul_of_isBlackboardIn {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a : ℝ}
    (h : K.IsBlackboardIn (horizontalPlane a)) (i : Fin 1) (t c : ℝ) :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (K.toLink i) t := by
  rw [Subsingleton.elim i 0]
  exact ne_smul_of_ne_smul (by simp) ((isBlackboardIn_horizontalPlane_iff K a).1 h t).1 c

/-- **The two forms of the blackboard framing agree.**  A knot framed by a field that is normal
to it and parallel to a horizontal plane is isotopic, as a framed knot, to the same knot framed
by the constant vertical field, the blackboard framing `Knot.FramedLink.IsBlackboard` of link
diagrams. -/
theorem isotopic_of_isBlackboardIn_of_isBlackboard
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a : ℝ}
    (h : K.IsBlackboardIn (horizontalPlane a)) (h' : K'.IsBlackboard)
    (hL : K.toLink = K'.toLink) : K.IsotopicB K' := by
  have hn := vertical_ne_smul_of_isBlackboardIn h
  have iso := K.isotopic_blackboard_of_inner_eq_zero (EuclideanSpace.single 2 1) hn
    (fun i t => (horizontal_of_isBlackboardIn h i t).2)
    (fun i t => by rw [inner_right_single_two]; exact (horizontal_of_isBlackboardIn h i t).1)
  have e : blackboard K.toLink (EuclideanSpace.single 2 1) hn = K' :=
    (isBlackboard_blackboard K.toLink hn).eq h' hL
  rw [← e]
  exact iso

/-- A knot has a blackboard framing with respect to a horizontal plane exactly when it can be
framed by the constant vertical field: both say that the knot has no vertical tangent line. -/
theorem exists_isBlackboardIn_horizontalPlane_iff
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a : ℝ) :
    (∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        K.toLink = L ∧ K.IsBlackboardIn (horizontalPlane a)) ↔
      ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = L ∧ K.IsBlackboard := by
  constructor
  · rintro ⟨K, rfl, h⟩
    exact ⟨blackboard K.toLink (EuclideanSpace.single 2 1)
      (vertical_ne_smul_of_isBlackboardIn h), rfl, isBlackboard_blackboard _ _⟩
  · rintro ⟨K, rfl, h⟩
    have hreg : ∀ i t (c : ℝ), deriv (K.toLink i) t ≠
        c • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := fun i t c =>
      ne_smul_of_ne_smul (K.toLink.deriv_ne_zero i t) (fun c' => h.not_tangent i t c') c
    refine ⟨crossFramed K.toLink (EuclideanSpace.single 2 1) (by simp) hreg, rfl,
      (isBlackboardIn_horizontalPlane_iff _ a).2 fun t => ⟨hreg 0 t, inner_cross_right _ _, ?_⟩⟩
    show cross (EuclideanSpace.single 2 1) (deriv (K.toLink 0) t) 2 = 0
    simp [cross]

/-- **The blackboard framing of a plane diagram.**  A plane diagram `D`, taken with its
blackboard framing in the sense of `Diagram.PlaneDiagram.IsBlackboardProjectionOf`, is the picture
of the framed knot `K` exactly when `D` is the vertical projection of the knot of `K` and `K`
carries the blackboard framing with respect to a horizontal plane. -/
theorem isBlackboardProjectionOf_iff {D : Diagram.PlaneDiagram 1}
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (a : ℝ) :
    D.IsBlackboardProjectionOf K ↔
      D.IsProjectionOf K.toLink ∧ K.IsBlackboardIn (horizontalPlane a) := by
  constructor
  · rintro ⟨hD, hK⟩
    refine ⟨hD, (isBlackboardIn_horizontalPlane_iff K a).2 fun t => ⟨?_, (hK 0 t).2, (hK 0 t).1⟩⟩
    exact ne_smul_of_ne_smul (K.toLink.deriv_ne_zero 0 t)
      fun c => hD.vertical_ne_smul_deriv 0 t c
  · rintro ⟨hD, h⟩
    exact ⟨hD, horizontal_of_isBlackboardIn h⟩

/-- **The self-linking number of the blackboard framing is the writhe.**  Let the knot diagram
`D` be the vertical projection of the knot of a framed knot `K` that carries the blackboard
framing with respect to a horizontal plane.  Then for every small `ε > 0` the Gauss linking
integral of the knot and of its push-off by `ε` along the field is `4π` times the writhe
of `D`. -/
theorem exists_pos_linkingIntegral_pushoff_eq_writhe
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a : ℝ} {D : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (h : K.IsBlackboardIn (horizontalPlane a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * (D.writhe : ℝ) :=
  hD.exists_pos_linkingIntegral_pushoff (horizontal_of_isBlackboardIn h)

/-- A knot that lies in a horizontal plane has self-linking number `0` with its blackboard
framing in that plane: the knot and its push-offs are coplanar. -/
theorem linkingIntegral_pushoff_eq_zero_of_planar
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a : ℝ} (hK : ∀ t, K.toFun 0 t 2 = 0)
    (h : K.IsBlackboardIn (horizontalPlane a)) (ε : ℝ) :
    linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) = 0 :=
  K.linkingIntegral_pushoff_eq_zero_of_flat 0 hK
    (fun t => (horizontal_of_isBlackboardIn h 0 t).1) ε

/-- The left trefoil has a blackboard framing with respect to every horizontal plane. -/
theorem exists_isBlackboardIn_leftTrefoil (a : ℝ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.toLink = leftTrefoil ∧ K.IsBlackboardIn (horizontalPlane a) :=
  (exists_isBlackboardIn_horizontalPlane_iff leftTrefoil a).2
    ⟨blackboard leftTrefoil (EuclideanSpace.single 2 1)
      Diagram.Example.trefoilPlane_isProjectionOf.vertical_ne_smul_deriv, rfl,
      isBlackboard_blackboard _ _⟩

/-- The left trefoil with the blackboard framing of its diagram seen from above has self-linking
number `-3`, the writhe of the diagram with three negative crossings: for every small `ε > 0`
the Gauss linking integral of the knot and of its push-off by `ε` is `4π · (-3)`. -/
theorem linkingIntegral_pushoff_leftTrefoil {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {a : ℝ} (hL : K.toLink = leftTrefoil) (h : K.IsBlackboardIn (horizontalPlane a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * (-3) := by
  have hD : Diagram.Example.trefoilPlane.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.Example.trefoilPlane_isProjectionOf
  obtain ⟨ε₀, h0, hε⟩ := exists_pos_linkingIntegral_pushoff_eq_writhe hD h
  refine ⟨ε₀, h0, fun ε h1 h2 => ?_⟩
  rw [hε ε h1 h2, Diagram.Example.writhe_trefoilPlane_eq]
  norm_num

/-- The right trefoil with the blackboard framing of its diagram seen from above has
self-linking number `3`. -/
theorem linkingIntegral_pushoff_rightTrefoil {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {a : ℝ} (hL : K.toLink = rightTrefoil) (h : K.IsBlackboardIn (horizontalPlane a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * 3 := by
  have hD : Diagram.Example.trefoilPlane.mirror.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.Example.trefoilPlane_isProjectionOf.mirror
  obtain ⟨ε₀, h0, hε⟩ := exists_pos_linkingIntegral_pushoff_eq_writhe hD h
  refine ⟨ε₀, h0, fun ε h1 h2 => ?_⟩
  rw [hε ε h1 h2, Diagram.PlaneDiagram.writhe_mirror, Diagram.Example.writhe_trefoilPlane_eq]
  norm_num

/-- The curl `t ↦ (cos t, sin 2t, sin t)`, a diagram of the unknot with one positive crossing,
has a blackboard framing with respect to every horizontal plane. -/
theorem exists_isBlackboardIn_curl (a : ℝ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.toLink = curl ∧ K.IsBlackboardIn (horizontalPlane a) :=
  (exists_isBlackboardIn_horizontalPlane_iff curl a).2
    ⟨blackboard curl (EuclideanSpace.single 2 1)
      (Diagram.PlaneDiagram.isProjectionOf_ofLink curl _ _ _ :
        curlDiagram.IsProjectionOf curl).vertical_ne_smul_deriv, rfl,
      isBlackboard_blackboard _ _⟩

/-- The curl with its blackboard framing has self-linking number `1`. -/
theorem linkingIntegral_pushoff_curl {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {a : ℝ} (hL : K.toLink = curl) (h : K.IsBlackboardIn (horizontalPlane a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi := by
  have hD : curlDiagram.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.PlaneDiagram.isProjectionOf_ofLink curl _ _ _
  obtain ⟨ε₀, h0, hε⟩ := exists_pos_linkingIntegral_pushoff_eq_writhe hD h
  refine ⟨ε₀, h0, fun ε h1 h2 => ?_⟩
  rw [hε ε h1 h2, writhe_curlDiagram]
  norm_num

/-- **Blackboard framed knots are classified by the knot and the writhe.**  Two knots with the
blackboard framings of their diagrams seen from above are isotopic as framed knots exactly when
the knots are isotopic and the diagrams have the same writhe. -/
theorem isotopic_iff_isotopic_toLink_and_writhe_eq
    {K₁ K₂ : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a₁ a₂ : ℝ}
    {D₁ D₂ : Diagram.PlaneDiagram 1} (hD₁ : D₁.IsProjectionOf K₁.toLink)
    (h₁ : K₁.IsBlackboardIn (horizontalPlane a₁)) (hD₂ : D₂.IsProjectionOf K₂.toLink)
    (h₂ : K₂.IsBlackboardIn (horizontalPlane a₂)) :
    K₁.IsotopicB K₂ ↔ K₁.toLink.IsotopicB K₂.toLink ∧ D₁.writhe = D₂.writhe :=
  hD₁.framed_isotopic_iff_toLink_and_writhe_eq (horizontal_of_isBlackboardIn h₁) hD₂
    (horizontal_of_isBlackboardIn h₂)

/-- **A kink changes the blackboard framing.**  The curl is isotopic to the plane circle as a
knot, but with their blackboard framings the two are not isotopic as framed knots. -/
theorem not_isotopic_curl_unknot {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a a' : ℝ}
    (hL : K.toLink = curl) (hL' : K'.toLink = unknot)
    (h : K.IsBlackboardIn (horizontalPlane a)) (h' : K'.IsBlackboardIn (horizontalPlane a')) :
    K.toLink.IsotopicB K'.toLink ∧ ¬ K.IsotopicB K' := by
  have hD : curlDiagram.IsProjectionOf K.toLink := by
    rw [hL]
    exact Diagram.PlaneDiagram.isProjectionOf_ofLink curl _ _ _
  have hD' : Diagram.Example.roundPlane.IsProjectionOf K'.toLink := by
    rw [hL']
    exact Diagram.Example.roundPlane_isProjectionOf_unknot
  refine ⟨by rw [hL, hL']; exact curl_isotopic_unknot, fun hiso => ?_⟩
  have hw := ((isotopic_iff_isotopic_toLink_and_writhe_eq hD h hD' h').1 hiso).2
  have h0 : Diagram.Example.roundPlane.writhe = 0 := by
    rw [Diagram.PlaneDiagram.writhe, Diagram.Example.roundPlane_crossings, finsum_mem_empty]
  rw [writhe_curlDiagram, h0] at hw
  exact one_ne_zero hw

/-- **Every framed knot is drawn by a diagram with its blackboard framing.**  Every framed knot
in `ℝ³` is isotopic, as a framed knot, to a framed knot over a knot diagram that carries the
blackboard framing with respect to the horizontal plane `z = 0`. -/
theorem exists_isBlackboardIn_isotopic (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (D : Diagram.PlaneDiagram 1) (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsProjectionOf K'.toLink ∧ K'.IsBlackboardIn (horizontalPlane 0) ∧ K.IsotopicB K' := by
  obtain ⟨D, K₁, hD, hb, hiso⟩ := K.exists_isProjectionOf_isBlackboard_isotopic
  obtain ⟨K', hL, h'⟩ :=
    (exists_isBlackboardIn_horizontalPlane_iff K₁.toLink 0).2 ⟨K₁, rfl, hb⟩
  refine ⟨D, K', ?_, h', hiso.trans (isotopic_of_isBlackboardIn_of_isBlackboard h' hb hL).symm⟩
  rw [hL]
  exact hD

/-! ### The plane circle: examples and non-examples -/

/-- The plane circle with its radial field carries the blackboard framing with respect to every
horizontal plane: the field is normal to the circle and lies in its plane. -/
theorem isBlackboardIn_radialCircle (a : ℝ) : radialCircle.IsBlackboardIn (horizontalPlane a) := by
  rw [isBlackboardIn_horizontalPlane_iff]
  intro t
  have hd : deriv (radialCircle.toFun 0) t = !₂[-Real.sin t, Real.cos t, 0] := deriv_unknot_toFun t
  have hv : radialCircle.framing 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl
  refine ⟨deriv_unknot_toFun_ne_smul_single t, ?_, ?_⟩
  · rw [hd, hv, inner_eq_three]
    simp
    ring
  · rw [hv]
    simp

/-- The plane circle with its radial field has self-linking number `0`: the circle and its
push-offs are coplanar. -/
theorem linkingIntegral_pushoff_radialCircle (ε : ℝ) :
    linkingIntegral (radialCircle.toFun 0)
      (fun t => radialCircle.toFun 0 t + ε • radialCircle.framing 0 t) = 0 :=
  linkingIntegral_pushoff_eq_zero_of_planar (fun t => by
    show unknotCurve t 2 = 0
    simp [unknotCurve]) (isBlackboardIn_radialCircle 0) ε

/-- The plane circle with the vertical field does not carry the blackboard framing with respect
to a horizontal plane: its field is perpendicular to the plane, not parallel to it. -/
theorem not_isBlackboardIn_verticalCircle (a : ℝ) :
    ¬ verticalCircle.IsBlackboardIn (horizontalPlane a) := by
  rw [isBlackboardIn_horizontalPlane_iff]
  intro h
  have h2 : verticalCircle.framing 0 0 2 = 0 := (h 0).2.2
  have hv : verticalCircle.framing 0 0 = EuclideanSpace.single 2 1 := rfl
  rw [hv] at h2
  simp at h2

/-- The plane circle with the sum of its radial field and of its velocity does not carry the
blackboard framing with respect to a horizontal plane: its field is parallel to the plane, but
not normal to the circle. -/
theorem not_isBlackboardIn_skewCircle (a : ℝ) :
    ¬ skewCircle.IsBlackboardIn (horizontalPlane a) := by
  rw [isBlackboardIn_horizontalPlane_iff]
  intro h
  have h1 := (h 0).2.1
  have hd : deriv (skewCircle.toFun 0) 0 = !₂[-Real.sin 0, Real.cos 0, 0] := deriv_unknot_toFun 0
  have hv : skewCircle.framing 0 0 =
      unknotCurve 0 + (!₂[-Real.sin 0, Real.cos 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    show unknotCurve 0 + deriv unknotCurve 0 = _
    rw [(hasDerivAt_unknotCurve 0).deriv]
  rw [hd, hv, inner_eq_three] at h1
  simp [unknotCurve] at h1

/-- The plane circle with the field that turns once around it does not carry the blackboard
framing with respect to any plane: the vectors of the field span the space. -/
theorem not_isBlackboardIn_twistedUnknot (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    ¬ twistedUnknot.IsBlackboardIn P := by
  intro h
  obtain ⟨n, hn, hP⟩ := exists_normal_of_isBlackboardIn h
  have hK := (isBlackboardIn_iff_of_direction_eq _ hn hP).1 h
  have h0 := (hK 0).2.2
  have h1 := (hK (Real.pi / 2)).2.2
  have h2 := (hK (Real.pi / 4)).2.2
  rw [twistedUnknot_framing, inner_eq_three] at h0 h1 h2
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    have h3 := Real.sin_two_mul (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h3
    linarith
  have e0 : n 0 = 0 := by simpa using h0
  have e2 : n 2 = 0 := by simpa using h1
  have e1 : n 1 = 0 := by
    simp only [e0, e2, mul_zero, zero_add, add_zero] at h2
    have h4 : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) * n 1 = 0 := by simpa using h2
    rw [mul_comm (Real.cos _), hsc] at h4
    linarith
  apply hn
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The twisted unknot is not isotopic, as a framed knot, to a knot that lies in the plane
`z = 0` with its blackboard framing in that plane. -/
theorem not_isotopic_twistedUnknot_of_isBlackboardIn
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {a : ℝ} (hK : ∀ t, K.toFun 0 t 2 = 0)
    (h : K.IsBlackboardIn (horizontalPlane a)) : ¬ twistedUnknot.IsotopicB K :=
  not_isotopic_twistedUnknot_of_flat K hK fun t => (horizontal_of_isBlackboardIn h 0 t).1

/-- The plane circle has no blackboard framing with respect to the vertical plane `y = 0`: its
projection to this plane is a segment run back and forth, and its velocity at the parameter `0`
is perpendicular to the plane. -/
theorem not_exists_isBlackboardIn_unknot_wall :
    ¬ ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = unknot ∧
      K.IsBlackboardIn (planeThrough 0 (EuclideanSpace.single 1 1)) := by
  rintro ⟨K, hL, h⟩
  have hn : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
  apply ((isBlackboardIn_planeThrough_iff K 0 hn).1 h 0).1 1
  show deriv (K.toLink.toFun 0) 0 = _
  rw [hL, deriv_unknot_toFun]
  ext i
  fin_cases i <;> simp

/-! ### Planes that are not horizontal -/

/-- The plane circle has a blackboard framing with respect to the tilted plane through the
origin with normal vector `(0, 1, 1)`, in which it is drawn as an ellipse. -/
theorem exists_isBlackboardIn_unknot_tilted :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K.toLink = unknot ∧
      K.IsBlackboardIn (planeThrough 0 !₂[0, 1, 1]) := by
  have hn : (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  refine (exists_isBlackboardIn_iff unknot _).2 ⟨finrank_direction_planeThrough 0 hn, fun t => ?_⟩
  rw [mem_orthogonal_direction_planeThrough]
  rintro ⟨c, hc⟩
  have hd : deriv (unknot.toFun 0) t = !₂[-Real.sin t, Real.cos t, 0] := deriv_unknot_toFun t
  rw [show deriv (unknot 0) t = deriv (unknot.toFun 0) t from rfl, hd] at hc
  have hc0 : c = 0 := by
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hc
    simpa using h2.symm
  have h0 : -Real.sin t = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hc
  have h1 : Real.cos t = 0 := by
    simpa [hc0] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hc
  have h2 := Real.sin_sq_add_cos_sq t
  rw [h1, neg_eq_zero.1 h0] at h2
  norm_num at h2

/-- Seen from any direction that is not horizontal, the plane circle gets the same framing: its
blackboard framing with respect to a plane whose normal vector `n` is not horizontal is isotopic
to the radial field. -/
theorem isotopic_radialCircle_of_isBlackboardIn
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : K.toLink = unknot)
    {p n : EuclideanSpace ℝ (Fin 3)} (hn : n 2 ≠ 0) (h : K.IsBlackboardIn (planeThrough p n)) :
    K.IsotopicB radialCircle := by
  have hn0 : n ≠ 0 := fun h0 => hn (by rw [h0]; rfl)
  have hK := (isBlackboardIn_planeThrough_iff K p hn0).1 h
  obtain ⟨s, hs⟩ : ∃ s : ℝ, 0 < s * n 2 := by
    rcases lt_or_gt_of_ne hn with h' | h'
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  have hd : ∀ (i : Fin 1) (t : ℝ),
      deriv (K.toLink i) t = !₂[-Real.sin t, Real.cos t, 0] := fun i t => by
    rw [Subsingleton.elim i 0, hL]
    exact deriv_unknot_toFun t
  have e1 : ∀ i t (c : ℝ), s • n ≠ c • deriv (K.toLink i) t := fun i t c hc => by
    rw [hd] at hc
    have h2 : s * n 2 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hc
    linarith
  have iso1 : K.IsotopicB (blackboard K.toLink (s • n) e1) :=
    K.isotopic_blackboard_of_inner_eq_zero (s • n) e1
      (fun i t => by rw [Subsingleton.elim i 0]; exact (hK t).2.1)
      (fun i t => by rw [Subsingleton.elim i 0, inner_smul_right, (hK t).2.2, mul_zero])
  refine iso1.trans (isotopic_of_framing_segment _ _ (fun i t => ?_) ?_)
  · show K.toLink.toFun i t = unknot.toFun i t
    rw [hL]
  · intro u _ i t c hc
    have hv : radialCircle.framing i t = unknotCurve t := rfl
    have hd' : deriv ((blackboard K.toLink (s • n) e1).toFun i) t =
        !₂[-Real.sin t, Real.cos t, 0] := hd i t
    rw [blackboard_framing, hv, hd'] at hc
    have h2 : (1 - u) * (s * n 2) = 0 := by
      simpa [unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hc
    have hu : 1 - u = 0 := (mul_eq_zero.1 h2).resolve_right hs.ne'
    rw [hu, zero_smul, zero_add, show u = 1 by linarith, one_smul] at hc
    exact unknotCurve_ne_smul_deriv t c (by rw [(hasDerivAt_unknotCurve t).deriv]; exact hc)

/-! ### Rigid motions -/

/-- **The blackboard framing is carried along by the linear isometries of space.**  If a framed
knot carries the blackboard framing with respect to the plane through `p` with normal vector `n`,
its image under a linear isometry `A` of `ℝ³` carries the blackboard framing with respect to
the image plane, the plane through `A p` with normal vector `A n`. -/
theorem isBlackboardIn_mapEquiv
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {p n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (h : K.IsBlackboardIn (planeThrough p n)) :
    (K.mapEquiv A.toContinuousLinearEquiv).IsBlackboardIn (planeThrough (A p) (A n)) := by
  have hn' : A n ≠ 0 := fun h0 => hn (A.injective (by rw [h0, map_zero]))
  rw [isBlackboardIn_planeThrough_iff _ _ hn']
  intro t
  obtain ⟨h1, h2, h3⟩ := (isBlackboardIn_planeThrough_iff K p hn).1 h t
  have hd : deriv ((K.mapEquiv A.toContinuousLinearEquiv).toFun 0) t =
      A (deriv (K.toFun 0) t) := K.deriv_mapEquiv_toFun _ 0 t
  have hv : (K.mapEquiv A.toContinuousLinearEquiv).framing 0 t = A (K.framing 0 t) := rfl
  rw [hd, hv, A.inner_map_map, A.inner_map_map]
  exact ⟨fun c hc => h1 c (A.injective (by rw [hc, map_smul])), h2, h3⟩

end PlaneBlackboard

end FramedLink

end Knot

end
