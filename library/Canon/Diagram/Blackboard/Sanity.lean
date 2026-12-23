/-
Tests for the blackboard framing of a plane diagram.
-/
import Canon.Diagram.Blackboard
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Tests for `Diagram.PlaneDiagram.IsBlackboardProjectionOf`

* What the relation says: the link of the framed link projects onto the diagram, and the field is
  read off the diagram, being at every point a nonzero multiple of the quarter turn of the velocity
  of the diagram.
* Every plane diagram with the blackboard framing is the picture of a framed link, and this framed
  link is unique up to isotopy of framed links; in particular the two horizontal normals give
  isotopic framed links.
* The constant field along the direction of projection, which is the blackboard framing of
  `Knot.FramedLink.blackboard`, is isotopic to the field of this file.
* The class of the framed link depends on the field and not only on the link: the unknot with a
  field that turns once around it is not isotopic to the framed unknot that the round circle
  presents.
* The self-linking number of the blackboard framing is the writhe: the linking integral of a
  framed knot with blackboard picture `D` and of its small push-offs along the field is `4π` times
  the writhe of `D`.  Hence the writhe of the picture is an invariant of the framed knot; a first
  Reidemeister move on the picture changes the class of the framed knot, and a framed first move
  keeps the self-linking number.
* Every framed knot is presented by a diagram with the blackboard framing: it is isotopic, as a
  framed knot, to a framed knot that is the picture of some diagram (kinks are added to a diagram
  of the knot until the writhe is the self-linking number of the framing).
* Examples over the round circle: the inward and the outward horizontal normals are blackboard
  framings, the vertical field and a skew horizontal field are not, and a framed unknot over the
  round circle is not a picture of the figure eight.  The figure eight with its crossing is the
  picture of the curl with its horizontal normals, a framed unknot that is not isotopic to the
  framed unknots over the round circle.
* Values: the blackboard framing of the round circle is the `0`-framing and that of the figure
  eight is the `1`-framing, the linking integrals with the small push-offs along the field being
  `0` and `4π`.
-/

namespace Diagram

namespace PlaneDiagram

open scoped Manifold ContDiff

variable {n : ℕ}

/-- The link of a framed link with blackboard picture `D` projects onto `D`. -/
theorem IsBlackboardProjectionOf.isProjectionOf {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K) :
    D.IsProjectionOf K.toLink :=
  h.1

/-- A plane diagram with the blackboard framing is a diagram of the link of the framed link that
it presents. -/
theorem IsBlackboardProjectionOf.isDiagramOf {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K) :
    D.IsDiagramOf K.toLink :=
  h.1.isDiagramOf

/-- The blackboard field is read off the diagram up to a factor: at every point it is a nonzero
multiple of the quarter turn of the velocity of the diagram, seen as a horizontal vector. -/
theorem IsBlackboardProjectionOf.exists_framing_eq_smul {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K)
    (i : Fin n) (t : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ K.framing i t =
      c • (!₂[-(deriv (D i) t 1), deriv (D i) t 0, 0] : EuclideanSpace ℝ (Fin 3)) :=
  h.1.exists_framing_eq_smul h.2 i t

/-- Conversely a framed link over `D` whose field is everywhere a multiple of the quarter turn of
the velocity of the diagram has blackboard picture `D`. -/
theorem isBlackboardProjectionOf_of_framing_eq_smul {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, ∃ c : ℝ, K.framing i t =
      c • (!₂[-(deriv (D i) t 1), deriv (D i) t 0, 0] : EuclideanSpace ℝ (Fin 3))) :
    D.IsBlackboardProjectionOf K := by
  refine ⟨h, fun i t => ?_⟩
  obtain ⟨c, hc⟩ := hK i t
  rw [hc, inner_eq_sum_three]
  have h0 : deriv (K.toFun i) t 0 = deriv (D i) t 0 := (h.deriv_apply i t).1
  have h1 : deriv (K.toFun i) t 1 = deriv (D i) t 1 := (h.deriv_apply i t).2
  refine ⟨by simp, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, h0, h1]
  simp
  ring

/-- Every link over a plane diagram, framed by the quarter turn of the horizontal part of its
velocity, has this diagram as its blackboard picture. -/
theorem isBlackboardProjectionOf_horizontalFramed {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) :
    D.IsBlackboardProjectionOf (horizontalFramed L h.deriv_horizontal) :=
  ⟨h, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩

/-- Every plane diagram with the blackboard framing presents a framed link. -/
theorem exists_isBlackboardProjectionOf (D : PlaneDiagram n) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n, D.IsBlackboardProjectionOf K := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  exact ⟨horizontalFramed L hL.deriv_horizontal, isBlackboardProjectionOf_horizontalFramed hL⟩

/-- The framed link presented by a plane diagram with the blackboard framing is unique up to
isotopy of framed links: neither the heights chosen for the link nor the choice between the two
horizontal normals matters. -/
theorem IsBlackboardProjectionOf.isotopic {D : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K)
    (h' : D.IsBlackboardProjectionOf K') : K.IsotopicB K' :=
  h.1.framed_isotopic h'.1 h.2 h'.2

/-- The links of two framed links presented by one diagram are isotopic. -/
theorem IsBlackboardProjectionOf.isotopic_toLink {D : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K)
    (h' : D.IsBlackboardProjectionOf K') : K.toLink.IsotopicB K'.toLink :=
  (h.isotopic h').toLink

/-- The blackboard framing by the constant field along the direction of projection is isotopic to
the blackboard framing by horizontal normals: the framed link `Knot.FramedLink.blackboard` over a
diagram is isotopic to every framed link that the diagram presents. -/
theorem IsBlackboardProjectionOf.blackboard_isotopic {D : PlaneDiagram n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K) :
    (Knot.FramedLink.blackboard K.toLink vertical h.1.vertical_ne_smul_deriv).IsotopicB K :=
  h.1.blackboard_isotopic_horizontalFramed.trans
    ((isBlackboardProjectionOf_horizontalFramed h.1).isotopic h)

/-- The same with the notion `Knot.FramedLink.IsBlackboard`: a framed link with the constant
vertical field is isotopic to the framed link that the diagram of its link presents. -/
theorem IsBlackboardProjectionOf.isotopic_of_isBlackboard {D : PlaneDiagram n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf K)
    (h' : K'.IsBlackboard) (hL : K'.toLink = K.toLink) : K'.IsotopicB K := by
  have e : K' = Knot.FramedLink.blackboard K.toLink vertical h.1.vertical_ne_smul_deriv :=
    h'.eq (Knot.FramedLink.isBlackboard_blackboard _ h.1.vertical_ne_smul_deriv) hL
  rw [e]
  exact h.blackboard_isotopic

/-- **The self-linking number of the blackboard framing is the writhe.**  For a framed knot with
blackboard picture `D` and every small `ε > 0`, the Gauss linking integral of the knot and of its
push-off by `ε` along the field is `4π` times the writhe of `D`. -/
theorem IsBlackboardProjectionOf.exists_pos_linkingIntegral_pushoff {D : PlaneDiagram 1}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : D.IsBlackboardProjectionOf K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * (D.writhe : ℝ) :=
  h.1.exists_pos_linkingIntegral_pushoff h.2

/-- The writhe of the blackboard picture is an invariant of the framed knot: the pictures of
isotopic framed knots have the same writhe. -/
theorem IsBlackboardProjectionOf.writhe_eq_of_isotopic {D D' : PlaneDiagram 1}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : D.IsBlackboardProjectionOf K)
    (h' : D'.IsBlackboardProjectionOf K') (hiso : K.IsotopicB K') : D.writhe = D'.writhe :=
  h.1.writhe_eq_of_framed_isotopic h.2 h'.1 h'.2 hiso

/-- A first Reidemeister move on the blackboard picture changes the class of the framed knot: the
move changes the writhe by one, and the writhe is the self-linking number of the framed knot. -/
theorem IsBlackboardProjectionOf.not_isotopic_of_isOmega1 {D D' : PlaneDiagram 1}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : D.IsBlackboardProjectionOf K)
    (h' : D'.IsBlackboardProjectionOf K') (hmove : D.IsOmega1 D') : ¬ K.IsotopicB K' := by
  intro hiso
  have e := h.writhe_eq_of_isotopic h' hiso
  rcases hmove.writhe with e' | e' <;> omega

/-- A framed first move on the blackboard picture keeps the self-linking number of the framed
knot: the linking integrals of the two framed knots with their small push-offs agree. -/
theorem IsBlackboardProjectionOf.exists_pos_linkingIntegral_pushoff_eq_of_isFOmega1
    {D D' : PlaneDiagram 1} {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : D.IsBlackboardProjectionOf K) (h' : D'.IsBlackboardProjectionOf K')
    (hmove : D.IsFOmega1 D') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε)
        = Knot.linkingIntegral (K'.toFun 0) (K'.pushoff 0 ε) := by
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_pos_linkingIntegral_pushoff
  obtain ⟨ε₂, hε₂, h2⟩ := h'.exists_pos_linkingIntegral_pushoff
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
  rw [h1 ε hε (hle.trans (min_le_left _ _)), h2 ε hε (hle.trans (min_le_right _ _)),
    hmove.writhe_eq]

/-- **Every framed knot is presented by a diagram with the blackboard framing.**  Every framed
knot in `ℝ³` is isotopic, as a framed knot, to a framed knot of which some plane diagram with its
blackboard framing is the picture: project a knot isotopic to the given one, and add kinks until
the writhe is the self-linking number of the framing. -/
theorem exists_isBlackboardProjectionOf_isotopic
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (D : PlaneDiagram 1) (K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsBlackboardProjectionOf K' ∧ K.IsotopicB K' := by
  -- a knot isotopic to the given one with a diagram, and the framing carried to it
  obtain ⟨L₀, D₀, hiso, hD₀⟩ := K.toLink.exists_isProjectionOf_isotopic
  obtain ⟨K₀, hK₀, hKK₀⟩ := K.exists_isotopic_of_link_isotopic hiso
  -- it differs from the blackboard framing by twists
  obtain ⟨k, hk⟩ := K₀.exists_isotopic_twist (horizontalFramed L₀ hD₀.deriv_horizontal)
    (fun i t => congrArg (fun M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 => M i t) hK₀)
  -- a diagram of the same knot with the right writhe
  obtain ⟨D, hw, hlink⟩ := exists_writhe_eq_add D₀ (k 0)
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  have hLL₀ : L₀.IsotopicB L := hL.isDiagramOf_iff_isotopic.1 ((hlink L₀).1 hD₀.isDiagramOf)
  refine ⟨D, horizontalFramed L hL.deriv_horizontal, isBlackboardProjectionOf_horizontalFramed hL,
    hKK₀.trans (hk.trans ?_)⟩
  -- the two framed knots have isotopic knots and the same self-linking number
  obtain ⟨ε₁, hε₁, e1⟩ :=
    (horizontalFramed L₀ hD₀.deriv_horizontal).exists_pos_forall_linkingIntegral_pushoff_twist k
  obtain ⟨ε₂, hε₂, e2⟩ :=
    (isBlackboardProjectionOf_horizontalFramed hD₀).exists_pos_linkingIntegral_pushoff
  obtain ⟨ε₃, hε₃, e3⟩ :=
    (isBlackboardProjectionOf_horizontalFramed hL).exists_pos_linkingIntegral_pushoff
  refine Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq
    (by rw [Knot.FramedLink.twist_toLink, horizontalFramed_toLink, horizontalFramed_toLink]
        exact hLL₀) ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε hle i => ?_⟩
  have h1 := e1 ε hε (hle.trans (min_le_left _ _)) 0
  have h2 := e2 ε hε (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := e3 ε hε (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Subsingleton.elim i 0, h3, hw]
  show Knot.linkingIntegral ((horizontalFramed L₀ hD₀.deriv_horizontal).toFun 0) _ = _
  rw [h1, h2]
  push_cast
  ring

end PlaneDiagram

/-- The round circle with the blackboard framing presents the unknot with the horizontal normals
that point to the centre. -/
theorem roundCircle_isBlackboardProjectionOf_inwardUnknot :
    roundCircle.IsBlackboardProjectionOf inwardUnknot :=
  PlaneDiagram.isBlackboardProjectionOf_horizontalFramed roundCircle_isProjectionOf_unknot

/-- The round circle with the blackboard framing also presents the unknot with the horizontal
normals that point away from the centre. -/
theorem roundCircle_isBlackboardProjectionOf_outwardUnknot :
    roundCircle.IsBlackboardProjectionOf outwardUnknot := by
  refine ⟨roundCircle_isProjectionOf_unknot, fun i t => ?_⟩
  show outwardUnknot.framing i t 2 = 0 ∧
    inner ℝ (outwardUnknot.framing i t) (deriv (Knot.unknot i) t) = 0
  rw [outwardUnknot_framing, deriv_unknot, inner_eq_sum_three]
  refine ⟨by simp, ?_⟩
  simp
  ring

/-- The two horizontal normals of the round circle give isotopic framed unknots. -/
theorem inwardUnknot_isotopic_outwardUnknot : inwardUnknot.IsotopicB outwardUnknot :=
  roundCircle_isBlackboardProjectionOf_inwardUnknot.isotopic
    roundCircle_isBlackboardProjectionOf_outwardUnknot

/-- The framed knot that the round circle presents is not the unknot with a field that turns once
around it, although the two knots are the same: the linking integral of a framed knot with its
push-off tells them apart. -/
theorem not_twistedUnknot_isotopic_of_roundCircle
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : roundCircle.IsBlackboardProjectionOf K) : ¬ Knot.twistedUnknot.IsotopicB K := by
  intro hc
  refine Knot.not_isotopic_twistedUnknot_of_flat inwardUnknot (fun t => ?_) (fun t => ?_)
    (hc.trans (h.isotopic roundCircle_isBlackboardProjectionOf_inwardUnknot))
  · exact Knot.unknot_apply_two 0 t
  · exact (roundCircle_isBlackboardProjectionOf_inwardUnknot.2 0 t).1

/-- The vertical field on the unknot is not parallel to the plane of the round circle, so it is
not the field of a blackboard picture. -/
theorem not_roundCircle_isBlackboardProjectionOf_verticalUnknot :
    ¬ roundCircle.IsBlackboardProjectionOf verticalUnknot := by
  intro h
  have h2 := (h.2 0 0).1
  rw [verticalUnknot_framing, vertical_apply_two] at h2
  exact one_ne_zero h2

/-- The vertically framed unknot is nevertheless isotopic to the framed unknots that the round
circle presents. -/
theorem verticalUnknot_isotopic_inwardUnknot : verticalUnknot.IsotopicB inwardUnknot :=
  roundCircle_isBlackboardProjectionOf_inwardUnknot.blackboard_isotopic

/-- A horizontal field on the unknot that is not perpendicular to the circle is not the field of a
blackboard picture. -/
theorem not_roundCircle_isBlackboardProjectionOf_skewUnknot :
    ¬ roundCircle.IsBlackboardProjectionOf skewUnknot := by
  intro h
  have h2 := (h.2 0 0).2
  have e : deriv (skewUnknot.toFun 0) 0 = deriv (Knot.unknot 0) 0 := rfl
  rw [skewUnknot_framing, e, deriv_unknot, inner_eq_sum_three] at h2
  simp at h2

/-- The figure eight is not a blackboard picture of a framed unknot over the round circle: the
curves differ. -/
theorem not_curlDiagram_isBlackboardProjectionOf_inwardUnknot :
    ¬ Knot.curlDiagram.IsBlackboardProjectionOf inwardUnknot := by
  intro h
  have h1 := h.1.1 0 (Real.pi / 2)
  have e1 : Knot.curlDiagram 0 (Real.pi / 2) = vertProj (Knot.curl 0 (Real.pi / 2)) := rfl
  have e2 : inwardUnknot.toFun 0 (Real.pi / 2) = Knot.unknotCurve (Real.pi / 2) := rfl
  rw [e1, Knot.vertProj_curl, e2] at h1
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h1
  have e3 : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [vertProj, Knot.unknotCurve, e3] at h3

/-- The figure eight with its crossing is the blackboard picture of the curl with its horizontal
normals. -/
theorem curlDiagram_isBlackboardProjectionOf_horizontalCurl :
    Knot.curlDiagram.IsBlackboardProjectionOf horizontalCurl :=
  PlaneDiagram.isBlackboardProjectionOf_horizontalFramed curlDiagram_isProjectionOf_curl

/-- The framed knots presented by the figure eight and by the round circle are different, although
both knots are unknots: the round circle has writhe `0` and the figure eight, with one crossing,
has odd writhe, and the writhe of the picture is the self-linking number of the framed knot. -/
theorem not_isotopic_of_curlDiagram_of_roundCircle
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.curlDiagram.IsBlackboardProjectionOf K)
    (h' : roundCircle.IsBlackboardProjectionOf K') : ¬ K.IsotopicB K' := by
  intro hiso
  have e := h.writhe_eq_of_isotopic h' hiso
  have h0 : roundCircle.writhe = 0 :=
    PlaneDiagram.writhe_eq_zero_of_crossings_eq_empty _ crossings_roundCircle
  have h1 := Knot.curlDiagram.writhe_emod_two
  rw [Knot.crossingNumber_curlDiagram, e, h0] at h1
  norm_num at h1

/-- In particular the curl with its horizontal normals is not isotopic, as a framed knot, to the
framed unknot over the round circle. -/
theorem not_horizontalCurl_isotopic_inwardUnknot : ¬ horizontalCurl.IsotopicB inwardUnknot :=
  not_isotopic_of_curlDiagram_of_roundCircle curlDiagram_isBlackboardProjectionOf_horizontalCurl
    roundCircle_isBlackboardProjectionOf_inwardUnknot

/-- The blackboard framing of the round circle is the `0`-framing: for every framed knot that the
round circle presents, the linking integral of the knot and of its small push-offs along the field
is `0`. -/
theorem exists_pos_linkingIntegral_pushoff_of_roundCircle
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : roundCircle.IsBlackboardProjectionOf K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 0 := by
  obtain ⟨ε₀, hε₀, e⟩ := h.exists_pos_linkingIntegral_pushoff
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  rw [e ε hε hle, PlaneDiagram.writhe_eq_zero_of_crossings_eq_empty _ crossings_roundCircle]
  simp

/-- The blackboard framing of the figure eight is the `1`-framing: for every framed knot that the
figure eight presents, the linking integral of the knot and of its small push-offs along the field
is `4π`, the writhe of the figure eight being `1`. -/
theorem exists_pos_linkingIntegral_pushoff_of_curlDiagram
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.curlDiagram.IsBlackboardProjectionOf K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi := by
  obtain ⟨ε₀, hε₀, e⟩ := h.exists_pos_linkingIntegral_pushoff
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  rw [e ε hε hle, Knot.writhe_curlDiagram]
  simp

end Diagram
