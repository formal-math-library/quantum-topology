/-
Tests for surgery presentations of bottom-top tangles and linking matrices of framed links.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.LinkingClasses
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingBlowDown
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingSurgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.BoxLinking
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Linking
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedPresentation
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.EmptyTangle
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheLinking
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryLinkingMatrix
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Tangle.CircleExamples
import Canon.Lemmas.Tangle.HopfLinking
import Canon.Lemmas.Tangle.Parenthesized

/-!
# Tests for surgery presentations

A tangle without link presents itself and no tangle with another framing, the top components coming
first; the ring of framing one presents the empty tangle in the cube, that of framing zero no tangle
in a homology cube, and no more does a ring of another framing than `1` and `-1` with an arc that
links it once.
-/

noncomputable section

namespace FiniteTypeFoundations.SurgerySanity

open Set Topology Metric AlgebraicTopology
open scoped ContDiff unitInterval

/-- **Property.**  Without a link only tangles in homology cubes are presented. -/
theorem isHomologyCube_of_noLink {g f : ℕ} {T : FramedTangleB (g + f) 0}
    {B : BottomTopTangle g f} (h : IsSurgeryOn T B) :
    B.toCobordism.IsHomologyCube := by
  obtain ⟨K, J, -, u, ν, hinj, -, hcov, -⟩ := h
  have hset : cubeExterior J = standardCube := by simp [cubeExterior]
  have : CompactSpace ↥(cubeExterior J) := by
    rw [hset]; exact compactSpace_standardCube
  have : T2Space B.carrier := B.isTopologicalManifold.t2Space
  have hsur : Function.Surjective u := by
    intro x
    obtain h | h := eq_univ_iff_forall.1 hcov x
    · exact h
    · simp at h
  let e : ↥standardCube ≃ₜ B.carrier := (Homeomorph.setCongr hset.symm).trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u ⟨hinj, hsur⟩) u.continuous)
  have : ContractibleSpace ↥standardCube :=
    convex_standardCube.contractibleSpace ⟨0, by simp [standardCube]⟩
  exact (hasHomologyOfPoint_congr ℤ e).1 (hasHomologyOfPoint_of_contractibleSpace ℤ _)

/-- **Example.**  With no component at all the box presents the empty tangle in the cube. -/
theorem empty_isSurgeryPresentation :
    IsSurgeryPresentation (g := 0) (f := 0) emptyFramedTangle emptyTangle := by
  refine ⟨LMOExamples.isHomologyCube_emptyTangle, ?_⟩
  refine ⟨fun a => isEmptyElim a, fun j => j.elim0, ⟨fun a => isEmptyElim a, fun j => j.elim0,
    fun a => isEmptyElim a, fun a => isEmptyElim a, fun j => j.elim0, fun p => isEmptyElim p.1,
    fun p => p.1.elim0, fun a => isEmptyElim a⟩,
    ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩, fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a => isEmptyElim a, fun q j => j.elim0⟩
  exact eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
    ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

/-- The tubes around the half circle, the only component. -/
theorem areTubesOf_arc (n : ℤ) :
    AreTubesOf (g := 0) (f := 1) (twistedArcTangle n) (fun _ => arcTube n)
      (fun j => j.elim0) := by
  refine ⟨fun a => ⟨contDiff_arcTube n, fun t _ => ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩,
    fun j => j.elim0, fun a w hw => ⟨?_, ?_⟩, fun a t ht w hw => arcTube_interior n ht hw,
    fun j => j.elim0, ?_, fun p => p.1.elim0, fun a j => j.elim0⟩
  · show arcTube n (t, 0) = _
    rw [arcTube_core]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCube, twistedArcTangle, halfCircleCurve]
  · rw [fderiv_arcTube, zero_smul, add_zero]
    refine congrArg _ (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [boxToCubeLinear, twistedArcTangle]
  · obtain rfl := eq_theArc a
    have hw' : w ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 hw
    refine (arcTube_eq n 0 ⟨w, hw'⟩).trans ?_
    rw [twistDisc_zero]
    exact congrArg Subtype.val (bottomArc_zero ⟨w, hw'⟩)
  · obtain rfl := eq_theArc a
    have hw' : w ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 hw
    refine (arcTube_eq n 1 ⟨w, hw'⟩).trans ?_
    rw [twistDisc_one]
    exact congrArg Subtype.val (bottomArc_one ⟨w, hw'⟩)
  · rintro ⟨a, p⟩ hp ⟨a', p'⟩ hp' e
    exact Prod.ext ((eq_theArc a).trans (eq_theArc a').symm) (arcTube_injOn n hp hp' e)

/-- **Example.**  The half circle with the framing `n` presents, with no link, the unknotted
bottom component with framing `n`. -/
theorem arc_isSurgeryPresentation (n : ℤ) :
    IsSurgeryPresentation (g := 0) (f := 1) (twistedArcTangle n) (twistedBottomTangle n) := by
  suffices h : IsSurgeryOn (g := 0) (f := 1) (twistedArcTangle n) (twistedBottomTangle n) from
    ⟨isHomologyCube_of_noLink h, h⟩
  refine ⟨fun _ => arcTube n, fun j => j.elim0, areTubesOf_arc n,
    ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩, fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a p e => Subtype.ext (e.trans (arcTube_eq n p.1 p.2)), fun q j => j.elim0⟩
  exact eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
    ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

/-- **Property.**  A presentation determines the linking matrix of the presented tangle, when the
linking matrix of its link is not singular. -/
theorem linkingMatrix_unique {g f k : ℕ} {T : FramedTangleB (g + f) k} {B B' : BottomTopTangle g f}
    (h : IsSurgeryPresentation T B) (h' : IsSurgeryPresentation T B')
    {N : Matrix (Fin k) (Fin k) ℤ} (hN : IsCircleLinkingMatrix T N) (hdet : N.det ≠ 0)
    {L L' : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hL : B.IsLinkingMatrix L)
    (hL' : B'.IsLinkingMatrix L') : L = L' := by
  obtain ⟨w, hw⟩ := NonAssocWord.exists_length_eq g
  obtain ⟨v, hv⟩ := NonAssocWord.exists_length_eq f
  obtain ⟨D, hD, -⟩ := QTangleDecomposition.exists_presents_boundary h.2 w v hw hv
  obtain ⟨U, C, -, hW⟩ := hD.exists_linkingMatrix h.2 hN
  exact smul_right_injective _ hdet ((h.2.det_smul_linkingMatrix hN hD hW hL).trans
    (h'.2.det_smul_linkingMatrix hN hD hW hL').symm)

/-- **Value.**  Every tangle that the half circle with the framing `n` presents has the linking
matrix `n`. -/
theorem isLinkingMatrix_of_arc {n : ℤ} {B : BottomTopTangle 0 1}
    (h : IsSurgeryPresentation (g := 0) (f := 1) (twistedArcTangle n) B) :
    B.IsLinkingMatrix fun _ _ => n := by
  obtain ⟨L, hL, -⟩ := B.existsUnique_isLinkingMatrix h.1
  obtain rfl := linkingMatrix_unique (N := 0) h (arc_isSurgeryPresentation n)
    ⟨1, one_pos, fun _ _ i => i.elim0⟩ (by simp) hL
    ((twistedBottomTangle_isLinkingMatrix_iff n fun _ _ => n).2 rfl)
  exact hL

/-- **Value.**  The framing of the arc is the framing of the presented component: the half circle
with the framing `n` presents the unknotted component with the framing `m` only for `m = n`. -/
theorem arc_isSurgeryPresentation_iff (n m : ℤ) :
    IsSurgeryPresentation (g := 0) (f := 1) (twistedArcTangle n) (twistedBottomTangle m) ↔
      m = n :=
  ⟨fun h => ((twistedBottomTangle_isLinkingMatrix_iff m _).1 (isLinkingMatrix_of_arc h)).symm,
    fun h => h ▸ arc_isSurgeryPresentation n⟩

/-- The half circle at the top of the box and the one at the bottom, in this order. -/
def twoArcCurve : Fin (1 + 1) → ℝ → ℝ × ℝ × ℝ :=
  ![fun t => (2, 0, 2) - halfCircleCurve t, halfCircleCurve]

/-- The tangle with a short arc on the top face and another on the bottom face. -/
def twoArcTangle : FramedTangleB (1 + 1) 0 where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  arc := twoArcCurve
  circle j := j.elim0
  arc_contDiff := Fin.forall_fin_two.2
    ⟨contDiff_const.sub ((twistedArcTangle 0).arc_contDiff 0), (twistedArcTangle 0).arc_contDiff 0⟩
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero := Fin.forall_fin_two.2 ⟨fun t ht => by
      change deriv (fun t => (2, 0, 2) - halfCircleCurve t) t ≠ 0
      rw [deriv_const_sub, neg_ne_zero]
      exact (twistedArcTangle 0).arc_deriv_ne_zero 0 t ht,
    (twistedArcTangle 0).arc_deriv_ne_zero 0⟩
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' e := by
    have h : halfCircleCurve t = halfCircleCurve t' → t = t' := fun h =>
      ((twistedArcTangle 0).arc_injective 0 0 t ht t' ht' h).2
    have h1 := Real.sin_le_one (Real.pi * t)
    have h2 := Real.sin_le_one (Real.pi * t')
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    fin_cases i <;> fin_cases i'
    · exact ⟨rfl, h (sub_right_injective e)⟩
    · change 2 - Real.sin (Real.pi * t) / 4 = Real.sin (Real.pi * t') / 4 at e2
      linarith
    · change Real.sin (Real.pi * t) / 4 = 2 - Real.sin (Real.pi * t') / 4 at e2
      linarith
    · exact ⟨rfl, h e⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox := Fin.forall_fin_two.2 ⟨fun t ht => by
      obtain ⟨h1, h2, -, -, h3, h4⟩ := (twistedArcTangle 0).arc_mem_openBox 0 t ht
      exact ⟨sub_pos.2 h2, sub_lt_self _ h1, by simp [halfCircleCurve, twoArcCurve],
        by simp [halfCircleCurve, twoArcCurve], sub_pos.2 h4, sub_lt_self _ h3⟩,
    (twistedArcTangle 0).arc_mem_openBox 0⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem := Fin.forall_fin_two.2 ⟨by
      simp [TangleB.endLines, twoArcCurve, halfCircleCurve]; norm_num,
    (twistedArcTangle 0).arc_zero_mem 0⟩
  arc_one_mem := Fin.forall_fin_two.2 ⟨by
      simp [TangleB.endLines, twoArcCurve, halfCircleCurve]; norm_num,
    (twistedArcTangle 0).arc_one_mem 0⟩
  arcFrame _ _ := (0, -1, 0)
  circleFrame j := j.elim0
  arcFrame_not_tangent := by
    have h0 : ∀ t, (deriv halfCircleCurve t).2.1 = 0 := fun t => by
      rw [(hasDerivAt_halfCircleCurve t).deriv]
    refine Fin.forall_fin_two.2 ⟨fun t _ c e => ?_, fun t _ c e => ?_⟩ <;>
      replace e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    · change -1 = (c • deriv (fun t => (2, 0, 2) - halfCircleCurve t) t).2.1 at e
      rw [deriv_const_sub] at e
      simp [h0] at e
    · change -1 = (c • deriv halfCircleCurve t).2.1 at e
      simp [h0] at e
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

theorem bottomArc_neg (p : ArcParam) : (bottomArc p : Space) 2 < 0 := by
  obtain ⟨-, h1, h2, h3⟩ := bottomArcPoint_bounds p
  have h4 := Real.sin_le_one (Real.pi * p.1)
  simp only [bottomArc, bottomArcPoint, ContinuousMap.coe_mk, Matrix.cons_val]
  nlinarith

/-- The tangle in the cube with an unknotted top component and an unknotted bottom component. -/
def twoArcs : BottomTopTangle 1 1 where
  toCobordism := cubeCobordism
  tube := Sum.elim (fun _ => cubeTurn.comp bottomArc) fun _ => bottomArc
  isEmbedding_tube := by
    have : T2Space cubeCobordism.carrier := inferInstanceAs (T2Space ↥standardCube)
    refine (Continuous.isClosedEmbedding (continuous_prod_of_discrete_left.2 fun a =>
      (Sum.elim (fun _ => cubeTurn.comp bottomArc) (fun _ => bottomArc) a).continuous)
      ?_).isEmbedding
    have h : ∀ p q, cubeTurn (bottomArc p) ≠ bottomArc q := fun p q e => by
      have h1 := bottomArc_neg p
      have h2 := bottomArc_neg q
      rw [← e] at h2
      exact lt_asymm (neg_neg_iff_pos.1 h2) h1
    rintro ⟨a | a, p⟩ ⟨b | b, q⟩ e <;> obtain rfl : a = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : b = 0 := Subsingleton.elim _ _
    · exact Prod.ext rfl
        (bottomArc_injective (Function.LeftInverse.injective cubeTurn_cubeTurn e))
    · exact (h _ _ e).elim
    · exact (h _ _ e.symm).elim
    · exact Prod.ext rfl (bottomArc_injective e)
  tube_zero a w := by
    rcases a with a | a <;> obtain rfl : a = 0 := Subsingleton.elim _ _
    · exact unknottedTopTangle.tube_zero (.inl 0) w
    · exact bottomArc_zero w
  tube_one a w := by
    rcases a with a | a <;> obtain rfl : a = 0 := Subsingleton.elim _ _
    · exact unknottedTopTangle.tube_one (.inl 0) w
    · exact bottomArc_one w
  tube_notMem a t w h0 h1 := by
    rcases a with a | a
    · exact unknottedTopTangle.tube_notMem (.inl 0) t w h0 h1
    · exact bottomArc_notMem_boundary t w h0 h1

/-- The half turn of the cube about the second axis, as a linear map. -/
def turn : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[-(q 0), q 1, -(q 2)]
      map_add' := fun p q => PiLp.ext fun i => by fin_cases i <;> simp <;> ring
      map_smul' := fun c q => PiLp.ext fun i => by fin_cases i <;> simp }

/-- The tubes around the two arcs in the cube. -/
def twoArcTube : ArcIndex 1 1 → ℝ × ℂ → Space :=
  Sum.elim (fun _ p => turn (arcTube 0 p)) fun _ => arcTube 0

theorem twoArcTube_eq (a : ArcIndex 1 1) (t : unitInterval) (w : closedBall (0 : ℂ) 2) :
    twoArcTube a ((t : ℝ), (w : ℂ)) = (twoArcs.tube a (t, w) : ↥standardCube).1 := by
  have h : arcTube 0 ((t : ℝ), (w : ℂ)) = bottomArc (t, w) := (arcTube_eq 0 t w).trans
    (congrArg bottomArcPoint (Prod.ext rfl (Subtype.ext (by simp [twistDisc]))))
  rcases a with a | a
  · exact congrArg turn h
  · exact h

theorem isTubeAlong_twoArcTube (a : ArcIndex 1 1) :
    IsTubeAlong (fun t => boxToCube (g := 1) (f := 1) twoArcTangle.toTangleB
        (twoArcTangle.arc (finSumFinEquiv a) t))
      (fun t => boxToCubeLinear (g := 1) (f := 1) twoArcTangle.toTangleB
        (twoArcTangle.arcFrame (finSumFinEquiv a) t)) (Icc 0 1) (twoArcTube a) := by
  have hd : ∀ t, fderiv ℝ (arcTube 0) (t, 0) (0, 1) =
      (1 / 12 : ℝ) • (!₂[(0 : ℝ), -1, 0] : Space) := fun t => by
    rw [fderiv_arcTube]
    simp [halfCircleFrame]
  have hb : boxToCubeLinear (g := 1) (f := 1) twoArcTangle.toTangleB (0, -1, 0) =
      !₂[(0 : ℝ), -1, 0] := by
    simp [boxToCubeLinear]
  rcases a with a | a <;> obtain rfl : a = 0 := Subsingleton.elim _ _
  · refine ⟨turn.contDiff.comp (contDiff_arcTube 0), fun t ht => ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩
    · change turn (arcTube 0 (t, 0)) = boxToCube _ ((2, 0, 2) - halfCircleCurve t)
      rw [arcTube_core]
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [boxToCube, twoArcTangle, halfCircleCurve, turn] <;> ring
    · change fderiv ℝ (turn ∘ arcTube 0) (t, 0) (0, 1) = _ • boxToCubeLinear _ (0, -1, 0) + _
      rw [hb, zero_smul, add_zero, fderiv_comp _ turn.differentiableAt
        ((contDiff_arcTube 0).differentiable (by simp) _), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.fderiv, hd, map_smul]
      congr 1
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [turn]
  · refine ⟨contDiff_arcTube 0, fun t ht => ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩
    · change arcTube 0 (t, 0) = boxToCube _ (halfCircleCurve t)
      rw [arcTube_core]
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [boxToCube, twoArcTangle, halfCircleCurve]
    · change fderiv ℝ (arcTube 0) (t, 0) (0, 1) = _ • boxToCubeLinear _ (0, -1, 0) + _
      rw [hb, zero_smul, add_zero, hd]

theorem areTubesOf_twoArcs :
    AreTubesOf (g := 1) (f := 1) twoArcTangle twoArcTube (fun j => j.elim0) := by
  have h : ∀ a (t : unitInterval) w, ‖w‖ ≤ 2 → ∃ w' : closedBall (0 : ℂ) 2, (w' : ℂ) = w ∧
      twoArcTube a ((t : ℝ), w) = (twoArcs.tube a (t, w') : ↥standardCube).1 := fun a t w hw =>
    ⟨⟨w, mem_closedBall_zero_iff.2 hw⟩, rfl, twoArcTube_eq a t ⟨w, mem_closedBall_zero_iff.2 hw⟩⟩
  refine ⟨isTubeAlong_twoArcTube, fun j => j.elim0, fun a w hw => ⟨?_, ?_⟩,
    fun a t ht w hw => ?_, fun j => j.elim0, ?_, fun p => p.1.elim0, fun a j => j.elim0⟩
  · obtain ⟨w', rfl, e⟩ := h a 0 w hw
    exact e.trans (congrArg Subtype.val (twoArcs.tube_zero a w'))
  · obtain ⟨w', rfl, e⟩ := h a 1 w hw
    exact e.trans (congrArg Subtype.val (twoArcs.tube_one a w'))
  · have hi := arcTube_interior 0 ht hw
    rcases a with a | a
    · simpa [openCube, twoArcTube, turn] using hi
    · exact hi
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨b, t', w'⟩ ⟨ht', hw'⟩ e
    obtain ⟨v, rfl, e1⟩ := h a ⟨t, ht⟩ w hw
    obtain ⟨v', rfl, e2⟩ := h b ⟨t', ht'⟩ w' hw'
    have := twoArcs.isEmbedding_tube.injective (a₁ := (a, ⟨t, ht⟩, v)) (a₂ := (b, ⟨t', ht'⟩, v'))
      (Subtype.ext (e1.symm.trans (e.trans e2)))
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    rfl

/-- **Example.**  The two short arcs present, with no link, the tangle in the cube with an unknotted
top component and an unknotted bottom component. -/
theorem twoArcs_isSurgeryPresentation :
    IsSurgeryPresentation (g := 1) (f := 1) twoArcTangle twoArcs := by
  suffices h : IsSurgeryOn (g := 1) (f := 1) twoArcTangle twoArcs from
    ⟨isHomologyCube_of_noLink h, h⟩
  refine ⟨twoArcTube, fun j => j.elim0, areTubesOf_twoArcs,
    ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩, fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a p e => Subtype.ext (e.trans (twoArcTube_eq a p.1 p.2)), fun q j => j.elim0⟩
  exact eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
    ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

/-- **Value.**  The top components come first among the arcs of the box: there is a presentation
of a tangle with one component of each kind whose first arc starts on the top face and whose second
arc starts on the bottom face. -/
theorem exists_presentation_top_first :
    ∃ (T : FramedTangleB (1 + 1) 0) (B : BottomTopTangle 1 1), IsSurgeryPresentation T B ∧
      (T.arc 0 0).2.2 = T.height ∧ (T.arc 1 0).2.2 = 0 :=
  ⟨twoArcTangle, twoArcs, twoArcs_isSurgeryPresentation, by
    simp [twoArcTangle, twoArcCurve, halfCircleCurve], by
    simp [twoArcTangle, twoArcCurve, halfCircleCurve]⟩

/-- **Counterexample.**  The half circle, which runs along the bottom face, presents no tangle
with a top component. -/
theorem arc_not_isSurgeryPresentation (n : ℤ) (B : BottomTopTangle 1 0) :
    ¬ IsSurgeryPresentation (g := 1) (f := 0) (twistedArcTangle n) B := by
  rintro ⟨-, K, J, ⟨hK, -, hends, -⟩, -⟩
  have h := ((hK (.inl 0)).2 0 (left_mem_Icc.2 zero_le_one)).1.symm.trans
    (hends (.inl 0) 0 (by simp)).1
  have h2 := congrArg (fun q : Space => q 2) h
  simp only [endPoint, facePoint_apply_two] at h2
  simp [boxToCube, twistedArcTangle, halfCircleCurve, ArcIndex.isTop, faceHeight] at h2
  norm_num at h2

/-- The tubes around the ring of framing one. -/
theorem areTubesOf_ring :
    AreTubesOf (g := 0) (f := 0) (FramedTangleB.twistedRing 1) (fun a => isEmptyElim a)
      (fun _ => ringTwistTube) := by
  have hn : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → ‖(Circle.exp (2 * Real.pi * t) : ℂ) * w‖ ≤ 2 :=
    fun t w hw => by rw [norm_mul, Circle.norm_coe, one_mul]; exact hw
  refine ⟨fun a => isEmptyElim a, fun j => ⟨contDiff_ringTwistTube, fun t _ =>
      ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩, fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun j t w hw => ⟨ringTube_interior t (hn t w hw), ?_⟩, fun p => isEmptyElim p.1, ?_,
    fun a => isEmptyElim a⟩
  · show ringTwistTube (t, 0) = _
    rw [ringTwistTube_core]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCube, ringCore, FramedTangleB.twistedRing,
      TangleB.roundCircle, TangleB.Curve.circle] <;> ring
  · rw [fderiv_ringTwistTube, zero_smul, add_zero]
    refine congrArg _ (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [boxToCubeLinear, FramedTangleB.twistedRing, TangleB.roundCircle]
  · simp only [ringTwistTube, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Circle.periodic_exp _, ringTube_periodic]
  · rintro ⟨j, p⟩ hp ⟨j', p'⟩ hp' e
    exact Prod.ext (Subsingleton.elim j j') (ringTwistTube_injOn hp hp' e)

/-- **Example.**  Surgery along the ring with framing one gives the empty tangle in the cube. -/
theorem ring_one_isSurgeryPresentation :
    IsSurgeryPresentation (g := 0) (f := 0) (FramedTangleB.twistedRing 1) emptyTangle := by
  refine ⟨LMOExamples.isHomologyCube_emptyTangle, ?_⟩
  let J : Fin 1 → ℝ × ℂ → Space := fun _ => ringTwistTube
  have hmem : ∀ q, q ∈ cubeExterior J ↔ q ∈ standardCube ∧ 1 / 12 ≤ ‖ringCoord q‖ := fun q => by
    simp only [cubeExterior, mem_sdiff, mem_iUnion, J, exists_const, mem_openRingTube_iff, not_lt]
  let u : C(cubeExterior J, ↥standardCube) :=
    ⟨fun q => ⟨discTwist q, discTwist_mem_cube q.2.1⟩,
      (continuousOn_discTwist.comp_continuous continuous_subtype_val
        fun q => ((hmem _).1 q.2).2).subtype_mk _⟩
  have hν : ∀ p, blowDownTorus p ∈ standardCube := fun p => by
    obtain ⟨s, hs⟩ := Function.LeftInverse.surjective Circle.exp_arg
      (p.1⁻¹ * Circle.exp (Real.arccos ((p.1 : ℂ) * (p.2 : ℂ)).re))
    have h : blowDownTorus p = ringTube (s / (2 * Real.pi), (p.1 : ℂ) * (p.2 : ℂ)) := by
      unfold blowDownTorus
      rw [← ringGlue_exp _ ⟨(p.1 : ℂ) * (p.2 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
        exact mem_closedBall_zero_iff.1 p.2.2⟩]
      congr 2
      rw [← hs]
      congr 1
      field_simp
    obtain ⟨h0, h1, h2⟩ := ringTube_interior (s / (2 * Real.pi))
      (w := (p.1 : ℂ) * (p.2 : ℂ)) (by
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact (mem_closedBall_zero_iff.1 p.2.2).trans one_le_two)
    exact h ▸ ⟨h0.le, h1.le, h2.le⟩
  refine ⟨fun a => isEmptyElim a, J, areTubesOf_ring, u,
    fun _ => ⟨fun p => ⟨blowDownTorus p, hν p⟩, continuous_blowDownTorus.subtype_mk _⟩,
    fun q q' e => Subtype.ext (discTwist_injective (congrArg Subtype.val e :)),
    fun p p' e => Prod.ext (Subsingleton.elim _ _)
      (blowDownTorus_injective (congrArg Subtype.val e :)), ?_, ?_, ?_, fun q a => isEmptyElim a,
    fun q j t θ e => Subtype.ext (by
      show discTwist (q : Space) = _
      rw [e]
      exact discTwist_ringTwistTube t θ)⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : ‖ringCoord (x : ↥standardCube).1‖ ≤ 1 / 12
    · obtain ⟨p, hp⟩ := exists_blowDownTorus hx
      exact Or.inr (mem_iUnion.2 ⟨0, p, Subtype.ext hp⟩)
    · obtain ⟨q, hq⟩ := exists_discTwist_eq (x : ↥standardCube).1
      have hq' : 1 / 12 ≤ ‖ringCoord q‖ := by
        rw [← ringCoord_discTwist q, hq]; exact (not_le.1 hx).le
      have hqc : q ∈ standardCube := by
        by_cases h : q 0 ^ 2 + q 2 ^ 2 ≤ 1 / 4
        · obtain ⟨k1, k2⟩ := turnAxis_radius (2 * Real.arccos (-(12 * q 1))) q
          rw [discTwist, if_pos h] at hq
          refine ⟨?_, ?_, ?_⟩
          · exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
          · rw [← k2, hq]; exact (x : ↥standardCube).2.2.1
          · exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
        · rw [discTwist, if_neg h] at hq
          exact hq ▸ (x : ↥standardCube).2
      exact Or.inl ⟨⟨q, (hmem q).2 ⟨hqc, hq'⟩⟩, Subtype.ext hq⟩
  · intro q j p e
    have e' : discTwist (q : Space) = blowDownTorus p := congrArg Subtype.val e
    have h1 := ((hmem _).1 q.2).2
    rw [← ringCoord_discTwist, e', ringCoord_blowDownTorus] at h1
    exact le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (by linarith)
  · intro q q' e
    refine Subtype.ext ?_
    show discTwist (q : Space) = (q' : Space)
    rw [← e]
    have hb : max |(q : Space) 0| (max |(q : Space) 1| |(q : Space) 2|) = 1 := by
      rw [e]
      have hq := (cubeParam q').2
      have hfr : cubeParam q' ∈ TopManifold.manifoldBoundary 3 standardCube := by
        rw [← range_cubeParam]; exact mem_range_self _
      change cubeParam q' ∈ TopManifold.boundary 3 standardCube at hfr
      rw [mem_boundary_standardCube] at hfr
      refine le_antisymm (max_le hq.1 (max_le hq.2.1 hq.2.2)) (not_lt.1 fun hlt => hfr ?_)
      simp only [max_lt_iff] at hlt
      exact hlt
    unfold discTwist
    split_ifs with h
    · have hy : (q : Space) 1 = 1 ∨ (q : Space) 1 = -1 := by
        have h0 : |(q : Space) 0| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith)
        have h2 : |(q : Space) 2| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith)
        have h1 : |(q : Space) 1| = 1 := le_antisymm q.2.1.2.1 (not_lt.1 fun hlt =>
          (max_lt h0 (max_lt hlt h2)).ne hb)
        exact eq_or_eq_neg_of_abs_eq h1
      rcases hy with hy | hy <;> rw [hy]
      · rw [Real.arccos_of_le_neg_one (by norm_num)]
        refine PiLp.ext fun k => ?_
        fin_cases k <;> simp [turnAxis]
      · rw [Real.arccos_of_one_le (by norm_num)]
        refine PiLp.ext fun k => ?_
        fin_cases k <;> simp [turnAxis]
    · rfl

/-- The tubes of framing zero around the ring exist. -/
theorem areTubesOf_ring_zero :
    AreTubesOf (g := 0) (f := 0) (FramedTangleB.twistedRing 0) (fun a => isEmptyElim a)
      (fun _ => ringTube) := by
  refine ⟨fun a => isEmptyElim a, fun j => ⟨contDiff_ringTube, fun t _ =>
      ⟨?_, 1 / 12, 0, by norm_num, ?_⟩⟩, fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun j t w hw => ⟨ringTube_interior t hw, ringTube_periodic t w⟩, fun p => isEmptyElim p.1,
    ?_, fun a => isEmptyElim a⟩
  · show ringTube (t, 0) = _
    rw [ringTube_core]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCube, ringCore, FramedTangleB.twistedRing,
      TangleB.roundCircle, TangleB.Curve.circle] <;> ring
  · rw [fderiv_ringTube, zero_smul, add_zero]
    refine congrArg _ (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [boxToCubeLinear, FramedTangleB.twistedRing, TangleB.roundCircle]
  · rintro ⟨j, p⟩ hp ⟨j', p'⟩ hp' e
    exact Prod.ext (Subsingleton.elim j j') (ringTube_injOn hp hp' e)

/-- **Value.**  What is removed is near the link: the middle of a face is left. -/
theorem face_mem_cubeExterior :
    !₂[(1 : ℝ), 0, 0] ∈ cubeExterior (fun _ : Fin 1 => ringTube) := by
  refine ⟨⟨by simp, by simp, by simp⟩, fun h => ?_⟩
  obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 h
  obtain ⟨h0, -, -⟩ := ringTube_interior p.1 ((le_of_lt hp).trans one_le_two)
  rw [show ringTube (p.1, p.2) = _ from e] at h0
  simp at h0

/-- **Example.**  In the setting of the source: a tangle in a homology cube with a presentation
whose link is not empty. -/
theorem exists_presentation_in_homologyCube :
    ∃ (k : ℕ) (T : FramedTangleB (0 + 0) k) (B : BottomTopTangle 0 0),
      0 < k ∧ B.toCobordism.IsHomologyCube ∧ IsSurgeryPresentation T B :=
  ⟨1, FramedTangleB.twistedRing 1, emptyTangle, one_pos, LMOExamples.isHomologyCube_emptyTangle,
    ring_one_isSurgeryPresentation⟩

/-- **Counterexample.**  Surgery along the ring with framing zero gives no tangle in a homology
cube: its linking matrix is not invertible. -/
theorem ring_zero_not_isSurgeryPresentation (B : BottomTopTangle 0 0) :
    ¬ IsSurgeryPresentation (g := 0) (f := 0) (FramedTangleB.twistedRing 0) B := by
  rintro ⟨hB, K, J, ⟨-, hJ, -, -, hbox, -, hinj, -⟩, u, ν, hu, hν, hcov, hmeet, -, -, hglue⟩
  have hcoreJ : ∀ t, J 0 (t, 0) = ringCore t := fun t => by
    rw [((hJ 0).2 t trivial).1]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCube, ringCore, FramedTangleB.twistedRing,
      TangleB.roundCircle, TangleB.Curve.circle] <;> ring
  have hfront : ∀ t, fderiv ℝ (J 0) (t, 0) (0, 1) 1 < 0 := by
    intro t
    obtain ⟨-, c, d, hc, e⟩ := (hJ 0).2 t trivial
    have hγ : Differentiable ℝ ringCore := by
      refine (contDiff_euclidean.2 fun k => ?_ : ContDiff ℝ 1 ringCore).differentiable one_ne_zero
      fin_cases k <;> simp [ringCore] <;> fun_prop
    have hy : (deriv ringCore t) 1 = 0 :=
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp_hasDerivAt t
        (hγ t).hasDerivAt).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s => by simp [ringCore]))
    have hcirc := funext fun s => ((hJ 0).2 s trivial).1.symm.trans (hcoreJ s)
    rw [hcirc] at e
    rw [e]
    simp [boxToCubeLinear, FramedTangleB.twistedRing, TangleB.roundCircle, hy]
    exact hc
  have hper : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → J 0 (t + 1, w) = J 0 (t, w) :=
    fun t w hw => (hbox 0 t w hw).2
  have hring : IsRingTube (J 0) :=
    ⟨(hJ 0).1.continuous, hper, fun p hp p' hp' e =>
      (Prod.mk.inj (hinj (x₁ := (0, p)) (x₂ := (0, p')) hp hp' e)).2,
    fun t w hw => ⟨(hbox 0 t w hw).1.1.le, (hbox 0 t w hw).1.2.1.le, (hbox 0 t w hw).1.2.2.le⟩,
    hcoreJ, exists_front_radius (hJ 0).1 hper hcoreJ hfront⟩
  have hset : standardCube \ J 0 '' {p | ‖p.2‖ < 1} = cubeExterior J := by
    ext q
    simp [cubeExterior]
  have hmem : ∀ q : ↥(standardCube \ J 0 '' {p | ‖p.2‖ < 1}), (q : Space) ∈ cubeExterior J :=
    fun q => hset.le q.2
  let h : C(↥(standardCube \ J 0 '' {p | ‖p.2‖ < 1}), B.carrier) :=
    u.comp ⟨fun q => ⟨q.1, hmem q⟩, continuous_subtype_val.subtype_mk _⟩
  have : T2Space B.carrier := B.isTopologicalManifold.t2Space
  have hs := ((hasHomologyOfPoint_iff (R := ℤ) B.carrier).1 hB).2 1 one_ne_zero
  refine not_subsingleton_of_ringSurgery hring h (ν 0) (fun q q' e =>
      Subtype.ext (congrArg (fun x : cubeExterior J => (x : Space)) (hu e)))
    (fun p p' e => (Prod.mk.inj (hν (a₁ := (0, p)) (a₂ := (0, p')) e)).2) ?_
    (fun q p e => hmeet _ 0 p e) (fun q t θ e => hglue _ 0 t θ e) hs
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨q, rfl⟩ | hx := eq_univ_iff_forall.1 hcov x
  · exact Or.inl ⟨⟨q.1, hset.ge q.2⟩, congrArg u (Subtype.ext rfl)⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact Or.inr (Subsingleton.elim j 0 ▸ hj)

variable {a k : ℕ}

/-- **Value.**  The ring with `k` turns of framing has the linking matrix `k`, positive or not,
and no other. -/
theorem twistedRing_isCircleLinkingMatrix_iff (m : ℤ) (M : Matrix (Fin 1) (Fin 1) ℤ) :
    IsCircleLinkingMatrix (FramedTangleB.twistedRing m) M ↔ M 0 0 = m := by
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      round (GaussLinking.gaussLinking 1 ((FramedTangleB.twistedRing m).circle 0)
        (fun t => (FramedTangleB.twistedRing m).circle 0 t +
          ε • (FramedTangleB.twistedRing m).circleFrame 0 t) / (4 * Real.pi)) = m := by
    intro ε h0 h1
    have e := FramedTangleB.pushOffLinking_twistedRing m h0 h1
    unfold FramedTangleB.pushOffLinking at e
    rw [e, round_intCast]
  constructor
  · rintro ⟨ε₀, hε, h⟩
    have hpos : 0 < min (ε₀ / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
    have := h _ ⟨hpos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩ 0 0
    rwa [curveLinkingNumber_eq, key _ hpos (min_le_right _ _)] at this
  · intro hM
    refine ⟨1 / 2, by norm_num, fun ε hε i j => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [curveLinkingNumber_eq, key _ hε.1 hε.2.le, hM]

/-- **Counterexample.**  The framings `1` and `-1` are told apart. -/
theorem twistedRing_one_not_neg :
    ¬ IsCircleLinkingMatrix (FramedTangleB.twistedRing 1) (fun _ _ => -1) := by
  intro h
  exact absurd ((twistedRing_isCircleLinkingMatrix_iff 1 _).1 h) (by decide)

/-- **Property.**  A framed link has at most one linking matrix. -/
theorem isCircleLinkingMatrix_unique (T : FramedTangleB a k) {M M' : Matrix (Fin k) (Fin k) ℤ}
    (h : IsCircleLinkingMatrix T M) (h' : IsCircleLinkingMatrix T M') : M = M' := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e', he', h'⟩ := h'
  ext i j
  have hm : min e e' / 2 ∈ Ioo 0 (min e e') :=
    ⟨half_pos (lt_min he he'), half_lt_self (lt_min he he')⟩
  rw [h _ ⟨hm.1, hm.2.trans_le (min_le_left _ _)⟩ i j,
    h' _ ⟨hm.1, hm.2.trans_le (min_le_right _ _)⟩ i j]

/-- **Property.**  Every framed tangle has a linking matrix of its closed components. -/
theorem exists_isCircleLinkingMatrix (T : FramedTangleB a k) :
    ∃ M, IsCircleLinkingMatrix T M := by
  have key : ∀ i j, ∃ m : ℤ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      round (GaussLinking.gaussLinking 1 (T.circle i)
        (fun t => T.circle j t + ε • T.circleFrame j t) / (4 * Real.pi)) = m := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨round (T.selfLinking i), (T.eventually_pushOffLinking_eq i).mono fun ε e => by
        rw [← e]; rfl⟩
    · exact ⟨round (GaussLinking.gaussLinking 1 (T.circle i) (T.circle j) / (4 * Real.pi)),
        (eventually_gaussLinking_push_eq T hij).mono fun ε e => by rw [e]⟩
  choose M hM using key
  obtain ⟨e, he, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hM i))
  exact ⟨M, e, he, fun ε hε i j => by rw [curveLinkingNumber_eq]; exact (h hε i j).symm⟩

/-- **Value.**  Whatever the framings, the two circles of the Hopf link of the box, run as
`hopfCircle`, link `-1` times, and the entries off the diagonal say so. -/
theorem hopf_isCircleLinkingMatrix (S : FramedTangleB 0 2)
    (hS : S.toTangleB = TangleB.hopfCircles) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsCircleLinkingMatrix S M) : M 0 1 = -1 ∧ M 1 0 = -1 := by
  have hc : S.circle = TangleB.hopfCircle := by
    rw [show S.circle = S.toTangleB.circle from rfl, hS]; rfl
  have hπ := Real.pi_ne_zero
  have h01 : GaussLinking.gaussLinking 1 (TangleB.hopfCircle 0) (TangleB.hopfCircle 1) =
      -(4 * Real.pi) := by
    have hω : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero hπ
    have h1 := GaussLinking.gaussLinking_comp_mul_left hω (2 * Real.pi)
      (fun s => (Real.cos s, Real.sin s, 0)) (fun t => (1 + Real.cos t, 0, Real.sin t))
    rw [div_self hω] at h1
    rw [← GaussLinking.gaussLinking_hopf_eq, ← h1,
      ← GaussLinking.gaussLinking_const_smul (by norm_num : (0 : ℝ) < 1 / 2) 1
        (fun s : ℝ => (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), (0 : ℝ)))
        (fun t : ℝ => (1 + Real.cos (2 * Real.pi * t), (0 : ℝ), Real.sin (2 * Real.pi * t))),
      ← GaussLinking.gaussLinking_add_const 1
        (fun s : ℝ =>
          (1 / 2 : ℝ) • (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), (0 : ℝ)))
        (fun t : ℝ =>
          (1 / 2 : ℝ) • (1 + Real.cos (2 * Real.pi * t), (0 : ℝ), Real.sin (2 * Real.pi * t)))
        (1, 0, 1)]
    congr 1 <;> funext s <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [TangleB.hopfCircle_zero, TangleB.hopfCircle_one, TangleB.ringCurve,
        TangleB.Curve.circle] <;> ring
  have h10 : GaussLinking.gaussLinking 1 (TangleB.hopfCircle 1) (TangleB.hopfCircle 0) =
      -(4 * Real.pi) := by
    rw [← h01]
    exact GaussLinking.gaussLinking_symm zero_le_one
      (contDiff_infty.1 (TangleB.contDiff_hopfCircle 1) 1)
      (contDiff_infty.1 (TangleB.contDiff_hopfCircle 0) 1) fun s t e =>
        absurd (TangleB.hopfCircles.circle_eq_imp (j := 1) (j' := 0) e).1 (by decide)
  have key : ∀ i j : Fin 2, i ≠ j →
      GaussLinking.gaussLinking 1 (TangleB.hopfCircle i) (TangleB.hopfCircle j) =
        -(4 * Real.pi) → M i j = -1 := fun i j hij e => by
    obtain ⟨ε₀, hε₀, h⟩ := hM
    obtain ⟨ε, h1, h2⟩ := ((eventually_gaussLinking_push_eq S hij).and
      (Filter.eventually_iff.2 (Ioo_mem_nhdsGT hε₀))).exists
    rw [h ε h2 i j, curveLinkingNumber_eq, h1, hc, e, neg_div, div_self (by positivity),
      show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, round_intCast]
  exact ⟨key 0 1 (by decide) h01, key 1 0 (by decide) h10⟩

/-- **Counterexample.**  An arc and a ring that it links once, with a framing `m` other than `1` and
`-1`, present no tangle in a homology cube, although surgery is possible: `m` times the framing of
the presented arc would be one less than a multiple of `m`.  For `m = 2` the surgery gives a space
whose first homology has order `2`. -/
theorem exists_ring_not_isSurgeryPresentation {m : ℤ} (hm : ¬ IsUnit m) :
    ∃ T : FramedTangleB (0 + 1) 1, (∃ B : BottomTopTangle 0 1, IsSurgeryOn T B) ∧
      IsCircleLinkingMatrix T (fun _ _ => m) ∧
      ∀ B : BottomTopTangle 0 1, ¬ IsSurgeryPresentation T B := by
  obtain ⟨T, x, ⟨-, D, hD, hW⟩, B, -, hB, -⟩ := exists_hasWrithe_isPresentedClass (g := 0) (f := 1)
    (k := 1) (fun u v => if u = v then (if u = .inr 0 then m else 0) else 1)
    (Matrix.IsSymm.ext fun u v => by aesop)
  obtain ⟨N, hN⟩ := exists_isCircleLinkingMatrix T
  obtain ⟨U, C, -, hUC⟩ := hD.exists_linkingMatrix hB hN
  have hC : C (.inr 0) 0 = 1 := by
    simpa using (hUC (.inl (.inr 0)) (.inr 0)).symm.trans (hW _ _)
  have hNm : N 0 0 = m := by
    simpa using (hUC (.inr 0) (.inr 0)).symm.trans (hW _ _)
  refine ⟨T, ⟨B, hB⟩, ?_, fun B' h => hm ?_⟩
  · exact (show N = fun _ _ => m from Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hNm]) ▸ hN
  obtain ⟨L, hL, -⟩ := B'.existsUnique_isLinkingMatrix h.1
  have h₁ := congrFun (congrFun (h.2.det_smul_linkingMatrix hN hD hUC hL) (.inr 0)) (.inr 0)
  rw [Matrix.adjugate_subsingleton, Matrix.mul_one, Matrix.det_fin_one, hNm, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.transpose_apply, hC, smul_eq_mul, smul_eq_mul, one_mul] at h₁
  exact isUnit_of_dvd_one ⟨U (.inr 0) (.inr 0) - L (.inr 0) (.inr 0), by rw [mul_sub, h₁]; ring⟩

end FiniteTypeFoundations.SurgerySanity

end
