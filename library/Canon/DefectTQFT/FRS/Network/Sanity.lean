/-
Tests of networks of world sheets.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.DefectTQFT.FRS.Network.Witnesses.PlainDouble
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.DefectTQFT.FRS.Witnesses.BulkFieldDisc
import Canon.DefectTQFT.FRS.Witnesses.Dumbbell
import Canon.DefectTQFT.FRS.Witnesses.OneFieldDisc
import Canon.DefectTQFT.FRS.Double.Sanity
import Canon.DefectTQFT.FRS.Fragments.Sanity
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.FlatCoupon
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.StandingCoupon
import Canon.Lemmas.DefectTQFT.FRS.Existence.DrawnNetwork
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.FRS.FlatSquares
import Canon.Lemmas.DefectTQFT.FRS.HalfPlaneMaps
import Canon.Lemmas.DefectTQFT.FRS.HalfPlaneTurn
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests of the networks of world sheets

The half-plane has a collar, and the disc with one boundary field has a network made by the
prescription, whose coupon must carry that field.  A network made by the prescription meets every
component of its world sheet, so the empty one is none; on a closed sheet without insertions three
times the number of vertices is twice the number of edges; the vertical ribbons carry `U` above and
`V` below, and the ribbon of a boundary field starts at its insertion with the colour of the field.
A network with two vertices and three edges on the disc, and one with the fragments of a bulk
field, are assembled by the rules and placed as prescribed; the germ of a bulk field is to the left
of its vertical ribbons; the white sides of squares agree with the orientation of the sheet, and
the first leg at a base is the one further left.  Every world sheet has a network of the
prescription: that of the sphere without insertions or with two bulk fields has vertices, edges and
columns, that of the disc without fields has module ribbons which run from one boundary vertex to
the next, and that of the disc with two boundary fields their ribbons; every circle of a boundary
carries a coupon.
A network of the prescription is a ribbon graph in the connecting manifold, without loops, with the
colours and valences of the fragments; for a symmetric algebra, and only then, the fixed rotations
and halves of edges do not matter.  In any network ribbons and coupons keep apart; a piece of ribbon
with loose ends is a network and no graph of the prescription, whose free ends alone lie on the
boundary of the connecting manifold, one at each marked point of the double.  With a double given,
networks are the ribbon graphs in its connecting manifold: those of the prescription are among them,
and ribbons across it, and coupons with ribbons of both directions, but no ribbon with loose ends.
Their coupons are the squares embedded inside the connecting manifold, which may also stand.
-/

namespace DefectTQFT.FRS.NetworkSanity

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter HalfPlane
open scoped Manifold ContDiff Topology

noncomputable section

/-- In the half-plane, the height and the projection to the line are a collar. -/
theorem isCollar_halfPlane : IsCollar (fun x : EuclideanHalfSpace 2 => x.1 0) toLine := by
  refine ⟨isBoundaryDefining_height₀, fun x _ => contMDiff_toLine x, ?_, ?_, ?_⟩
  · intro x hx
    rw [boundary_halfPlane] at hx
    apply Subtype.ext
    rw [toLine_val]
    simp [dropHeight, height₀, hx]
  · intro x _
    refine fun (v : EuclideanSpace ℝ (Fin 2)) h₁ h₂ => ?_
    rw [(hasMFDerivAt_height₀ x).mfderiv] at h₁
    rw [(hasMFDerivAt_toLine x).mfderiv] at h₂
    change height₀ v = (0 : ℝ) at h₁
    change dropHeight v = (0 : EuclideanSpace ℝ (Fin 2)) at h₂
    change v - height₀ v • EuclideanSpace.single 0 (1 : ℝ) = 0 at h₂
    rw [h₁] at h₂
    rw [zero_smul, sub_zero] at h₂
    exact h₂
  · refine ⟨fun x hx => ⟨(boundary_halfPlane _).2 ?_, x.2, hx⟩, ?_, ?_⟩
    · simp [toLine_val, dropHeight, height₀]
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      apply Subtype.ext
      have := congrArg Subtype.val h.1
      simpa [toLine_val, dropHeight, height₀, h.2] using this
    · rintro ⟨p, t⟩ ⟨hp, h0, h1⟩
      rw [boundary_halfPlane] at hp
      dsimp only at hp h0 h1
      refine ⟨⟨p.1 + t • EuclideanSpace.single 0 1, by simpa [hp] using h0⟩,
        by simpa [hp] using h1, Prod.ext (Subtype.ext ?_) (by simp [hp])⟩
      simp [toLine_val, dropHeight, height₀, hp]

/-- The line of the collar over the origin reaches to depth `1` and no further. -/
theorem collarLine_halfPlane :
    (⟨EuclideanSpace.single 0 (1 / 2), by simp⟩ : EuclideanHalfSpace 2) ∈
        collarLine (fun x : EuclideanHalfSpace 2 => x.1 0) toLine ⟨0, le_rfl⟩ ∧
      (⟨EuclideanSpace.single 0 2, by simp⟩ : EuclideanHalfSpace 2) ∉
        collarLine (fun x : EuclideanHalfSpace 2 => x.1 0) toLine ⟨0, le_rfl⟩ := by
  refine ⟨⟨by norm_num, Subtype.ext ?_⟩, fun h => ?_⟩
  · ext i
    fin_cases i <;> simp [toLine_val, dropHeight, height₀]
  · have := h.1
    norm_num at this

/-- A projection which is only once differentiable somewhere in the collar is none. -/
theorem not_isCollar_kink :
    ¬ IsCollar (fun x : EuclideanHalfSpace 2 => x.1 0) (toLineBy kink) := fun h => by
  let x : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 (1 / 2), by simp⟩
  have h2 : ContDiffAt ℝ ∞ (fun v => ((𝓡∂ 2).symm (linePoint kink v)).1 1) x.1 := by
    have hx : range (𝓡∂ 2) ∈ nhds x.1 := by
      have hc : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 := height₀.continuous
      rw [range_modelWithCornersEuclideanHalfSpace]
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < x.1 0 by simp [x]))]
        with v hv using hv.le
    have := (contMDiffAt_iff.1 (h.2.1 x (by norm_num [x]))).2
    simp only [extChartAt, mfld_simps] at this
    have h' := ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp x.1
        (this.contDiffAt hx)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hx] with v hv
    show ((𝓡∂ 2).symm (linePoint kink v)).1 1 = (toLineBy kink ((𝓡∂ 2).symm v)).1 1
    rw [toLineBy, show ((𝓡∂ 2).symm v).1 = v from (𝓡∂ 2).right_inv hv]
  have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) (1 / 2) := by
    have hp : ContDiffAt ℝ ∞ (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 2) :=
      contDiffAt_id.smul_const _
    have he : x.1 = (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [x]
    rw [he] at h2
    refine ((h2.comp (1 / 2 : ℝ) hp).sub
      (contDiffAt_const (c := (1 / 4 : ℝ)))).congr_of_eventuallyEq (.of_forall fun t => ?_)
    show _ = ((𝓡∂ 2) ((𝓡∂ 2).symm (linePoint kink _))) 1 - 1 / 4
    rw [(𝓡∂ 2).right_inv (linePoint_mem _ _)]
    simp [linePoint, kink]
  have h4 : DifferentiableAt ℝ (fun t : ℝ => 2 * |t - 1 / 2|) (1 / 2) := by
    have : DifferentiableAt ℝ (deriv fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) (1 / 2) :=
      ((h3.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ))
    rwa [show deriv (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) = fun t => 2 * |t - 1 / 2| from
      funext fun t => (hasDerivAt_absMulSelf t).deriv] at this
  apply not_differentiableAt_abs_zero
  have h5 : DifferentiableAt ℝ (fun s : ℝ => (2 * |(s + 1 / 2) - 1 / 2|) / 2) 0 :=
    ((by simpa using h4 : DifferentiableAt ℝ (fun t : ℝ => 2 * |t - 1 / 2|) (0 + 1 / 2)).comp 0
      (differentiableAt_id.add_const _)).div_const 2
  simpa using h5

/-- A projection with a critical point on a line of constant depth is none. -/
theorem not_isCollar_squeeze :
    ¬ IsCollar (fun x : EuclideanHalfSpace 2 => x.1 0) (toLineBy squeeze) := fun h => by
  let x : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 (1 / 2), by simp⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hq : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 2) => squeeze v) x.1 := by
    have : (1 : ℝ) + 4 * x.1 0 ^ 2 ≠ 0 := by positivity
    unfold squeeze
    fun_prop (disch := assumption)
  have hline : HasDerivAt (fun u : ℝ => squeeze (x.1 + u • EuclideanSpace.single 1 1)) 0 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u + 1 * (u ^ 3 - u)) (1 + 1 * (3 * 0 ^ 2 - 1)) 0 :=
      (hasDerivAt_id 0).add (((hasDerivAt_pow 3 0).sub (hasDerivAt_id 0)).const_mul 1)
    convert h1 using 1
    · funext u
      norm_num [squeeze, x]
    · norm_num
  have h0 : fderiv ℝ squeeze x.1 (EuclideanSpace.single 1 1) = 0 := by
    have hc : HasDerivAt (fun u : ℝ => x.1 + u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add x.1
    exact (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hq.hasFDerivAt hc (by simp)).unique hline
  have hv := h.2.2.2.1 x (by norm_num [x])
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
  rw [(hasMFDerivAt_height₀ x).mfderiv, (hasMFDerivAt_toLineBy hq.hasFDerivAt).mfderiv] at hv
  have hne : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  refine hne (hv ?_ ?_)
  · change height₀ (EuclideanSpace.single 1 1) = 0
    simp [height₀]
  · change fderiv ℝ squeeze x.1 (EuclideanSpace.single 1 1) • EuclideanSpace.single (1 : Fin 2)
      (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2))
    rw [h0, zero_smul]

/-- In the region `t² ≤ 1` of the half-plane a straight descent to the slots, framed across its
projection, is a column: from `t = 1` for `U` and from `t = -1` for `V`. -/
theorem isColumn_halfPlane (above : Bool) :
    IsColumn (fun _ : EuclideanHalfSpace 2 => (1 : ℝ)) (upperChart (0, 0)) upperChart above
      (fun s => (upperChart ((if above then 1 else 3) * s, s),
        (if above then 1 else -1) * (1 - s)))
      (fun _ => ((if above then 1 else -1 : ℝ) • EuclideanSpace.single 1 1, (0 : ℝ))) := by
  refine ⟨id, monotone_id.monotoneOn _, rfl, rfl, fun s _ => rfl, by simp, ?_, ?_⟩
  · intro s hs
    cases above <;> simp [abs_lt] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [hs.1, hs.2]
  · intro s hs
    refine ⟨0, 1, ?_, zero_le_one, by simp, by simp⟩
    simp only [zero_smul, add_zero, id_eq, _root_.mul_one]
    rw [(hasMFDerivAt_upperChart _ (show (0 : ℝ) < s + 1 by linarith [hs.1])).mfderiv]
    change _ = (if above then (1 : ℝ) else -1) • (_ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1, 0)
    simp

/-- A depth that is nowhere zero is no collar of the half-plane. -/
theorem not_isCollar_const (π : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) :
    ¬ IsCollar (fun _ => (2 : ℝ)) π := fun h => by
  have := (h.1.eq_zero_iff ⟨0, le_rfl⟩).2 ((boundary_halfPlane _).2 rfl)
  norm_num at this

/-- The collar must be the whole product: a projection to one point is none. -/
theorem not_isCollar_point (p : EuclideanHalfSpace 2) :
    ¬ IsCollar (fun x : EuclideanHalfSpace 2 => x.1 0) (fun _ => p) := fun h => by
  have h0 := h.2.2.1 ⟨0, le_rfl⟩ ((boundary_halfPlane _).2 rfl)
  have h1 := h.2.2.1 ⟨EuclideanSpace.single 1 1, by simp⟩ ((boundary_halfPlane _).2 (by simp))
  have := congrArg (fun v : EuclideanHalfSpace 2 => v.1 1) (h0.symm.trans h1)
  simp at this

/-- Along the line into the half-plane the framing that turns from downwards over the side where
it and the velocity are a positive pair makes a half twist. -/
theorem isHalfTwist_turn : IsHalfTwist planeOrientation (inwardLine 0) (turn 1) := by
  refine ⟨⟨(turn_zero 1).1, by simp [(turn_zero 1).2]⟩, fun s hs => Or.inr ?_,
    1 / 2, by norm_num, fun h => ?_⟩
  swap
  · have hp := sin_pi_mul_pos (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [turn] at this
    simp [this] at hp
  refine (isPositivePair_halfPlane_iff _ _ _).2 ?_
  show 0 < area (turn 1 s).1 (curveVelocity (inwardLine 0) s).1
  rw [show (curveVelocity (inwardLine 0) s).1 = EuclideanSpace.single 0 1 from
    congrArg Prod.fst (mfderivWithin_inwardLine 0 (Ioo_subset_Ioc_self hs)), area_turn,
      _root_.one_mul]
  exact sin_pi_mul_pos hs

/-- The framing that turns over the other side makes none. -/
theorem not_isHalfTwist_turn : ¬ IsHalfTwist planeOrientation (inwardLine 0) (turn (-1)) :=
    fun h => by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hp := sin_pi_mul_pos hs
  rcases h.2.1 _ hs with h1 | h1
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    simp [turn] at this
    simp [this] at hp
  · have h1 : 0 < area (turn (-1) (1 / 2)).1 (curveVelocity (inwardLine 0) (1 / 2)).1 :=
      (isPositivePair_halfPlane_iff _ _ _).1 h1
    rw [show (curveVelocity (inwardLine 0) (1 / 2)).1 = EuclideanSpace.single 0 1 from
      congrArg Prod.fst (mfderivWithin_inwardLine 0 (Ioo_subset_Ioc_self hs)), area_turn] at h1
    linarith

/-- A band that stands upwards all the way makes none. -/
theorem not_isHalfTwist_up :
    ¬ IsHalfTwist planeOrientation (inwardLine 0) (fun _ => (0, 1)) := fun h => by
  have := h.1.2
  norm_num at this

/-- A band that stands downwards all the way, never leaning, makes none either: the fragment of
a negative germ differs from that of a positive one along the ribbon, not only at its start. -/
theorem not_isHalfTwist_down :
    ¬ IsHalfTwist planeOrientation (inwardLine 0) (fun _ => (0, -1)) := fun h => by
  obtain ⟨s, -, hs⟩ := h.2.2
  exact hs rfl

/-- A band that starts upwards and leans to the same side turns the other half turn: it makes
none. -/
theorem not_isHalfTwist_turn_back :
    ¬ IsHalfTwist planeOrientation (inwardLine 0) (fun s => ((turn 1 s).1, -(turn 1 s).2)) :=
  fun h => by
  have := h.1.2
  simp [(turn_zero 1).2] at this
  linarith

/-- A line that runs inwards up to the bottom base of a square, with the framing upwards, is
attached to that base; with the framing downwards it is not. -/
theorem isAttachedAt_halfPlane :
    IsAttachedAt (inwardLine (1 / 2)) (fun _ => (0, 1)) upperChart true false (1 / 2) ∧
      ¬ IsAttachedAt (inwardLine (1 / 2)) (fun _ => (0, -1)) upperChart true false (1 / 2) := by
  refine ⟨⟨?_, ⟨0, 1, one_pos, ?_⟩, rfl⟩, fun h => ?_⟩
  · simp [inwardLine, RibbonGraphB.level]
  · have hq : ((1 / 2 : ℝ), RibbonGraphB.level false) ∈ RibbonGraphB.unitSquare := by
      norm_num [RibbonGraphB.unitSquare, RibbonGraphB.level]
    rw [show curveVelocity (inwardLine (1 / 2)) (RibbonGraphB.level true) = _ from
      mfderivWithin_inwardLine (1 / 2) (by norm_num [RibbonGraphB.level])]
    rw [squareDeriv, squareDeriv]
    erw [mfderivWithin_upperChart_square hq, mfderivWithin_upperChart_square hq]
    simp [RibbonGraphB.outward]
  · have := congrArg Prod.snd h.2.2
    norm_num at this

section Pieces

/-- A square whose first coordinate grows towards the boundary crosses the depth `1` in its
middle with the boundary on its right. -/
theorem crossesAt_plane : CrossesAt (fun q : ℝ × ℝ => 3 / 2 - q.1) id (1 / 2) := fun q _ => by
  constructor <;> constructor <;> intro h <;> simp only [id] at * <;> linarith

/-- With the boundary on the left it does not. -/
theorem not_crossesAt_plane : ¬ CrossesAt (fun q : ℝ × ℝ => 1 / 2 + q.1) id (1 / 2) := fun h => by
  have := (h (1, 0) (by simp [RibbonGraphB.unitSquare])).2.2 (by norm_num)
  norm_num [id] at this

/-- Of the line, with itself as depth, the collar holds `0` and not `2`. -/
theorem collarPart_line :
    (0 : ℝ) ∈ collarPart id univ ∧ (2 : ℝ) ∉ collarPart id univ :=
  ⟨⟨trivial, zero_le_one⟩, fun h => by have := h.2; norm_num [id] at this⟩

/-- A component which is a point is no open disc. -/
theorem not_hasDiscFaces_point : ¬ HasDiscFaces (fun _ : Unit => (2 : ℝ)) ∅ := fun h => by
  obtain ⟨e⟩ := h () (by simp) (by norm_num)
  have : Subsingleton (ℝ × ℝ) := e.symm.toEquiv.subsingleton
  exact zero_ne_one (congrArg Prod.fst (Subsingleton.elim ((0 : ℝ), (0 : ℝ)) (1, 0)))

/-- A component which is an annulus, here the plane without a point, is no open disc. -/
theorem not_hasDiscFaces_annulus : ¬ HasDiscFaces (fun _ : ℂ => (2 : ℝ)) {0} := fun h => by
  obtain ⟨e⟩ := h 1 (by simp) (by norm_num)
  rw [Complex.isPathConnected_compl_zero.isConnected.isPreconnected.connectedComponentIn
    (by simp)] at e
  exact Complex.not_simplyConnectedSpace_compl_zero e.toHomotopyEquiv.simplyConnectedSpace

/-- The plane is an open disc. -/
theorem hasDiscFaces_plane : HasDiscFaces (fun _ : ℝ × ℝ => (2 : ℝ)) ∅ := fun x _ _ => by
  rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨Homeomorph.Set.univ _⟩

end Pieces

section Network

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X}

theorem endsAsModule_isPlanar {r : Fin N.graph.ribbons} (hr : N.EndsAsModule r) : N.IsPlanar r := by
  rintro p above ⟨c, hc, hl⟩
  obtain ⟨c', hk, hl'⟩ := hr
  by_cases h : c' = c
  · subst h
    rcases hk with ⟨x, hx⟩ | ⟨b, hb⟩ <;> simp_all
  · exact List.disjoint_left.1 (N.graph.legs_disjoint c' false c false (by simp [h]))
      (List.mem_of_getElem? hl') (List.mem_of_getElem? hl)

theorem isOnBoundaryLine_mem_shadow {x : X.carrier} (hx : N.IsOnBoundaryLine x) :
    x ∈ N.shadow := by
  rcases hx with ⟨r, hr, hx⟩ | ⟨c, -, hx⟩
  · exact Or.inr (mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨endsAsModule_isPlanar hr, hx⟩⟩)
  · exact Or.inl (mem_iUnion.2 ⟨c, hx⟩)

/-- Every component of the world sheet meets the shadow: on a component with boundary the shifted
boundary does, and a closed component is no open disc. -/
theorem shadow_meets_connectedComponent (h : N.IsFRS D) (x : X.carrier) :
    (connectedComponent x ∩ N.shadow).Nonempty := by
  obtain ⟨d, π, hc, hs, hf⟩ := h.2.2
  have hd : Continuous d := hc.1.contMDiff.continuous
  have hK : IsCompact {z | d z ≤ 1} := (isClosed_le hd continuous_const).isCompact
  have hpi : ContinuousOn π {z | d z ≤ 1} := fun z hz =>
    (hc.2.1 z hz).continuousAt.continuousWithinAt
  let Φ : X.carrier → X.carrier × ℝ := fun z => (π z, d z)
  -- the collar lines are connected
  have line : ∀ z, d z ≤ 1 → ∃ w ∈ connectedComponent z, d w = 1 := by
    intro z hz
    have := isCompact_iff_compactSpace.1 hK
    have hy : π z ∈ (𝓡∂ 2).boundary X.carrier := (hc.2.2.2.2.mapsTo hz).1
    let f : {z | d z ≤ 1} → ↥((𝓡∂ 2).boundary X.carrier ×ˢ Icc (0 : ℝ) 1) :=
      fun w => ⟨Φ w, hc.2.2.2.2.mapsTo w.2⟩
    have hf : Continuous f :=
      ((hpi.prodMk hd.continuousOn).domRestrict).subtype_mk _
    let e : {z | d z ≤ 1} ≃ₜ ↥((𝓡∂ 2).boundary X.carrier ×ˢ Icc (0 : ℝ) 1) :=
      hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hc.2.2.2.2.bijective)
    let seg : Icc (0 : ℝ) 1 → X.carrier := fun t => (e.symm ⟨(π z, t.1), hy, t.2⟩).1
    have hseg : Continuous seg := by fun_prop
    have hΦ : ∀ t, Φ (seg t) = (π z, t.1) := fun t =>
      congrArg Subtype.val (e.apply_symm_apply ⟨(π z, t.1), hy, t.2⟩)
    let t₀ : Icc (0 : ℝ) 1 := ⟨d z, (hc.2.2.2.2.mapsTo hz).2⟩
    have hz₀ : seg t₀ = z := hc.2.2.2.2.injOn (e.symm _).2 hz (hΦ t₀)
    refine ⟨seg ⟨1, by simp⟩, ?_, congrArg Prod.snd (hΦ _)⟩
    have := (isConnected_range hseg).isPreconnected.subset_connectedComponent ⟨t₀, hz₀⟩
    exact this (mem_range_self _)
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hout : ∀ z ∈ connectedComponent x, 1 < d z := by
    intro z hz
    by_contra hlt
    obtain ⟨w, hw, hw1⟩ := line z (not_lt.1 hlt)
    rw [← connectedComponent_eq hz] at hw
    have : w ∈ connectedComponent x ∩ N.shadow := ⟨hw, isOnBoundaryLine_mem_shadow (hs.1 w hw1)⟩
    rw [hne] at this
    exact this
  have hsub : connectedComponent x ⊆ N.shadowᶜ := fun z hz hzs =>
    (hne.subset ⟨hz, hzs⟩ : z ∈ (∅ : Set X.carrier))
  have hx : x ∈ N.shadowᶜ := hsub mem_connectedComponent
  have heq : connectedComponentIn N.shadowᶜ x = connectedComponent x :=
    Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hx))
      (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent hsub)
  obtain ⟨e⟩ := hf x hx (hout x mem_connectedComponent)
  rw [heq] at e
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x)).isCompact
  have : CompactSpace (ℝ × ℝ) := e.compactSpace
  exact not_compactSpace_iff.2 inferInstance ‹CompactSpace (ℝ × ℝ)›

/-- The empty network is the graph of no world sheet that has a point. -/
theorem not_isFRS_of_isEmpty (hr : IsEmpty (Fin N.graph.ribbons))
    (hc : IsEmpty (Fin N.graph.coupons)) [hX : Nonempty X.carrier] : ¬ N.IsFRS D := fun h => by
  obtain ⟨z, -, hz⟩ := shadow_meets_connectedComponent h hX.some
  simp [Network.shadow] at hz

/-- On the world sheet without points a network is empty, and it is the graph of the sheet. -/
theorem isFRS_of_isEmpty [IsEmpty X.carrier] (N : Network X) : N.IsFRS D := by
  have hc : IsEmpty (Fin N.graph.coupons) := ⟨fun c => isEmptyElim (N.plaque c (0, 0))⟩
  have hr : IsEmpty (Fin N.graph.ribbons) := ⟨fun r => isEmptyElim (N.strand r 0).1⟩
  have hb : IsEmpty X.Bulk := ⟨fun b => isEmptyElim (X.bulkPt b)⟩
  have hd : IsEmpty X.Bdry := ⟨fun b => isEmptyElim (X.bdryPt b)⟩
  refine ⟨⟨fun c => isEmptyElim c, fun b => isEmptyElim b, fun b => isEmptyElim b,
    fun b => isEmptyElim b, fun c => isEmptyElim c, fun r => isEmptyElim r⟩,
    ⟨fun r => isEmptyElim r, fun r => isEmptyElim r, fun b => isEmptyElim b,
      ⟨isEmptyElim, isEmptyElim, fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩,
    ⟨isEmptyElim, id, ?_, ?_, fun x => isEmptyElim x⟩⟩
  · exact ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun p hp => isEmptyElim p.1⟩
  · exact ⟨fun x => isEmptyElim x, fun r => isEmptyElim r, fun c => isEmptyElim c,
      fun b => isEmptyElim b, fun x => isEmptyElim x⟩

/-- The vertical ribbons start on the two sheets: the one coloured `U` above and the one coloured
`V` below the slice. -/
theorem vertical_ribbon (h : N.IsFRS D) {p : X.Bulk} {above : Bool}
    {r : Fin N.graph.ribbons} (hr : N.IsVertical p above r) :
    N.colouring.ribbon r = (if above then X.bulkLeft p else X.bulkRight p) ∧
      N.strand r 0 =
        (X.bulkPt p, (if above then 1 else -1) * Real.sqrt (D.height (X.bulkPt p))) := by
  obtain ⟨Φ, O, -, hΦ⟩ := h.2.1.2.2.2
  obtain ⟨-, -, -, -, -, -, h0, -, -, hcol⟩ := hΦ p
  obtain ⟨g, -, hg0, -, hproj, hstart, -⟩ := hcol above r hr
  constructor
  · obtain ⟨c, hc, hl⟩ := hr
    have hs := h.1.1 c
    obtain ⟨bot, top, hlegs, hbot, -⟩ := hs
    simp only [hc, CouponKind.bottom, List.map_eq_cons_iff, List.map_eq_nil_iff] at hbot
    obtain ⟨u, _, rfl, hu, a, _, rfl, -, w, _, rfl, hw, rfl⟩ := hbot
    cases above <;> simp [hlegs.1] at hl <;> subst hl <;> simp [hu, hw]
  · refine Prod.ext ?_ hstart
    rw [hproj 0 (by simp), hg0]
    simp [h0]

/-- **The germ of a bulk insertion is to the left of both of its vertical ribbons**: the projection
of each runs, never back, along a curve that leaves the insertion in a direction which with the
germ forms a positive pair. -/
theorem vertical_ribbon_germ {height : X.carrier → ℝ} (h : N.IsPlacedIn height) {p : X.Bulk}
    {above : Bool} {r : Fin N.graph.ribbons} (hr : N.IsVertical p above r) :
    ∃ (path : ℝ → X.carrier) (g : ℝ → ℝ), path 0 = X.bulkPt p ∧ ContinuousOn g (Icc 0 1) ∧
      MonotoneOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 = path (g s)) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) path 0 ∧
      IsPositivePair X.orientation (X.bulkPt p)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) path 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) (X.bulkVec p) := by
  obtain ⟨Φ, O, -, hΦ⟩ := h.2.2.2
  obtain ⟨hO, hsub, hinj, hs, -, hpos, h0, ⟨a, ha, hup⟩, -, hcol⟩ := hΦ p
  obtain ⟨g, hg, hg0, hg1, hproj, -⟩ := hcol above r hr
  set slot : ℝ := if above then 1 else 3 with hslot
  have hslot0 : 0 < slot ∧ slot ≤ 4 := by rw [hslot]; split <;> norm_num
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ O p := hsub ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (slot * t, t) ∈ O p := fun t ht =>
    hsub ⟨⟨mul_nonneg hslot0.1.le ht.1, by nlinarith [ht.1, ht.2]⟩, ht.1, by linarith [ht.2]⟩
  have hgI : MapsTo g (Icc 0 1) (Icc 0 1) := fun s hs' =>
    ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) hs' hs'.1,
      hg1 ▸ hg hs' (right_mem_Icc.2 zero_le_one) hs'.2⟩
  have hline : HasDerivAt (fun t : ℝ => (slot * t, t)) (slot, 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul slot).prodMk (hasDerivAt_id (0 : ℝ))
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (slot * 0, 0) := by
    rw [MulZeroClass.mul_zero]
    exact ((hs _ h00).contMDiffAt (hO.mem_nhds h00)).mdifferentiableAt (by simp)
  have hc := HasMFDerivAt.comp (f := fun t : ℝ => (slot * t, t)) (g := Φ p) 0 hd.hasMFDerivAt
    hline.hasFDerivAt.hasMFDerivAt
  have hgc : ContinuousOn g (Icc 0 1) := by
    let j : Icc (0 : ℝ) 1 → X.carrier := fun t => Φ p (slot * t, t)
    have hjc : Continuous j := hs.continuousOn.comp_continuous (by fun_prop) fun t => hmem t t.2
    have hj : Function.Injective j := fun t t' he =>
      Subtype.ext (Prod.ext_iff.1 (hinj (hmem t t.2) (hmem t' t'.2) he)).2
    have hl : Continuous fun s : Icc (0 : ℝ) 1 => (⟨g s, hgI s.2⟩ : Icc (0 : ℝ) 1) :=
      (hjc.isClosedEmbedding hj).isEmbedding.continuous_iff.2
        ((continuousOn_iff_continuous_domRestrict.1
          (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)).congr
            fun s => hproj s s.2)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hl)
  refine ⟨fun t => Φ p (slot * t, t), g, by simp [h0], hgc, hg, hg0, hg1, hproj,
    hc.mdifferentiableAt, ?_⟩
  set e₁ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (0, 0) (1, 0) with he₁
  set e₂ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (0, 0) (0, 1) with he₂
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => Φ p (slot * t, t)) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = slot • e₁ + e₂ := by
    erw [hc.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (slot * 0, 0) ((1 : ℝ) • (slot, (1 : ℝ))) = _
    rw [one_smul, MulZeroClass.mul_zero, show (slot, (1 : ℝ)) =
      slot • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp]
    exact (map_add _ _ _).trans (congrArg (· + e₂) (map_smul _ _ _))
  have hp : IsPositivePair X.orientation (X.bulkPt p) e₁ e₂ := h0 ▸ hpos _ h00
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (X.bulkPt p)
  have hp' : 0 < σ * area e₁ e₂ := (hσ _ _).1 hp
  rw [hv]
  refine (hσ _ _).2 ?_
  change 0 < σ * area (slot • e₁ + e₂) (X.bulkVec p : EuclideanSpace ℝ (Fin 2))
  have hb : (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) = a⁻¹ • e₂ := by
    rw [he₂]; exact ((congrArg (a⁻¹ • ·) hup).trans (inv_smul_smul₀ ha.ne' _)).symm
  rw [hb, show σ * area (slot • e₁ + e₂) (a⁻¹ • e₂) = slot * a⁻¹ * (σ * area e₁ e₂) by
    simp [area]; ring]
  exact mul_pos (mul_pos hslot0.1 (inv_pos.2 ha)) hp'

/-- **Over a bulk insertion the framings of the vertical ribbons are those of the marked points**:
where the ribbon stands over the insertion, either the band is seen from its side, with its framing
upwards, or the horizontal part of the framing forms with the germ the pair that
`Double.marks_bulk` asks of the framing of the marked point. -/
theorem vertical_ribbon_framing (h : N.IsFRS D) {p : X.Bulk} {above : Bool}
    {r : Fin N.graph.ribbons} (hr : N.IsVertical p above r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hp : (N.strand r s).1 = X.bulkPt p) :
    (N.framing r s).1 = 0 ∧ 0 < (N.framing r s).2 ∨
      if above then IsPositivePair X.orientation (X.bulkPt p) (N.framing r s).1 (X.bulkVec p)
      else IsPositivePair X.orientation (X.bulkPt p) (X.bulkVec p) (N.framing r s).1 := by
  obtain ⟨Φ, O, -, hΦ⟩ := h.2.1.2.2.2
  obtain ⟨-, hsub, hinj, -, -, hpos, h0, ⟨a, ha, hup⟩, -, hcol⟩ := hΦ p
  obtain ⟨g, hg, hg0, hg1, hproj, -, -, hfr⟩ := hcol above r hr
  obtain ⟨α, β, hν, hβ, hzero, -⟩ := hfr s hs
  have hgI : g s ∈ Icc (0 : ℝ) 1 :=
    ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1.le,
      hg1 ▸ hg (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2.le⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ O p := hsub ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
  set slot : ℝ := if above then 1 else 3 with hslot
  have hslot' : 0 ≤ slot ∧ slot ≤ 3 := by rw [hslot]; split <;> norm_num
  have hmem : (slot * g s, g s) ∈ O p :=
    hsub ⟨⟨by nlinarith [hgI.1], by nlinarith [hgI.1, hgI.2]⟩, hgI.1, by linarith [hgI.2]⟩
  have hz : g s = 0 := (Prod.ext_iff.1 (hinj hmem h00
    ((hproj s (Ioo_subset_Icc_self hs)).symm.trans (hp.trans h0.symm)))).2
  rw [hz, MulZeroClass.mul_zero] at hν
  rcases hβ.eq_or_lt with hb | hb
  · obtain ⟨hα, hv⟩ := hzero hb.symm
    refine Or.inl ⟨hν.trans ?_, hv⟩
    simp only [hα, ← hb, MulZeroClass.mul_zero, zero_smul, add_zero]
    rfl
  set e₁ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (0, 0) (1, 0) with he₁
  set e₂ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) (0, 0) (0, 1) with he₂
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (X.bulkPt p)
  have hd : 0 < β * a⁻¹ * (σ * area e₁ e₂) :=
    mul_pos (mul_pos hb (inv_pos.2 ha)) ((hσ _ _).1 (h0 ▸ hpos _ h00))
  have hv : (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) = a⁻¹ • e₂ := by
    rw [he₂]; exact ((congrArg (a⁻¹ • ·) hup).trans (inv_smul_smul₀ ha.ne' _)).symm
  have hlin : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (c d : ℝ),
      area (c • x + d • y) (a⁻¹ • y) = c * a⁻¹ * area x y ∧
        area (a⁻¹ • y) (c • x + d • y) = -(c * a⁻¹ * area x y) := fun x y c d => by
    simp [area]
    constructor <;> ring
  refine Or.inr ?_
  cases above
  · refine (hσ _ _).2 (hd.trans_eq ?_)
    change _ = σ * area (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) (N.framing r s).1
    rw [hν, hv]
    erw [(hlin e₁ e₂ _ α).2]
    simp
    ring
  · refine (hσ _ _).2 (hd.trans_eq ?_)
    change _ = σ * area (N.framing r s).1 (X.bulkVec p : EuclideanSpace ℝ (Fin 2))
    rw [hν, hv]
    erw [(hlin e₁ e₂ _ α).1]
    simp
    ring

/-- Without coupons there is no assembly over an insertion. -/
theorem not_isAssembled_of_isEmpty (hc : IsEmpty (Fin N.graph.coupons)) [Nonempty X.Bdry] :
    ¬ N.IsAssembled := fun h => by
  obtain ⟨c, -⟩ := h.2.2.2.1 (Classical.arbitrary X.Bdry)
  exact isEmptyElim c

/-- Without coupons no boundary is shifted to the depth `1`. -/
theorem not_isShiftedBoundary_of_isEmpty (hc : IsEmpty (Fin N.graph.coupons))
    {d : X.carrier → ℝ} {π : X.carrier → X.carrier} {x : X.carrier} (hx : d x = 1) :
    ¬ N.IsShiftedBoundary d π := fun h => by
  rcases h.1 x hx with ⟨r, ⟨c, -⟩, -⟩ | ⟨c, -⟩ <;> exact isEmptyElim c

/-- **The start of the ribbon of a boundary field fits the marked point of the double**: it is
there, and the band stands vertically, to the sheet to which the framing of that point leans. So
the two fragments of the prescription, for the two relative orientations, are told apart at the
marked point. -/
theorem boundary_ribbon_start (h : N.IsFRS D) {b : X.Bdry} {r : Fin N.graph.ribbons}
    (hr : N.IsBoundaryLeg b r) :
    ∃ m ∈ D.surface.marks, N.strand r 0 = D.incl m.pt ∧ (N.framing r 0).1 = 0 ∧
      0 < (N.framing r 0).2 * rateAlong (fun y => (D.incl y).2) m.pt m.vec := by
  obtain ⟨m, hm, hpt, -, -, -, hplus, hminus⟩ := D.marks_bdry b
  obtain ⟨hstart, htwist⟩ := h.2.1.2.2.1 b r hr
  refine ⟨m, hm, hstart.trans hpt.symm, ?_⟩
  by_cases hp : IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)
  swap
  · obtain ⟨⟨h1, h2⟩, -⟩ := htwist hp
    exact ⟨h1, mul_pos_of_neg_of_neg h2 (hminus hp)⟩
  obtain ⟨c, hc, hl⟩ := hr
  have hcoupon : ∀ c' i, (N.graph.legs c' false)[i]? = some (r, true) → c' = c := fun c' i hl' => by
    by_contra hne
    exact List.disjoint_left.1 (N.graph.legs_disjoint c' false c false (by simp [hne]))
      (List.mem_of_getElem? hl') (List.mem_of_getElem? hl)
  have hplanar : N.IsPlanar r := fun p above ⟨c', hc', hl'⟩ => by
    rw [hcoupon c' _ hl'] at hc'
    simp [hc'] at hc
  have hvert : ∀ s ∈ Ioo (0 : ℝ) 1, N.framing r s = (0, 1) :=
    h.2.1.2.1 r hplanar fun b' ⟨c', hc', hl'⟩ => by
      rw [hcoupon c' _ hl', hc] at hc'
      exact CouponKind.boundaryField.inj hc' ▸ hp
  set lift : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ) :=
    fun s => ⟨N.strand r s, N.framing r s⟩
  have hlift : ContinuousOn lift (Icc 0 1) := N.framing_continuousOn r
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hlim : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact h0
  have hpair := (contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (M := X.carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn hlift
  have hsnd : ContinuousOn (fun s => (N.framing r s).2) (Icc 0 1) :=
    ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn hpair)).snd
  have : NeBot (𝓝[Ioo 0 1] (0 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.1 hlim
  have e2 : (N.framing r 0).2 = 1 :=
    tendsto_nhds_unique ((hsnd 0 h0).mono Ioo_subset_Icc_self).tendsto
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [hvert s hs]))
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) (N.strand r 0).1
  have hfst : ContinuousOn (fun s =>
      (⟨(N.strand r s).1, (N.framing r s).1⟩ : TangentBundle (𝓡∂ 2) X.carrier)) (Icc 0 1) :=
    continuous_fst.comp_continuousOn hpair
  have hb0 : (N.strand r 0).1 ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (N.strand r 0).1
  have hnear : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N.strand r s).1 ∈ e.baseSet :=
    ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) 0 h0
      ).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hb0)
  have hval : ContinuousWithinAt (fun s => (e ⟨(N.strand r s).1, (N.framing r s).1⟩).2)
      (Icc 0 1) 0 :=
    (continuous_snd.continuousAt.comp (e.continuousOn.continuousAt
      (e.open_source.mem_nhds (e.mem_source.2 hb0)))).comp_continuousWithinAt (hfst 0 h0)
  have hz : (e ⟨(N.strand r 0).1, (N.framing r 0).1⟩).2 = 0 := by
    refine tendsto_nhds_unique ((hval.mono Ioo_subset_Icc_self).tendsto)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_mono _ Ioo_subset_Icc_self hnear] with s hs hsb
    rw [hvert s hs]
    exact ((e.linear ℝ hsb).map_zero).symm
  refine ⟨?_, by rw [e2, _root_.one_mul]; exact hplus hp⟩
  exact (e.continuousLinearEquivAt ℝ _ hb0).injective (hz.trans (map_zero _).symm)

/-- The ribbon of a boundary field has the colour of its insertion and starts there. -/
theorem boundary_ribbon (h : N.IsFRS D) {b : X.Bdry} {r : Fin N.graph.ribbons}
    (hr : N.IsBoundaryLeg b r) :
    N.colouring.ribbon r = X.bdryColour b ∧ N.strand r 0 = (X.bdryPt b, 0) := by
  refine ⟨?_, (h.2.1.2.2.1 b r hr).1⟩
  obtain ⟨c, hc, hl⟩ := hr
  have hs := h.1.1 c
  obtain ⟨bot, top, hlegs, hbot, -⟩ := hs
  simp only [hc, CouponKind.bottom, List.map_eq_cons_iff, List.map_eq_nil_iff] at hbot
  obtain ⟨m, _, rfl, -, u, _, rfl, hu, rfl⟩ := hbot
  simp [hlegs.1] at hl
  exact hl ▸ hu

/-- **A graph of the prescription makes the connecting manifold a cobordism to the double**: its
free ends are starts of ribbons and correspond to the marked points of the double, with their
colours. -/
theorem free_ends_marks (h : N.IsFRS D) :
    (∀ m ∈ D.surface.marks, ∃! r, N.graph.IsFree (r, false) ∧ N.strand r 0 = D.incl m.pt ∧
        N.colouring.ribbon r = m.colour) ∧
      ∀ r e, N.graph.IsFree (r, e) → e = false ∧ ∃ m ∈ D.surface.marks,
        N.strand r 0 = D.incl m.pt := by
  have bulk : ∀ p above, ∃ r, N.IsVertical p above r := fun p above => by
    obtain ⟨c, hc, -⟩ := h.1.2.1 p
    obtain ⟨bot, top, hl, hb, -⟩ := h.1.1 c
    rw [hc] at hb
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1
      ((List.length_map _).symm.trans (congrArg List.length hb))
    cases above
    · exact ⟨z, c, hc, by rw [hl.1]; rfl⟩
    · exact ⟨x, c, hc, by rw [hl.1]; rfl⟩
  have bdry : ∀ b, ∃ r, N.IsBoundaryLeg b r := fun b => by
    obtain ⟨c, hc, -⟩ := h.1.2.2.2.1 b
    obtain ⟨bot, top, hl, hb, -⟩ := h.1.1 c
    rw [hc] at hb
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1
      ((List.length_map _).symm.trans (congrArg List.length hb))
    exact ⟨y, c, hc, by rw [hl.1]; rfl⟩
  have free := h.1.2.2.2.2.2
  refine ⟨fun m hm => ?_, fun r e hr => ?_⟩
  · obtain ⟨r, hf, hs, hcol⟩ : ∃ r, N.graph.IsFree (r, false) ∧ N.strand r 0 = D.incl m.pt ∧
        N.colouring.ribbon r = m.colour := by
      have same : ∀ m' ∈ D.surface.marks, D.incl m'.pt = D.incl m.pt → m' = m := fun m' hm' he =>
        D.surface.injOn_pt hm' hm (D.injective_incl he)
      rcases D.marks_over m hm with ⟨p, hp⟩ | ⟨b, hb⟩
      · have ht : (D.incl m.pt).2 ^ 2 = D.height (X.bulkPt p) :=
          (D.range_incl.subset (mem_range_self m.pt)).trans (congrArg _ hp.symm)
        obtain ⟨above, ha⟩ : ∃ above : Bool,
            (D.incl m.pt).2 = (if above then 1 else -1) * √(D.height (X.bulkPt p)) := by
          rw [← ht, Real.sqrt_sq_eq_abs]
          rcases abs_choice (D.incl m.pt).2 with e | e
          · exact ⟨true, by simp [e]⟩
          · exact ⟨false, by simp [e]⟩
        obtain ⟨m', hm', hpt, -, hc', -⟩ := D.marks_bulk p above
        obtain rfl := same m' hm' (hpt.trans (Prod.ext hp ha.symm))
        obtain ⟨r, hr⟩ := bulk p above
        obtain ⟨h1, h2⟩ := vertical_ribbon h hr
        exact ⟨r, (free r false).2 ⟨rfl, .inl ⟨p, above, hr⟩⟩, h2.trans hpt.symm, h1.trans hc'.symm⟩
      · obtain ⟨m', hm', hpt, -, hc', -⟩ := D.marks_bdry b
        have ht : (D.incl m.pt).2 ^ 2 = D.height (X.bdryPt b) :=
          (D.range_incl.subset (mem_range_self m.pt)).trans (congrArg _ hb.symm)
        rw [(D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)] at ht
        obtain rfl := same m' hm'
          (hpt.trans (Prod.ext hb (pow_eq_zero_iff two_ne_zero |>.1 ht).symm))
        obtain ⟨r, hr⟩ := bdry b
        obtain ⟨h1, h2⟩ := boundary_ribbon h hr
        exact ⟨r, (free r false).2 ⟨rfl, .inr ⟨b, hr⟩⟩, h2.trans hpt.symm, h1.trans hc'.symm⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    exact ⟨r, ⟨hf, hs, hcol⟩, fun r' hr' =>
      (N.strand_injective r' r 0 h0 0 h0 (hr'.2.1.trans hs.symm)).1⟩
  · obtain ⟨rfl, ⟨p, above, hv⟩ | ⟨b, hb⟩⟩ := (free r e).1 hr
    · obtain ⟨m, hm, hpt, -⟩ := D.marks_bulk p above
      exact ⟨rfl, m, hm, (vertical_ribbon h hv).2.trans hpt.symm⟩
    · obtain ⟨m, hm, hpt, -⟩ := D.marks_bdry b
      exact ⟨rfl, m, hm, (boundary_ribbon h hb).2.trans hpt.symm⟩

/-- On a closed world sheet without insertions every coupon is a vertex or an edge, and as the
decomposition is trivalent, three times the vertices are twice the edges. -/
theorem three_mul_vertices (h : N.IsFRS D) [IsEmpty X.Bulk] [IsEmpty X.Bdry]
    (hX : (𝓡∂ 2).boundary X.carrier = ∅) :
    3 * Nat.card {c // N.kind c = .vertex} = 2 * Nat.card {c // N.kind c = .edge} := by
  classical
  have kinds : ∀ c, N.kind c = .vertex ∨ N.kind c = .edge := fun c => by
    cases hk : N.kind c with
    | vertex => simp
    | edge => simp
    | pair b => exact isEmptyElim b
    | bulkField b => exact isEmptyElim b
    | boundaryVertex y => exact absurd y.2.1 (by simp [hX])
    | boundaryField b => exact isEmptyElim b
  have size : ∀ c, (∀ e : Bool, ∀ z ∈ N.graph.legs c (!e), z.2 = e) ∧
      (N.graph.legs c true).length = (if N.kind c = .vertex then 3 else 0) ∧
      (N.graph.legs c false).length = (if N.kind c = .edge then 2 else 0) := by
    intro c
    obtain ⟨bot, top, hlegs, hbot, htop, -⟩ := h.1.1 c
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | _) z hz
      · rw [Bool.not_false, hlegs.2] at hz
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz
        rfl
      · rw [Bool.not_true, hlegs.1] at hz
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz
        rfl
    · rw [hlegs.2, List.length_map, ← List.length_map (f := N.colouring.ribbon), htop]
      rcases kinds c with hk | hk <;> simp [hk, CouponKind.top]
    · rw [hlegs.1, List.length_map, ← List.length_map (f := N.colouring.ribbon), hbot]
      rcases kinds c with hk | hk <;> simp [hk, CouponKind.bottom]
  have closed : ∀ r e, ∃ c, (r, e) ∈ N.graph.legs c (!e) := by
    intro r e
    have hnf : ¬ N.graph.IsFree (r, e) := fun hf => by
      rcases ((h.1.2.2.2.2.2 r e).1 hf).2 with ⟨p, -, -⟩ | ⟨b, -⟩ <;> exact isEmptyElim ‹_›
    simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hnf
    obtain ⟨c, top, hm⟩ := hnf
    obtain rfl : top = !e := by
      have := (size c).1 (!top) (r, e) (by simpa using hm)
      simp at this
      simp [this]
    exact ⟨c, hm⟩
  have count : ∀ e : Bool, Fintype.card (Fin N.graph.ribbons) =
      ∑ c, (N.graph.legs c (!e)).length := by
    intro e
    have hleg : ∀ c, ∀ z ∈ N.graph.legs c (!e), z.2 = e := fun c => (size c).1 e
    rw [← Finset.sum_congr rfl fun c _ => List.toFinset_card_of_nodup
      (N.graph.legs_nodup c (!e)), ← Finset.card_biUnion]
    · refine Finset.card_bij (fun r _ => (r, e)) ?_ (by simp) ?_
      · intro r _
        obtain ⟨c, hc⟩ := closed r e
        simpa using ⟨c, hc⟩
      · intro z hz
        obtain ⟨c, hc⟩ : ∃ c, z ∈ N.graph.legs c (!e) := by simpa using hz
        exact ⟨z.1, Finset.mem_univ _, Prod.ext rfl (hleg c z hc).symm⟩
    · intro c _ c' _ hne
      simp only [Function.onFun, Finset.disjoint_left, List.mem_toFinset]
      exact fun z hz hz' => List.disjoint_left.1
        (N.graph.legs_disjoint c (!e) c' (!e) (by simp [hne])) hz hz'
  have hv : ∑ c, (N.graph.legs c true).length = 3 * Nat.card {c // N.kind c = .vertex} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => (size c).2.1
  have he : ∑ c, (N.graph.legs c false).length = 2 * Nat.card {c // N.kind c = .edge} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => (size c).2.2
  rw [← hv, ← he]
  exact (count false).symm.trans (count true)

omit [RightRigidCategory C] in
/-- The colours at the bases of every kind of coupon make up the source and the target of its
morphism. -/
theorem morphism_source_target (K : CouponKind X) :
    K.morphism.left = RibbonGraphB.tensorList K.bottom ∧
      K.morphism.right = RibbonGraphB.tensorList K.top := by
  cases K <;> exact ⟨rfl, rfl⟩

omit [RightRigidCategory C] in
/-- Every world sheet, also one without insertions and boundary, offers a vertex from which three
ribbons start and an edge in whose middle two end. -/
theorem exists_vertex_edge (X : WorldSheet k A) :
    ∃ v e : CouponKind X, v.top.length = 3 ∧ v.bottom = [] ∧ e.bottom.length = 2 ∧ e.top = [] :=
  ⟨.vertex, .edge, rfl, rfl, rfl, rfl⟩

omit [RightRigidCategory C] in
/-- The three ways to turn the fragment of an inner vertex make one kind: there is a single one from
which three ribbons of `A` start and at which none ends. -/
theorem existsUnique_vertex (X : WorldSheet k A) :
    ∃! κ : CouponKind X, κ.bottom = [] ∧ κ.top = [A, A, A] :=
  ⟨.vertex, ⟨rfl, rfl⟩, fun κ h => by
    cases κ <;> simp_all [CouponKind.bottom, CouponKind.top]⟩

omit [RightRigidCategory C] in
/-- The two ways to place the fragment of an edge make one kind: there is a single one at which two
ribbons of `A` end and from which none starts. -/
theorem existsUnique_edge (X : WorldSheet k A) :
    ∃! κ : CouponKind X, κ.bottom = [A, A] ∧ κ.top = [] :=
  ⟨.edge, ⟨rfl, rfl⟩, fun κ h => by
    cases κ <;> simp_all [CouponKind.bottom, CouponKind.top]⟩

omit [RightRigidCategory C] in
/-- At every boundary point that is no insertion, also on a circle without insertions, a ribbon of
`A` can leave the ribbon of the boundary condition. -/
theorem exists_boundary_branching (x : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)) :
    ∃ κ : CouponKind X, κ.bottom = [(X.segmentLabel x).X] ∧
      κ.top = [A, (X.segmentLabel x).X] :=
  ⟨.boundaryVertex x, rfl, rfl⟩

omit [RightRigidCategory C] in
/-- Every bulk insertion has a pair of ribbons of `A` of its own. -/
theorem exists_own_pair (X : WorldSheet k A) :
    ∃ p : X.Bulk → CouponKind X, p.Injective ∧ ∀ b, (p b).bottom = [] ∧ (p b).top = [A, A] :=
  ⟨.pair, fun _ _ h => by cases h; rfl, fun _ => ⟨rfl, rfl⟩⟩

omit [RightRigidCategory C] in
/-- The coupon at an inner vertex is such that a ribbon joined to its first leg by an edge branches
by the comultiplication. -/
theorem vertex_fragment :
    ∃ f : 𝟙_ C ⟶ A ⊗ A ⊗ A, (CouponKind.vertex : CouponKind X).morphism = Arrow.mk f ∧
      (A ◁ f) ≫ (α_ A A (A ⊗ A)).inv ≫ (edgeMorphism A ▷ (A ⊗ A)) ≫ (λ_ (A ⊗ A)).hom =
        (ρ_ A).hom ≫ ComonObj.comul (X := A) :=
  ⟨_, rfl, FragmentsSanity.vertexMorphism_branch A⟩

/-- With its incoming end bent up it is `Δ ∘ Φ⁻¹`. -/
theorem vertex_fragment_dual :
    ∃ e : A ≅ (Aᘁ : C), e.hom = TensorCat.pairingMapRight A (ComonObj.counit (X := A)) ∧
      (CouponKind.vertex : CouponKind X).morphism =
        Arrow.mk (η_ A (Aᘁ : C) ≫ (A ◁ (e.inv ≫ ComonObj.comul (X := A)))) := by
  obtain ⟨e, he, hv⟩ := FragmentsSanity.exists_iso_vertexMorphism A
  exact ⟨e, he, congrArg Arrow.mk hv⟩

omit [RightRigidCategory C] in
/-- The coupon in the middle of an edge straightens a pair of outgoing ribbons. -/
theorem edge_fragment :
    ∃ f : A ⊗ A ⟶ 𝟙_ C, (CouponKind.edge : CouponKind X).morphism = Arrow.mk f ∧
      (pairMorphism A ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ f) = (λ_ A).hom ≫ (ρ_ A).inv :=
  ⟨_, rfl, FragmentsSanity.pairMorphism_zigzag A⟩

omit [RightRigidCategory C] in
/-- The coupon at a boundary vertex is such that a ribbon joined to its new leg by an edge acts on
the boundary condition. -/
theorem boundaryVertex_fragment (x : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)) :
    ∃ f : (X.segmentLabel x).X ⟶ A ⊗ (X.segmentLabel x).X,
      (CouponKind.boundaryVertex x : CouponKind X).morphism = Arrow.mk f ∧
      (A ◁ f) ≫ (α_ A A _).inv ≫ (edgeMorphism A ▷ _) ≫ (λ_ _).hom =
        (ModObj.smul (M := A) (X := (X.segmentLabel x).X) :
          A ⊗ (X.segmentLabel x).X ⟶ (X.segmentLabel x).X) :=
  ⟨_, rfl, FragmentsSanity.boundaryVertexMorphism_branch A (X.segmentLabel x).X⟩

omit [RightRigidCategory C] in
/-- The two coupons of a bulk insertion: the field, with its legs regrouped, and a pair which an
edge straightens. -/
theorem bulk_fragment (b : X.Bulk) :
    (∃ f : X.bulkLeft b ⊗ A ⊗ X.bulkRight b ⟶ A, (CouponKind.bulkField b).morphism = Arrow.mk f ∧
      (α_ (X.bulkLeft b) A (X.bulkRight b)).hom ≫ f = X.bulkField b) ∧
    ∃ p : 𝟙_ C ⟶ A ⊗ A, (CouponKind.pair b).morphism = Arrow.mk p ∧
      (p ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ edgeMorphism A) = (λ_ A).hom ≫ (ρ_ A).inv :=
  ⟨⟨_, rfl, Iso.hom_inv_id_assoc _ _⟩, ⟨_, rfl, FragmentsSanity.pairMorphism_zigzag A⟩⟩

/-- The disc with the boundary field `ψ : M ⊗ U ⟶ M` has a network with one coupon and two
ribbons which, in every double, is made by the prescription exactly when the coupon carries
`ψ`. -/
theorem exists_isFRS_disc (M : Mod C A) (U : C) (ψ : boundaryFields k M M U) :
    ∃ N : (M.X ⊗ U ⟶ M.X) → Network (SpiralDisc.sheet M U ψ),
      (∀ f, (N f).graph.coupons = 1 ∧ (N f).graph.ribbons = 2) ∧
        ∀ f D, (N f).IsFRS D ↔ f = ψ.1 :=
  ⟨SpiralDisc.network M U ψ, fun _ => ⟨rfl, rfl⟩, SpiralDisc.isFRS_network_iff M U ψ⟩

/-- **Every world sheet has a graph of the prescription**, whatever its genus and its boundary, in
the connecting manifold of each of its doubles; the fields of all insertions are on its coupons. -/
theorem exists_isFRS (D : Double X) : ∃ N : Network X, N.IsFRS D ∧
    (∀ p, ∃ c, Arrow.mk (N.colouring.coupon c) =
      Arrow.mk ((α_ (X.bulkLeft p) A (X.bulkRight p)).inv ≫ X.bulkField p)) ∧
    ∀ b, ∃ c, Arrow.mk (N.colouring.coupon c) = Arrow.mk (X.bdryField b) := by
  obtain ⟨N, h⟩ := exists_isFRS_network D
  refine ⟨N, h, fun p => ?_, fun b => ?_⟩
  · obtain ⟨c, hc, -⟩ := h.1.2.1 p
    obtain ⟨-, -, -, -, -, hm⟩ := h.1.1 c
    exact ⟨c, hm.trans (congrArg CouponKind.morphism hc)⟩
  · obtain ⟨c, hc, -⟩ := h.1.2.2.2.1 b
    obtain ⟨-, -, -, -, -, hm⟩ := h.1.1 c
    exact ⟨c, hm.trans (congrArg CouponKind.morphism hc)⟩

/-- The disc without insertions, whose boundary carries any module, has a network with two
vertices, three edges and six ribbons which is assembled by the rules and placed in the slice as
prescribed. -/
theorem exists_network_vertices_edges (M : Mod C A) :
    ∃ N : Network (DiscWitness.plainDisc (k := k) M), N.graph.ribbons = 6 ∧ N.IsAssembled ∧
      (∀ h, N.IsPlacedIn h) ∧ Nat.card {c // N.kind c = .vertex} = 2 ∧
        Nat.card {c // N.kind c = .edge} = 3 := by
  refine ⟨Dumbbell.network M, rfl, Dumbbell.isAssembled M, Dumbbell.isPlacedIn M,
    (Nat.card_congr (Equiv.subtypeEquivRight (q := fun c : Fin 5 => (c : ℕ) < 2)
      fun c => ?_)).trans ?_,
    (Nat.card_congr (Equiv.subtypeEquivRight (q := fun c : Fin 5 => 2 ≤ (c : ℕ))
      fun c => ?_)).trans ?_⟩
  · fin_cases c <;> simp [Dumbbell.kindOf]
  · rw [Nat.card_eq_fintype_card]
    rfl
  · fin_cases c <;> simp [Dumbbell.kindOf]
  · rw [Nat.card_eq_fintype_card]
    rfl

/-- The disc with any bulk field `φ : U ⊗ A ⊗ V ⟶ A` has a network with the field, the pair
beside it and an edge, five ribbons in all, which is assembled by the rules and placed as
prescribed in the region `t² ≤ 1`.  Its ribbon of `U` comes from the height `1` over the
insertion and its ribbon of `V` from the height `-1`. -/
theorem exists_network_bulk (M : Mod C A) (U V : C) (φ : bulkFields k A U V) :
    ∃ N : Network (BulkFieldDisc.sheet M U V φ), N.graph.coupons = 3 ∧ N.graph.ribbons = 5 ∧
      N.IsAssembled ∧ N.IsPlacedIn (fun _ => 1) ∧ (∃ c, N.kind c = .edge) ∧
        (∃ r, N.IsVertical () true r ∧ N.colouring.ribbon r = U ∧
          N.strand r 0 = (BulkFieldDisc.chart (0, 0), 1)) ∧
        ∃ r, N.IsVertical () false r ∧ N.colouring.ribbon r = V ∧
          N.strand r 0 = (BulkFieldDisc.chart (0, 0), -1) :=
  ⟨BulkFieldDisc.network M U V φ, rfl, rfl, BulkFieldDisc.isAssembled M U V φ,
    BulkFieldDisc.isPlacedIn M U V φ, ⟨(2 : Fin 3), rfl⟩,
    ⟨(0 : Fin 5), (BulkFieldDisc.isVertical_iff M U V φ).2 rfl, rfl, by
      simp [BulkFieldDisc.strand, BulkFieldDisc.path, BulkFieldDisc.height, BulkFieldDisc.start,
        BulkFieldDisc.course, BulkFieldDisc.side]⟩,
    (1 : Fin 5), (BulkFieldDisc.isVertical_iff M U V φ).2 rfl, rfl, by
      simp [BulkFieldDisc.strand, BulkFieldDisc.path, BulkFieldDisc.height, BulkFieldDisc.start,
        BulkFieldDisc.course, BulkFieldDisc.side]⟩

/-- The sphere without insertions has a network of the prescription, with a vertex and an edge. -/
theorem exists_isFRS_sphere :
    ∃ N : Network (BareSphere.sheet k A), N.IsFRS (BareSphere.double k A) ∧
      (∃ c, N.kind c = .vertex) ∧ ∃ c, N.kind c = .edge := by
  obtain ⟨N, h⟩ := exists_isFRS_network (BareSphere.double k A)
  have : IsEmpty (BareSphere.sheet k A).Bulk := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (BareSphere.sheet k A).Bdry := inferInstanceAs (IsEmpty Empty)
  have : Nonempty (BareSphere.sheet k A).carrier :=
    ⟨RoundSheets.toSheet (RoundSheets.polePt true)⟩
  have hX : (𝓡∂ 2).boundary (BareSphere.sheet k A).carrier = ∅ :=
    eq_empty_of_forall_notMem RoundSheets.notMem_boundary_sheet
  have h3 := three_mul_vertices h hX
  obtain ⟨c⟩ : Nonempty (Fin N.graph.coupons) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    refine not_isFRS_of_isEmpty ⟨fun r => ?_⟩ hc h
    by_cases hf : N.graph.IsFree (r, true)
    · exact absurd ((h.1.2.2.2.2.2 r true).1 hf).1 (by simp)
    · simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hf
      obtain ⟨c, -⟩ := hf
      exact isEmptyElim c
  refine ⟨N, h, ?_⟩
  have some_of (K : CouponKind (BareSphere.sheet k A)) (hK : 0 < Nat.card {c // N.kind c = K}) :
      ∃ c, N.kind c = K :=
    let ⟨⟨c, hc⟩⟩ := (Nat.card_pos_iff.1 hK).1; ⟨c, hc⟩
  have pos_of (K : CouponKind (BareSphere.sheet k A)) (hK : N.kind c = K) :
      0 < Nat.card {c // N.kind c = K} :=
    Nat.card_pos_iff.2 ⟨⟨⟨c, hK⟩⟩, inferInstance⟩
  cases hk : N.kind c with
  | vertex => exact ⟨⟨c, hk⟩, some_of _ (by linarith [pos_of _ hk])⟩
  | edge => exact ⟨some_of _ (by linarith [pos_of _ hk]), ⟨c, hk⟩⟩
  | pair b => exact isEmptyElim b
  | bulkField b => exact isEmptyElim b
  | boundaryVertex y => exact absurd y.2.1 (by simp [hX])
  | boundaryField b => exact isEmptyElim b

/-- In the network of the sphere with two bulk fields the first ribbon of the pair beside a field
enters the coupon of the field from below, between the ribbons of `U` and `V`, and the second ends
at an edge. -/
theorem exists_isFRS_pairLegs {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    ∃ N : Network (RoundSheets.spherePair φ hφ), N.IsFRS (RoundSheets.sphereDouble φ hφ) ∧
      ∀ b, ∃ c c' c'' x y, N.kind c = .pair b ∧ N.graph.legs c true = [(x, false), (y, false)] ∧
        N.kind c' = .bulkField b ∧ (N.graph.legs c' false)[1]? = some (x, true) ∧
        N.kind c'' = .edge ∧ (y, true) ∈ N.graph.legs c'' false := by
  obtain ⟨N, h⟩ := exists_isFRS_network (RoundSheets.sphereDouble φ hφ)
  refine ⟨N, h, fun b => ?_⟩
  obtain ⟨c, hc, -⟩ := h.1.2.2.1 b
  obtain ⟨bot, top, hl, -, ht, -⟩ := h.1.1 c
  rw [hc] at ht
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1
    ((List.length_map _).symm.trans (congrArg List.length ht))
  have h₀ := h.1.2.2.2.2.1 c 0 x (by rw [hl.2]; rfl)
  have h₁ := h.1.2.2.2.2.1 c 1 y (by rw [hl.2]; rfl)
  unfold Network.HasTarget at h₀ h₁
  rw [hc] at h₀ h₁
  obtain ⟨c', hc', hx⟩ := h₀
  obtain ⟨c'', hc'', hy⟩ := h₁
  exact ⟨c, c', c'', x, y, hc, hl.2, hc', hx, hc'', hy⟩

/-- The sphere with two bulk fields has a network of the prescription in its double; the second
half of each pair ends at an edge, and over each insertion stand two columns, from the heights
`±1`. -/
theorem exists_isFRS_spherePair {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    ∃ N : Network (RoundSheets.spherePair φ hφ), N.IsFRS (RoundSheets.sphereDouble φ hφ) ∧
      (∃ c, N.kind c = .edge) ∧ ∀ b above, ∃ x, N.IsVertical b above x ∧
        N.strand x 0 = ((RoundSheets.spherePair φ hφ).bulkPt b, if above then 1 else -1) := by
  obtain ⟨N, h⟩ := exists_isFRS_network (RoundSheets.sphereDouble φ hφ)
  refine ⟨N, h, ?_, fun b above => ?_⟩
  · obtain ⟨c, hc, -⟩ := h.1.2.2.1 true
    obtain ⟨bot, top, hl, -, ht, -⟩ := h.1.1 c
    rw [hc] at ht
    obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1
      ((List.length_map _).symm.trans (congrArg List.length ht))
    have := h.1.2.2.2.2.1 c 1 x₁ (by rw [hl.2]; rfl)
    unfold Network.HasTarget at this
    rw [hc] at this
    obtain ⟨c', hc', -⟩ := this
    exact ⟨c', hc'⟩
  · obtain ⟨c, hc, -⟩ := h.1.2.1 b
    obtain ⟨bot, top, hl, hb, -, -⟩ := h.1.1 c
    rw [hc] at hb
    obtain ⟨x₀, x₁, x₂, rfl⟩ := List.length_eq_three.1
      ((List.length_map _).symm.trans (congrArg List.length hb))
    have hv : N.IsVertical b above (if above then x₀ else x₂) :=
      ⟨c, hc, by rw [hl.1]; cases above <;> rfl⟩
    refine ⟨_, hv, ?_⟩
    rw [(vertical_ribbon h hv).2]
    cases above <;> simp [RoundSheets.sphereDouble]

/-- No coupon is drawn by the square that turns the orientation of the disc over: the white sides
agree with the orientation of the sheet. -/
theorem plaque_ne_mirror (M : Mod C A) (N : Network (FlatDisc.bareSheet (k := k) M))
    (c : Fin N.graph.coupons) : N.plaque c ≠ FlatDisc.mirror := fun h => by
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by simp [RibbonGraphB.unitSquare]
  have hp := N.plaque_positive c (0, 0) hq
  rw [h] at hp
  exact FlatDisc.not_isPositivePair_mirror hq hp

/-- Of two legs at the bottom base of a coupon the first is the one further left. -/
theorem first_leg_left (N : Network X) (c : Fin N.graph.coupons) (a b : Fin N.graph.ribbons × Bool)
    (hl : N.graph.legs c false = [a, b]) :
    ¬ ((N.strand a.1 (RibbonGraphB.level a.2)).1 = N.plaque c (3 / 4, 0) ∧
      (N.strand b.1 (RibbonGraphB.level b.2)).1 = N.plaque c (1 / 4, 0)) := fun ⟨ha, hb⟩ => by
  obtain ⟨xs, hs, hI, hF⟩ := N.legs_attached c false
  rw [hl] at hF
  rcases hF with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩
  rename_i x y
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ RibbonGraphB.unitSquare := fun t ht =>
    ⟨ht, by simp⟩
  have e1 :=
    congrArg Prod.fst (N.plaque_injective c c _ (mem _ (Ioo_subset_Icc_self (hI x (by simp))))
    _ (mem (3 / 4) (by norm_num))
      (by rw [← ha]; simpa [RibbonGraphB.level] using (congrArg Prod.fst hx.1).symm)).2
  have e2 :=
    congrArg Prod.fst (N.plaque_injective c c _ (mem _ (Ioo_subset_Icc_self (hI y (by simp))))
    _ (mem (1 / 4) (by norm_num))
      (by rw [← hb]; simpa [RibbonGraphB.level] using (congrArg Prod.fst hy.1).symm)).2
  have := (List.sortedLT_iff_pairwise.1 hs)
  simp at this e1 e2
  linarith

/-- In a network of the prescription every ribbon runs into the bottom base of a coupon: there
is no loop. -/
theorem ribbon_end_at_coupon (h : N.IsFRS D) (r : Fin N.graph.ribbons) :
    ∃ c, (r, true) ∈ N.graph.legs c false := by
  have hnf : ¬ N.graph.IsFree (r, true) := fun hf => by simpa using ((h.1.2.2.2.2.2 r true).1 hf).1
  simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hnf
  obtain ⟨c, top, hm⟩ := hnf
  obtain ⟨bot, tp, hl, -⟩ := h.1.1 c
  cases top
  · exact ⟨c, hm⟩
  · rw [hl.2] at hm
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hm
    cases congrArg Prod.snd hx

/-- Its ribbons carry `A`, the module of a segment, or a module or an object of a field. -/
theorem ribbon_colour (h : N.IsFRS D) (r : Fin N.graph.ribbons) :
    N.colouring.ribbon r = A ∨ (∃ x, N.colouring.ribbon r = (X.segmentLabel x).X) ∨
      (∃ b, N.colouring.ribbon r = (X.bdrySource b).X ∨ N.colouring.ribbon r = X.bdryColour b) ∨
      ∃ p, N.colouring.ribbon r = X.bulkLeft p ∨ N.colouring.ribbon r = X.bulkRight p := by
  obtain ⟨c, hm⟩ := ribbon_end_at_coupon h r
  obtain ⟨bot, tp, hl, hb, -⟩ := h.1.1 c
  rw [hl.1] at hm
  obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hm
  obtain rfl : x = r := congrArg Prod.fst hxr
  have := hb ▸ List.mem_map_of_mem (f := N.colouring.ribbon) hx
  cases hk : N.kind c with
  | vertex => simp [hk, CouponKind.bottom] at this
  | edge => exact Or.inl (by simpa [hk, CouponKind.bottom] using this)
  | pair b => simp [hk, CouponKind.bottom] at this
  | bulkField b =>
    simp [hk, CouponKind.bottom] at this
    rcases this with e | e | e
    · exact Or.inr (Or.inr (Or.inr ⟨b, Or.inl e⟩))
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr ⟨b, Or.inr e⟩))
  | boundaryVertex y => exact Or.inr (Or.inl ⟨y, by simpa [hk, CouponKind.bottom] using this⟩)
  | boundaryField b =>
    exact Or.inr (Or.inr (Or.inl ⟨b, by simpa [hk, CouponKind.bottom] using this⟩))

/-- Its coupons have two or three ribbons, but those of bulk fields four: the ribbons of `U` and
`V` besides two of `A`. -/
theorem coupon_valence (h : N.IsFRS D) (c : Fin N.graph.coupons) :
    let n := (N.graph.legs c false).length + (N.graph.legs c true).length
    n = 2 ∨ n = 3 ∨ n = 4 ∧ ∃ p, N.kind c = .bulkField p := by
  obtain ⟨bot, tp, hl, hb, ht, -⟩ := h.1.1 c
  have e₁ : (N.graph.legs c false).length = (N.kind c).bottom.length := by
    rw [hl.1, List.length_map, ← hb, List.length_map]
  have e₂ : (N.graph.legs c true).length = (N.kind c).top.length := by
    rw [hl.2, List.length_map, ← ht, List.length_map]
  intro n
  cases hk : N.kind c <;> simp_all [n, CouponKind.bottom, CouponKind.top]

/-- **A network of the prescription is a ribbon graph in the connecting manifold** `t² ≤ h`: an
end of a ribbon lies on the base of a coupon to which it is attached or on the boundary, the rest
of a ribbon is off the boundary, and so is every coupon. -/
theorem isRibbonGraph (h : N.IsFRS D) :
    (∀ r e, (∃ c top, (r, e) ∈ N.graph.legs c top ∧ ∃ x ∈ Ioo (0 : ℝ) 1,
        N.strand r (RibbonGraphB.level e) = (N.plaque c (x, RibbonGraphB.level top), 0)) ∨
      (N.strand r (RibbonGraphB.level e)).2 ^ 2 = D.height (N.strand r (RibbonGraphB.level e)).1) ∧
    (∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) ∧
    ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, (0 : ℝ) ^ 2 < D.height (N.plaque c q) := by
  have inner : ∀ x ∈ (𝓡∂ 2).interior X.carrier, (0 : ℝ) ^ 2 < D.height x := fun x hx => by
    rw [zero_pow two_ne_zero]
    exact (DoubleSanity.pos_iff_interior D.isBoundaryDefining x).2 hx
  refine ⟨fun r e => ?_, fun r s hs => ?_, fun c q hq => inner _ (N.plaque_interior c q hq)⟩
  · by_cases hf : N.graph.IsFree (r, e)
    · obtain ⟨rfl, ⟨p, above, hv⟩ | ⟨b, hb⟩⟩ := (h.1.2.2.2.2.2 r e).1 hf
      · refine Or.inr ?_
        simp only [RibbonGraphB.level, Bool.false_eq_true, if_false]
        rw [(vertical_ribbon h hv).2, mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
        cases above <;> norm_num
      · refine Or.inr ?_
        simp only [RibbonGraphB.level, Bool.false_eq_true, if_false]
        rw [(boundary_ribbon h hb).2, (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]
        exact zero_pow two_ne_zero
    · simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hf
      obtain ⟨c, top, hm⟩ := hf
      obtain ⟨xs, -, hI, hF⟩ := N.legs_attached c top
      obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hm
      have hlen := hF.length_eq
      have ha := List.Forall₂.get hF (i := n) hn (hlen ▸ hn)
      rw [List.get_eq_getElem, he, List.get_eq_getElem] at ha
      exact Or.inl ⟨c, top, hm, _, hI _ (List.getElem_mem _), ha.1⟩
  · by_cases hv : N.IsPlanar r
    · obtain ⟨hflat, hin⟩ := h.2.1.1 r hv
      rw [hflat s (Ioo_subset_Icc_self hs)]
      exact inner _ (hin s (Ioo_subset_Ioc_self hs))
    · simp only [Network.IsPlanar, not_forall, not_not] at hv
      obtain ⟨p, above, hv⟩ := hv
      obtain ⟨Φ, O, -, hΦ⟩ := h.2.1.2.2.2
      obtain ⟨g, -, -, -, -, -, hin, -⟩ := (hΦ p).2.2.2.2.2.2.2.2.2 above r hv
      exact (hin s hs).2

/-- Whatever its free ends do, in a network a ribbon off its ends meets no other ribbon and no
coupon, and two coupons do not meet. -/
theorem ribbons_coupons_apart {O : Option (Double X)} (N : Network X O) :
    (∀ r, ∀ s ∈ Ioo (0 : ℝ) 1,
      (∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, N.strand r' s' = N.strand r s → r' = r ∧ s' = s) ∧
        ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.strand r s ≠ (N.plaque c q, (N.kind c).height q)) ∧
    ∀ c c', c ≠ c' → Disjoint
      ((fun q => (N.plaque c q, (N.kind c).height q)) '' RibbonGraphB.unitSquare)
      ((fun q => (N.plaque c' q, (N.kind c').height q)) '' RibbonGraphB.unitSquare) := by
  refine ⟨fun r s hs => ⟨fun r' s' hs' e =>
      N.strand_injective r' r s' hs' s (Ioo_subset_Icc_self hs) e, fun c q hq e => ?_⟩,
    fun c c' hne => Set.disjoint_left.2 ?_⟩
  · obtain ⟨b, -, -, rfl, -⟩ := N.strand_plaque r c s (Ioo_subset_Icc_self hs) q hq e
    cases b <;> simp [RibbonGraphB.level] at hs
  · rintro - ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    cases O
    · exact hne (N.plaque_injective c c' q hq q' hq' e1.symm).1
    · exact hne (N.plaque_injective c c' q hq q' hq' ⟨e1.symm, e2.symm⟩).1

/-- At a coupon of a draft the white side of a ribbon faces as that of the coupon: upwards. -/
theorem framing_at_coupon (N : Network X) {r : Fin N.graph.ribbons} {e : Bool}
    {c : Fin N.graph.coupons} {top : Bool} (hm : (r, e) ∈ N.graph.legs c top) :
    N.framing r (RibbonGraphB.level e) = (0, 1) := by
  obtain ⟨xs, -, -, hF⟩ := N.legs_attached c top
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hm
  have hlen := hF.length_eq
  have ha := List.Forall₂.get hF (i := n) hn (hlen ▸ hn)
  rw [List.get_eq_getElem, he] at ha
  exact ha.2.2

/-- **Of a network of the prescription exactly the free ends lie on the boundary of the connecting
manifold**, and every other point of a ribbon is inside it. -/
theorem meets_boundary_iff (h : N.IsFRS D) (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.strand r s).2 ^ 2 ≤ D.height (N.strand r s).1 ∧
      ((N.strand r s).2 ^ 2 = D.height (N.strand r s).1 ↔
        ∃ e, N.graph.IsFree (r, e) ∧ s = RibbonGraphB.level e) := by
  obtain ⟨hends, hin, hcp⟩ := isRibbonGraph h
  have hlev : (∃ e, s = RibbonGraphB.level e) ∨ s ∈ Ioo (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · exact Or.inl ⟨false, by simp [RibbonGraphB.level, ← h0]⟩
    · rcases eq_or_lt_of_le hs.2 with h1 | h1
      · exact Or.inl ⟨true, by simp [RibbonGraphB.level, h1]⟩
      · exact Or.inr ⟨h0, h1⟩
  obtain ⟨e, rfl⟩ | hi := hlev
  · by_cases hf : N.graph.IsFree (r, e)
    · obtain ⟨rfl, ⟨p, above, hv⟩ | ⟨b, hb⟩⟩ := (h.1.2.2.2.2.2 r e).1 hf
      · have e1 : (N.strand r (RibbonGraphB.level false)).2 ^ 2 =
            D.height (N.strand r (RibbonGraphB.level false)).1 := by
          simp only [RibbonGraphB.level, Bool.false_eq_true, if_false]
          rw [(vertical_ribbon h hv).2, mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
          cases above <;> norm_num
        exact ⟨e1.le, iff_of_true e1 ⟨false, hf, rfl⟩⟩
      · have e1 : (N.strand r (RibbonGraphB.level false)).2 ^ 2 =
            D.height (N.strand r (RibbonGraphB.level false)).1 := by
          simp only [RibbonGraphB.level, Bool.false_eq_true, if_false]
          rw [(boundary_ribbon h hb).2,
            (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]
          exact zero_pow two_ne_zero
        exact ⟨e1.le, iff_of_true e1 ⟨false, hf, rfl⟩⟩
    · simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hf
      obtain ⟨c, top, hm⟩ := hf
      obtain ⟨xs, -, hI, hF⟩ := N.legs_attached c top
      obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hm
      have hlen := hF.length_eq
      have ha := List.Forall₂.get hF (i := n) hn (hlen ▸ hn)
      rw [List.get_eq_getElem, he, List.get_eq_getElem] at ha
      have hq : (xs[n], RibbonGraphB.level top) ∈ RibbonGraphB.unitSquare := by
        have := hI _ (List.getElem_mem (hlen ▸ hn))
        cases top <;> simp [RibbonGraphB.unitSquare, RibbonGraphB.level, this.1.le, this.2.le]
      have hlt : (N.strand r (RibbonGraphB.level e)).2 ^ 2 <
          D.height (N.strand r (RibbonGraphB.level e)).1 := by
        rw [ha.1]
        exact hcp c _ hq
      refine ⟨hlt.le, iff_of_false hlt.ne ?_⟩
      rintro ⟨e', hf', he'⟩
      have : e' = e := by cases e <;> cases e' <;> simp [RibbonGraphB.level] at he' ⊢
      subst this
      exact hf'.2 c top hm
  · refine ⟨(hin r s hi).le, iff_of_false (hin r s hi).ne ?_⟩
    rintro ⟨e, -, rfl⟩
    cases e <;> simp [RibbonGraphB.level] at hi

/-- **A graph of the prescription is a ribbon graph in the connecting manifold**, with its coupons
in the middle slice. -/
theorem exists_inDouble (h : N.IsFRS D) :
    ∃ N' : Network X (some D), N'.graph = N.graph ∧ N'.colouring ≍ N.colouring ∧
      N'.strand ≍ N.strand ∧ N'.framing ≍ N.framing ∧ N'.plaque ≍ N.plaque ∧
      ∀ c, (N'.kind c).height = 0 :=
  ⟨FurtherTheory.ConnectingGraph.ofDraft N D fun r s hs => by
      simpa only [and_comm] using meets_boundary_iff h r hs,
    rfl, .rfl, .rfl, .rfl, .rfl, fun _ => rfl⟩

/-- **The labels are read off the drawing**: if the coupons of a graph of the prescription are given
other labels and it is one still, only boundary vertices have been renamed. -/
theorem kind_unique (h : N.IsFRS D) {κ : Fin N.graph.coupons → CouponKind X}
    (h' : Network.IsFRS { N with kind := κ } D) (c : Fin N.graph.coupons) :
    κ c = N.kind c ∨ ∃ y y', κ c = .boundaryVertex y ∧ N.kind c = .boundaryVertex y' := by
  have bulk {c : Fin N.graph.coupons} {p p' : X.Bulk} (hc : N.kind c = .bulkField p)
      (hc' : κ c = .bulkField p') : p' = p := by
    obtain ⟨bot, top, hl, hb, -⟩ := h.1.1 c
    rw [hc] at hb
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1
      ((List.length_map _).symm.trans (congrArg List.length hb))
    have h0 : N.IsVertical p true x := ⟨c, hc, by rw [hl.1]; rfl⟩
    have h1 : Network.IsVertical { N with kind := κ } p' true x := ⟨c, hc', by
      show (N.graph.legs c false)[0]? = _
      rw [hl.1]; rfl⟩
    exact X.bulkPt_injective (congrArg Prod.fst
      ((vertical_ribbon h' h1).2.symm.trans (vertical_ribbon h h0).2))
  obtain ⟨bot, top, hl, hb, ht, -⟩ := h.1.1 c
  obtain ⟨bot', top', hl', hb', ht', -⟩ := h'.1.1 c
  have e1 : (κ c).bottom.length = (N.kind c).bottom.length := by
    rw [← hb]
    refine (congrArg List.length hb').symm.trans ?_
    simpa using congrArg List.length (hl'.1.symm.trans hl.1)
  have e2 : (κ c).top.length = (N.kind c).top.length := by
    rw [← ht]
    refine (congrArg List.length ht').symm.trans ?_
    simpa using congrArg List.length (hl'.2.symm.trans hl.2)
  cases hk : N.kind c <;> cases hk' : κ c <;> rw [hk, hk'] at e1 e2 <;>
    simp only [CouponKind.bottom, CouponKind.top, List.length_cons, List.length_nil] at e1 e2 <;>
    first
      | exact .inl rfl
      | exact .inr ⟨_, _, rfl, rfl⟩
      | omega
      | skip
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1
      ((List.length_map _).symm.trans (congrArg List.length (hk ▸ ht)))
    have h0 := h.1.2.2.2.2.1 c 0 x (by rw [hl.2]; rfl)
    have h1 := h'.1.2.2.2.2.1 c 0 x (by
      show (N.graph.legs c true)[0]? = _
      rw [hl.2]; rfl)
    simp only [Network.HasTarget, hk, hk'] at h0 h1
    obtain ⟨c₀, hc₀, hx₀⟩ := h0
    obtain ⟨c₁, hc₁, hx₁⟩ := h1
    obtain rfl : c₀ = c₁ := by
      by_contra hne
      exact N.graph.legs_disjoint c₀ false c₁ false (by simpa using hne)
        (List.mem_of_getElem? hx₀) (List.mem_of_getElem? hx₁)
    exact .inl (congrArg CouponKind.pair (bulk hc₀ hc₁))
  · exact .inl (congrArg CouponKind.bulkField (bulk hk hk'))
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1
      ((List.length_map _).symm.trans (congrArg List.length (hk ▸ hb)))
    have h0 := boundary_ribbon h (r := y) ⟨c, hk, by rw [hl.1]; rfl⟩
    have h1 := boundary_ribbon h' (r := y) ⟨c, hk', by
      show (N.graph.legs c false)[1]? = _
      rw [hl.1]; rfl⟩
    exact .inl (congrArg CouponKind.boundaryField
      (X.bdryPt_injective (congrArg Prod.fst (h1.2.symm.trans h0.2))))

/-- **With a double given, a network is a ribbon graph in the connecting manifold**: each end of a
ribbon lies on the base of a coupon to which it is attached, or on the boundary; the rest of the
ribbon is off the boundary, and so is every coupon. -/
theorem isRibbonGraph_some (N : Network X (some D)) :
    (∀ r e, (∃ c top, (r, e) ∈ N.graph.legs c top ∧ ∃ x ∈ Ioo (0 : ℝ) 1,
        N.strand r (RibbonGraphB.level e) =
          (N.plaque c (x, RibbonGraphB.level top), N.kind c (x, RibbonGraphB.level top))) ∨
      (N.strand r (RibbonGraphB.level e)).2 ^ 2 = D.height (N.strand r (RibbonGraphB.level e)).1) ∧
    (∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) ∧
    ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.kind c q ^ 2 < D.height (N.plaque c q) := by
  have key r s hs := (N.framing_independent r s hs).2
  refine ⟨fun r e => ?_, fun r s hs => ?_, fun c q hq => (N.plaque_positive c q hq).2.2⟩
  · by_cases hf : N.graph.IsFree (r, e)
    · refine Or.inr ((key r _ ?_).2.2 ⟨e, rfl, hf⟩)
      cases e <;> simp [RibbonGraphB.level]
    · simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hf
      obtain ⟨c, top, hm⟩ := hf
      obtain ⟨xs, -, hI, hF⟩ := N.legs_attached c top
      obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hm
      have hlen := hF.length_eq
      have ha := List.Forall₂.get hF (i := n) hn (hlen ▸ hn)
      rw [List.get_eq_getElem, he, List.get_eq_getElem] at ha
      exact Or.inl ⟨c, top, hm, _, hI _ (List.getElem_mem _), ha.1⟩
  · refine lt_of_le_of_ne (key r s (Ioo_subset_Icc_self hs)).1 fun h0 => ?_
    obtain ⟨e, rfl, -⟩ := (key r s (Ioo_subset_Icc_self hs)).2.1 h0
    cases e <;> simp [RibbonGraphB.level] at hs

/-- **The coupons in a connecting manifold are the embedded squares inside it.** -/
theorem exists_coupon_iff (D : Double X) (F : ℝ × ℝ → X.carrier × ℝ) :
    (∃ (N : Network X (some D)) (c : Fin N.graph.coupons),
        F = fun q => (N.plaque c q, N.kind c q)) ↔
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ F RibbonGraphB.unitSquare ∧
        InjOn F RibbonGraphB.unitSquare ∧
        (∀ q ∈ RibbonGraphB.unitSquare, Function.Injective
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F RibbonGraphB.unitSquare q)) ∧
        ∀ q ∈ RibbonGraphB.unitSquare, (F q).2 ^ 2 < D.height (F q).1 := by
  have key (g : ℝ × ℝ → X.carrier) (t : ℝ × ℝ → ℝ) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
      (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g RibbonGraphB.unitSquare)
      (ht : ContDiffWithinAt ℝ ∞ t RibbonGraphB.unitSquare q) :
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (fun q => (g q, t q)) RibbonGraphB.unitSquare q) ↔
        LinearIndependent ℝ ![spaceSquareDeriv g t q (1, 0), spaceSquareDeriv g t q (0, 1)] := by
    rw [← FurtherTheory.ConnectingGraph.mfderivWithin_square hq hg ht,
      ← FurtherTheory.ConnectingGraph.mfderivWithin_square hq hg ht]
    exact FurtherTheory.ConnectingGraph.injective_iff_pair _
  constructor
  · rintro ⟨N, c, rfl⟩
    have ht : ContDiffOn ℝ ∞ (N.kind c) RibbonGraphB.unitSquare := fun q hq =>
      (N.plaque_positive c q hq).1
    exact ⟨(N.plaque_contMDiffOn c).prodMk ht.contMDiffOn, fun q hq q' hq' e =>
      (N.plaque_injective c c q hq q' hq' (Prod.mk.inj e)).2, fun q hq =>
        (key _ _ hq (N.plaque_contMDiffOn c) (ht q hq)).2 (N.plaque_positive c q hq).2.1,
      fun q hq => (N.plaque_positive c q hq).2.2⟩
  · rintro ⟨hs, hi, hr, hin⟩
    have hg := contMDiff_fst.comp_contMDiffOn hs
    have ht := contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hs)
    exact ⟨FurtherTheory.ConnectingGraph.ofSquare D (fun q => (F q).1) (fun q => (F q).2) hg ht
      (fun q hq => (key _ _ hq hg (ht q hq)).1 (hr q hq)) hi hin, (0 : Fin 1), rfl⟩

/-- **The ribbons across a connecting manifold are the framed arcs in it which meet its boundary at
their two ends only.** -/
theorem exists_ribbon_iff (D : Double X) (f : ℝ → X.carrier × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) :
    (∃ (N : Network X (some D)) (r : Fin N.graph.ribbons),
        f = N.strand r ∧ ν = N.framing r ∧ ∀ e, N.graph.IsFree (r, e)) ↔
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
        ContinuousOn (fun s => (⟨f s, ν s⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s]) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (f s).2 ^ 2 ≤ D.height (f s).1 ∧
          ((f s).2 ^ 2 = D.height (f s).1 ↔ s = 0 ∨ s = 1) := by
  refine ⟨?_, fun ⟨hf, hi, hν, hl, hD⟩ => ⟨FurtherTheory.ConnectingGraph.ofArc D f ν hf hi hν hl hD,
    (0 : Fin 1), rfl, rfl, fun _ => ⟨rfl, fun c : Fin 0 => isEmptyElim c⟩⟩⟩
  rintro ⟨N, r, rfl, rfl, hr⟩
  have key s hs := N.framing_independent r s hs
  exact ⟨N.strand_contMDiffOn r, fun s hs s' hs' e => (N.strand_injective r r s hs s' hs' e).2,
    N.framing_continuousOn r, fun s hs => (key s hs).1, fun s hs => ⟨(key s hs).2.1,
      (key s hs).2.2.trans (FurtherTheory.ConnectingGraph.exists_end_iff hr s)⟩⟩

/-- **At a coupon the white side of a ribbon faces as that of the coupon**: if a coupon in the
connecting manifold lies in the middle slice, white side up, so does the end of a ribbon at it. -/
theorem framing_at_flat_coupon (N : Network X (some D)) {r : Fin N.graph.ribbons} {e : Bool}
    {c : Fin N.graph.coupons} {top : Bool} (hm : (r, e) ∈ N.graph.legs c top)
    (hc : (N.kind c).height = fun _ => 0)
    (hp : ∀ q ∈ RibbonGraphB.unitSquare, IsPositivePair X.orientation (N.plaque c q)
      (squareDeriv (N.plaque c) q (1, 0)) (squareDeriv (N.plaque c) q (0, 1))) :
    0 < (N.framing r (RibbonGraphB.level e)).2 := by
  obtain ⟨xs, -, hI, hF⟩ := N.legs_attached c top
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hm
  have hlen := hF.length_eq
  have ha := List.Forall₂.get hF (i := n) hn (hlen ▸ hn)
  rw [List.get_eq_getElem, he, List.get_eq_getElem, hc] at ha
  have h2 := ha.2.2
  simp only [FurtherTheory.ConnectingGraph.spaceSquareDeriv_zero] at h2
  refine (FurtherTheory.ConnectingGraph.isPositiveTriple_iff (hp _ ?_) _).1 h2
  have := hI _ (List.getElem_mem (hlen ▸ hn))
  cases top <;> simp [RibbonGraphB.unitSquare, RibbonGraphB.level, this.1.le, this.2.le]

/-- **A coupon may stand**: in the connecting manifold of the disc every `f : U ⟶ V` colours a
coupon whose square is upright over a line of the disc, with a ribbon of `U` from the lower sheet of
the double up to its bottom base and one of `V` from its top base up to the upper sheet. -/
theorem exists_standing_coupon (M : Mod C A) (D : Double (FlatDisc.bareSheet (k := k) M)) {U V : C}
    (f : U ⟶ V) :
    ∃ (N : Network (FlatDisc.bareSheet (k := k) M) (some D)) (c : Fin N.graph.coupons)
      (r r' : Fin N.graph.ribbons) (a : ℝ),
      Arrow.mk (N.colouring.coupon c) = Arrow.mk f ∧ 0 < a ∧
      (∀ x y y', N.plaque c (x, y) = N.plaque c (x, y')) ∧
      (∀ x, N.kind c (x, 0) = -a ∧ N.kind c (x, 1) = a) ∧
      N.graph.legs c false = [(r, true)] ∧ N.colouring.ribbon r = U ∧ (N.strand r 0).2 < -a ∧
      N.graph.legs c true = [(r', false)] ∧ N.colouring.ribbon r' = V ∧ a < (N.strand r' 1).2 := by
  obtain ⟨a, ha, haR, hD⟩ := FurtherTheory.StandingCoupon.exists_bound D
  obtain ⟨u, hu⟩ := FurtherTheory.StandingCoupon.exists_front
  exact ⟨FurtherTheory.StandingCoupon.network D f ha haR
    (Real.sq_sqrt (D.isBoundaryDefining.nonneg _)) hD hu, (0 : Fin 1), (0 : Fin 2), (1 : Fin 2), a,
    rfl, ha, fun _ _ _ => rfl, fun _ => ⟨show a * (2 * 0 - 1) = -a by ring,
      show a * (2 * 1 - 1) = a by ring⟩, rfl, rfl,
    show -√(D.height _) + (-a - -√(D.height _)) * 0 < -a by simpa using haR, rfl, rfl,
    show a < a + (√(D.height _) - a) * 1 by simpa using haR⟩

/-- The vertical piece of ribbon over the point `p`, from the height `a` to the height `b`, coloured
`A`, with no coupon. -/
abbrev piece (X : WorldSheet k A) (p : X.carrier) {a b : ℝ} (hab : a < b) : Network X where
  graph := FurtherTheory.ConnectingGraph.arcGraph
  colouring := ⟨fun _ => A, fun c => isEmptyElim c⟩
  kind := isEmptyElim
  strand _ s := (p, a + (b - a) * s)
  framing _ _ := (EuclideanSpace.single 0 1, 0)
  plaque := isEmptyElim
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn _ := (contMDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff).contMDiffOn
  framing_continuousOn _ :=
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X.carrier)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := 0)).continuous.comp
      ((continuous_const (y := (⟨p, EuclideanSpace.single 0 1⟩ :
        TangentBundle (𝓡∂ 2) X.carrier))).prodMk
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          (continuous_const (y := (0 : ℝ))))))).continuousOn
  framing_independent _ s hs := by
    have hv : curveVelocity (fun t : ℝ => (p, a + (b - a) * t)) s = (0, b - a) := by
      have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (fun t : ℝ => (p, a + (b - a) * t)) (Icc 0 1) s
          ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
            (ContinuousLinearMap.toSpanSingleton ℝ (b - a))) :=
        (hasMFDerivWithinAt_const p (Icc 0 1) s).prodMk
          (((((hasDerivAt_id s).const_mul (b - a)).const_add a).hasDerivWithinAt.congr_deriv
            (mul_one _)).hasFDerivWithinAt.hasMFDerivWithinAt)
      rw [curveVelocity, hd.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn s hs)]
      exact Prod.ext rfl (one_mul _)
    change LinearIndependent ℝ ![curveVelocity (fun t : ℝ => (p, a + (b - a) * t)) s,
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))]
    rw [hv, LinearIndependent.pair_iff]
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show ((x • (0 : EuclideanSpace ℝ (Fin 2)) +
      y • EuclideanSpace.single 0 (1 : ℝ)), x * (b - a) + y * 0) = (0, 0) from hxy)
    exact ⟨by simpa [(sub_pos.2 hab).ne'] using h2, by simpa using congrArg (fun v => v 0) h1⟩
  plaque_contMDiffOn c := isEmptyElim c
  plaque_interior c := isEmptyElim c
  plaque_positive c := isEmptyElim c
  plaque_injective c := isEmptyElim c
  strand_injective r r' _ _ _ _ e := ⟨Subsingleton.elim r r',
    mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel (congrArg Prod.snd e))⟩
  strand_plaque _ c := isEmptyElim c
  legs_attached c := isEmptyElim c

/-- **A network may be a piece, a graph of the prescription is none**: over any point, one of the
boundary too, a vertical piece of ribbon is a network, with both ends free, and for no double is
it a graph of the prescription. -/
theorem exists_piece (p : X.carrier) :
    ∃ N : Network X, ∃ r, N.strand r 0 = (p, 0) ∧ N.strand r 1 = (p, 1) ∧
      (∀ e, N.graph.IsFree (r, e)) ∧ ∀ D : Double X, ¬ N.IsFRS D := by
  refine ⟨piece X p zero_lt_one, 0, Prod.ext rfl (by simp), Prod.ext rfl (by simp),
    fun e => ⟨rfl, fun c => isEmptyElim c⟩, fun D h => ?_⟩
  obtain ⟨c, -⟩ := ribbon_end_at_coupon h (0 : Fin 1)
  exact isEmptyElim c

/-- The vertical ribbon across the connecting manifold over the inner point `p`. -/
abbrev column (D : Double X) (p : X.carrier) (hp : 0 < D.height p) : Network X (some D) :=
  FurtherTheory.ConnectingGraph.ofDraft (piece X p (neg_lt_self (Real.sqrt_pos.2 hp))) D
    fun r s hs => by
      have hq : (-√(D.height p) + (√(D.height p) - -√(D.height p)) * s) ^ 2 =
          D.height p - 4 * D.height p * (s * (1 - s)) := by
        linear_combination (2 * s - 1) ^ 2 * Real.sq_sqrt hp.le
      have hs' : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
      change _ ^ 2 ≤ D.height p ∧ (_ ^ 2 = D.height p ↔ _)
      rw [hq]
      refine ⟨by nlinarith, fun h0 => ?_, ?_⟩
      · have h1 := (mul_eq_zero.1 (sub_eq_self.1 h0)).resolve_left (by positivity)
        obtain h1 | h1 := mul_eq_zero.1 h1
        · exact ⟨false, by simp [RibbonGraphB.level, h1], rfl, fun c => isEmptyElim c⟩
        · exact ⟨true, by simp [RibbonGraphB.level]; linarith, rfl, fun c => isEmptyElim c⟩
      · rintro ⟨e, rfl, -⟩
        cases e <;> simp [RibbonGraphB.level]

/-- **A ribbon may cross the connecting manifold**: over any inner point there is a ribbon in it,
from the lower sheet of the double to the upper one, with both ends free. -/
theorem exists_column (D : Double X) {p : X.carrier} (hp : p ∈ (𝓡∂ 2).interior X.carrier) :
    ∃ N : Network X (some D), ∃ r, (∀ e, N.graph.IsFree (r, e)) ∧
      N.strand r 0 = (p, -√(D.height p)) ∧ N.strand r 1 = (p, √(D.height p)) := by
  refine ⟨column D p ((DoubleSanity.pos_iff_interior D.isBoundaryDefining p).2 hp), (0 : Fin 1),
    fun e => ⟨rfl, fun c : Fin 0 => isEmptyElim c⟩, Prod.ext rfl ?_, Prod.ext rfl ?_⟩
  · show -√(D.height p) + _ * 0 = _
    simp
  · show -√(D.height p) + (√(D.height p) - -√(D.height p)) * 1 = _
    simp

/-- **In a connecting manifold no end is loose**: no vertical piece of ribbon that starts in the
middle slice, with both ends free, is part of a network there. -/
theorem strand_ne_piece (N : Network X (some D)) (r : Fin N.graph.ribbons)
    (hr : ∀ e, N.graph.IsFree (r, e)) (p : X.carrier) : N.strand r ≠ fun s => (p, s) := fun h => by
  have key s hs := (N.framing_independent r s hs).2
  rw [h] at key
  have h0 := (key 0 (by simp)).2.2 ⟨false, by simp [RibbonGraphB.level], hr _⟩
  have h1 := (key 1 (by simp)).2.2 ⟨true, by simp [RibbonGraphB.level], hr _⟩
  norm_num at h0 h1
  linarith

/-- **Ribbons of both directions meet at a coupon**: in the connecting manifold of the disc every
`φ : U ⊗ Vᘁ ⟶ W ⊗ Yᘁ ⊗ Z` colours a coupon with the ribbons of `U` and `V` at its bottom base, the
second one leaving there, and those of `W`, `Y` and `Z` at its top base, the second one arriving
there.  Each of them has one free end; the coupon lies in the middle slice, and all white sides are
up. -/
theorem exists_coupon (M : Mod C A) (D : Double (FlatDisc.bareSheet (k := k) M)) {U V W Y Z : C}
    (φ : U ⊗ Vᘁ ⟶ W ⊗ Yᘁ ⊗ Z) :
    ∃ (N : Network (FlatDisc.bareSheet (k := k) M) (some D)) (c : Fin N.graph.coupons)
      (r : Fin 5 → Fin N.graph.ribbons),
      N.graph.legs c false = [(r 0, true), (r 1, false)] ∧
      N.graph.legs c true = [(r 2, false), (r 3, true), (r 4, false)] ∧
      (∀ i, N.colouring.ribbon (r i) = ![U, V, W, Y, Z] i) ∧
      Arrow.mk (N.colouring.coupon c) = Arrow.mk φ ∧ (∀ i, ∃! e, N.graph.IsFree (r i, e)) ∧
      N.plaque c = FlatDisc.upright ∧ (∀ q, N.kind c q = 0) ∧ ∀ i s, N.framing (r i) s = (0, 1) :=
  ⟨FurtherTheory.FlatCoupon.network D φ, (0 : Fin 1), id, rfl, rfl, fun _ => rfl, rfl, fun i =>
    ⟨!FurtherTheory.FlatCoupon.inner i, FurtherTheory.FlatCoupon.isFree_iff.2 rfl,
      fun _ => FurtherTheory.FlatCoupon.isFree_iff.1⟩, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **The disc with two boundary fields has a network of the prescription**, with a leg from each
insertion, of its colour, into the coupon of its field.  As the germs are positive, the legs are not
twisted. -/
theorem exists_isFRS_twoFieldDisc (ms : Bool → Mod C A) {c : Bool → C}
    (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
    (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b)) :
    ∃ N : Network (FlatDisc.discPair ms ψ hψ), N.IsFRS (FlatDisc.flatDouble ms ψ hψ) ∧
      ∀ b, ∃ r e, N.IsBoundaryLeg b r ∧ N.colouring.ribbon r = c b ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, N.framing r s = (0, 1)) ∧
        N.kind e = .boundaryField b ∧ Arrow.mk (N.colouring.coupon e) = Arrow.mk (ψ b) := by
  obtain ⟨N, h⟩ := exists_isFRS_network (FlatDisc.flatDouble ms ψ hψ)
  refine ⟨N, h, fun b => ?_⟩
  obtain ⟨e, he, -⟩ := h.1.2.2.2.1 b
  obtain ⟨bot, top, hl, hb, -, hm⟩ := h.1.1 e
  rw [he] at hb hm
  obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1
    ((List.length_map _).symm.trans (congrArg List.length hb))
  have hr : N.IsBoundaryLeg b x₁ := ⟨e, he, by rw [hl.1]; rfl⟩
  exact ⟨x₁, e, hr, (boundary_ribbon h hr).1, h.2.1.2.1 x₁ (fun p => p.elim)
    fun b' _ => FlatDisc.isBoundaryPositive_endVec b', he, hm⟩

/-- **From a boundary vertex the module ribbon runs on along the boundary**: the second ribbon at
its top carries the module of the segment and is the first at the bottom of a boundary coupon; the
first one carries `A` and ends at an edge. -/
theorem boundary_vertex_ribbons (h : N.IsFRS D) {c : Fin N.graph.coupons}
    {y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)} (hc : N.kind c = .boundaryVertex y) :
    ∃ r r', N.graph.legs c true = [(r, false), (r', false)] ∧ N.colouring.ribbon r = A ∧
      (∃ e, N.kind e = .edge ∧ (r, true) ∈ N.graph.legs e false) ∧
      N.colouring.ribbon r' = (X.segmentLabel y).X ∧
      ∃ c', (N.graph.legs c' false)[0]? = some (r', true) ∧
        ((∃ y', N.kind c' = .boundaryVertex y') ∨ ∃ b, N.kind c' = .boundaryField b) := by
  obtain ⟨bot, top, hl, -, ht, -⟩ := h.1.1 c
  rw [hc] at ht
  obtain ⟨r, r', rfl⟩ := List.length_eq_two.1
    ((List.length_map _).symm.trans (congrArg List.length ht))
  have hA := List.cons.inj ht
  have h0 := h.1.2.2.2.2.1 c 0 r (by rw [hl.2]; rfl)
  have h1 := h.1.2.2.2.2.1 c 1 r' (by rw [hl.2]; rfl)
  simp only [Network.HasTarget, hc] at h0 h1
  obtain ⟨c', hk, he⟩ := h1
  exact ⟨r, r', hl.2, hA.1, h0, (List.cons.inj hA.2).1, c', he, hk⟩

/-- **Every circle of the boundary carries a coupon**, of a vertex or of a field. -/
theorem exists_boundaryCoupon {d : X.carrier → ℝ} {π : X.carrier → X.carrier} (hd : IsCollar d π)
    (hs : N.IsShiftedBoundary d π) {x : X.carrier} (hx : x ∈ (𝓡∂ 2).boundary X.carrier) :
    ∃ c, ((∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b) ∧
      ∃ q ∈ RibbonGraphB.unitSquare, d (N.plaque c q) = 1 ∧
        π (N.plaque c q) ∈ connectedComponentIn ((𝓡∂ 2).boundary X.carrier) x := by
  obtain ⟨z, -, hz⟩ := hd.2.2.2.2.surjOn (show (x, (1 : ℝ)) ∈ _ from ⟨hx, zero_le_one, le_rfl⟩)
  obtain ⟨rfl, hz1⟩ := Prod.mk.inj hz
  rcases hs.1 z hz1 with ⟨r, hr, t, ht, rfl⟩ | ⟨c, hk, q, hq, rfl⟩
  · have hr1 := hs.2.1 r hr
    have hf : ContinuousOn (fun s => (N.strand r s).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
    have hc : ContinuousOn (fun s => π (N.strand r s).1) (Icc 0 1) := fun s hs' =>
      ContinuousAt.comp_continuousWithinAt (f := fun s => (N.strand r s).1)
        (hd.2.1 _ (hr1 s hs').le).continuousAt (hf s hs')
    have hsub := (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
      (mem_image_of_mem _ ht) (F := (𝓡∂ 2).boundary X.carrier) (by
        rintro _ ⟨s, hs', rfl⟩
        exact (hd.2.2.2.2.mapsTo (hr1 s hs').le).1)
    obtain ⟨c, hk, hl⟩ := hr
    obtain ⟨xs, -, hI, hF⟩ := N.legs_attached c false
    obtain ⟨n, hn⟩ := List.getElem?_eq_some_iff.1 hl
    have hlen := hF.length_eq
    have ha := List.Forall₂.get hF (i := 0) n (hlen ▸ n)
    rw [List.get_eq_getElem, hn, List.get_eq_getElem] at ha
    have he : (N.strand r 1).1 = N.plaque c (xs[0], 0) := congrArg Prod.fst ha.1
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨c, hk, _, ⟨Ioo_subset_Icc_self (hI _ (List.getElem_mem _)), le_rfl, zero_le_one⟩,
      he ▸ hr1 1 h1, he ▸ hsub (mem_image_of_mem _ h1)⟩
  · exact ⟨c, hk, q, hq, hz1, mem_connectedComponentIn hx⟩

/-- **A world sheet without fields and with a boundary has a network of the prescription**, on the
disc: its boundary line consists of boundary vertices and ribbons of its module, which run from one
vertex to the next. -/
theorem exists_isFRS_boundaryVertex (M : Mod C A) :
    ∃ (X : WorldSheet k A) (D : Double X) (N : Network X), N.IsFRS D ∧ IsEmpty X.Bulk ∧
      IsEmpty X.Bdry ∧ ∃ c c' y y' r, N.kind c = .boundaryVertex y ∧
        (N.graph.legs c true)[1]? = some (r, false) ∧ N.colouring.ribbon r = M.X ∧
        N.kind c' = .boundaryVertex y' ∧ (N.graph.legs c' false)[0]? = some (r, true) := by
  obtain ⟨N, h⟩ := exists_isFRS_network (DiscWitness.plainDouble (k := k) M)
  obtain ⟨d, π, hd, hs, -⟩ := h.2.2
  obtain ⟨x, -, hx⟩ := hd.2.2.2.2.surjOn (show (DiscWitness.diameterEnd true, (1 : ℝ)) ∈ _ from
    ⟨DiscWitness.diameterEnd_mem_boundary true, zero_le_one, le_rfl⟩)
  have key : ∃ c y, N.kind c = .boundaryVertex y := by
    rcases hs.1 x (congrArg Prod.snd hx) with
      ⟨r, ⟨c, ⟨y, hy⟩ | ⟨b, -⟩, -⟩, -⟩ | ⟨c, ⟨y, hy⟩ | ⟨b, -⟩, -⟩
    · exact ⟨c, y, hy⟩
    · exact b.elim
    · exact ⟨c, y, hy⟩
    · exact b.elim
  obtain ⟨c, y, hc⟩ := key
  obtain ⟨r, r', hl, -, -, hM, c', he, ⟨y', hy'⟩ | ⟨b, -⟩⟩ := boundary_vertex_ribbons h hc
  · exact ⟨_, _, N, h, ⟨fun b => b.elim⟩, ⟨fun b => b.elim⟩, c, c', y, y', r', hc, by rw [hl]; rfl,
      hM, hy', he⟩
  · exact b.elim

/-- The kinds of coupons are two plain ones, two for each bulk insertion, one for each boundary
point that is no insertion and one for each boundary insertion. -/
def couponKindEquiv (X : WorldSheet k A) : CouponKind X ≃
    (Bool ⊕ (X.Bulk × Bool)) ⊕
      (↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) ⊕ X.Bdry) where
  toFun
    | .vertex => .inl (.inl true)
    | .edge => .inl (.inl false)
    | .pair b => .inl (.inr (b, true))
    | .bulkField b => .inl (.inr (b, false))
    | .boundaryVertex x => .inr (.inl x)
    | .boundaryField b => .inr (.inr b)
  invFun
    | .inl (.inl true) => .vertex
    | .inl (.inl false) => .edge
    | .inl (.inr (b, true)) => .pair b
    | .inl (.inr (b, false)) => .bulkField b
    | .inr (.inl x) => .boundaryVertex x
    | .inr (.inr b) => .boundaryField b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ((_ | _) | ⟨b, _ | _⟩) | (_ | _) <;> rfl

section Symmetric

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- **The fixed rotation is harmless for a symmetric algebra**: turned by one place, with the
twist on the ribbon that goes round, the coupon of a vertex has the same morphism, hence turned
by any number of places. -/
theorem vertex_choice (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    (CouponKind.vertex : CouponKind X).morphism =
        Arrow.mk (vertexMorphism A ≫ (β_ A (A ⊗ A)).hom ≫ ((A ⊗ A) ◁ θ.hom.app A) ≫
          (α_ A A A).hom) ∧
      ∀ b, (CouponKind.pair b : CouponKind X).morphism =
        Arrow.mk (pairMorphism A ≫ (β_ A A).hom ≫ A ◁ θ.hom.app A) :=
  ⟨congrArg Arrow.mk (FragmentsSanity.vertexMorphism_rotate A θ hs).symm,
    fun _ => congrArg Arrow.mk (FragmentsSanity.pairMorphism_rotate A θ hs).symm⟩

/-- **The fixed half of an edge is harmless exactly for a symmetric algebra**: the edge coupon
with its halves exchanged has the same morphism if and only if the algebra is symmetric. -/
theorem edge_choice :
    (CouponKind.edge : CouponKind X).morphism =
        Arrow.mk ((β_ A A).hom ≫ (θ.hom.app A ▷ A) ≫ edgeMorphism A) ↔
      TensorCat.IsSymmetricAlgebra A θ ε[A] := by
  rw [FragmentsSanity.isSymmetricAlgebra_iff_edgeMorphism A θ]
  exact ⟨fun h => ((Arrow.mk_inj _ _).1 h).symm, fun h => congrArg Arrow.mk h.symm⟩

/-- For such an algebra either of the two maps `A ⟶ A^∨` gives the coupon of an edge. -/
theorem edge_choice_dual (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    (CouponKind.edge : CouponKind X).morphism =
        Arrow.mk ((TensorCat.pairingMapRight A ε[A] ▷ A) ≫ ε_ A (Aᘁ : C)) ∧
      (CouponKind.edge : CouponKind X).morphism =
        Arrow.mk ((TensorCat.pairingMapLeft A θ ε[A] ▷ A) ≫ ε_ A (Aᘁ : C)) :=
  ⟨congrArg Arrow.mk (FragmentsSanity.edgeMorphism_eq_pairingMapRight A),
    congrArg Arrow.mk (FragmentsSanity.edgeMorphism_eq_pairingMapLeft A θ hs)⟩

end Symmetric

end Network

end

end DefectTQFT.FRS.NetworkSanity
