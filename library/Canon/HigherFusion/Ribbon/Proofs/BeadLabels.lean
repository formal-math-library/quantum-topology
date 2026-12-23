import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies
import Canon.HigherFusion.Ribbon.Proofs.BeadFrames
import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.HigherFusion.Ribbon.Proofs.GlueDerivative

/-!
# Framed tangles with beads as smooth families with beads

The conditions on the colour and the height of a framed tangle with beads say that its labels by
planes, colours and heights form a smooth family with beads: the height is that of a smooth
function rising at the beads exactly when it is one near each point.  So these tangles are the
tangles labelled by frames, colours and heights that read as such families, and this condition
does not see paths with the same upward vectors.

## Main definitions

* `HigherFusion.beadMembers`: the family of tangles with beads of a labelled tangle.

## Main results

* `HigherFusion.BeadLabelled.isSmoothBeadFamily`
* `HigherFusion.exists_beadLabel_eq`, `HigherFusion.BeadLabelled.beadLabel_injective`
* `HigherFusion.isSmoothBeadFamily_congr`: paths with the same upward vectors.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Set Filter Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped Topology ContDiff unitInterval RealInnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {S : Type} [TopologicalSpace S] {c l : ℕ} {k : Fin 3 → ℕ}

/-- The point without heights at the times of a point of space. -/
def timesPoint (x : SpacePoint l) : Canon.Bordism.Ambient (2 + 1) :=
  inclLinear (2 + 1) 0 ((0 : Fin 0 → ℝ), x.1)

/-- Its vector is that of the coordinates. -/
theorem toEuclid_timesPoint (x : SpacePoint l) :
    toEuclid (2 + 1) (timesPoint x) = (fibrePoint ((0, x) : Total 0 3 l)).1 := by
  change euclid 0 (2 + 1) (projLinear (2 + 1) 0 (inclLinear (2 + 1) 0 _)) = _
  rw [projLinear_inclLinear]
  rfl

section Members

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane 2 1)}
  (τ : LabelledSimplex (r := 0) (e := 2) (n := 1) (pathStart π) k l)

/-- The label of a point of a labelled tangle in its family. -/
theorem label_simplexMembers_timesPoint {x : SpacePoint l}
    (h : ((0, x) : Total 0 3 l) ∈ τ.M) :
    (simplexMembers τ x.2).label (timesPoint x) =
      some (τ.label ⟨fibrePoint ((0, x) : Total 0 3 l), h⟩) := by
  have he : timesPoint x ∈ (simplexMembers τ x.2).base.union := mem_union_stableTuple.2
    ⟨funext fun j ↦ by simp [timesPoint, inclLinear], by rw [toEuclid_timesPoint]; exact h⟩
  rw [label_simplexMembers_of_mem τ he]
  exact congrArg some (τ.label_congr (Prod.ext (toEuclid_timesPoint x) rfl))

/-- A labelled point of the family is the point of a point of space. -/
theorem exists_timesPoint_eq {s : ExtSimplex l} {e : Canon.Bordism.Ambient (2 + 1)}
    {z : PathSpace π} (hz : (simplexMembers τ s).label e = some z) :
    ∃ (x : SpacePoint l) (h : ((0, x) : Total 0 3 l) ∈ τ.M), x.2 = s ∧ timesPoint x = e ∧
      τ.label ⟨fibrePoint ((0, x) : Total 0 3 l), h⟩ = z := by
  by_cases he : e ∈ (simplexMembers τ s).base.union
  · obtain ⟨he0, hef⟩ := mem_union_stableTuple.1 he
    have ht : timesPoint ((e.2, s) : SpacePoint l) = e :=
      Prod.ext (funext fun j ↦ by simp [timesPoint, inclLinear, he0]) rfl
    have hfib : toEuclid (2 + 1) e = (fibrePoint ((0, (e.2, s)) : Total 0 3 l)).1 :=
      (congrArg (toEuclid (2 + 1)) ht.symm).trans (toEuclid_timesPoint _)
    rw [hfib] at hef
    exact ⟨(e.2, s), hef, rfl, ht, Option.some_injective _
      ((label_simplexMembers_timesPoint τ hef).symm.trans (ht.symm ▸ hz))⟩
  · exact absurd (hz.symm.trans (label_simplexMembers_of_notMem τ he)) (Option.some_ne_none z)

/-- The labelled points of space of a family. -/
theorem mem_timesTotal_simplexMembers {p : Bead.Times × ExtSimplex l} :
    p ∈ timesTotal (simplexMembers τ) ↔ ((0, (p.1.2, p.2)) : Total 0 3 l) ∈ τ.M := by
  have hp : inclLinear (2 + 1) 0 p.1 = timesPoint ((p.1.2, p.2) : SpacePoint l) :=
    congrArg (inclLinear (2 + 1) 0) (Prod.ext (Subsingleton.elim _ _) rfl)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (mem_union_stableTuple.1 h).2
    rw [hp, toEuclid_timesPoint] at h'
    exact h'
  · refine mem_union_stableTuple.2 ⟨funext fun j ↦ by simp [inclLinear], ?_⟩
    rw [hp, toEuclid_timesPoint]
    exact h

end Members

/-- Labels with the same colours, heights and upward vectors give families of the same kind. -/
theorem isSmoothBeadFamily_congr
    {v v' : ExtSimplex l → TangMember (Bead.beadPlane S) k}
    (hv : (tangModel (Bead.beadPlane S) k).IsSmooth v)
    (hbase : ∀ s, (v' s).base = (v s).base)
    (hlabel : ∀ s e z', (v' s).label e = some z' → ∃ z, (v s).label e = some z ∧
      z.1.1 = z'.1.1 ∧ ∀ w, Bead.IsUpwardVector z'.1.2 w → Bead.IsUpwardVector z.1.2 w)
    (hv' : IsTangFamily v') (h : Bead.IsSmoothBeadFamily c v) :
    Bead.IsSmoothBeadFamily c v' := by
  refine ⟨⟨hv', ?_⟩, Bead.isBeadFamily_of_avoidsIntervals hv' (fun s e z' hz' hm w hw => ?_)
    (fun s e z' hz' hm => ?_), fun p hp => ?_⟩
  · obtain ⟨q, hq⟩ := hv.2
    exact ⟨q, hq.trans (funext fun s => (hbase s).symm)⟩
  · obtain ⟨z, hz, hzz, hup⟩ := hlabel s e z' hz'
    rw [hbase s, ← congrArg Prod.snd hzz]
    filter_upwards [h.2.1.passingUp s e z hz (by rw [congrArg Prod.snd hzz]; exact hm) w
      (hup w hw)] with e' he' z₁' hz₁'
    obtain ⟨z₁, hz₁, hz₁z, -⟩ := hlabel s e' z₁' hz₁'
    rw [← congrArg Prod.snd hz₁z]
    exact he' z₁ hz₁
  · obtain ⟨z, hz, hzz, -⟩ := hlabel s e z' hz'
    rw [hbase s]
    exact h.2.1.avoidsIntervals s e z hz (by rw [congrArg Prod.snd hzz]; exact hm)
  · have hp' : p ∈ timesTotal v := by
      change _ ∈ (v p.2).base.union
      rw [← hbase p.2]
      exact hp
    obtain ⟨N, H, hN, hpN, hH, hHv⟩ := h.2.2 p hp'
    refine ⟨N, H, hN, hpN, hH, fun q hq z' hz' => ?_⟩
    obtain ⟨z, hz, hzz, hup⟩ := hlabel q.2 _ z' hz'
    obtain ⟨h₁, h₂⟩ := hHv q hq z hz
    rw [← congrArg Prod.snd hzz]
    exact ⟨h₁, fun hm w hw => h₂ hm w (hup w hw)⟩

/-- The labels by planes, colours and heights. -/
def toPlanes (ρ : LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S) k l) :
    LabelledSimplex (r := 0) (e := 2) (n := 1) (pathStart (Bead.beadPlane S)) k l :=
  ρ.move ((beadFramePlanes S).comp .snd) (fun _ => pathStart_beadFramePlanes) (.const _ 0)

/-- **The family of tangles with beads of a tangle labelled by frames, colours and heights.** -/
def beadMembers (ρ : LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S) k l) :
    ExtSimplex l → TangMember (Bead.beadPlane S) k :=
  simplexMembers (toPlanes ρ)

/-- The height as a function of times and coordinates of the parameter. -/
def timesFunction (H : SpacePoint l → ℝ) (q : Bead.Times × (Fin (l + 1) → ℝ)) : ℝ :=
  H (spaceRetract (q.1.2, q.2))

/-- On points over the simplex its derivative along the fibres is that of the slices. -/
theorem fibreDeriv_timesFunction {H : SpacePoint l → ℝ} {O : Set (SpacePoint l)} (hO : IsOpen O)
    (hH : ContDiffOn ℝ ∞ (fun v => H (spaceRetract v)) (spaceRetract ⁻¹' O))
    {q : Bead.Times × ExtSimplex l} (hq : ((q.1.2, q.2) : SpacePoint l) ∈ O) (u : Bead.Times) :
    fibreDeriv (fun p : Bead.Times × ExtSimplex l => timesFunction H (p.1, p.2.1)) q u =
      sliceDeriv H ((q.1.2, q.2) : SpacePoint l) u.2 := by
  have hd := (hasFDerivAt_slice_of_contDiffOn hO hH hq).differentiableAt.hasFDerivAt
  have h := hd.comp (f := fun e : Bead.Times => e.2) q.1
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin 3 → ℝ)).hasFDerivAt
  have h' : HasFDerivAt (fun e : Bead.Times => timesFunction H (e, q.2.1))
      ((sliceDeriv H ((q.1.2, q.2) : SpacePoint l)).comp
        (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin 3 → ℝ))) q.1 :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun e => by
      simp [timesFunction, spaceRetract, retractToSimplex_val, Function.comp_apply])
  change fderiv ℝ (fun e : Bead.Times => timesFunction H (e, q.2.1)) q.1 u = _
  rw [h'.fderiv]
  rfl

/-- A vector of space is that of its coordinates. -/
theorem timesDirection_spaceVector (u : Fin 3 → ℝ) :
    (Bead.timesDirection (spaceVector u)).2 = u := by
  funext i
  simp [Bead.timesDirection, spaceVector, ofEuclid, projLinear_inclLinear]

namespace BeadLabelled

variable (a : BeadLabelled S c k l)

/-- The upward vectors at a point are the positive multiples of the cross product. -/
theorem exists_pos_of_isUpwardVector {x : SpacePoint l} (hx : x ∈ curvesOf a.tangle)
    {w : TangleSpace 2 1}
    (hw : Bead.IsUpwardVector
      ((toPlanes a.beadLabel).label ⟨fibrePoint ((0, x) : Total 0 3 l), hx⟩).1.2 w) :
    ∃ r : ℝ, 0 < r ∧ r • spaceVector (rowCross (normalAt a.tangle x)) = w := by
  let q : points a.tangle.M := ⟨fibrePoint ((0, x) : Total 0 3 l), hx⟩
  have h0 := isUpwardVector_frameUpward (a.beadLabel.label q).1
  rw [a.frameUpward_beadLabel q] at h0
  exact h0.exists_pos_smul hw

/-- The height at a point is the height of the label. -/
theorem height_eq {x : SpacePoint l} (hx : x ∈ curvesOf a.tangle) :
    ((toPlanes a.beadLabel).label ⟨fibrePoint ((0, x) : Total 0 3 l), hx⟩).1.1.2 = a.height x :=
  rfl

/-- **A tangle with beads is a smooth family with beads.** -/
theorem isSmoothBeadFamily : Bead.IsSmoothBeadFamily c (beadMembers a.beadLabel) := by
  set τ := toPlanes a.beadLabel
  obtain ⟨O, H, hO, hMO, hH, he, hpos⟩ := a.isBead.exists_smooth
  let H' := timesFunction H
  let N : Set (Bead.Times × (Fin (l + 1) → ℝ)) :=
    (fun q => ((q.1.2, q.2) : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ))) ⁻¹' (spaceRetract ⁻¹' O)
  have hp : Continuous fun q : Bead.Times × (Fin (l + 1) → ℝ) =>
      ((q.1.2, q.2) : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hN : IsOpen N := (hO.preimage (continuous_spaceRetract l)).preimage hp
  have hmem : ∀ q : Bead.Times × ExtSimplex l,
      (q.1, q.2.1) ∈ N ↔ ((q.1.2, q.2) : SpacePoint l) ∈ O := fun q => by
    simp [N, spaceRetract, retractToSimplex_val]
  have hH' : ContDiffOn ℝ ∞ H' N :=
    hH.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq => hq
  have hdir : ∀ (q : Bead.Times × ExtSimplex l) (hq : ((q.1.2, q.2) : SpacePoint l) ∈
      curvesOf a.tangle), Bead.IsMiddle c (a.height (q.1.2, q.2)) → ∀ w,
      Bead.IsUpwardVector (τ.label ⟨fibrePoint ((0, (q.1.2, q.2)) : Total 0 3 l), hq⟩).1.2 w →
        0 < fibreDeriv (fun p : Bead.Times × ExtSimplex l => H' (p.1, p.2.1)) q
          (Bead.timesDirection w) := by
    intro q hq hm w hw
    obtain ⟨r, hr, rfl⟩ := a.exists_pos_of_isUpwardVector hq hw
    rw [fibreDeriv_timesFunction hO hH (hMO hq), map_smul, Prod.smul_snd,
      timesDirection_spaceVector, map_smul, smul_eq_mul]
    exact mul_pos hr (hpos _ hq hm)
  refine ⟨⟨isTangFamily_simplexMembers τ, stableTuple τ.toPBordSimplex, rfl⟩,
    Bead.isBeadFamily_of_avoidsIntervals (isTangFamily_simplexMembers τ) ?_ ?_, fun p hp =>
      ⟨N, H', hN, ?_, hH', fun q hq z hz => ?_⟩⟩
  · intro s e z hz hm w hw
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := exists_timesPoint_eq τ hz
    let h₁ : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)) → ℝ := fun y =>
      H' ((euclid 0 (2 + 1)).symm y, x.2.1)
    have hq : toEuclid (2 + 1) (timesPoint x) = euclid 0 (2 + 1) (0, x.1) := toEuclid_timesPoint x
    have hh : HasFDerivAt h₁ ((fibreDeriv (fun p : Bead.Times × ExtSimplex l => H' (p.1, p.2.1))
        (((0 : Fin 0 → ℝ), x.1), x.2)).comp
          (euclid 0 (2 + 1)).symm.toContinuousLinearMap) (toEuclid (2 + 1) (timesPoint x)) := by
      rw [hq]
      have hd : DifferentiableAt ℝ (fun e : Bead.Times => H' (e, x.2.1))
          ((euclid 0 (2 + 1)).symm (euclid 0 (2 + 1) (0, x.1))) := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact DifferentiableAt.comp (g := H') (f := fun e : Bead.Times => (e, x.2.1))
          ((0 : Fin 0 → ℝ), x.1) ((hH'.contDiffAt (hN.mem_nhds
            ((hmem (((0 : Fin 0 → ℝ), x.1), x.2)).2 (hMO hx)))).differentiableAt (by simp))
          (differentiableAt_id.prodMk (differentiableAt_const x.2.1))
      have := hd.hasFDerivAt.comp (euclid 0 (2 + 1) (0, x.1))
        (euclid 0 (2 + 1)).symm.hasFDerivAt
      rw [ContinuousLinearEquiv.symm_apply_apply] at this
      exact this
    have hwpos : 0 < (innerSL ℝ w) w := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hw.ne_zero.1) 2
    have hdw : 0 < fibreDeriv (fun p : Bead.Times × ExtSimplex l => H' (p.1, p.2.1))
        (((0 : Fin 0 → ℝ), x.1), x.2) ((euclid 0 (2 + 1)).symm w) := by
      convert hdir (((0 : Fin 0 → ℝ), x.1), x.2) hx hm w hw using 2
      exact (congrArg (euclid 0 (2 + 1)).symm (toEuclid_ofEuclid w)).symm.trans
        (by simp [Bead.timesDirection, toEuclid, ofEuclid, projLinear_inclLinear])
    have hval : ∀ e' z', (simplexMembers τ x.2).label e' = some z' →
        h₁ (toEuclid (2 + 1) e') = z'.1.1.2 := by
      intro e' z' hz'
      obtain ⟨x', hx', hs, rfl, rfl⟩ := exists_timesPoint_eq τ hz'
      rw [a.height_eq hx', ← he hx']
      obtain ⟨y, s'⟩ := x'
      obtain rfl : s' = x.2 := hs
      simp [h₁, H', timesFunction, toEuclid_timesPoint, fibrePoint, spaceRetract,
        retractToSimplex_val]
    filter_upwards [Bead.eventually_mul_pos (isTangFamily_simplexMembers τ)
      (label_simplexMembers_timesPoint τ hx) hw hh (innerSL ℝ w).hasFDerivAt
      (mul_pos hdw hwpos)] with e' hsign z' hz'
    have hi : (innerSL ℝ w) (toEuclid (2 + 1) e') -
        (innerSL ℝ w) (toEuclid (2 + 1) (timesPoint x)) =
        ⟪toEuclid (2 + 1) (e' - timesPoint x), w⟫ := by
      rw [← map_sub, ← map_sub, innerSL_apply_apply, real_inner_comm]
    rw [hi, hval e' z' hz', hval _ _ (label_simplexMembers_timesPoint τ hx)] at hsign
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · exact sub_neg.1 (neg_of_mul_pos_left (hsign fun h => by simp [h] at hlt) hlt.le)
    · exact sub_pos.1 (pos_of_mul_pos_left (hsign fun h => by simp [h] at hlt) hlt.le)
  · intro s e z hz hm i j hij
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := exists_timesPoint_eq τ hz
    exact a.isBead.not_cut x hx hm ⟨i, j, hij.1, hij.2⟩
  · exact (hmem p).2 (hMO ((mem_timesTotal_simplexMembers τ).1 hp))
  · obtain ⟨x, hx, hs, ht, rfl⟩ := exists_timesPoint_eq τ hz
    obtain rfl : x = (q.1.2, q.2) := Prod.ext (congrArg Prod.snd ht) hs
    refine ⟨?_, fun hm w hw => hdir q hx hm w hw⟩
    rw [a.height_eq hx, ← he hx]
    simp [H', timesFunction, spaceRetract, retractToSimplex_val]

/-- A tangle with beads is determined by its labels. -/
theorem beadLabel_injective :
    Function.Injective (beadLabel (S := S) (c := c) (k := k) (l := l)) := by
  intro a b h
  have hlab : ∀ (x : SpacePoint l) (hx : x ∈ curvesOf a.tangle) (hx' : x ∈ curvesOf b.tangle),
      a.beadLabel.label ⟨fibrePoint ((0, x) : Total 0 3 l), hx⟩ =
        b.beadLabel.label ⟨fibrePoint ((0, x) : Total 0 3 l), hx'⟩ := fun x hx hx' =>
    label_eq_of_eq h (q := fibrePoint ((0, x) : Total 0 3 l)) hx hx'
  have hM : curvesOf a.tangle = curvesOf b.tangle :=
    congrArg (fun τ : LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S) k l =>
      ({x | ((0, x) : Total 0 3 l) ∈ τ.M} : Set (SpacePoint l))) h
  have hf : a.framesLabel = b.framesLabel := by
    refine LabelledSimplex.ext_label (congrArg LabelledSimplex.toPBordSimplex h :) fun q hq hq' =>
        ?_
    exact congrArg (fun z : BeadFrame S => z.1.1) (label_eq_of_eq h hq hq')
  refine BeadLabelled.ext' (FramedLabelled.framesLabel_injective hf
    (a.rot_eq.trans b.rot_eq.symm)) (funext fun x => ?_) (funext fun x => ?_)
  · by_cases hx : x ∈ curvesOf a.tangle
    · have h' := congrArg (fun z : BeadFrame S => z.2.1) (hlab x hx (hM ▸ hx))
      change (a.colour x).get _ = (b.colour x).get _ at h'
      exact (Option.some_get _).symm.trans ((congrArg some h').trans (Option.some_get _))
    · rw [a.isBead.colour_eq_none hx, b.isBead.colour_eq_none (hM ▸ hx)]
  · by_cases hx : x ∈ curvesOf a.tangle
    · exact congrArg (fun z : BeadFrame S => z.2.2) (hlab x hx (hM ▸ hx))
    · rw [a.isBead.height_eq_zero x hx, b.isBead.height_eq_zero x (hM ▸ hx)]

end BeadLabelled

/-- **Labelled tangles that read as smooth families with beads are tangles with beads.** -/
theorem exists_beadLabel_eq [DiscreteTopology S]
    (ρ : LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S) k l)
    (h : Bead.IsSmoothBeadFamily c (beadMembers ρ)) :
    ∃ a : BeadLabelled S c k l, a.beadLabel = ρ := by
  classical
  obtain ⟨A, hA, hArot⟩ := exists_framesLabel_eq
    (ρ.move (a' := framePlane) ((⟨fun z : BeadFrame S => z.1.1, continuous_subtype_val.comp
      continuous_fst⟩ : C(BeadFrame S, FrameTrack)).comp .snd) (fun _ _ => rfl) (.const _ 0))
    (ContinuousMap.const _ 1) fun q => (ρ.label ⟨q.1, q.2⟩).1.2
  set τ := toPlanes ρ
  have hM : ∀ x : SpacePoint l, x ∈ curvesOf A.tangle ↔ ((0, x) : Total 0 3 l) ∈ τ.M := fun x =>
    iff_of_eq (congrArg (fun τ : LabelledSimplex (r := 0) (e := 2) (n := 1) framePlane k l =>
      ((0, x) : Total 0 3 l) ∈ τ.M) hA)
  let colour : SpacePoint l → Option S := fun x =>
    if hx : ((0, x) : Total 0 3 l) ∈ τ.M then
      some (ρ.label ⟨fibrePoint ((0, x) : Total 0 3 l), hx⟩).2.1 else none
  let height : SpacePoint l → ℝ := fun x =>
    if hx : ((0, x) : Total 0 3 l) ∈ τ.M then
      (ρ.label ⟨fibrePoint ((0, x) : Total 0 3 l), hx⟩).2.2 else 0
  have hup : ∀ (x : SpacePoint l) (hx : x ∈ curvesOf A.tangle), Bead.IsUpwardVector
      (τ.label ⟨fibrePoint ((0, x) : Total 0 3 l), (hM x).1 hx⟩).1.2
      (spaceVector (rowCross (normalAt A.tangle x))) := by
    intro x hx
    have h0 := isUpwardVector_frameUpward
      (ρ.label ⟨fibrePoint ((0, x) : Total 0 3 l), (hM x).1 hx⟩).1
    have e : frameUpward (ρ.label ⟨fibrePoint ((0, x) : Total 0 3 l), (hM x).1 hx⟩).1.1 0 =
        spaceVector (rowCross (normalAt A.tangle x)) := by
      have hs := label_eq_of_eq hA (q := fibrePoint ((0, x) : Total 0 3 l)) hx ((hM x).1 hx)
      change spaceVector (rowCross (normalOfFrame (startFrame _).1)) = _
      rw [normalAt_of_mem _ hx, ← A.startFrame_framesPoint]
      exact congrArg (fun z : FrameTrack => spaceVector (rowCross
        (normalOfFrame (startFrame z).1))) hs.symm
    exact e ▸ h0
  -- one smooth function for the height
  have hloc : ∀ p : {x : SpacePoint l // ((0, x) : Total 0 3 l) ∈ τ.M},
      ∃ (W : Set ((Fin 3 → ℝ) × (Fin (l + 1) → ℝ)))
        (g : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → ℝ), IsOpen W ∧ (p.1.1, p.1.2.1) ∈ W ∧
        ContDiffOn ℝ ∞ g W ∧ ∀ (x : SpacePoint l), (x.1, x.2.1) ∈ W → x ∈ curvesOf A.tangle →
          g (x.1, x.2.1) = height x ∧ (Bead.IsMiddle c (height x) →
            0 < fibreDeriv g (x.1, x.2.1) (rowCross (normalAt A.tangle x))) := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨N, G, hN, hpN, hG, hGv⟩ := h.2.2 (((0 : Fin 0 → ℝ), x₀.1), x₀.2)
      ((mem_timesTotal_simplexMembers τ).2 hx₀)
    let ι : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Bead.Times × (Fin (l + 1) → ℝ) :=
      fun q => ((0, q.1), q.2)
    have hι : ContDiff ℝ ∞ ι := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    refine ⟨ι ⁻¹' N, G ∘ ι, hN.preimage hι.continuous, hpN, hG.comp hι.contDiffOn fun q hq => hq,
      fun x hxW hx => ?_⟩
    have hxM := (hM x).1 hx
    obtain ⟨h₁, h₂⟩ := hGv (((0 : Fin 0 → ℝ), x.1), x.2) hxW _
      (label_simplexMembers_timesPoint τ hxM)
    have hheight : height x = (τ.label ⟨fibrePoint ((0, x) : Total 0 3 l), hxM⟩).1.1.2 :=
      dif_pos hxM
    rw [hheight]
    refine ⟨h₁.symm, fun hm => ?_⟩
    have hpos := h₂ hm _ (hup x hx)
    have hd : DifferentiableAt ℝ (fun e : Bead.Times => G (e, x.2.1)) (0, x.1) :=
      DifferentiableAt.comp (g := G) (f := fun e : Bead.Times => (e, x.2.1))
        ((0 : Fin 0 → ℝ), x.1) ((hG.contDiffAt (hN.mem_nhds hxW)).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x.2.1))
    have hchain := hd.hasFDerivAt.comp (f := fun y : Fin 3 → ℝ => ((0 : Fin 0 → ℝ), y)) x.1
      (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) (Fin 3 → ℝ)).hasFDerivAt
    change 0 < fderiv ℝ (fun y => G (ι (y, x.2.1))) x.1 _
    rw [show (fun y => G (ι (y, x.2.1))) = (fun e => G (e, x.2.1)) ∘ fun y => (0, y) from rfl,
      hchain.fderiv]
    refine lt_of_lt_of_eq hpos ?_
    change fderiv ℝ (fun e : Bead.Times => G (e, x.2.1)) (0, x.1) _ =
      fderiv ℝ (fun e : Bead.Times => G (e, x.2.1)) (0, x.1) (0, rowCross (normalAt A.tangle x))
    congr 1
  choose W g hW hpW hg hgv using hloc
  let U : Set ((Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) := ⋃ p, W p
  have hU : IsOpen U := isOpen_iUnion hW
  obtain ⟨φ, hφ⟩ := exists_smoothPartition hU W hW subset_rfl
  let G := fun q => ∑ᶠ p, φ p q • g p q
  have hG : ContDiffOn ℝ ∞ G U := by
    have h := hφ.contDiffOn_glue isOpen_univ hW fun p => (hg p).mono inter_subset_left
    rwa [inter_univ] at h
  let O : Set (SpacePoint l) := Ribbon.spaceCoord ⁻¹' U
  have hcoord : ∀ y : SpacePoint l, spaceRetract (Ribbon.spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  have hO : IsOpen O := hU.preimage (Ribbon.continuous_spaceCoord l)
  have hGv : ∀ x ∈ curvesOf A.tangle, G (Ribbon.spaceCoord x) = height x :=
    fun x hx => hφ.glue_mem_convex g (mem_iUnion.2 ⟨⟨x, (hM x).1 hx⟩, hpW _⟩)
      (convex_singleton (height x)) fun p hp => (hgv p x hp hx).1
  refine ⟨{ toFramedLabelled := A, rot_eq := hArot, colour := colour, height := height,
            isBead := ⟨fun x => ?_, fun x hx => ?_, fun x hx => dif_neg (mt (hM x).2 hx),
              ⟨O, G ∘ Ribbon.spaceCoord, hO, fun x hx => mem_iUnion.2 ⟨⟨x, (hM x).1 hx⟩, hpW _⟩,
                ?_, hGv, fun x hx hm => ?_⟩, fun x hx hm ⟨i, j, hlo, hhi⟩ => ?_⟩ }, ?_⟩
  · by_cases hx : ((0, x) : Total 0 3 l) ∈ τ.M
    · simp [colour, hM x]
    · simp [colour, hM x]
  · have hxM := (hM x).1 hx
    have hc : Continuous fun y : {y : SpacePoint l // ((0, y) : Total 0 3 l) ∈ τ.M} =>
        (ρ.label ⟨fibrePoint ((0, y.1) : Total 0 3 l), y.2⟩).2.1 :=
      continuous_fst.comp (continuous_snd.comp (ρ.label.continuous.comp
        ((continuous_fibrePoint.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
          _)))
    have hev := hc.continuousAt (x := ⟨x, hxM⟩) |>.preimage_mem_nhds
      ((isOpen_discrete {(ρ.label ⟨fibrePoint ((0, x) : Total 0 3 l), hxM⟩).2.1}).mem_nhds rfl)
    rw [nhds_subtype_eq_comap, mem_comap] at hev
    obtain ⟨V, hV, hVsub⟩ := hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with y hy hyM
    simp only [colour, dif_pos ((hM y).1 hyM), dif_pos hxM]
    exact congrArg some (hVsub (a := ⟨y, (hM y).1 hyM⟩) hy)
  · refine (hG.comp ((contDiff_fst.prodMk ((contDiff_retractToSimplex l).comp
      contDiff_snd))).contDiffOn fun v hv => ?_).congr fun v _ => rfl
    exact hv
  · have hxU : Ribbon.spaceCoord x ∈ U := mem_iUnion.2 ⟨⟨x, (hM x).1 hx⟩, hpW _⟩
    have hpos : fibreDeriv G (x.1, x.2.1) ∈
        ({L | 0 < L (rowCross (normalAt A.tangle x))} : Set ((Fin 3 → ℝ) →L[ℝ] ℝ)) :=
      hφ.fibreDeriv_glue_mem_convex (fun p => isSmoothAlongFibres_of_contDiffOn (hW p) (hg p))
        hxU (y := height x) (fun p hp => (hgv p x hp hx).1)
        (convex_halfSpace_gt (𝕜 := ℝ) (ContinuousLinearMap.apply ℝ ℝ
          (rowCross (normalAt A.tangle x))).toLinearMap.isLinear 0)
        fun p hp => (hgv p x hp hx).2 hm
    exact hpos
  · have hxM := (hM x).1 hx
    have hz := label_simplexMembers_timesPoint τ hxM
    have hI : A.tangle.I = τ.I :=
      congrArg (fun τ : LabelledSimplex (r := 0) (e := 2) (n := 1) framePlane k l => τ.I) hA
    rw [hI] at hlo hhi
    refine h.2.1.avoidsIntervals x.2 (timesPoint x) _ hz ?_ i j ⟨hlo, hhi⟩
    rwa [show height x = _ from dif_pos hxM] at hm
  · refine LabelledSimplex.ext_label (congrArg LabelledSimplex.toPBordSimplex hA :)
      fun q hq hq' => ?_
    have hx : ((0, fibreSpacePoint q) : Total 0 3 l) ∈ τ.M := by rw [← totalPoint_eq]; exact hq'
    have hlab : ρ.label ⟨fibrePoint ((0, fibreSpacePoint q) : Total 0 3 l), hx⟩ =
        ρ.label ⟨q, hq'⟩ :=
      ρ.label_congr (show fibrePoint ((0, fibreSpacePoint q) : Total 0 3 l) = q by
        rw [← totalPoint_eq, fibrePoint_totalPoint])
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · exact label_eq_of_eq hA hq hq'
    · change Option.get (colour (fibreSpacePoint q)) _ = _
      simp only [colour, dif_pos hx, Option.get_some, hlab]
    · change height (fibreSpacePoint q) = _
      simp only [height, dif_pos hx, hlab]

end HigherFusion

end
