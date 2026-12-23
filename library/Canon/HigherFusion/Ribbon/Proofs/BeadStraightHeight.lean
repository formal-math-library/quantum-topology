import Canon.HigherFusion.Ribbon.Proofs.BeadMove
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes

/-!
# Heights given by a function of the times

Near a bead a linear form positive on an upward vector, moved to take the middle at the moving
bead, is on the same sides of the middles as the height.  So there is a function of times and
parameters compatible with the height everywhere and equal to it near the faces, and the straight
homotopy of heights to it keeps the beads.

## Main definitions

* `HigherFusion.Bead.timesBox`: the box of a family in the chart of parameters.
* `HigherFusion.Bead.HasHeightFunction`: the heights of a family are given by a function of times
  rising at the beads.

## Main results

* `HigherFusion.Bead.exists_straightHeight`
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c l : ℕ}
  {v : ExtSimplex l → TangMember (beadPlane S) K}

/-- The point of times and chart of a point over a parameter. -/
def chartPoint (e : Canon.Bordism.Ambient (2 + 1)) (s : ExtSimplex l) : Times × (Fin l → ℝ) :=
  (projLinear (2 + 1) 0 e, ExtSimplex.chart l s)

/-- The point of times and chart is continuous. -/
theorem continuous_chartPoint :
    Continuous fun q : Canon.Bordism.Ambient (2 + 1) × ExtSimplex l ↦ chartPoint q.1 q.2 :=
  ((projLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk
    ((ExtSimplex.chart l).continuous.comp continuous_snd)

/-- The times in the box of a family, in the chart of parameters. -/
def timesBox (v : ExtSimplex l → TangMember (beadPlane S) K) : Set (Times × (Fin l → ℝ)) :=
  {q | ∀ i, q.1.2 i ∈ Ioo ((v ((ExtSimplex.chart l).symm q.2)).base.lo i 0)
    ((v ((ExtSimplex.chart l).symm q.2)).base.hi i (Fin.last (K i)))}

/-- The times of the family in the chart. -/
abbrev chartFamily (v : ExtSimplex l → TangMember (beadPlane S) K) :
    (Fin l → ℝ) → TangMember (beadPlane S) K :=
  fun x ↦ v ((ExtSimplex.chart l).symm x)

/-- The box is open. -/
theorem isOpen_timesBox (hv : IsTangFamily v) : IsOpen (timesBox v) := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have heq : timesBox v = {q | ∀ i, q.1.2 i ∈ Ioo (G.grid.lo i 0 ((ExtSimplex.chart l).symm q.2))
      (G.grid.hi i (Fin.last (K i)) ((ExtSimplex.chart l).symm q.2))} := by
    ext q
    refine forall_congr' fun i ↦ ?_
    rw [← congrFun hG]
    rfl
  rw [heq]
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have ht : Continuous fun q : Times × (Fin l → ℝ) ↦ q.1.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have hs : Continuous fun q : Times × (Fin l → ℝ) ↦ (ExtSimplex.chart l).symm q.2 :=
    (ExtSimplex.chart l).symm.continuous.comp continuous_snd
  exact (isOpen_lt ((G.grid.lo i 0).continuous.comp hs) ht).inter
    (isOpen_lt ht ((G.grid.hi i (Fin.last (K i))).continuous.comp hs))

/-- The family lies in its box. -/
theorem chartPoint_mem_timesBox (hv : IsTangFamily v) {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (2 + 1)} (he : e ∈ (v s).base.union) :
    chartPoint e s ∈ timesBox v := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have h := (isParamFamilyIn_part G hG hv).mem_box (e, s)
    ((Set.ext_iff.1 (fibre_part_eq_union G hG s) e).2 he)
  intro i
  change e.2 i ∈ _
  rw [chartPoint, Homeomorph.symm_apply_apply, ← congrFun hG]
  exact h i

/-- The times of a family are closed in its box. -/
theorem isOpen_timesBox_diff (hv : IsTangFamily v) :
    IsOpen (timesBox v \ timesTotal (chartFamily v)) := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  let ι : Times × (Fin l → ℝ) → Canon.Bordism.Ambient (2 + 1) × ExtSimplex l := fun q ↦
    (inclLinear (2 + 1) 0 q.1, (ExtSimplex.chart l).symm q.2)
  have hι : Continuous ι := ((inclLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk
    ((ExtSimplex.chart l).symm.continuous.comp continuous_snd)
  rw [show timesBox v \ timesTotal (chartFamily v) = timesBox v ∩ ι ⁻¹' (closure (G.part 0))ᶜ
    from ?_]
  · exact (isOpen_timesBox hv).inter (isClosed_closure.isOpen_compl.preimage hι)
  ext q
  refine and_congr_right fun hq ↦ not_congr ⟨fun h ↦ subset_closure
    ((Set.ext_iff.1 (fibre_part_eq_union G hG _) _).2 h), fun h ↦ ?_⟩
  refine (Set.ext_iff.1 (fibre_part_eq_union G hG _) _).1 (hM.isClosed _ h fun i ↦ ?_)
  have hi := hq i
  rw [← congrFun hG] at hi
  exact hi

/-- The times of a family in the chart lie in the box. -/
theorem timesTotal_chartFamily_subset (hv : IsTangFamily v) :
    timesTotal (chartFamily v) ⊆ timesBox v := fun q hq ↦ by
  have h := chartPoint_mem_timesBox hv hq
  rwa [chartPoint, projLinear_inclLinear, Homeomorph.apply_symm_apply] at h

/-- **Compatible functions at beads.** Near a bead a moved linear form is compatible with the
height. -/
theorem exists_compatibleHeight_bead {P : Type} [TopologicalSpace P]
    {u : P → TangMember (beadPlane S) K} (hu : IsTangFamily u) (hp : ∀ s, IsPassingUp c (u s))
    {p : Times × P} {z : PathSpace (beadPlane S)}
    (hz : (u p.2).label (inclLinear (2 + 1) 0 p.1) = some z) (hm : IsMiddle c z.1.1.2) :
    ∃ (W : Set (Times × P)) (G : Times × P → ℝ), IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres G W ∧
      ∀ q ∈ W, IsCompatibleHeight c u G q := by
  obtain ⟨up, hup⟩ := exists_continuous_upward S
  obtain ⟨lab, hlab, hlabv⟩ := hu.exists_label
  set w₀ := up z
  have hw₀ : IsUpwardVector z.1.2 w₀ := (hup z).1
  have hφ : 0 < (innerSL ℝ w₀) w₀ := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hw₀.ne_zero.1) 2
  obtain ⟨U, W₀, b, hU, hpU, hW₀, hpW₀, hb₀, hbc, -, huniq⟩ :=
    exists_beadSection hu hp hz hm hw₀ (innerSL ℝ w₀) hφ
  let Φ : Times →L[ℝ] ℝ := (innerSL ℝ w₀).comp
    ((toEuclid (2 + 1)).comp (inclLinear (2 + 1) 0))
  have hdir : ∀ x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)),
      Φ (timesDirection x) = ⟪w₀, x⟫ := fun x ↦ by
    change ⟪w₀, _⟫ = _
    congr 1
    ext (i | i)
    · exact i.elim0
    · rfl
  let G : Times × P → ℝ := fun q ↦
    Φ q.1 + (z.1.1.2 - (innerSL ℝ w₀) (toEuclid (2 + 1) (b q.2)))
  let ι : Times × P → Canon.Bordism.Ambient (2 + 1) × P :=
    fun q ↦ (inclLinear (2 + 1) 0 q.1, q.2)
  have hι : Continuous ι :=
    ((inclLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk continuous_snd
  have hshift : ContinuousOn (fun q : Times × P ↦
      z.1.1.2 - (innerSL ℝ w₀) (toEuclid (2 + 1) (b q.2))) (Prod.snd ⁻¹' U) :=
    continuousOn_const.sub (((innerSL ℝ w₀).continuous.comp (toEuclid (2 + 1)).continuous)
      |>.comp_continuousOn (hbc.comp continuous_snd.continuousOn fun _ hq ↦ hq))
  have hG : IsSmoothAlongFibres G (Prod.snd ⁻¹' U) :=
    (IsSmoothAlongFibres.of_contDiff (P := P) (g := fun x : Times ↦ Φ x) Φ.contDiff).add
      (isSmoothAlongFibres_of_snd
        (f := fun s ↦ z.1.1.2 - (innerSL ℝ w₀) (toEuclid (2 + 1) (b s))) hshift)
  have hcl : IsOpen {x : totalSet fun s ↦ (u s).base |
      |(lab x).1.1.2 - z.1.1.2| < 1 ∧ 0 < ⟪up (lab x), w₀⟫} :=
    (isOpen_lt ((continuous_snd.comp (continuous_fst.comp
      (continuous_subtype_val.comp hlab))).sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const ((up.continuous.comp hlab).inner (𝕜 := ℝ) continuous_const))
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hcl
  have hGo : IsOpen ({q | q.2 ∈ U} ∩ G ⁻¹' Metric.ball z.1.1.2 1 : Set (Times × P)) :=
    hG.continuousOn.isOpen_inter_preimage (hU.preimage continuous_snd) Metric.isOpen_ball
  refine ⟨({q | q.2 ∈ U} ∩ G ⁻¹' Metric.ball z.1.1.2 1) ∩ ι ⁻¹' (O ∩ W₀ ×ˢ univ), G,
    hGo.inter ((hO.inter (hW₀.prod isOpen_univ)).preimage hι), ⟨⟨hpU, ?_⟩, ?_, hpW₀, trivial⟩,
    hG.mono fun q hq ↦ hq.1.1, fun q hq z' hz' ↦ ?_⟩
  · change G p ∈ Metric.ball z.1.1.2 1
    rw [show G p = z.1.1.2 by
      simp only [G, hb₀]
      change (innerSL ℝ w₀) _ + _ = _
      rw [← add_sub_assoc]
      exact add_sub_cancel_left _ _]
    exact Metric.mem_ball_self one_pos
  · have hx : inclLinear (2 + 1) 0 p.1 ∈ (u p.2).base.union := hu.mem_union hz
    refine (Set.ext_iff.1 hOeq ⟨ι p, hx⟩).2 ?_
    change |(lab _).1.1.2 - _| < 1 ∧ _
    rw [show lab ⟨ι p, hx⟩ = z from Option.some_injective _ ((hlabv _).1.symm.trans hz), sub_self,
      abs_zero]
    exact ⟨one_pos, hφ.trans_eq (innerSL_apply_apply ℝ w₀ w₀)⟩
  obtain ⟨⟨hqU, hqG⟩, hqO, hqW₀, -⟩ := hq
  let x : totalSet fun s ↦ (u s).base := ⟨ι q, hu.mem_union hz'⟩
  obtain ⟨hnear, hpos⟩ : |z'.1.1.2 - z.1.1.2| < 1 ∧ 0 < ⟪up z', w₀⟫ := by
    have h := (Set.ext_iff.1 hOeq x).1 hqO
    rwa [mem_ofPred_eq, show lab x = z' from
      Option.some_injective _ ((hlabv x).1.symm.trans hz')] at h
  obtain ⟨hone, hlow, hhigh⟩ := huniq q.2 hqU _ hqW₀ z' hz'
  have hGlt : G q < z.1.1.2 ↔ z'.1.1.2 < z.1.1.2 := by
    rw [hlow]
    change (innerSL ℝ w₀) (toEuclid (2 + 1) (inclLinear (2 + 1) 0 q.1)) + _ < _ ↔ _
    constructor <;> intro h <;> linarith
  have hGgt : z.1.1.2 < G q ↔ z.1.1.2 < z'.1.1.2 := by
    rw [hhigh]
    change _ < (innerSL ℝ w₀) (toEuclid (2 + 1) (inclLinear (2 + 1) 0 q.1)) + _ ↔ _
    constructor <;> intro h <;> linarith
  have hGnear : |G q - z.1.1.2| < 1 := by
    rw [← Real.dist_eq]
    exact hqG
  refine ⟨fun m hm' ↦ ?_, fun hm' w hw ↦ ?_⟩
  · by_cases hmy : m = z.1.1.2
    · subst hmy
      exact ⟨hGlt, hGgt⟩
    -- another middle is at least one away
    have hfar : 1 ≤ |m - z.1.1.2| := not_lt.1 fun h ↦ hmy (hm'.eq_of_abs_sub_lt hm h)
    obtain ⟨g₁, g₂⟩ := abs_lt.1 hGnear
    obtain ⟨n₁, n₂⟩ := abs_lt.1 hnear
    rcases le_abs.1 hfar with h | h
    · exact ⟨iff_of_true (by linarith) (by linarith),
        iff_of_false (by linarith) (by linarith)⟩
    · exact ⟨iff_of_false (by linarith) (by linarith),
        iff_of_true (by linarith) (by linarith)⟩
  · have hd : fibreDeriv G q = Φ := by
      change fderiv ℝ (fun e ↦ Φ e + (z.1.1.2 - (innerSL ℝ w₀) (toEuclid (2 + 1) (b q.2)))) q.1 = Φ
      exact (Φ.hasFDerivAt.add_const _).fderiv
    rw [hd, hdir]
    obtain ⟨r, hr, rfl⟩ := (hup z').1.exists_pos_smul hw
    rw [inner_smul_right, real_inner_comm]
    exact mul_pos hr hpos

/-- The heights of a family are given by a function of times and parameters, smooth along fibres
on the box, rising at the beads. -/
structure HasHeightFunction (c : ℕ) (v : ExtSimplex l → TangMember (beadPlane S) K)
    (H : Times × (Fin l → ℝ) → ℝ) : Prop where
  isSmooth : IsSmoothAlongFibres H (timesBox v)
  eq : ∀ s e z, (v s).label e = some z → z.1.1.2 = H (chartPoint e s)
  pos : ∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 → ∀ w, IsUpwardVector z.1.2 w →
    0 < fibreDeriv H (chartPoint e s) (timesDirection w)

/-- The height of a member, zero off it. -/
def heightAt (μ : TangMember (beadPlane S) K) (e : Canon.Bordism.Ambient (2 + 1)) : ℝ :=
  ((μ.label e).map (·.1.1.2)).getD 0

/-- The height at a labelled point. -/
theorem heightAt_of_label {μ : TangMember (beadPlane S) K} {e : Canon.Bordism.Ambient (2 + 1)}
    {z : PathSpace (beadPlane S)} (h : μ.label e = some z) : heightAt μ e = z.1.1.2 := by
  simp [heightAt, h]

/-- **Straightening the height.** A family with germs of heights near some faces deforms, keeping
them, to one whose height is a function of the times. -/
theorem exists_straightHeight {F : Finset (Fin (l + 1))} (hv : IsBeadFamily c v)
    {U : Set (ExtSimplex l)} (hU : IsOpen U) (hFU : ∀ j ∈ F, ∀ s, s.1 j = 0 → s ∈ U)
    (hg : HasHeightGerms c fun s : U ↦ v s) :
    ∃ (w : ExtSimplex l → TangMember (beadPlane S) K) (W : _) (H : Times × (Fin l → ℝ) → ℝ),
      IsKeptMove c F v w W ∧ (∀ s, (w s).base = (v s).base) ∧ HasHeightFunction c w H := by
  let ch := ExtSimplex.chart l
  have hvt := hv.isTangFamily
  have hvc : IsTangFamily (chartFamily v) := hvt.comp ⟨ch.symm, ch.symm.continuous⟩
  obtain ⟨H, hH, hHv⟩ := exists_compatibleHeight (c := c) hvc (isOpen_timesBox hvt)
    (timesTotal_chartFamily_subset hvt) (isOpen_timesBox_diff hvt)
    (hU.preimage ch.symm.continuous) (isClosed_faceUnion F)
    (fun x ⟨j, hj, hx⟩ ↦ hFU j hj _ hx)
    (hg.comp ⟨fun x : ch.symm ⁻¹' U ↦ ⟨ch.symm x.1, x.2⟩,
      (ch.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    fun p _ z hz hm ↦ exists_compatibleHeight_bead hvc (fun x ↦ hv.passingUp _) hz hm
  have hpt : ∀ {s e z}, (v s).label e = some z → chartPoint e s ∈ timesTotal (chartFamily v) ∧
      (chartFamily v (chartPoint e s).2).label (inclLinear (2 + 1) 0 (chartPoint e s).1) =
        some z := fun {s e z} hz ↦ by
    have hincl : inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) = e :=
      Prod.ext (funext fun j ↦ by simp [inclLinear, hvt.fst_eq_zero s e (hvt.mem_union hz)]) rfl
    constructor
    · change inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e) ∈ (v (ch.symm (ch s))).base.union
      rw [hincl, Homeomorph.symm_apply_apply]
      exact hvt.mem_union hz
    · change (v (ch.symm (ch s))).label (inclLinear (2 + 1) 0 (projLinear (2 + 1) 0 e)) = _
      rw [hincl, Homeomorph.symm_apply_apply]
      exact hz
  -- the straight homotopy of heights
  let h : ExtSimplex l × I → Canon.Bordism.Ambient (2 + 1) → ℝ := fun q e ↦
    (1 - (q.2 : ℝ)) * heightAt (v q.1) e + (q.2 : ℝ) * H (chartPoint e q.1)
  let W : ExtSimplex l × I → TangMember (beadPlane S) K := fun q ↦ withHeight (h q) (v q.1)
  have hb : IsBeadFamily c W := by
    refine (hv.comp ⟨Prod.fst, continuous_fst⟩).withHeight_sameSides ?_ fun q e z hz ↦ ?_
    · obtain ⟨lab, hlab, hlabv⟩ := hvt.exists_label
      let x' : totalSet (fun q : ExtSimplex l × I ↦ (v q.1).base) →
          totalSet (fun s ↦ (v s).base) := fun x ↦ ⟨(x.1.1, x.1.2.1), x.2⟩
      have hx' : Continuous x' := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      have ht : Continuous fun x : totalSet (fun q : ExtSimplex l × I ↦ (v q.1).base) ↦
          ((x.1.2.2 : I) : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val))
      refine ((continuous_const.sub ht).mul ?_).add (ht.mul ?_)
      · refine ((continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
          (hlab.comp hx'))))).congr fun x ↦ ?_
        exact (heightAt_of_label (hlabv (x' x)).1).symm
      · exact hH.continuousOn.comp_continuous
          ((continuous_chartPoint.comp continuous_subtype_val).comp hx')
          fun x ↦ chartPoint_mem_timesBox hvt x.2
    · simp only [h]
      rw [show heightAt (v q.1) e = z.1.1.2 from heightAt_of_label hz]
      exact convex_setOf_isOnSameSides c _ (show IsOnSameSides c z.1.1.2 z.1.1.2 from
          fun _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
        ((hHv _ (hpt hz).1).1 z (hpt hz).2).1 (by linarith [q.2.2.2]) q.2.2.1 (by ring)
  refine ⟨fun s ↦ W (s, 1), W, H, ⟨hb, fun s ↦ ?_, fun s ↦ rfl, fun j hj s t hs ↦ ?_⟩,
    fun s ↦ rfl, hH, fun s e z hz ↦ ?_, fun s e z hz hm w hw ↦ ?_⟩
  · exact withHeight_eq_self fun e z hz ↦ by simp [h, heightAt_of_label hz]
  · refine withHeight_eq_self fun e z hz ↦ ?_
    have heq := (hHv _ (hpt hz).1).2 ⟨j, hj, by
      change (ch.symm (ch s)).1 j = 0
      rw [Homeomorph.symm_apply_apply]
      exact hs⟩ z (hpt hz).2
    simp only [h, heightAt_of_label hz, ← heq]
    ring
  · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    change h (s, 1) e = _
    simp [h]
  · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨hside, hpos⟩ := (hHv _ (hpt hz₀).1).1 z₀ (hpt hz₀).2
    replace hm : IsMiddle c (H (chartPoint e s)) := by
      change IsMiddle c (h (s, 1) e) at hm
      simpa [h] using hm
    refine hpos ?_ w hw
    have heq : z₀.1.1.2 = H (chartPoint e s) := le_antisymm
      (not_lt.1 fun hlt ↦ lt_irrefl _ ((hside _ hm).2.2 hlt))
      (not_lt.1 fun hlt ↦ lt_irrefl _ ((hside _ hm).1.2 hlt))
    rwa [heq]

end HigherFusion.Bead

end
