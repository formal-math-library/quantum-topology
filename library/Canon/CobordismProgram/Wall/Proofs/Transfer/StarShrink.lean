import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkChart
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarCollar
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPosition
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarVelocity

/-!
# The shrink of a star across the wall

The stages of a blow-up across the axis of a chart of a collared star with its fold on the wall,
with the blown first position kept apart, give families of one patch with the times, frames and
labels of the stages of the plain blow-up.  They have a standard collar and their folds stay on
the wall, through scale zero.

## Main definitions

* `CobordismProgram.Transfer.collarShrinkPatches`, `collarShrinkFamily`: the families.

## Main results

* `CobordismProgram.Transfer.isRepositioned_collarShrink`: they differ in the positions only.
* `CobordismProgram.Transfer.hasCollar_collarShrinkFamily`: the collar.
* `CobordismProgram.Transfer.foldOnWall_collarShrinkFamily`: the fold.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (Coord BirthChart BlowStage axisBlow axisScale axisLine blowSpan
  blowParam blowCoords blowPosition scaledTimes scaledDom lowerPart rowDir)
open CobordismGeneral.Sites (gridOf coordinateFrame inclLinear_fst)
open CobordismProgram.Collar (HasCollar collarVec)
open scoped ContDiff Topology

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  {C : BirthChart p Q σ} {R : Type} [TopologicalSpace R]
  {S : BlowStage (Canon.TopologicalSimplex a.len) R}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k}

variable (C S D) in
/-- The patches of the stages with the first position kept apart. -/
abbrev collarShrinkPatches : Patches R (j + 2) m :=
  collarBlowPatches C.map p C.func S D C.dom C.colourSet (C.shrinkFrame S)

/-- The domains cover the points over the squeezed intervals. -/
theorem iUnion_dom_shrinkPatches :
    ⋃ β, (C.shrinkPatches S D).dom β = blowSpan p C.map C.func S D C.dom := by
  refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun z hz ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.dom_subset_iUnion_colourSet hz.1.2)
  exact mem_iUnion.2 ⟨β, hz, hβ⟩

/-- **The stages are placed** when those of the plain blow-up are and the factors are bounded. -/
theorem isPlaced_collarShrinkPatches {M : ℝ} (hM : ∀ w, S.factor w ≤ M)
    (hS : (C.shrinkPatches S D).IsPlaced (D.comap S.base)) :
    (collarShrinkPatches C S D).IsPlaced (D.comap S.base) := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  refine isPlaced_collarBlowPatches C.isAxisPatch C.isPatch.smooth hS
    (isBounded_collarBlowPos C.isAxisPatch hM C.isBounded_map_fst ?_)
  rw [← iUnion_dom_shrinkPatches, image_iUnion]
  exact Bornology.isBounded_iUnion.2 hS.bounded

variable [T2Space R] (hS : (collarShrinkPatches C S D).IsPlaced (D.comap S.base))
  (g : C(Canon.TopologicalSimplex b.len, R))

/-- **The families of the stages.** -/
def collarShrinkFamily : StructuredFamily (fieldStructure (labelType (j + 2))) m k b :=
  CobordismGeneral.Sites.labelled hS (C.continuousOn_shrinkTag S D) g

/-- **They differ from those of the plain blow-up in the positions only.** -/
theorem isRepositioned_collarShrink
    (hA : (C.shrinkPatches S D).IsPlaced (D.comap S.base)) :
    IsRepositioned (C.shrinkFamily hA g) (collarShrinkFamily hS g)
      {q | (q.1, g q.2) ∈ blowSpan p C.map C.func S D C.dom}
      (fun q ↦ blowParam p C.map C.func S (q.1, g q.2))
      (fun q ↦ (collarBlowPos p C.map S (q.1, g q.2),
        (blowParam p C.map C.func S (q.1, g q.2)).2)) := by
  have h := isRepositioned_labelled hA hS (C.continuousOn_shrinkTag S D) g
    (φ := blowParam p C.map C.func S) (fun _ ↦ rfl) (ψ := collarBlowPos p C.map S) fun _ ↦ rfl
  rwa [iUnion_dom_shrinkPatches] at h

omit [T2Space R] in
/-- The changes of the points. -/
theorem fibreDeriv_collarShrinkParam {z : Coord (j + 2) × R}
    (hz : S.lift z ∈ scaledDom p C.dom) (v : Coord (j + 2)) :
    fibreDeriv (fun z ↦ (collarBlowPos p C.map S z, (blowParam p C.map C.func S z).2)) z v =
      (collarPosition (S.shift z.2) (S.factor z.2)
        (fibreDeriv (axisBlow p C.map) (z.1, S.base z.2, S.scale z.2) v)
        (fibreDeriv C.map (Pi.single p (z.1 p), S.base z.2) (Pi.single p (v p))).1,
        fibreDeriv (scaledTimes p (fun q ↦ (C.map q).2) C.func) (S.lift z) v) := by
  have h₁ := (isSmoothAlongFibres_collarBlowPos (S := S) C.isAxisPatch
    C.isPatch.smooth).hasFDerivAt (q := z) hz
  have h₂ := ((CobordismGeneral.Generation.isSmoothAlongFibres_blowParam (S := S) C.isAxisPatch
    C.isPatch.smooth).hasFDerivAt (q := z) hz).snd
  refine (DFunLike.congr_fun (h₁.prodMk h₂).fderiv v).trans (Prod.ext ?_ ?_)
  · exact fibreDeriv_collarBlowPos C.isAxisPatch C.isPatch.smooth hz v
  · exact CobordismGeneral.Generation.fibreDeriv_blowParam_snd C.isAxisPatch C.isPatch.smooth hz v

variable {hS g}

omit [T2Space R] in
/-- **The velocity of the collar of a stage.** -/
theorem inclLinear_fibreDeriv_collarShrinkParam (hwall : FoldOnWall σ) {z : Coord (j + 2) × R}
    (hz : S.lift z ∈ scaledDom p C.dom)
    (hq : (axisScale p (S.scale z.2) z.1, S.base z.2) ∈ collarRegion C) :
    inclLinear (j + 2) (blowCoords j C.size + 1)
        (fibreDeriv (fun z ↦ (collarBlowPos p C.map S z, (blowParam p C.map C.func S z).2)) z
          (collarLift C (axisScale p (S.scale z.2) z.1, S.base z.2))) =
      √(S.factor z.2) • collarVec (j + 1) (√(S.factor z.2) *
        headCoord C.size (axisBlow p C.map (z.1, S.base z.2, S.scale z.2)).1) := by
  have hu : (z.1, S.base z.2, S.scale z.2) ∈ CobordismGeneral.Generation.blowDom p C.dom := hz
  have hp := collarLift_self hq
  have hV := fibreDeriv_collarLift hq
  rw [fibreDeriv_collarShrinkParam hz, fibreDeriv_axisBlow_collarLift hu hq, hp, Pi.single_zero,
    map_zero, Prod.fst_zero, BlowStage.lift,
    fibreDeriv_scaledTimes_collarLift hwall hz hq]
  set V := fibreDeriv C.map (axisScale p (S.scale z.2) z.1, S.base z.2)
    (collarLift C (axisScale p (S.scale z.2) z.1, S.base z.2))
  have hhead : headCoord C.size V.1 = 1 := by
    rw [headCoord_eq V.1 V.2]
    simpa [collarVec] using congrArg (fun e : Ambient (j + 2) ↦ e.1 0) hV
  have htail : tailCoords C.size V.1 = 0 := funext fun i ↦ by
    have h := inclLinear_tailCoords (j := j) V.1 V.2 i
    rw [inclLinear_fst, dif_pos i.2] at h
    exact h.trans (by simpa [collarVec] using congrArg (fun e : Ambient (j + 2) ↦ e.1 (i + 1)) hV)
  have hV₂ : V.2 = Pi.single (Fin.last (j + 1))
      (2 * chartHead C (axisScale p (S.scale z.2) z.1, S.base z.2)) := congrArg Prod.snd hV
  have hlow : lowerPart j V.2 = 0 := funext fun r ↦ by
    rw [CobordismGeneral.Generation.lowerPart_apply, hV₂]
    by_cases hr : (r : ℕ) < j
    · have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hr
      simp [hr, hne]
    · simp [hr]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · rcases i with _ | i
    · rw [inclLinear_collarPosition_zero, hhead]
      simp [collarVec]
    · have hzero : blowPosition (S.shift z.2) (tailCoords C.size V.1, V.2)
          (tailCoords C.size (0 : Fin C.size → ℝ)) = 0 := by
        simp [htail, blowPosition, hlow, CobordismLow.DimensionOne.shiftCoords]
      rw [inclLinear_collarPosition_succ, hzero, inclLinear_fst]
      simp [collarVec]
  · funext r
    change Pi.single (M := fun _ ↦ ℝ) (Fin.last (j + 1)) _ r = _
    rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
    · simp only [collarVec, Pi.single_eq_same, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm √(S.factor z.2) 2, ← mul_assoc √(S.factor z.2) √(S.factor z.2),
        Real.mul_self_sqrt (zero_le_one.trans (S.one_le_factor z.2))]
      ring
    · simp [collarVec, hr]

/-- A point of the wall of a stage is over a point of the wall. -/
theorem exists_of_mem_wall (hcol : HasCollar σ) (hwall : FoldOnWall σ)
    {x : (collarShrinkFamily hS g).family.total} (hx : x.1.1.1 0 = 0) :
    ∃ u, (u, g x.1.2) ∈ blowSpan p C.map C.func S D C.dom ∧
      inclLinear (j + 2) (blowCoords j C.size + 1) (collarBlowPos p C.map S (u, g x.1.2),
        (blowParam p C.map C.func S (u, g x.1.2)).2) = x.1.1 ∧
      headCoord C.size (axisBlow p C.map (u, S.base (g x.1.2), S.scale (g x.1.2))).1 = 0 ∧
      (axisScale p (S.scale (g x.1.2)) u, S.base (g x.1.2)) ∈ collarRegion C := by
  obtain ⟨β, u, hu, he⟩ := (hS.mem_total_family_iff g x.1).1 x.2
  have h0 : headCoord C.size (axisBlow p C.map (u, S.base (g x.1.2), S.scale (g x.1.2))).1 = 0 := by
    rw [← he] at hx
    change (inclLinear (j + 2) (blowCoords j C.size + 1) (collarPosition _ _ _ _, _)).1 0 = 0 at hx
    rw [inclLinear_collarPosition_zero] at hx
    exact (mul_eq_zero.1 hx).resolve_left
      (Real.sqrt_pos.2 (zero_lt_one.trans_le (S.one_le_factor _))).ne'
  have hd : (u, S.base (g x.1.2), S.scale (g x.1.2)) ∈
      CobordismGeneral.Generation.blowDom p C.dom := hu.1.1
  refine ⟨u, hu.1, he, h0, mem_collarRegion hcol hd.2 ?_⟩
  rw [chartHead_axisScale hwall hd, h0, mul_zero]

/-- **The stages have a standard collar.** -/
theorem hasCollar_collarShrinkFamily (hcol : HasCollar σ) (hwall : FoldOnWall σ)
    (hA : (C.shrinkPatches S D).IsPlaced (D.comap S.base)) :
    HasCollar (collarShrinkFamily hS g) := by
  have hP := (isRepositioned_collarShrink hS g hA).right
  have hK := C.isPatch.continuousOn_frame
  -- the frame at a point
  have hval : ∀ (x : (collarShrinkFamily hS g).family.total) {u : Coord (j + 2)},
      (u, g x.1.2) ∈ blowSpan p C.map C.func S D C.dom →
      inclLinear (j + 2) (blowCoords j C.size + 1) (collarBlowPos p C.map S (u, g x.1.2),
        (blowParam p C.map C.func S (u, g x.1.2)).2) = x.1.1 → ∀ i,
      (value (collarShrinkFamily hS g) x).1 i = inclLinear (j + 2) (blowCoords j C.size + 1)
        (fibreDeriv (fun z ↦ (collarBlowPos p C.map S z, (blowParam p C.map C.func S z).2))
          (u, g x.1.2) (C.shrinkFrame S (u, g x.1.2) i)) := fun x u hu he i ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.dom_subset_iUnion_colourSet hu.1.2)
    exact congrFun (congrArg Prod.fst (CobordismGeneral.Sites.value_labelled hS
      (C.continuousOn_shrinkTag S D) g x (i := β) ⟨hu, hβ⟩ he)) i
  refine hasCollar_of_tangent hP (fun x hx ↦ ?_) (fun x hx i ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨u, hu, he, -, hq⟩ := exists_of_mem_wall hcol hwall hx
    have hc : Continuous fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
        (axisScale p (S.scale (g q.2)) q.1, S.base (g q.2)) := by
      simp only [CobordismGeneral.Generation.axisScale_apply]
      exact (((continuous_single p).comp ((continuous_apply p).comp continuous_fst)).add
        ((S.scale.continuous.comp (g.continuous.comp continuous_snd)).smul
          ((CobordismGeneral.Generation.axisCross p).continuous.comp continuous_fst))).prodMk
        (S.base.continuous.comp (g.continuous.comp continuous_snd))
    have hxe : inclPoint (blowCoords j C.size + 1) ((collarBlowPos p C.map S (u, g x.1.2),
        (blowParam p C.map C.func S (u, g x.1.2)).2), x.1.2) = x.1 := by
      rw [inclPoint_eq]
      exact Prod.ext he rfl
    have hev := hP.eventually_exists (collarShrinkFamily hS g).family.isBordismFamily_total
      (q₀ := (u, x.1.2)) hu (O' := (fun q ↦ (axisScale p (S.scale (g q.2)) q.1, S.base (g q.2))) ⁻¹'
        collarRegion C) ((isOpen_interior.preimage hc).mem_nhds hq)
    dsimp only at hev
    rw [hxe] at hev
    filter_upwards [hev] with y hy hym
    obtain ⟨⟨v, t⟩, ⟨hvq, hv⟩, rfl⟩ := hy hym
    rw [hP.verticalTangent_eq (q := (v, t)) hv]
    refine ⟨_, ⟨(√(S.factor (g t)))⁻¹ • collarLift C
      (axisScale p (S.scale (g t)) v, S.base (g t)), rfl⟩, ?_⟩
    change inclLinear (j + 2) (blowCoords j C.size + 1) (fibreDeriv (fun z ↦
      (collarBlowPos p C.map S z, (blowParam p C.map C.func S z).2)) (v, g t) _) = _
    rw [map_smul, map_smul, inclLinear_fibreDeriv_collarShrinkParam hwall hv.1 hvq,
      inv_smul_smul₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le (S.one_le_factor _))).ne']
    rw [inclPoint_eq]
    exact congrArg (collarVec (j + 1)) (inclLinear_collarPosition_zero _).symm
  · obtain ⟨u, hu, he, h0, hq⟩ := exists_of_mem_wall hcol hwall hx
    have hd : (u, S.base (g x.1.2), S.scale (g x.1.2)) ∈
        CobordismGeneral.Generation.blowDom p C.dom := hu.1
    set q := (axisScale p (S.scale (g x.1.2)) u, S.base (g x.1.2))
    have hh : chartHead C q = 0 := by rw [chartHead_axisScale hwall hd, h0, mul_zero]
    have hf : headCoord C.size (fibreDeriv C.map q (coordinateFrame σ C.map q i.castSucc)).1 =
        0 := by
      rw [headCoord_eq _ (fibreDeriv C.map q (coordinateFrame σ C.map q i.castSucc)).2]
      refine (congrArg (fun e : Ambient (j + 2) ↦ e.1 0) (C.isPatch.fibreDeriv_frame
        (collarRegion_subset hq) i.castSucc)).trans (hcol.frame_tangent _ ?_ i)
      exact inclPoint_fst_zero.trans hh
    rw [hval x hu he, fibreDeriv_collarShrinkParam hu.1, inclLinear_collarPosition_zero]
    refine mul_eq_zero_of_right _ ?_
    exact (headCoord_fibreDeriv_axisBlow_blowFrame hwall hu.1 hq h0 hK i.castSucc).trans hf
  · obtain ⟨u, hu, he, h0, hq⟩ := exists_of_mem_wall hcol hwall hx
    have hd : (u, S.base (g x.1.2), S.scale (g x.1.2)) ∈
        CobordismGeneral.Generation.blowDom p C.dom := hu.1
    set q := (axisScale p (S.scale (g x.1.2)) u, S.base (g x.1.2))
    have hh : chartHead C q = 0 := by rw [chartHead_axisScale hwall hd, h0, mul_zero]
    obtain ⟨κ, hκ, hn⟩ := hcol.frame_normal ⟨_, (C.isPatch.mem_inter (collarRegion_subset hq)).2⟩
      (inclPoint_fst_zero.trans hh)
    have hlast : coordinateFrame σ C.map q (Fin.last (j + 1)) = κ • collarLift C q := by
      refine C.isPatch.injective_fibreDeriv q (collarRegion_subset hq)
        (LeftInverse.injective projLinear_inclLinear ?_)
      rw [map_smul, map_smul, fibreDeriv_collarLift hq, hh,
        C.isPatch.fibreDeriv_frame (collarRegion_subset hq), hn]
      simp [collarVec, ← Pi.single_smul']
    have hframe : C.shrinkFrame S (u, g x.1.2) (Fin.last (j + 1)) = κ • collarLift C q := by
      simp only [BirthChart.shrinkFrame, CobordismGeneral.Generation.blowFrame]
      rw [hlast]
      simp [collarLift_self hq]
    refine ⟨κ * √(S.factor (g x.1.2)),
      mul_pos hκ (Real.sqrt_pos.2 (zero_lt_one.trans_le (S.one_le_factor _))), ?_⟩
    rw [hval x hu he, hframe, map_smul, map_smul,
      inclLinear_fibreDeriv_collarShrinkParam hwall hu.1 hq, h0, mul_zero, smul_smul]
    simp [collarVec, ← Pi.single_smul']

variable (hA : (C.shrinkPatches S D).IsPlaced (D.comap S.base))
  (hQ : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
    (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
      (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) → Q J → Q J')
  (hstar : CobordismLow.Sites.IsStarFold (CobordismGeneral.Generation.lastTwoGrid D) C.profile
    fun s ↦ {X | X ∈ C.foldSet s ∧ (C.map (axisLine p (X, s), s)).2 ∈ D.span s})
include hA hQ hstar

/-- **Their folds stay on the wall.** -/
theorem foldOnWall_collarShrinkFamily : FoldOnWall (collarShrinkFamily hS g) := by
  refine (foldOnWall_iff ((isRepositioned_collarShrink hS g hA).birthChart
    (C.shrinkChart hA g hQ hstar))).2 fun s X hX ↦ ?_
  have hD : axisBlow p C.map (axisLine p (X, s), S.base (g s), S.scale (g s)) = 0 := by
    rcases eq_or_ne (S.scale (g s)) 0 with h | h
    · rw [h]
      simp [axisLine]
    · rw [CobordismGeneral.Generation.axisBlow_of_ne p h]
      simp [axisLine]
  simp only [BirthChart.axisPoint, IsRepositioned.birthChart, inclPoint_eq, collarBlowPos]
  rw [inclLinear_collarPosition_zero, hD]
  simp

end CobordismProgram.Transfer
