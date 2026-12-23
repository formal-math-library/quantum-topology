/-
The folded ribbons of the window of a cap.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapColumns
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.FoldReading

/-!
# The ribbons in the window of a cap

In the window of a cap a ribbon of the slice framed by the vertical is folded to the ribbon of the
window in the tube, framed by the core, and a column to the column of the picture.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.CircleColumn.isFoldedRibbon_window`: a ribbon of the slice.
* `DefectTQFT.FRS.CircleColumn.isFoldedRibbon_column`: a column.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Real
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open Net (Plane)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The velocity of a curve read in coordinates. -/
theorem curveVelocity_of_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : E → X.carrier × ℝ} {c : ℝ → E} {d : E} {s : ℝ} {f₀ : ℝ → X.carrier × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hΨ : MDifferentiableAt 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (c s))
    (hc : HasDerivAt c d s) (heq : f₀ =ᶠ[𝓝[Icc 0 1] s] Ψ ∘ c) :
    curveVelocity f₀ s = mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (c s) d := by
  rw [curveVelocity, heq.mfderivWithin_eq (heq.self_of_nhdsWithin hs),
    ((hΨ.hasMFDerivAt.comp s hc.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt).mfderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt]
  show mfderiv 𝓘(ℝ, E) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (c s)
    (ContinuousLinearMap.toSpanSingleton ℝ d (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

omit [RightRigidCategory C] in
/-- The product of a map to the sheet with the relative level. -/
theorem mdifferentiableAt_relative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → X.carrier} {x : E × ℝ} (hΦ : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ 2) Φ x.1)
    (hpos : 0 < D.height (Φ x.1)) :
    MDifferentiableAt 𝓘(ℝ, E × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun q : E × ℝ => (Φ q.1, q.2 * √(D.height (Φ q.1)))) x := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E × ℝ) (𝓡∂ 2) (fun q : E × ℝ => Φ q.1) x :=
    hΦ.comp x differentiableAt_fst.mdifferentiableAt
  have h2 : DifferentiableAt ℝ (fun q : E × ℝ => D.height (Φ q.1)) x :=
    (((D.isBoundaryDefining.contMDiff _).mdifferentiableAt (by simp)).comp x
      h1).differentiableAt
  exact h1.prodMk (differentiableAt_snd.mul (h2.sqrt hpos.ne')).mdifferentiableAt

omit [RightRigidCategory C] in
/-- The unit vertical is the image of the axis of the relative level. -/
theorem mfderiv_relative_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → X.carrier} {x : E × ℝ} (hΦ : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ 2) Φ x.1)
    (hpos : 0 < D.height (Φ x.1)) :
    (mfderiv 𝓘(ℝ, E × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun q : E × ℝ => (Φ q.1, q.2 * √(D.height (Φ q.1)))) x
        ((0 : E), (√(D.height (Φ x.1)))⁻¹) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1) := by
  set c : ℝ → E × ℝ := fun t => (x.1, x.2 + t * (√(D.height (Φ x.1)))⁻¹)
  have hc : HasDerivAt c ((0 : E), (√(D.height (Φ x.1)))⁻¹) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const (√(D.height (Φ x.1)))⁻¹).const_add x.2)
    simpa [c] using h
  have hc0 : c 0 = x := by simp [c]
  have hd := (mdifferentiableAt_relative (D := D) hΦ hpos).hasMFDerivAt
  rw [← hc0] at hd
  have h1 := hd.comp 0 hc.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      ((fun q : E × ℝ => (Φ q.1, q.2 * √(D.height (Φ q.1)))) ∘ c) 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) := by
    have h3 : HasDerivAt (fun t => (x.2 + t * (√(D.height (Φ x.1)))⁻¹) * √(D.height (Φ x.1)))
        (1 : ℝ) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const (√(D.height (Φ x.1)))⁻¹).const_add
        x.2).mul_const (√(D.height (Φ x.1)))
      rwa [one_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne'] at h
    have h4 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (Φ x.1) (0 : ℝ)).prodMk
      h3.hasFDerivAt.hasMFDerivAt
    rw [show ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ from
      ContinuousLinearMap.ext fun t => by simp] at h4
    exact h4
  have h5 := congrArg (fun L => L (1 : ℝ)) (h1.mfderiv.symm.trans h2.mfderiv)
  rw [hc0] at h5
  refine Eq.trans ?_ h5
  show _ = mfderiv 𝓘(ℝ, E × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) _ x
    (ContinuousLinearMap.toSpanSingleton ℝ ((0 : E), (√(D.height (Φ x.1)))⁻¹) (1 : ℝ))
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- The coordinates of the new tube over the window of the cap `b` and a relative level. -/
def capTubeCoord (b : Bool) (l : ℝ) (q : Plane × ℝ) : ℝ × ℝ × ℝ :=
  windowPlace b (l / 16) 0 q.1 + (-side b * (π / 2 * q.2), 0, 0)

theorem differentiable_capTubeCoord (b : Bool) (l : ℝ) :
    Differentiable ℝ (capTubeCoord b l) := by
  have h : ∀ m : Fin 2, Differentiable ℝ fun q : Plane × ℝ => q.1 m := fun m =>
    ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiable).comp differentiable_fst
  have h0 := h 0
  have h1 := h 1
  unfold capTubeCoord windowPlace
  fun_prop

theorem fieldTubeCoord_eq (b : Bool) (l : ℝ) :
    fieldTubeCoord b l = fun x => capTubeCoord b l (CapPiece.fieldMap x.1, x.2) :=
  rfl

theorem differentiable_fieldTubeCoord (b : Bool) (l : ℝ) :
    Differentiable ℝ (fieldTubeCoord b l) := by
  have hF : ContDiff ℝ ∞ CapPiece.fieldMap := by
    rw [show CapPiece.fieldMap = CapPiece.fieldPlane ∘ BulkPiece.toPlane from
      funext fun q => (CapPiece.fieldPlane_toPlane q).symm]
    exact CapPiece.contDiff_fieldPlane.comp (contDiff_affineSquare _ _ _)
  rw [fieldTubeCoord_eq]
  exact (differentiable_capTubeCoord b l).comp
    (((hF.differentiable (by simp)).comp differentiable_fst).prodMk differentiable_snd)

variable (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
  (he' : D'.IsConnectingManifold W' eY) {b : Bool} {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 32)

include hl hl' in
omit [RightRigidCategory C] in
/-- The window lies in the middle of the cap. -/
theorem sq_mul_le_of_mem_box {x : Plane} (hx : x ∈ CapPiece.box) :
    l ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ 3 / 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  calc l ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ (1 / 32) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by gcongr
    _ ≤ 3 / 4 := by nlinarith

include he' in
omit [RightRigidCategory C] in
/-- A level read in the filling is between the ends. -/
theorem level_mem_Icc {Φ : Y.sheet.carrier} {u : ℝ} {z : W'.carrier}
    (hpos : 0 < D'.height Φ) (hz : eY z = (Φ, u * √(D'.height Φ))) : u ∈ Icc (-1 : ℝ) 1 := by
  have h : (eY z).2 ^ 2 ≤ D'.height (eY z).1 :=
    (he'.range_eq ▸ mem_range_self z : eY z ∈ {a : Y.sheet.carrier × ℝ | a.2 ^ 2 ≤ D'.height a.1})
  rw [hz, mul_pow, Real.sq_sqrt hpos.le] at h
  rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos

include hf he hτ he' hl hl'

omit [RightRigidCategory C] in
/-- **The window of a cap is folded as its place in the tube.** -/
theorem isFoldedAs_window {x : Plane} (hx : x ∈ CapPiece.box) (u : ℝ) :
    IsFoldedAs eX S eY (fun q : Plane × ℝ => (Y.capFrame l b q.1,
      q.2 * √(D'.height (Y.capFrame l b q.1)))) (capTubeCoord b l) (x, u) := by
  have hpos : ∀ y ∈ CapPiece.box, 0 < D'.height (Y.capFrame l b y) := fun y hy =>
    D'.height_pos (Y.capFrame_mem_interior hf.width.1 hl hl' hy)
  refine ⟨mdifferentiableAt_relative ((Y.isLocalDiffeomorphAt_capFrame hf.width.1 hl hl' b
    hx).mdifferentiableAt (by simp)) (hpos x hx), differentiable_capTubeCoord b l _, ?_⟩
  filter_upwards [((CapPiece.isOpen_box.prod isOpen_univ).mem_nhds
    (⟨hx, mem_univ _⟩ : (x, u) ∈ CapPiece.box ×ˢ univ))] with q hq z hz
  rw [foldGlue_capFrame hf he hτ (b := b) (u := q.2) (sq_mul_le_of_mem_box hl hl' hq.1)
    (level_mem_Icc he' (hpos _ hq.1) hz) hz]
  refine congrArg S.newTube (Prod.ext ?_ ?_)
  · refine congrArg Circle.exp ?_
    cases b <;> simp [capTubeCoord, windowPlace, capAngle, side] <;> ring
  · refine Complex.ext ?_ ?_ <;> simp [capTubeCoord, windowPlace] <;> ring

omit [RightRigidCategory C] in
/-- **The coordinates of a field are folded as the column coordinates.** -/
theorem isFoldedAs_field {x : (ℝ × ℝ) × ℝ} (hx : CapPiece.fieldMap x.1 ∈ CapPiece.box) :
    IsFoldedAs eX S eY (levelPlace D'.height (Y.capFrame l b ∘ CapPiece.fieldMap))
      (fieldTubeCoord b l) x := by
  have hF : ContDiff ℝ ∞ CapPiece.fieldMap := by
    rw [show CapPiece.fieldMap = CapPiece.fieldPlane ∘ BulkPiece.toPlane from
      funext fun q => (CapPiece.fieldPlane_toPlane q).symm]
    exact CapPiece.contDiff_fieldPlane.comp (contDiff_affineSquare _ _ _)
  have hpos : ∀ y ∈ CapPiece.box, 0 < D'.height (Y.capFrame l b y) := fun y hy =>
    D'.height_pos (Y.capFrame_mem_interior hf.width.1 hl hl' hy)
  refine ⟨mdifferentiableAt_relative (((Y.isLocalDiffeomorphAt_capFrame hf.width.1 hl hl' b
    hx).mdifferentiableAt (by simp)).comp x.1 (hF.differentiable (by simp) _).mdifferentiableAt)
      (hpos _ hx), differentiable_fieldTubeCoord b l x, ?_⟩
  filter_upwards [((hF.continuous.comp continuous_fst).continuousAt (x := x)).preimage_mem_nhds
    (CapPiece.isOpen_box.mem_nhds hx)] with q hq z hz
  exact foldGlue_levelPlace hf he hτ hl hl' hq (level_mem_Icc he' (hpos _ hq) hz) hz

omit [RightRigidCategory C] in
/-- **A ribbon of the slice in a window**, along a curve `c` run through as `T`. -/
theorem isFoldedRibbon_window {f₀ : ℝ → Y.sheet.carrier × ℝ} {c c' : ℝ → Plane} {s t κ σ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : c' t ∈ CapPiece.box) {v : Plane} (hcv : HasDerivAt c' v t)
    (hcd : HasDerivAt c ((κ * σ) • v) s) (hst : c s = c' t) (hκ : 0 < κ) (hσ : σ ≠ 0)
    (heq : f₀ =ᶠ[𝓝[Icc 0 1] s] fun u => (Y.capFrame l b (c u), (0 : ℝ))) :
    IsFoldedRibbon eX S eY f₀ (fun _ => (0, 1)) s
      (fun u => windowPlace b (l / 16) 0 (c' u)) (fun _ => windowFraming b) σ t := by
  have hF := isFoldedAs_window (S := S) (b := b) hf he hτ he' hl hl' hc 0
  have hpos : 0 < D'.height (Y.capFrame l b (c' t)) :=
    D'.height_pos (Y.capFrame_mem_interior hf.width.1 hl hl' hc)
  set γ : ℝ → Plane × ℝ := fun u => (c u, 0)
  have hγs : γ s = (c' t, 0) := by simp [γ, hst]
  have hγ : HasDerivAt γ (((κ * σ) • v, 0) : Plane × ℝ) s := hcd.prodMk (hasDerivAt_const s 0)
  set Ψ : Plane × ℝ → Y.sheet.carrier × ℝ :=
    fun q => (Y.capFrame l b q.1, q.2 * √(D'.height (Y.capFrame l b q.1)))
  have hfs : f₀ s = Ψ (c' t, 0) := by
    rw [heq.self_of_nhdsWithin hs]
    simp [Ψ, hst]
  refine ⟨Plane × ℝ, inferInstance, inferInstance, Ψ, capTubeCoord b l, (c' t, 0),
    ((κ * σ) • v, 0), (0, (√(D'.height (Y.capFrame l b (c' t))))⁻¹), κ,
    π / 2 * (√(D'.height (Y.capFrame l b (c' t))))⁻¹, 0, hF, ?_, hfs, ?_, ?_, ?_, hκ,
    by positivity, hσ, ?_, ?_⟩
  · rw [hfs]
    simpa [Ψ] using hpos
  · rw [← hγs]
    refine curveVelocity_of_coordinates hs (by rw [hγs]; exact hF.1) hγ (heq.trans ?_)
    exact Eventually.of_forall fun u => Prod.ext rfl (zero_mul _).symm
  · exact (mfderiv_relative_vertical ((Y.isLocalDiffeomorphAt_capFrame hf.width.1 hl hl' b
      hc).mdifferentiableAt (by simp)) hpos).symm
  · simp [capTubeCoord]
  · have h1 : HasDerivAt (fun u => windowPlace b (l / 16) 0 (c' u))
        (fderiv ℝ (capTubeCoord b l) (c' t, 0) (v, 0)) t := by
      have e : (fun u => windowPlace b (l / 16) 0 (c' u)) = capTubeCoord b l ∘ fun u => (c' u, 0) :=
        funext fun u => by simp [capTubeCoord]
      rw [e]
      exact (differentiable_capTubeCoord b l _).hasFDerivAt.comp_hasDerivAt t
        (hcv.prodMk (hasDerivAt_const t 0))
    rw [h1.deriv, ← map_smul, Prod.smul_mk, smul_zero]
  · set c₀ := (√(D'.height (Y.capFrame l b (c' t))))⁻¹
    have h1 : HasDerivAt (fun u : ℝ => capTubeCoord b l (c' t, u * c₀))
        ((π / 2 * c₀) • windowFraming b) 0 := by
      have e : (fun u : ℝ => capTubeCoord b l (c' t, u * c₀)) = fun u =>
          windowPlace b (l / 16) 0 (c' t) + u • ((π / 2 * c₀) • windowFraming b) :=
        funext fun u => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [capTubeCoord, windowFraming] <;> ring
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((π / 2 * c₀) • windowFraming b)).const_add
        (windowPlace b (l / 16) 0 (c' t))
    have h2 := (differentiable_capTubeCoord b l (c' t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (c' t)).prodMk ((hasDerivAt_id (0 : ℝ)).mul_const c₀))
      (by simp)
    rw [zero_smul, add_zero, h1.unique h2, one_mul]

omit [RightRigidCategory C] in
/-- **A column is folded as the column of the picture.** -/
theorem isFoldedRibbon_column {above : Bool} {s₀ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : CapPiece.fieldMap (columnLevel above s₀ s).1 ∈ CapPiece.box)
    (hslot : CapPiece.fieldMap ((if above then 1 else 3), 1) ∈ CapPiece.box) (hs1 : 0 < s) :
    IsFoldedRibbon eX S eY (columnLift D'.height (Y.capFrame l b ∘ CapPiece.fieldMap) above s₀)
      (columnLiftFraming D'.height (Y.capFrame l b ∘ CapPiece.fieldMap) l above s₀) s
      (columnStrand b above l s₀) (columnFraming b above s₀) 1 s := by
  have hF := isFoldedAs_field (S := S) (b := b) hf he hτ he' hl hl' hx
  set Ψ := levelPlace D'.height (Y.capFrame l b ∘ CapPiece.fieldMap)
  set m := liftScale D'.height (Y.capFrame l b ∘ CapPiece.fieldMap) above
  have hm : 0 < m := by
    have := Real.sqrt_pos.2 (D'.height_pos (Y.capFrame_mem_interior hf.width.1 hl hl' (b := b)
      hslot))
    exact div_pos pi_pos (mul_pos two_pos this)
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (columnLevel above s₀) d s := by
    have h := (contDiff_columnReach s₀).differentiable (by simp) s
    have : DifferentiableAt ℝ (columnLevel above s₀) s := by
      unfold columnLevel
      fun_prop
    exact ⟨_, this.hasDerivAt⟩
  have hpos : 0 < D'.height (Y.capFrame l b (CapPiece.fieldMap (columnLevel above s₀ s).1)) :=
    D'.height_pos (Y.capFrame_mem_interior hf.width.1 hl hl' hx)
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, inferInstance, Ψ, fieldTubeCoord b l,
    columnLevel above s₀ s, d, m • columnLevelTurn above l s₀ s, 1, m, 0, hF, ?_, rfl,
    curveVelocity_of_coordinates hs hF.1 hd EventuallyEq.rfl, rfl,
    fieldTubeCoord_columnLevel b above l s₀ s, one_pos, hm, one_ne_zero, ?_, ?_⟩
  · show ((side above * (1 - s) ^ 2) * √(D'.height (Y.capFrame l b (CapPiece.fieldMap
      (columnLevel above s₀ s).1)))) ^ 2 < _
    rw [mul_pow, Real.sq_sqrt hpos.le]
    refine mul_lt_of_lt_one_left hpos ((sq_lt_one_iff_abs_lt_one _).2 ?_)
    rw [CircleFold.abs_side_mul', abs_of_nonneg (sq_nonneg _)]
    nlinarith [hs.2]
  · rw [one_mul, one_smul,
      show columnStrand b above l s₀ = fieldTubeCoord b l ∘ columnLevel above s₀ from
        funext fun u => (fieldTubeCoord_columnLevel b above l s₀ u).symm,
      (hF.2.1.hasFDerivAt.comp_hasDerivAt s hd).deriv]
  · rw [map_smul, fderiv_fieldTubeCoord_turn b above hl.ne' s₀ s, zero_smul, add_zero]

end DefectTQFT.FRS.CircleColumn

end
