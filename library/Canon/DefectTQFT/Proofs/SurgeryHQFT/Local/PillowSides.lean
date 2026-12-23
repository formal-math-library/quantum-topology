/-
The pillow ball and its mirror image.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowArcs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowRegular

/-!
# The pillow on either side

Mirrored in the plane of the pillow, the two systems have all signs reversed and the cell above
the plane is still the positive one.  The column is mirrored along with them: over the cube its
chart stays the same.

## Main definitions

* `DefectTQFT.Pillow.spaceOn`, `DefectTQFT.Pillow.onBall`: the ball and the systems, mirrored
  or not.
* `DefectTQFT.Pillow.chartOn`: the column.
-/

open Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology
open LatticeConjectures.Skein (IsSpaceChart IsPositiveMap)

noncomputable section

namespace DefectTQFT.Pillow

open Flatten TetraSystem
open DualModel hiding height

/-! ### Mirroring space -/

theorem onSide_onSide (up : Bool) (q : ℝ × ℝ × ℝ) : onSide up (onSide up q) = q := by
  cases up <;> simp [onSide]

theorem onSide_xor (up σ : Bool) (q : ℝ × ℝ × ℝ) :
    onSide (!σ) (onSide up q) = onSide (xor σ up) q := by
  cases up <;> cases σ <;> simp [onSide]

/-- Space mirrored in the plane, or not. -/
def mirrorEquiv (σ : Bool) : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ where
  toFun := onSide (!σ)
  invFun := onSide (!σ)
  left_inv := onSide_onSide _
  right_inv := onSide_onSide _
  continuous_toFun := (onSide (!σ)).continuous
  continuous_invFun := (onSide (!σ)).continuous

/-- The ball, mirrored or not. -/
def spaceOn (σ : Bool) : Set (ℝ × ℝ × ℝ) :=
  mirrorEquiv σ '' space

theorem isCompact_spaceOn (σ : Bool) : IsCompact (spaceOn σ) :=
  isCompact_space.image (mirrorEquiv σ).continuous

theorem frontier_spaceOn (σ : Bool) : frontier (spaceOn σ) = mirrorEquiv σ '' frontier space :=
  ((mirrorEquiv σ).image_frontier space).symm

theorem interior_spaceOn (σ : Bool) : interior (spaceOn σ) = mirrorEquiv σ '' interior space :=
  ((mirrorEquiv σ).image_interior space).symm

/-- A system in the ball, mirrored or not. -/
def onBall (σ : Bool) (T : TetraSystem space (Subtype.val ⁻¹' frontier space)) :
    TetraSystem (spaceOn σ) (Subtype.val ⁻¹' frontier (spaceOn σ)) where
  card := T.card
  cell t := ⟨fun y => ⟨mirrorEquiv σ (T.cell t y), mem_image_of_mem _ (T.cell t y).2⟩,
    Continuous.subtype_mk
      ((mirrorEquiv σ).continuous.comp (continuous_subtype_val.comp (T.cell t).continuous)) _⟩
  positive t := xor σ (T.positive t)
  mate := T.mate
  mate_symm := T.mate_symm
  mate_ne := T.mate_ne
  cell_face a b h q :=
    Subtype.ext (congrArg (fun x : space => mirrorEquiv σ x) (T.cell_face a b h q))
  direction a b h := by
    have := T.direction a b h
    cases σ <;> revert this <;> cases T.positive a.1 <;> cases T.positive b.1 <;>
      cases DualModel.isUpper a.2 <;> cases DualModel.isUpper b.2 <;> simp
  cell_injective t t' y y' hy e :=
    T.cell_injective t t' y y' hy
      (Subtype.ext ((mirrorEquiv σ).injective (congrArg Subtype.val e)))
  cell_surjective x := by
    obtain ⟨-, x₀, hx₀, rfl⟩ := x
    obtain ⟨t, y, hy⟩ := T.cell_surjective ⟨x₀, hx₀⟩
    exact ⟨t, y, Subtype.ext (congrArg (fun x : space => mirrorEquiv σ x) hy)⟩
  mem_boundary t y hy := by
    rw [← T.mem_boundary t y hy]
    show mirrorEquiv σ _ ∈ frontier (spaceOn σ) ↔ _
    rw [frontier_spaceOn]
    exact (mirrorEquiv σ).injective.mem_set_image

theorem outgoing_onBall (σ : Bool) (T : TetraSystem space (Subtype.val ⁻¹' frontier space))
    (a : Fin T.card × Fin 4) : (onBall σ T).outgoing a = xor σ (T.outgoing a) := by
  show (xor σ (T.positive a.1) == DualModel.isUpper a.2) =
    xor σ (T.positive a.1 == DualModel.isUpper a.2)
  cases σ <;> cases T.positive a.1 <;> cases DualModel.isUpper a.2 <;> rfl

theorem spaceChart_onBall (σ : Bool) (T : TetraSystem space (Subtype.val ⁻¹' frontier space))
    (t : Fin T.card) : (onBall σ T).spaceChart t = onSide (!σ) ∘ T.spaceChart t := by
  funext p
  simp only [spaceChart, chart, Function.comp_apply]
  split_ifs <;> rfl

theorem spaceSew_onBall (σ : Bool) (T : TetraSystem space (Subtype.val ⁻¹' frontier space))
    (a b : Fin T.card × Fin 4) : (onBall σ T).spaceSew a b = onSide (!σ) ∘ T.spaceSew a b := by
  funext w
  simp only [spaceSew, sew, Function.comp_apply]
  split_ifs
  · exact congrFun (spaceChart_onBall σ T a.1) _
  · exact congrFun (spaceChart_onBall σ T b.1) _

theorem det3_onSide (σ : Bool) (u v w : ℝ × ℝ × ℝ) :
    det3 (onSide (!σ) u) (onSide (!σ) v) (onSide (!σ) w) = (if σ then -1 else 1) * det3 u v w := by
  cases σ <;> simp [onSide, det3]
  ring

theorem fderiv_onSide_comp {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (up : Bool) {p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (onSide up ∘ f) p v = onSide up (fderiv ℝ f p v) := by
  rw [((onSide up).hasFDerivAt.comp p hf.hasFDerivAt).fderiv]
  rfl

theorem isInnerRegular_onBall (σ : Bool) {T : TetraSystem space (Subtype.val ⁻¹' frontier space)}
    (h : T.IsInnerRegular) : (onBall σ T).IsInnerRegular where
  smooth_chart t p hp := by
    erw [spaceChart_onBall σ T t]
    exact (h.smooth_chart t p hp).mono fun q hq => (onSide (!σ)).contDiff.contDiffAt.comp q hq
  det_chart t p hp := by
    have hd := (h.smooth_chart t p hp).self_of_nhds.differentiableAt (by simp)
    erw [spaceChart_onBall σ T t, fderiv_onSide_comp _ hd, fderiv_onSide_comp _ hd,
      fderiv_onSide_comp _ hd, det3_onSide]
    have := h.det_chart t p hp
    show 0 < (if xor σ (T.positive t) then (1 : ℝ) else -1) * _
    cases σ <;> cases hpos : T.positive t <;> simp [hpos] at this ⊢ <;> linarith
  smooth_sew a b hab := by
    erw [spaceSew_onBall σ T a b]
    exact (h.smooth_sew a b hab).mono fun q hq => (onSide (!σ)).contDiff.contDiffAt.comp q hq
  det_sew a b hab := by
    have hd := (h.smooth_sew a b hab).self_of_nhds.differentiableAt (by simp)
    erw [spaceSew_onBall σ T a b, fderiv_onSide_comp _ hd, fderiv_onSide_comp _ hd,
      fderiv_onSide_comp _ hd, det3_onSide]
    exact mul_ne_zero (by cases σ <;> norm_num) (h.det_sew a b hab)

/-! ### The column -/

/-- The chart of the column, mirrored or not. -/
def chartOn (σ : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  onSide (!σ) (columnChart (if σ then flipCube p else p))

theorem contDiff_chartOn (σ : Bool) : ContDiff ℝ ∞ (chartOn σ) := by
  cases σ
  · exact (onSide true).contDiff.comp contDiff_columnChart
  · exact (onSide false).contDiff.comp (contDiff_columnChart.comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.sub contDiff_snd.snd))))

theorem fderiv_chartOn (σ : Bool) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (chartOn σ) p v =
      onSide (!σ) (fderiv ℝ columnChart (if σ then flipCube p else p) (onSide (!σ) v)) := by
  have hc : ∀ q, HasFDerivAt columnChart (fderiv ℝ columnChart q) q := fun q =>
    (contDiff_columnChart.differentiable (by simp) q).hasFDerivAt
  cases σ
  · rw [show chartOn false = onSide true ∘ columnChart from rfl,
      ((onSide true).hasFDerivAt.comp p (hc p)).fderiv]
    rfl
  · rw [show chartOn true = onSide false ∘ columnChart ∘ flipCube from rfl,
      ((onSide false).hasFDerivAt.comp p ((hc _).comp p (hasFDerivAt_flipCube p))).fderiv]
    rfl

theorem isSpaceChart_chartOn (σ : Bool) :
    IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (chartOn σ) columnDomain :=
  IsPositiveMap.isSpaceChart ⟨(contDiff_chartOn σ).contDiffOn, fun p _ q _ e => by
      have e' := injective_columnChart ((mirrorEquiv σ).injective e)
      cases σ
      · exact e'
      · simpa [flipCube, Prod.ext_iff] using e',
    fun p _ => by
      rw [fderiv_chartOn, fderiv_chartOn, fderiv_chartOn, det3_onSide]
      have h := det_columnChart (if σ then flipCube p else p)
      cases σ
      · simpa [onSide] using h
      · have hz : negHeight (0, 0, 1) = -((0, 0, 1) : ℝ × ℝ × ℝ) := by simp
        simp only [onSide, Bool.not_true, Bool.false_eq_true, if_false, if_true, hz, map_neg] at h ⊢
        simp [det3] at h ⊢
        linarith⟩ (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))

theorem mapsTo_chartOn (σ : Bool) : MapsTo (chartOn σ) columnDomain (interior (spaceOn σ)) := by
  intro p hp
  rw [interior_spaceOn]
  refine mem_image_of_mem _ (mapsTo_columnChart ?_)
  cases σ
  · exact hp
  · obtain ⟨hx, hy, ht, ht'⟩ := hp
    exact ⟨hx, hy, show -5 / 4 < 1 - p.2.2 by linarith, show 1 - p.2.2 < 9 / 4 by linarith⟩

/-- The point over the plane with the flattened height made thin. -/
def thinning : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (thin • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

@[simp] theorem thinning_apply (q : ℝ × ℝ × ℝ) : thinning q = (q.1, q.2.1, thin * q.2.2) :=
  rfl

theorem onSide_thinning (up : Bool) (q : ℝ × ℝ × ℝ) :
    onSide up (thinning q) = thinning (onSide up q) := by
  cases up <;> simp [onSide]

theorem flip_readBack (σ : Bool) (q : ℝ × ℝ × ℝ) :
    (if σ then flipCube (readBack q) else readBack q) = readBack (onSide (!σ) q) := by
  cases σ
  · rfl
  · exact (readBack_negHeight q).symm

/-- **Over the cube the chart does not depend on the side.** -/
theorem chartOn_readBack (σ : Bool) {q : ℝ × ℝ × ℝ} (hq : |q.2.2| ≤ cubeLevel) :
    chartOn σ (readBack q) = thinning q ∧
      ∀ v, fderiv ℝ (chartOn σ) (readBack q) (fderiv ℝ readBack q v) = thinning v := by
  have hle : (onSide (!σ) q).2.2 ≤ cubeLevel := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hq
    cases σ <;> simp [onSide] <;> linarith
  constructor
  · rw [chartOn, flip_readBack, columnChart_readBack hle]
    exact (congrArg _ rfl).trans ((onSide_thinning _ _).trans
      (congrArg thinning (onSide_onSide _ q)))
  · intro v
    rw [fderiv_chartOn, flip_readBack, ← fderiv_readBack_onSide,
      fderiv_columnChart_readBack hle]
    exact (onSide_thinning _ _).trans (congrArg thinning (onSide_onSide _ v))

end DefectTQFT.Pillow

end
