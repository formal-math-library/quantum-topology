/-
The coordinates of the region over a frame.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLegs
import Canon.DefectTQFT.Proofs.FRS.Cube.Disc
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.CubeModel
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame

/-!
# The region over a frame in coordinates

Over a frame the region `t² < h` is the product of the frame and the line: the point `(η, q)`
stands over `F q` at the height `√h · Λ η / √(1 + Λ² η²)`.  These coordinates are smooth and
keep the orientation.

## Main definitions

* `DefectTQFT.FRS.BulkFrame.chart`: the frame as a column chart.
* `DefectTQFT.FRS.BulkFrame.liftMap`, `DefectTQFT.FRS.BulkFrame.liftCoord`: the coordinates.
* `DefectTQFT.FRS.BulkFrame.cubeChart`: the cube over the columns in `X × ℝ`.

## Main results

* `DefectTQFT.FRS.BulkFrame.preservesAt_liftMap`: the coordinates keep the orientation.
-/

open CategoryTheory Set DGGPR
open RibbonGraphB (spaceOrientation spaceCoord)
open DGGPR.Spanning (column squash unsquash)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X}

/-- A disc in the frame's rectangle. -/
theorem square_subset_frameRect : Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ⊆ frameRect :=
  prod_mono (fun _ h => ⟨h.1.le, by linarith [h.2]⟩) fun _ h => ⟨by linarith [h.1], h.2.le⟩

namespace BulkFrame

variable (F : BulkFrame X b)

/-- A frame is in particular a column chart. -/
def chart : ColumnChart X where
  toFun := F
  dom := F.dom
  isOpen_dom := F.isOpen_dom
  rect_subset := (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num))).trans F.rect_subset
  contMDiffOn := F.contMDiffOn
  injOn := F.injOn
  mapsTo_interior := F.mapsTo_interior
  positive := F.positive

/-- The height in the region over a point of the coordinates. -/
def liftHeight (h : X.carrier → ℝ) (Λ : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (h (F u.2)) * squash (Λ * u.1)

/-- The point of the region with given coordinates. -/
def liftMap (h : X.carrier → ℝ) (Λ : ℝ) (u : ℝ × ℝ × ℝ) : X.carrier × ℝ :=
  (F u.2, F.liftHeight h Λ u)

/-- The coordinates of a point of the region. -/
def liftCoord (h : X.carrier → ℝ) (Λ : ℝ) (p : X.carrier × ℝ) : ℝ × ℝ × ℝ :=
  (unsquash (p.2 / Real.sqrt (h p.1)) / Λ, F.chart.inv p.1)

/-- The cube over the columns, turned by the angle `κ`. -/
def cubeChart (h : X.carrier → ℝ) (Λ κ : ℝ) : ℝ × ℝ × ℝ → X.carrier × ℝ :=
  F.liftMap h Λ ∘ cubeMap κ

omit [RightRigidCategory C] in
theorem height_pos (D : Double X) {q : ℝ × ℝ} (hq : q ∈ F.dom) : 0 < D.height (F q) := by
  refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e0 => ?_
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (F.mapsTo_interior hq)
    ((D.isBoundaryDefining.eq_zero_iff _).1 e0.symm)

variable {Λ : ℝ}

omit [RightRigidCategory C] in
theorem sq_liftHeight_lt (D : Double X) (Λ : ℝ) {u : ℝ × ℝ × ℝ} (hu : u.2 ∈ F.dom) :
    F.liftHeight D.height Λ u ^ 2 < D.height (F u.2) := by
  have h0 := F.height_pos D hu
  rw [liftHeight, mul_pow, Real.sq_sqrt h0.le]
  exact mul_lt_of_lt_one_right h0
    ((sq_lt_one_iff_abs_lt_one _).2 (DGGPR.Spanning.abs_squash_lt _))

omit [RightRigidCategory C] in
theorem injOn_liftMap (D : Double X) (hΛ : Λ ≠ 0) :
    InjOn (F.liftMap D.height Λ) {u | u.2 ∈ F.dom} := by
  intro u hu v hv e
  have e1 : u.2 = v.2 := F.injOn hu hv (congrArg Prod.fst e)
  have e2 : Real.sqrt (D.height (F u.2)) * squash (Λ * u.1) =
      Real.sqrt (D.height (F v.2)) * squash (Λ * v.1) := congrArg Prod.snd e
  rw [← e1] at e2
  have := DGGPR.Spanning.strictMono_squash.injective
    (mul_left_cancel₀ (Real.sqrt_pos.2 (F.height_pos D hu)).ne' e2)
  exact Prod.ext (mul_left_cancel₀ hΛ this) e1

omit [RightRigidCategory C] in
theorem liftMap_liftCoord (D : Double X) (hΛ : Λ ≠ 0) {p : X.carrier × ℝ}
    (hp : p.1 ∈ F '' F.dom) (ht : p.2 ^ 2 < D.height p.1) :
    F.liftMap D.height Λ (F.liftCoord D.height Λ p) = p := by
  have hq : F (F.chart.inv p.1) = p.1 := F.chart.apply_inv hp
  refine Prod.ext hq ?_
  show Real.sqrt (D.height (F (F.chart.inv p.1))) * squash (Λ * (unsquash _ / Λ)) = p.2
  have h0 : 0 < D.height p.1 := lt_of_le_of_lt (sq_nonneg _) ht
  have hs := Real.sqrt_pos.2 h0
  rw [hq, mul_div_cancel₀ _ hΛ, DGGPR.Spanning.squash_unsquash ?_, mul_div_cancel₀ _ hs.ne']
  rw [abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) ht

omit [RightRigidCategory C] in
theorem liftCoord_liftMap (D : Double X) (hΛ : Λ ≠ 0) {u : ℝ × ℝ × ℝ} (hu : u.2 ∈ F.dom) :
    F.liftCoord D.height Λ (F.liftMap D.height Λ u) = u :=
  F.injOn_liftMap D hΛ (F.chart.inv_mem (mem_image_of_mem F hu)) hu
    (F.liftMap_liftCoord D hΛ (mem_image_of_mem F hu) (F.sq_liftHeight_lt D Λ hu))

omit [RightRigidCategory C] in
theorem contDiffAt_liftHeight (D : Double X) (Λ : ℝ) {u : ℝ × ℝ × ℝ} (hu : u.2 ∈ F.dom) :
    ContDiffAt ℝ ∞ (F.liftHeight D.height Λ) u := by
  have hh : ContDiffAt ℝ ∞ (fun q => D.height (F q)) u.2 :=
    contMDiffAt_iff_contDiffAt.1 (D.isBoundaryDefining.contMDiff.contMDiffAt.comp u.2
      (F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hu)))
  exact ((hh.comp u contDiffAt_snd).sqrt (F.height_pos D hu).ne').mul
    (DGGPR.Spanning.contDiff_squash.contDiffAt.comp u (contDiffAt_const.mul contDiffAt_fst))

omit [RightRigidCategory C] in
theorem contMDiffAt_liftMap (D : Double X) (Λ : ℝ) {u : ℝ × ℝ × ℝ} (hu : u.2 ∈ F.dom) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (F.liftMap D.height Λ) u :=
  ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hu)).comp u
    contDiff_snd.contMDiff.contMDiffAt).prodMk (F.contDiffAt_liftHeight D Λ hu).contMDiffAt

omit [RightRigidCategory C] in
theorem contMDiffAt_liftCoord (D : Double X) (Λ : ℝ) {p : X.carrier × ℝ} (hp : p.1 ∈ F '' F.dom)
    (ht : p.2 ^ 2 < D.height p.1) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (F.liftCoord D.height Λ) p := by
  have h0 : 0 < D.height p.1 := lt_of_le_of_lt (sq_nonneg _) ht
  have hs := Real.sqrt_pos.2 h0
  have hsm : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X.carrier × ℝ => Real.sqrt (D.height p.1)) p :=
    (Real.contDiffAt_sqrt h0.ne').contMDiffAt.comp p
      (D.isBoundaryDefining.contMDiff.contMDiffAt.comp p contMDiff_fst.contMDiffAt)
  have hb : |p.2 / Real.sqrt (D.height p.1)| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) ht
  have h1 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : X.carrier × ℝ =>
        ((unsquash (p.2 / Real.sqrt (D.height p.1)) / Λ, F.chart.inv p.1) : ℝ × ℝ × ℝ)) p :=
    ContMDiffAt.prodMk_space
      (((DGGPR.Spanning.contDiffAt_unsquash hb).div_const Λ).contMDiffAt.comp p
        (f := fun p : X.carrier × ℝ => p.2 / Real.sqrt (D.height p.1))
        (contMDiff_snd.contMDiffAt.div₀ hsm hs.ne'))
      ((F.chart.contMDiffAt_inv hp).comp p contMDiff_fst.contMDiffAt)
  exact h1

omit [RightRigidCategory C] in
/-- The coordinates preserve the orientation. -/
theorem preservesAt_liftMap (D : Double X) (hΛ : 0 < Λ) {u : ℝ × ℝ × ℝ} (hu : u.2 ∈ F.dom) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) (F.liftMap D.height Λ) u := by
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => (u.2.1, u.2.2, F.liftHeight D.height Λ u) with hT
  set ψ : ℝ × ℝ × ℝ → X.carrier × ℝ := fun v => (F (v.1, v.2.1), v.2.2) with hψ
  have hq : ((T u).1, (T u).2.1) = u.2 := rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun q : ℝ × ℝ × ℝ => F (q.1, q.2.1)) (T u)
      ((F.chart.diff u.2).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) :=
    (hq ▸ (F.chart.mdifferentiableAt hu).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F ((T u).1, (T u).2.1) (F.chart.diff u.2)).comp (T u)
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.hasMFDerivAt)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ × ℝ => q.2.2) (T u)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.hasMFDerivAt
  have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T u) v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (F.chart.diff u.2 (v.1, v.2.1), v.2.2) := fun v => by
    rw [hψ, (h1.prodMk h2).mfderiv]
    rfl
  have hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) ψ (T u) := by
    refine preservesAt_slab (u := F.chart.diff u.2 (1, 0)) (v := F.chart.diff u.2 (0, 1))
      (a := 0) (b := 0) (β := 1) (F.positive u.2 hu) one_pos ?_ ?_ ?_
    · exact hd _
    · exact hd _
    · exact (hd _).trans (by simp [Prod.mk_zero_zero]; rfl)
  have hH := (F.contDiffAt_liftHeight D Λ hu).differentiableAt (by simp)
  have hTd : HasFDerivAt T
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (fderiv ℝ (F.liftHeight D.height Λ) u))) u :=
    ((hasFDerivAt_fst.comp u hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp u hasFDerivAt_snd).prodMk hH.hasFDerivAt))
  have hη : 0 < fderiv ℝ (F.liftHeight D.height Λ) u (1, 0, 0) := by
    have hline : HasDerivAt (fun x => F.liftHeight D.height Λ (x, u.2))
        (fderiv ℝ (F.liftHeight D.height Λ) u (1, 0, 0)) u.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x, u.2) : ℝ × ℝ × ℝ)) u.1 hH.hasFDerivAt
        ((hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2))
    have hsq : HasDerivAt (fun x => Real.sqrt (D.height (F u.2)) * squash (Λ * x))
        (Real.sqrt (D.height (F u.2)) * (deriv squash (Λ * u.1) * (Λ * 1))) u.1 :=
      ((DGGPR.Spanning.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp u.1
        ((hasDerivAt_id u.1).const_mul Λ)).const_mul _
    rw [hline.unique hsq]
    exact mul_pos (Real.sqrt_pos.2 (F.height_pos D hu))
      (mul_pos (DGGPR.Spanning.deriv_squash_pos _) (by linarith))
  have hdet : 0 < (fderiv ℝ T u).det := by
    rw [hTd.fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simpa [LinearMap.toMatrix_apply, spaceCoord] using hη
  exact hψo.comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos spaceOrientation hdet)
    (h1.prodMk h2).mdifferentiableAt hTd.differentiableAt.mdifferentiableAt

variable {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

end BulkFrame

end DefectTQFT.FRS

end
