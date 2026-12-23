/-
The ends of the graph outside the shell on the double.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterGraph

/-!
# The ends of the columns outside

At its pole a column outside the shell runs evenly along the collar of the outside into the mark
of its side and pole, with the framing of the mark.  So the columns and the two squares form
ribbons and coupons from the double to the empty surface.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.outerBands`: the ribbons and squares.

## Main results

* `DefectTQFT.FRS.SphereSketch.outer_end_eq`: the ends.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

/-- The pole of a side on the double. -/
def doublePole (b above : Bool) : twoSpheres.carrier :=
  doublePt above (polePt b)

/-- The framing of the mark there. -/
def doubleVec (b above : Bool) : TangentSpace (𝓡 2) (doublePole b above) :=
  show EuclideanSpace ℝ (Fin 2) from poleVec b (0, 1, 0)

/-- The height of the sphere outside which a collar depth puts on a side. -/
def outerHeight (above : Bool) (t : ℝ) : ℝ :=
  side above * (1 + 2 * t)

/-- The collar of the outside over a side, read in the three-sphere. -/
theorem shellReading_inCollar (above : Bool) (y : S2) {t : ℝ} (ht : 0 ≤ t) :
    shellReading (outerShell.inCollar (Manifold.halfLineMk t, doublePt above y)) =
      near (Knot.coords3 (cylinderSpace
        (translateFun ((-2 * t) • shift above) (sideFlip above y), outerHeight above t))) := by
  have h := SpaceDomain.outerReading_inCollar (S := twoSpheres) (D := shell)
    (hD := isOrientationReversing_shellCollar) (h0 := zero_mem_shellSet)
    (h0' := zero_notMem_range_shellCollar) (Manifold.halfLineMk t) (doublePt above y)
  have hs : slid (-t) = -2 * t := by rw [slid_of_le (by linarith)]; ring
  have e : shell.collarMap (doublePt above y, -t) = sideCollar above (y, -t) := by
    cases above <;> rfl
  rw [show (Manifold.halfLineMk t).1 0 = t from Manifold.halfLineCoord_mk_of_nonneg ht] at h
  refine h.trans (congrArg (fun v => near (Knot.coords3 v)) (e.trans ?_))
  rw [sideCollar_eq, hs, outerHeight]
  congr 2
  ring

/-- The plane of the drawing at a height, in space. -/
theorem readVec_eq_plane (η X Z : ℝ) (u : ℝ × ℝ) :
    readVec (η, X + shear η, Z) (0, u.1, u.2) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (fun w => near (Knot.coords3 (cylinderSpace (planePt w, η)))) (planeTilt (X, Z))
        (planeTilt u) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  set G : ℝ × ℝ → (BordismB.sphere 2).carrier :=
    fun w => near (Knot.coords3 (cylinderSpace (planePt w, η)))
  have hG : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) G := fun w =>
    (isLocalDiffeomorph_near.mdifferentiable (by simp) _).comp w
      (((Knot.coords3.contMDiff (n := ∞)).comp
        (contMDiff_cylinderSpace.comp (contMDiff_planePt.prodMk contMDiff_const))).mdifferentiableAt
          (by simp))
  let A : ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (η, w.1 + shear η, w.2)
  have hA : HasFDerivAt A ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (X, Z) :=
    (hasFDerivAt_const η _).prodMk (((hasFDerivAt_fst.add_const (shear η)).prodMk
      hasFDerivAt_snd).congr_fderiv rfl)
  have hf : (near ∘ drawingSpace) ∘ A = G ∘ planeTilt := funext fun w => by
    show near (drawingSpace (η, w.1 + shear η, w.2)) = _
    rw [drawingSpace_eq]
    simp [G]
  have h1 := mfderiv_comp_apply (X, Z) (g := near ∘ drawingSpace) (f := A)
    (((isLocalDiffeomorph_near.contMDiff.comp
      contDiff_drawingSpace.contMDiff).mdifferentiableAt (by simp)))
    hA.differentiableAt.mdifferentiableAt u
  have h2 := mfderiv_comp_apply (X, Z) (g := G) (f := planeTilt) (hG _)
    planeTilt.differentiableAt.mdifferentiableAt u
  -- the vectors are compared in the model space, so that no two points are ever compared
  have congr_fun' : ∀ {f g : ℝ × ℝ → (BordismB.sphere 2).carrier}, f = g →
      @Eq (EuclideanSpace ℝ (Fin (2 + 1))) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) f (X, Z) u)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g (X, Z) u) := by
    rintro _ _ rfl
    rfl
  rw [mfderiv_eq_fderiv, hA.fderiv] at h1
  rw [mfderiv_eq_fderiv, planeTilt.fderiv] at h2
  have e1 : @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ((near ∘ drawingSpace) ∘ A) (X, Z) u)
      (readVec (η, X + shear η, Z) (0, u.1, u.2)) := h1.trans (readVec_eq _ _)
  exact e1.symm.trans ((congr_fun' hf).trans h2)

theorem planeTilt_markVec (above : Bool) :
    planeTilt (side above / 2, side above * tilt / 2) = (side above / 2, 0) := by
  rw [planeTilt_apply]
  exact Prod.ext rfl (by ring)

/-- The vector of a mark pushed along the collar, read in the three-sphere. -/
theorem mfderiv_reading_collarSlice (b above : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) shellReading
        (outerShell.inCollar (Manifold.halfLineMk t, doublePole b above))
        (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => outerShell.inCollar (Manifold.halfLineMk t, y))
          (doublePole b above) (doubleVec b above)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      readVec (outerHeight above t, (if above then scale else 3 * scale) * (-2 * t) +
          shear (outerHeight above t), poleLevel b + scale * (-2 * t))
        (0, side above / 2, side above * tilt / 2) := by
  set η := outerHeight above t
  set c := (-2 * t) • shift above
  set f : S2 → S2 := fun y => translateFun c (sideFlip above y)
  set H : S2 → (BordismB.sphere 2).carrier := fun y => near (Knot.coords3 (cylinderSpace (y, η)))
  set ι : S2 → twoSpheres.carrier := doublePt above
  set slice : twoSpheres.carrier → outerShell.carrier :=
    fun y => outerShell.inCollar (Manifold.halfLineMk t, y)
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    (contMDiff_translateFun_right c).comp (contMDiff_sideFlip above)
  have hH : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ H :=
    isLocalDiffeomorph_near.contMDiff.comp ((Knot.coords3.contMDiff).comp
      (contMDiff_cylinderSpace.comp (contMDiff_id.prodMk contMDiff_const)))
  have hslice : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) slice (doublePole b above) :=
    (outerShell.isLocalDiffeomorph_inCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) shellReading
      (slice (doublePole b above)) :=
    SpaceDomain.contMDiff_outerReading.mdifferentiableAt (by simp)
  refine ((mfderiv_comp_apply (doublePole b above) (g := shellReading) (f := slice) hR hslice
    (doubleVec b above)).symm).trans ?_
  have hι : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (shellReading ∘ slice) (doublePole b above)
        (doubleVec b above) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (H ∘ f) (polePt b) (poleVec b (0, 1, 0)) := by
    rw [show H ∘ f = (shellReading ∘ slice) ∘ ι from
      funext fun y => (shellReading_inCollar above y ht).symm]
    cases above
    · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ (2 + 1))
        (M := S2) (M' := S2) (shellReading ∘ slice) (polePt b)) (poleVec b (0, 1, 0))).symm
    · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ (2 + 1))
        (M := S2) (M' := S2) (shellReading ∘ slice) (polePt b)) (poleVec b (0, 1, 0))).symm
  refine hι.trans ((mfderiv_comp_apply (polePt b) (hH.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) _).trans ?_)
  have hslot : planeTilt ((-2 * t) * slot above, poleLevel b + (-2 * t) * scale) =
      (0, poleLevel b) + c :=
    (smul_shift_add above b (-2 * t)).symm
  have hpt : f (polePt b) = planePt ((0, poleLevel b) + c) := by
    show translateFun c (sideFlip above (polePt b)) = _
    rw [sideFlip_polePt, ← planePt_pole b, translateFun_planePt]
    rfl
  have hv := mfderiv_slide_poleVec above b c (f := f) fun _ => rfl
  let D : S2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (2 + 1)) :=
    fun p x => mfderiv (𝓡 2) (𝓡∂ (2 + 1)) H p x
  show D _ (_ : EuclideanSpace ℝ (Fin 2)) = _
  rw [hv, hpt]
  refine ((mfderiv_comp_apply ((0, poleLevel b) + c) (g := H) (f := planePt)
    (hH.mdifferentiableAt (by simp)) (contMDiff_planePt.mdifferentiableAt (by simp)) _).symm).trans ?_
  rw [← hslot, ← planeTilt_markVec above]
  refine (readVec_eq_plane η ((-2 * t) * slot above) (poleLevel b + (-2 * t) * scale)
    (side above / 2, side above * tilt / 2)).symm.trans ?_
  simp only [slot, mul_comm (-2 * t)]

/-- A vector of the outside read in the three-sphere. -/
def readingVector (w : outerShell.carrier) (x : EuclideanSpace ℝ (Fin (2 + 1))) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) shellReading w x

theorem tangentBundle_ext {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {w w' : M} (x : TangentSpace (𝓡∂ (2 + 1)) w)
    (x' : TangentSpace (𝓡∂ (2 + 1)) w') (hw : w = w')
    (hx : (x : EuclideanSpace ℝ (Fin (2 + 1))) = x') :
    (⟨w, x⟩ : TangentBundle (𝓡∂ (2 + 1)) M) = ⟨w', x'⟩ :=
  Bundle.TotalSpace.ext hw (heq_of_eq hx)

theorem readingVector_injective (w : outerShell.carrier) : Injective (readingVector w) :=
  injective_mfderiv_shellReading w

theorem readingVector_outerVec {p : ℝ × ℝ × ℝ} (hp : 1 ≤ |p.1|) (v : ℝ × ℝ × ℝ) :
    readingVector (outerPt p) (outerVec p v) = readVec p v :=
  mfderiv_reading_outerVec hp v

theorem readingVector_collarSlice (b above : Bool) {t : ℝ} (ht : 0 ≤ t) :
    readingVector (outerShell.inCollar (Manifold.halfLineMk t, doublePole b above))
        (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => outerShell.inCollar (Manifold.halfLineMk t, y))
          (doublePole b above) (doubleVec b above)) =
      readVec (outerHeight above t, (if above then scale else 3 * scale) * (-2 * t) +
          shear (outerHeight above t), poleLevel b + scale * (-2 * t))
        (0, side above / 2, side above * tilt / 2) :=
  mfderiv_reading_collarSlice b above ht

theorem outerStrand_eq_inCollar (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hlt : |s - 1| < 1 / (16 * outerRate (columnOf n).1 (columnOf n).2)) :
    outerStrand n s = outerShell.inCollar (Manifold.halfLineMk
        (outerRate (columnOf n).1 (columnOf n).2 * |s - 1|),
      doublePole (columnOf n).1 (columnOf n).2) ∧
    0 ≤ outerRate (columnOf n).1 (columnOf n).2 * |s - 1| ∧
    outerFrame (columnOf n).1 (columnOf n).2 s =
      (0, side (columnOf n).2 / 2, side (columnOf n).2 * tilt / 2) ∧
    outerCurve (columnOf n).1 (columnOf n).2 s =
      (outerHeight (columnOf n).2 (outerRate (columnOf n).1 (columnOf n).2 * |s - 1|),
        (if (columnOf n).2 then scale else 3 * scale) *
            (-2 * (outerRate (columnOf n).1 (columnOf n).2 * |s - 1|)) +
          shear (outerHeight (columnOf n).2 (outerRate (columnOf n).1 (columnOf n).2 * |s - 1|)),
        poleLevel (columnOf n).1 +
          scale * (-2 * (outerRate (columnOf n).1 (columnOf n).2 * |s - 1|))) := by
  set b := (columnOf n).1
  set above := (columnOf n).2
  have hk := outerRate_pos b above
  rw [abs_of_nonpos (by linarith [hs.2]), neg_sub] at hlt ⊢
  set t := outerRate b above * (1 - s) with ht
  have ht0 : 0 ≤ t := mul_nonneg hk.le (by linarith [hs.2])
  have hlt' : t < 1 / 16 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    rw [ht]
    linarith
  obtain ⟨hc, hF⟩ := outerCurve_eq_of_near b above hs.2 hlt'
  have habs := (one_le_abs_outerCurve b above hs).1
  have hpt : shellReading (outerStrand n s) =
      shellReading (outerShell.inCollar (Manifold.halfLineMk t, doublePole b above)) := by
    refine (reading_outerPt habs).trans ?_
    refine Eq.trans ?_ (shellReading_inCollar above (polePt b) ht0).symm
    rw [hc, drawingSpace_eq, add_sub_cancel_right]
    refine congrArg (fun q => near (Knot.coords3 (cylinderSpace q))) (Prod.ext ?_ rfl)
    show planePt (planeTilt _) = translateFun ((-2 * t) • shift above) (sideFlip above (polePt b))
    rw [sideFlip_polePt, ← planePt_pole b, translateFun_planePt]
    refine congrArg planePt ?_
    refine Eq.trans ?_ (smul_shift_add above b (-2 * t)).symm
    simp only [slot, mul_comm (-2 * t)]
    rw [ht]
  have hpt' : outerStrand n s =
      outerShell.inCollar (Manifold.halfLineMk t, doublePole b above) :=
    SpaceDomain.injective_outerReading hpt
  exact ⟨hpt', ht0, hF, hc⟩

/-- **A column ends in the collar as the mark.** -/
theorem outer_end_eq (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hlt : |s - 1| < 1 / (16 * outerRate (columnOf n).1 (columnOf n).2)) :
    (⟨outerStrand n s, outerStrandFraming n s⟩ : TangentBundle (𝓡∂ (2 + 1)) outerShell.carrier) =
      tangentMap (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => outerShell.inCollar (Manifold.halfLineMk
          (outerRate (columnOf n).1 (columnOf n).2 * |s - 1|), y))
        ⟨doublePole (columnOf n).1 (columnOf n).2,
          doubleVec (columnOf n).1 (columnOf n).2⟩ := by
  obtain ⟨hpt, ht0, hF, hc⟩ := outerStrand_eq_inCollar n hs hlt
  refine tangentBundle_ext _ _ hpt (readingVector_injective (outerStrand n s)
    ((readingVector_outerVec (one_le_abs_outerCurve _ _ hs).1 _).trans ?_))
  rw [hF, hc]
  exact (readingVector_collarSlice _ _ ht0).symm.trans
    (congrArg (fun w => readingVector w _) hpt.symm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l r : Bool → C} (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- The colours. -/
def outerNetColouring : outerNetGraph.Colouring C where
  ribbon := (![l true, l false, r true, r false] : Fin 4 → C)
  coupon := Fin.cases a (Fin.cases c finZeroElim)

/-- **The ribbons and squares outside.** -/
def outerBands : BordismRibbons (doubleSurface l r) (DecoratedSurface.empty : DecoratedSurface C)
    outerShell where
  graph := outerNetGraph
  colouring := outerNetColouring a c
  strand := outerStrand
  framing := outerStrandFraming
  plaque := outerPlaque
  annular_eq _ := rfl
  strand_contMDiffOn n :=
    contMDiffOn_outerPt.comp (contDiff_outerCurve _ _).contMDiff.contMDiffOn
      fun s hs => (one_le_abs_outerCurve _ _ hs).1
  framing_contMDiffOn n := by
    refine SpaceDomain.contMDiffOn_outsideVector
      (contDiff_drawingSpace.comp (contDiff_outerCurve _ _)).contDiffOn ?_
      fun s hs => drawingSpace_mem_offDomain (one_le_abs_outerCurve _ _ hs).1
    exact (((contDiff_drawingSpace.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_outerCurve _ _)).clm_apply (contDiff_outerFrame _ _)).contDiffOn
  framing_independent n s hs := by
    change Fin 4 at n
    set b := (columnOf n).1
    set above := (columnOf n).2
    have habs := (one_le_abs_outerCurve b above hs).1
    obtain ⟨β, hβ, γ, hF⟩ := exists_outerFrame_eq b above hs
    rw [velocity_outerStrand n hs]
    refine LinearIndependent.pair_iff.2 fun p q e => ?_
    have e' : outerVec (outerCurve b above s)
        (p • deriv (outerCurve b above) s + q • outerFrame b above s) =
        outerVec (outerCurve b above s) ((0 : ℝ) • deriv (outerCurve b above) s) := by
      rw [outerVec_add, outerVec_smul, outerVec_smul, outerVec_smul, zero_smul]
      exact e
    have h := outerVec_injective habs e'
    rw [zero_smul, hF, deriv_outerCurve, deriv_columnPoint] at h
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero, mul_one, mul_zero,
      zero_add] at h
    obtain ⟨h1, -, h3⟩ := h
    have hq : q * β = 0 := by
      linear_combination h1 - (deriv (Ribbon.column b above).elevation (outerLevel b above s)) * h3
    have hq0 : q = 0 := (mul_eq_zero.1 hq).resolve_right hβ.ne'
    rw [hq0] at h3
    refine ⟨?_, hq0⟩
    exact (mul_eq_zero.1 (show p * (poleLevel b - (Ribbon.column b above).ends.1) = 0 by
      linarith)).resolve_right (sub_pos.2 (column_start_lt b above)).ne'
  plaque_contMDiffOn c := ⟨univ, isOpen_univ, subset_univ _,
    contMDiffOn_outerPt.comp (contDiff_capSquare _).contMDiff.contMDiffOn
      fun q _ => (one_lt_capSquare _ q).le⟩
  plaque_immersion c q _ := fun v w e => by
    change Fin 2 at c
    have h := outerVec_injective (one_lt_capSquare (capOf c) q).le
      ((mfderiv_outerPlaque c q v).symm.trans (e.trans (mfderiv_outerPlaque c q w)))
    obtain ⟨-, hW, -, hH⟩ := (Rect.cap (capOf c)).sides_mem
    simp only [Prod.mk.injEq, true_and] at h
    exact Prod.ext (mul_left_cancel₀ (sub_ne_zero.2 hW.ne') h.1)
      (mul_left_cancel₀ (sub_ne_zero.2 hH.ne') h.2)
  plaque_interior c q _ := outerPt_interior (one_lt_capSquare _ q)
  strand_interior n s hs hne := by
    change Fin 4 at n
    refine outerPt_interior ((one_le_abs_outerCurve _ _ hs).2 (lt_of_le_of_ne hs.2 ?_))
    exact hne true ((isFree_outerNetGraph n true).2 rfl)
  strand_injective n n' s hs s' hs' h := by
    change Fin 4 at n n'
    have he := outerPt_inj (one_le_abs_outerCurve _ _ hs).1 (one_le_abs_outerCurve _ _ hs').1 h
    obtain ⟨e1, e2, e3⟩ : (outerCurve (columnOf n).1 (columnOf n).2 s).1 = _ ∧
        (outerCurve (columnOf n).1 (columnOf n).2 s).2.1 = _ ∧
        (outerCurve (columnOf n).1 (columnOf n).2 s).2.2 = _ :=
      ⟨congrArg Prod.fst he, congrArg (fun p => p.2.1) he, congrArg (fun p => p.2.2) he⟩
    simp only [outerCurve, columnPoint, Function.comp_apply] at e1 e2 e3
    have hm := outerLevel_mem (columnOf n).1 (columnOf n).2 hs
    have hm' := outerLevel_mem (columnOf n').1 (columnOf n').2 hs'
    have hend : ∀ b above, poleLevel b ≤ (Ribbon.column b above).ends.2 := fun b above => by
      cases above <;> simp [Ribbon.ends, scale_pos.le]
    rw [← e3] at hm' e1 e2
    have hr := Ribbon.apart _ _ ⟨hm.1, hm.2.trans (hend _ _)⟩ ⟨hm'.1, hm'.2.trans (hend _ _)⟩
      (by simp only [Ribbon.depth]; rw [e1, e2]) e2
    simp only [Ribbon.column.injEq] at hr
    obtain rfl : n = n' := by
      fin_cases n <;> fin_cases n' <;> simp_all [columnOf]
    exact ⟨rfl, outerLevel_injective _ _ e3⟩
  plaque_injective c c' q _ q' _ h := by
    change Fin 2 at c c'
    have he := outerPt_inj (one_lt_capSquare _ q).le (one_lt_capSquare _ q').le h
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain rfl : c = c' := by
      fin_cases c <;> fin_cases c' <;> simp_all [capOf, side] <;> norm_num at *
    exact ⟨rfl, (Rect.cap (capOf c)).square_injective e2⟩
  strand_plaque n c s hs q hq h := by
    change Fin 4 at n
    change Fin 2 at c
    set b := (columnOf n).1 with hb
    set above := (columnOf n).2 with habove
    have he := outerPt_inj (one_le_abs_outerCurve _ _ hs).1 (one_lt_capSquare _ q).le h
    have hsq := (Rect.cap (capOf c)).square_mem hq
    have e2 : ((Rect.cap (capOf c)).square q).1 = columnPlace b above (outerLevel b above s) :=
      (congrArg (fun p => p.2.1) he).symm
    have e3 : ((Rect.cap (capOf c)).square q).2 = outerLevel b above s :=
      (congrArg (fun p => p.2.2) he).symm
    have hm := outerLevel_mem b above hs
    have hlow : outerLevel b above s < -(3 : ℝ) := by
      have := hsq.2.2
      rw [e3] at this
      cases h' : capOf c <;> simp only [h', Rect.sides] at this <;> linarith
    rw [columnPlace_of_le b above (by linarith)] at e2
    have hx := hsq.1
    rw [e2] at hx
    have hc : capOf c = above := by
      revert hx
      cases capOf c <;> cases b <;> cases above <;>
        norm_num [Rect.sides, bottomPlace, scale]
    have hH := (Rect.cap (capOf c)).sides_mem.2.2.2
    have hz : (Rect.cap (capOf c)).sides.2.1 +
        ((Rect.cap (capOf c)).sides.2.2 - (Rect.cap (capOf c)).sides.2.1) * q.2 =
        outerLevel b above s := e3
    have htop : (Rect.cap above).sides.2.2 = (Ribbon.column b above).ends.1 := by
      cases above <;> rfl
    have h2 : q.2 = 1 ∧ outerLevel b above s = (Ribbon.column b above).ends.1 := by
      rw [hc] at hz hH
      have := mul_le_of_le_one_right (sub_pos.2 hH).le hq.2.2
      have hle : outerLevel b above s ≤ (Ribbon.column b above).ends.1 := by linarith
      have heq := le_antisymm hle hm.1
      refine ⟨?_, heq⟩
      have : ((Rect.cap above).sides.2.2 - (Rect.cap above).sides.2.1) * (q.2 - 1) = 0 := by
        linarith
      linarith [(mul_eq_zero.1 this).resolve_left (sub_pos.2 hH).ne']
    refine ⟨false, true, ?_, outerLevel_injective b above (h2.2.trans (by simp [outerLevel,
      RibbonGraphB.level])), h2.1.trans (by simp [RibbonGraphB.level])⟩
    show (n, false) ∈ (![[(0, false), (1, false)], [(2, false), (3, false)]] c :
      List (Fin 4 × Bool))
    fin_cases n <;> fin_cases c <;> simp_all [columnOf, capOf]
  legs_attached c top := by
    change Fin 2 at c
    cases top
    · exact ⟨[], List.Pairwise.sortedLT List.Pairwise.nil, by simp, List.Forall₂.nil⟩
    fin_cases c
    · refine ⟨[legAt 0, legAt 1], List.Pairwise.sortedLT ?_, ?_,
        .cons (outer_leg 0 0 rfl) (.cons (outer_leg 1 0 rfl) .nil)⟩
      · simp [legAt, columnOf, Rect.sides, bottomPlace]
        norm_num
      · simpa using ⟨legAt_mem _, legAt_mem _⟩
    · refine ⟨[legAt 2, legAt 3], List.Pairwise.sortedLT ?_, ?_,
        .cons (outer_leg 2 1 rfl) (.cons (outer_leg 3 1 rfl) .nil)⟩
      · simp [legAt, columnOf, Rect.sides, bottomPlace, scale]
        norm_num
      · simpa using ⟨legAt_mem _, legAt_mem _⟩
  free_end := by
    rintro ⟨n, e⟩ hb
    obtain rfl := (isFree_outerNetGraph n e).1 hb
    change Fin 4 at n
    refine ⟨false, (if (columnOf n).2 then MarkedPoint.inl (poleMark false l (columnOf n).1)
      else MarkedPoint.inr (poleMark false r (columnOf n).1)), ?_, ?_, ?_, ?_,
      1 / (16 * outerRate (columnOf n).1 (columnOf n).2),
      by have := outerRate_pos (columnOf n).1 (columnOf n).2; positivity,
      outerRate (columnOf n).1 (columnOf n).2, outerRate_pos _ _, fun s hs hlt => ?_⟩
    · fin_cases n
      exacts [Or.inl ⟨_, ⟨true, rfl⟩, rfl⟩, Or.inl ⟨_, ⟨false, rfl⟩, rfl⟩,
        Or.inr ⟨_, ⟨true, rfl⟩, rfl⟩, Or.inr ⟨_, ⟨false, rfl⟩, rfl⟩]
    · fin_cases n <;> rfl
    · fin_cases n <;> rfl
    · have h := congrArg Bundle.TotalSpace.proj (outer_end_eq n (s := 1)
        (right_mem_Icc.2 zero_le_one) (by
          have := outerRate_pos (columnOf n).1 (columnOf n).2
          rw [sub_self, abs_zero]
          positivity))
      simp only [tangentMap, sub_self, abs_zero, mul_zero] at h
      fin_cases n <;> exact h
    · refine (outer_end_eq n hs hlt).trans ?_
      fin_cases n <;> exact congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq (poleVec_eq _ _)))
  marks_bottom := by
    have hend : ∀ n : Fin 4, outerStrand n (RibbonGraphB.level true) =
        outerShell.inEnd (doublePole (columnOf n).1 (columnOf n).2) := fun n => by
      have h := congrArg Bundle.TotalSpace.proj (outer_end_eq n (s := 1)
        (right_mem_Icc.2 zero_le_one) (by
          have := outerRate_pos (columnOf n).1 (columnOf n).2
          rw [sub_self, abs_zero]
          positivity))
      simp only [tangentMap, sub_self, abs_zero, mul_zero] at h
      exact h
    rintro p (⟨q, ⟨b, rfl⟩, rfl⟩ | ⟨q, ⟨b, rfl⟩, rfl⟩)
    · cases b
      exacts [⟨((1 : Fin 4), true), (isFree_outerNetGraph _ _).2 rfl, hend 1⟩,
        ⟨((0 : Fin 4), true), (isFree_outerNetGraph _ _).2 rfl, hend 0⟩]
    · cases b
      exacts [⟨((3 : Fin 4), true), (isFree_outerNetGraph _ _).2 rfl, hend 3⟩,
        ⟨((2 : Fin 4), true), (isFree_outerNetGraph _ _).2 rfl, hend 2⟩]
  marks_top p _ := isEmptyElim p.pt

end DefectTQFT.FRS.SphereSketch

end
