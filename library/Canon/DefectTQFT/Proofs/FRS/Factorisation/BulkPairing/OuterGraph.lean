/-
The graph outside the shell which closes the two-point sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.CollarLines
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterDrawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.BordismRibbons

/-!
# The graph outside the shell

The four columns below their poles, with two squares at the bottom which close the upper and the
lower ones, are a graph in the outside of the shell from the double of the two-point sphere to the
empty surface.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.outerShell`: the outside of the shell as a cofilling.
* `DefectTQFT.FRS.SphereSketch.outerPt`, `DefectTQFT.FRS.SphereSketch.outerVec`: the drawing
  there.
* `DefectTQFT.FRS.SphereSketch.outerNetGraph`: the ribbon graph of the columns and squares.

## Main results

* `DefectTQFT.FRS.SphereSketch.mfderiv_reading_outerVec`: read in the three-sphere.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

theorem injective_fderiv_drawingSpace (p : ℝ × ℝ × ℝ) : Injective (fderiv ℝ drawingSpace p) :=
  injective_of_det3_pos _ (det3_fderiv_drawingSpace p)

/-- The surface of the two spheres. -/
abbrev twoSpheres : ClosedOrientedManifold 2 :=
  (ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)

instance : Nonempty twoSpheres.carrier :=
  ⟨Sum.inl (polePt true)⟩

/-- The outside of the shell as a cofilling. -/
@[reducible] def outerShell : BordismB twoSpheres (ClosedOrientedManifold.empty 2) :=
  SpaceDomain.cofilling (S := twoSpheres) shell isOrientationReversing_shellCollar zero_mem_shellSet
    zero_notMem_range_shellCollar

/-- The outside read in the three-sphere. -/
def shellReading : outerShell.carrier → (BordismB.sphere 2).carrier :=
  SpaceDomain.outerReading (S := twoSpheres) shell isOrientationReversing_shellCollar
    zero_mem_shellSet zero_notMem_range_shellCollar

theorem injective_mfderiv_shellReading (w : outerShell.carrier) :
    Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) shellReading w) :=
  SpaceDomain.injective_mfderiv_outerReading w

/-- A point of the drawing in the outside. -/
def outerPt (p : ℝ × ℝ × ℝ) : outerShell.carrier :=
  SpaceDomain.outsidePoint (S := twoSpheres) shell isOrientationReversing_shellCollar
    zero_mem_shellSet zero_notMem_range_shellCollar (drawingSpace p)

/-- A vector of the drawing in the outside. -/
def outerVec (p v : ℝ × ℝ × ℝ) : TangentSpace (𝓡∂ (2 + 1)) (outerPt p) :=
  SpaceDomain.outsideVector (S := twoSpheres) shell isOrientationReversing_shellCollar
    zero_mem_shellSet zero_notMem_range_shellCollar (drawingSpace p) (fderiv ℝ drawingSpace p v)

theorem reading_outerPt {p : ℝ × ℝ × ℝ} (hp : 1 ≤ |p.1|) :
    shellReading (outerPt p) = near (drawingSpace p) :=
  SpaceDomain.outerReading_outsidePoint (drawingSpace_mem_offDomain hp)

theorem outerPt_inj {p p' : ℝ × ℝ × ℝ} (hp : 1 ≤ |p.1|) (hp' : 1 ≤ |p'.1|)
    (h : outerPt p = outerPt p') : p = p' :=
  drawingSpace_injective (SpaceDomain.outsidePoint_injOn (drawingSpace_mem_offDomain hp)
    (drawingSpace_mem_offDomain hp') h)

/-- A vector of the drawing read in the three-sphere. -/
def readVec (p v : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) near (drawingSpace p) (fderiv ℝ drawingSpace p v)

theorem readVec_eq (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (near ∘ drawingSpace) p v :
      EuclideanSpace ℝ (Fin (2 + 1))) = readVec p v := by
  refine (mfderiv_comp_apply p (isLocalDiffeomorph_near.mdifferentiable (by simp) _)
    ((contDiff_drawingSpace.differentiable (by simp)) p).mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- **The vectors of the drawing outside are read as those of the drawing.** -/
theorem mfderiv_reading_outerVec {p : ℝ × ℝ × ℝ} (hp : 1 ≤ |p.1|) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) shellReading (outerPt p) (outerVec p v) :
      EuclideanSpace ℝ (Fin (2 + 1))) = readVec p v :=
  SpaceDomain.mfderiv_outerReading_outsideVector (drawingSpace_mem_offDomain hp) _

theorem outerVec_add (p v w : ℝ × ℝ × ℝ) : outerVec p (v + w) = outerVec p v + outerVec p w := by
  rw [outerVec, map_add]
  exact SpaceDomain.outsideVector_add _ _ _

theorem outerVec_smul (p v : ℝ × ℝ × ℝ) (c : ℝ) : outerVec p (c • v) = c • outerVec p v := by
  rw [outerVec, map_smul]
  exact SpaceDomain.outsideVector_smul _ _ _

theorem outerVec_injective {p : ℝ × ℝ × ℝ} (hp : 1 ≤ |p.1|) : Injective (outerVec p) :=
  (SpaceDomain.injective_outsideVector (drawingSpace_mem_offDomain hp)).comp
    (injective_fderiv_drawingSpace p)

theorem contMDiffOn_outerPt :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ outerPt {p | 1 ≤ |p.1|} :=
  SpaceDomain.contMDiffOn_outsidePoint.comp contDiff_drawingSpace.contMDiff.contMDiffOn
    fun _ hp => drawingSpace_mem_offDomain hp

theorem mfderiv_outerPt {p : ℝ × ℝ × ℝ} (hp : 1 < |p.1|) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) outerPt p v : EuclideanSpace ℝ (Fin (2 + 1))) =
      outerVec p v := by
  refine (mfderiv_comp_apply p (SpaceDomain.mdifferentiableAt_outsidePoint zero_mem_shellSet
    (notMem_shellSet_drawingSpace hp))
    ((contDiff_drawingSpace.differentiable (by simp)) p).mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact SpaceDomain.mfderiv_outsidePoint zero_mem_shellSet (notMem_shellSet_drawingSpace hp) _

theorem preservesAt_outerPt {p : ℝ × ℝ × ℝ} (hp : 1 < |p.1|) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      outerShell.orientation outerPt p :=
  (SpaceDomain.preservesAt_outsidePoint zero_mem_shellSet
    (notMem_shellSet_drawingSpace hp)).comp
    (preservesAt_space_of_det3_pos (det3_fderiv_drawingSpace p))
    (SpaceDomain.mdifferentiableAt_outsidePoint zero_mem_shellSet
      (notMem_shellSet_drawingSpace hp))
    ((contDiff_drawingSpace.differentiable (by simp)) p).mdifferentiableAt

theorem outerPt_interior {p : ℝ × ℝ × ℝ} (hp : 1 < |p.1|) :
    outerPt p ∈ (𝓡∂ (2 + 1)).interior outerShell.carrier :=
  (SpaceDomain.outsidePoint_interior_iff zero_mem_shellSet
    (drawingSpace_mem_offDomain hp.le)).2 (notMem_shellSet_drawingSpace hp)

/-- The side and pole of a ribbon. -/
def columnOf : Fin 4 → Bool × Bool :=
  ![(true, true), (false, true), (true, false), (false, false)]

/-- The side of a square. -/
def capOf : Fin 2 → Bool :=
  ![true, false]

/-- A ribbon outside. -/
def outerStrand (n : Fin 4) (s : ℝ) : outerShell.carrier :=
  outerPt (outerCurve (columnOf n).1 (columnOf n).2 s)

/-- Its framing. -/
def outerStrandFraming (n : Fin 4) (s : ℝ) :
    TangentSpace (𝓡∂ (2 + 1)) (outerStrand n s) :=
  outerVec _ (outerFrame (columnOf n).1 (columnOf n).2 s)

/-- A square outside. -/
def outerPlaque (c : Fin 2) (q : ℝ × ℝ) : outerShell.carrier :=
  outerPt (capSquare (capOf c) q)

theorem one_lt_capSquare (above : Bool) (q : ℝ × ℝ) : 1 < |(capSquare above q).1| := by
  cases above <;> norm_num [capSquare, side]

theorem velocity_outerStrand (n : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) s (1 : ℝ) =
      outerVec _ (deriv (outerCurve (columnOf n).1 (columnOf n).2) s) := by
  set γ := outerCurve (columnOf n).1 (columnOf n).2
  have hγ : Differentiable ℝ γ := (contDiff_outerCurve _ _).differentiable (by simp)
  have h := SpaceDomain.mfderivWithin_outsidePoint (hD := isOrientationReversing_shellCollar)
    (h0 := zero_mem_shellSet) (h0' := zero_notMem_range_shellCollar) (c := drawingSpace ∘ γ)
    (K := Icc 0 1) ((contDiff_drawingSpace.differentiable (by simp)).comp hγ)
    (uniqueDiffOn_Icc zero_lt_one)
    (fun t ht => drawingSpace_mem_offDomain (one_le_abs_outerCurve _ _ ht).1) hs
  refine h.trans (congrArg (SpaceDomain.outsideVector (S := twoSpheres) shell
    isOrientationReversing_shellCollar zero_mem_shellSet zero_notMem_range_shellCollar
      (drawingSpace (γ s))) ?_)
  exact ((contDiff_drawingSpace.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
    (hγ s).hasDerivAt |>.deriv

theorem mfderiv_outerPlaque (c : Fin 2) (q v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque c) q v : EuclideanSpace ℝ (Fin (2 + 1))) =
      outerVec (capSquare (capOf c) q)
        (0, ((Rect.cap (capOf c)).sides.1.2 - (Rect.cap (capOf c)).sides.1.1) * v.1,
          ((Rect.cap (capOf c)).sides.2.2 - (Rect.cap (capOf c)).sides.2.1) * v.2) := by
  have hd : HasFDerivAt (capSquare (capOf c))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (fderiv ℝ (Rect.cap (capOf c)).square q)) q :=
    (hasFDerivAt_const _ _).prodMk
      (((Rect.cap (capOf c)).contDiff_square.differentiable (by simp)) q).hasFDerivAt
  refine (mfderiv_comp_apply q ((contMDiffOn_outerPt.contMDiffAt (mem_of_superset
    ((isOpen_lt continuous_const (continuous_fst.abs)).mem_nhds (one_lt_capSquare (capOf c) q))
      fun p hp => le_of_lt (show 1 < |p.1| from hp))).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt v).trans ?_
  refine (mfderiv_outerPt (one_lt_capSquare _ q) _).trans (congrArg (outerVec _) ?_)
  rw [mfderiv_eq_fderiv]
  refine (DFunLike.congr_fun hd.fderiv v).trans ?_
  exact Prod.ext rfl ((Rect.cap (capOf c)).fderiv_square q v)

/-- The graph: each square has two columns leaving its top base. -/
def outerNetGraph : RibbonGraphB where
  ribbons := 4
  coupons := 2
  dir _ := true
  annular _ := false
  legs c top := if top then ![[(0, false), (1, false)], [(2, false), (3, false)]] c else []
  legs_nodup := by decide
  legs_disjoint := by
    simp only [List.disjoint_left]
    decide
  annular_not_leg := by simp

theorem isFree_outerNetGraph : ∀ (n : Fin 4) (e : Bool),
    outerNetGraph.IsFree (n, e) ↔ e = true := by
  intro n e
  show (false = false ∧ ∀ (c : Fin 2) (top : Bool), ((n, e) : Fin 4 × Bool) ∉
    (if top then ![[(0, false), (1, false)], [(2, false), (3, false)]] c else [] :
      List (Fin 4 × Bool))) ↔ _
  revert n e
  decide

theorem columnPoint_bottom (b above : Bool) {Z : ℝ} (h : Z < -(3 : ℝ)) :
    columnPoint b above Z = (side above * 2, bottomPlace b above, Z) := by
  have hg : segment b Z ≤ -1 :=
    segment_le_iff.2 (h.le.trans (by cases b <;> norm_num [poleLevel, scale]))
  exact Prod.ext (level_of_le above hg) (Prod.ext (columnPlace_of_le b above (by linarith)) rfl)

theorem column_start_lt_three (b above : Bool) :
    (Ribbon.column b above).ends.1 < -(3 : ℝ) := by
  cases above <;> norm_num [Ribbon.ends]

theorem outerCurve_zero (b above : Bool) :
    outerCurve b above 0 =
      (side above * 2, bottomPlace b above, (Ribbon.column b above).ends.1) := by
  show columnPoint b above (outerLevel b above 0) = _
  rw [show outerLevel b above 0 = (Ribbon.column b above).ends.1 by simp [outerLevel],
    columnPoint_bottom b above (column_start_lt_three b above)]

theorem deriv_outerCurve_zero (b above : Bool) :
    deriv (outerCurve b above) 0 =
      (0, 0, poleLevel b - (Ribbon.column b above).ends.1) := by
  rw [deriv_outerCurve, show outerLevel b above 0 = (Ribbon.column b above).ends.1 by
    simp [outerLevel]]
  have he : columnPoint b above =ᶠ[𝓝 (Ribbon.column b above).ends.1]
      fun Z => (side above * 2, bottomPlace b above, Z) :=
    (eventually_lt_nhds (column_start_lt_three b above)).mono fun Z hZ =>
      columnPoint_bottom b above hZ
  rw [he.deriv_eq, ((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv]
  simp

/-- The place of a column on the base of its square. -/
def legAt (n : Fin 4) : ℝ :=
  (bottomPlace (columnOf n).1 (columnOf n).2 - (Rect.cap (columnOf n).2).sides.1.1) /
    ((Rect.cap (columnOf n).2).sides.1.2 - (Rect.cap (columnOf n).2).sides.1.1)

theorem legAt_mem (n : Fin 4) : legAt n ∈ Ioo (0 : ℝ) 1 := by
  fin_cases n <;> norm_num [legAt, columnOf, Rect.sides, bottomPlace, scale]

/-- A column leaves the top base of its square, framed on its front. -/
theorem outer_leg (n : Fin 4) (c : Fin 2) (hn : capOf c = (columnOf n).2) :
    outerStrand n 0 = outerPlaque c (legAt n, 1) ∧
    ∃ (a : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
      v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque c) (legAt n, 1)
        ((1 : ℝ), (0 : ℝ)) ∧
      v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque c) (legAt n, 1)
        ((0 : ℝ), (1 : ℝ)) ∧
      0 < β ∧ (-outward false) •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand n) (Icc 0 1) 0
            (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) = a • v₁ + (β * outward true) • v₂ ∧
      ∃ φ : ℝ × ℝ × ℝ → outerShell.carrier, φ 0 = outerStrand n 0 ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          outerShell.orientation φ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
          (outerStrandFraming n 0 :
            EuclideanSpace ℝ (Fin (2 + 1))) := by
  set b := (columnOf n).1
  set above := (columnOf n).2 with habove
  obtain ⟨-, hW, -, hH⟩ := (Rect.cap above).sides_mem
  set W := (Rect.cap above).sides.1.2 - (Rect.cap above).sides.1.1
  set H := (Rect.cap above).sides.2.2 - (Rect.cap above).sides.2.1
  have hW' : 0 < W := sub_pos.2 hW
  have hH' : 0 < H := sub_pos.2 hH
  have hsq : capSquare above (legAt n, 1) = outerCurve b above 0 := by
    rw [outerCurve_zero]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [capSquare, Rect.square, legAt, ← habove]
      show _ + W * (_ / W) = _
      rw [mul_div_cancel₀ _ hW'.ne']
      ring
    · cases above <;> norm_num [capSquare, Rect.square, Rect.sides, Ribbon.ends]
  have hout := one_lt_capSquare above (legAt n, 1)
  set P := capSquare above (legAt n, 1)
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    P + frameMap (0, W, 0) (0, 0, H) (1, 0, 0) p
  have hA0 : A 0 = P := by simp [A]
  have hA : HasFDerivAt A (frameMap (0, W, 0) (0, 0, H) (1, 0, 0)) 0 :=
    (frameMap _ _ _).hasFDerivAt.const_add _
  have hdet : 0 < det3 ((0 : ℝ), W, (0 : ℝ)) (0, 0, H) (1, 0, 0) := by
    simp [det3]
    positivity
  have hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) outerPt (A 0) := by
    rw [hA0]
    exact (contMDiffOn_outerPt.contMDiffAt (mem_of_superset
      ((isOpen_lt continuous_const (continuous_fst.abs)).mem_nhds hout)
        fun p hp => le_of_lt (show 1 < |p.1| from hp))).mdifferentiableAt (by simp)
  have hd : ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPt ∘ A) 0 w :
      EuclideanSpace ℝ (Fin (2 + 1))) = outerVec P (frameMap (0, W, 0) (0, 0, H) (1, 0, 0) w) := by
    intro w
    refine (mfderiv_comp_apply 0 hP hA.differentiableAt.mdifferentiableAt w).trans ?_
    refine (mfderiv_outerPt (by rw [hA0]; exact hout) _).trans ?_
    rw [mfderiv_eq_fderiv, hA.fderiv, hA0]
    rfl
  have hpl : outerPlaque c (legAt n, 1) = outerPt P := by rw [outerPlaque, hn]
  have hpd : ∀ v : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque c) (legAt n, 1) v :
        EuclideanSpace ℝ (Fin (2 + 1))) = outerVec P (0, W * v.1, H * v.2) := fun v => by
    rw [mfderiv_outerPlaque, hn]
  refine ⟨?_, 0, (poleLevel b - (Ribbon.column b above).ends.1) / H, _, _, rfl, rfl,
    div_pos (sub_pos.2 (column_start_lt b above)) hH', ?_, outerPt ∘ A, ?_,
    hP.comp 0 hA.differentiableAt.mdifferentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hpl, hsq]
    rfl
  · rw [hpd, hpd, velocity_outerStrand n (left_mem_Icc.2 zero_le_one),
      deriv_outerCurve_zero, ← hsq]
    let L : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun v => outerVec P v
    have hL : ∀ v (r : ℝ), L (r • v) = r • L v := fun v r => outerVec_smul P v r
    show (-outward false) • L _ = (0 : ℝ) • L _ + _ • L _
    rw [zero_smul, zero_add, ← hL, ← hL]
    refine congrArg _ ?_
    simp [outward]
    field_simp
    rfl
  · show outerPt (A 0) = _
    rw [hA0, hsq]
    rfl
  · exact Manifold.Orientation.PreservesAt.comp (g := outerPt) (f := A)
      (by rw [hA0]; exact preservesAt_outerPt hout) (preservesAt_add_frameMap P hdet 0) hP
      hA.differentiableAt.mdifferentiableAt
  · refine (hd _).trans (Eq.trans ?_ (hpd _).symm)
    exact congrArg _ (by simp [frameMap])
  · refine (hd _).trans (Eq.trans ?_ (hpd _).symm)
    exact congrArg _ (by simp [frameMap])
  · refine (hd _).trans ?_
    rw [hsq]
    show (outerVec (outerCurve b above 0) _ : EuclideanSpace ℝ (Fin (2 + 1))) =
      outerVec (outerCurve b above 0) (outerFrame b above 0)
    rw [outerFrame_zero]
    exact congrArg _ (by simp [frameMap])

end DefectTQFT.FRS.SphereSketch

end
