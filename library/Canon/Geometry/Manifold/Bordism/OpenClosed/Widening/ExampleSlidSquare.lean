import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Geometry.Manifold.Bordism.OpenClosed.Widening.ExampleColouredUnitSquare
import Canon.Models.SquareTwoBordism
import Mathlib.Analysis.Calculus.Deriv.Inv


noncomputable section

namespace SlidSquareEquivalence

open Set Topology Manifold SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)


def blackEdges : Set ℝ² := {p | (p 1 = 0 ∨ p 1 = 1) ∧ 0 ≤ p 0 ∧ p 0 ≤ 1}

def blackChart (p : blackEdges) : Sq :=
  pt (projIcc 0 1 zero_le_one (p.1 0)) (projIcc 0 1 zero_le_one (p.1 1))

theorem blackChart_zero (hp : (!₂[(0 : ℝ), 0] : ℝ²) ∈ blackEdges) :
    blackChart ⟨_, hp⟩ = pt 0 0 :=
  ext_coord (by simp [blackChart, sc, pt]) (by simp [blackChart, tc, pt])


theorem not_equivalent_swap {S : Type} {a b : S} (hab : a ≠ b) :
    ¬ (square a b).Equivalent (square b a) blackEdges blackChart blackChart := by
  rintro ⟨h, -, hΦ, hcol⟩
  have hp : (!₂[(0 : ℝ), 0] : ℝ²) ∈ blackEdges := ⟨Or.inl (by simp), by simp, by simp⟩
  have hfix : h.toDiffeomorph (pt 0 0) = pt 0 0 := by
    have e : h.toDiffeomorph (blackChart ⟨_, hp⟩) = blackChart ⟨_, hp⟩ := congrFun hΦ ⟨_, hp⟩
    rw [blackChart_zero hp] at e
    exact e
  have hc := hcol (leftPt 0) (leftPt 0) hfix.symm
  have h1 := colouring_left b a 0
  have h2 := colouring_left a b 0
  exact hab (h1.symm.trans (hc.trans h2)).symm


theorem sc_slideSq (p : Sq) : sc (slideSq p) = sc p := rfl

theorem tc_slideSq (p : Sq) : (tc (slideSq p) : ℝ) = (tc p : ℝ) / (2 - tc p) := rfl

theorem slideSq_half :
    (tc (slideSq (pt 0 half)) : ℝ) = 1 / 3 ∧ slideSq (pt 0 half) ≠ pt 0 half := by
  have h : (tc (slideSq (pt 0 half)) : ℝ) = 1 / 3 := by
    rw [tc_slideSq]
    norm_num [tc, pt, half]
  refine ⟨h, fun e => ?_⟩
  rw [e] at h
  norm_num [tc, pt, half] at h

theorem slideInv_eq_iff (t : unitInterval) :
    (slideInv t = 0 ↔ t = 0) ∧ (slideInv t = 1 ↔ t = 1) := by
  have h0 : slideInv 0 = 0 := by
    have := slideInv_slide 0
    rwa [slide_zero] at this
  have h1 : slideInv 1 = 1 := by
    have := slideInv_slide 1
    rwa [slide_one] at this
  refine ⟨⟨fun h => ?_, fun h => h ▸ h0⟩, ⟨fun h => ?_, fun h => h ▸ h1⟩⟩
  · rw [← slide_slideInv t, h, slide_zero]
  · rw [← slide_slideInv t, h, slide_one]

theorem image_face_slideSq (j : Fin 2) :
    slideSq '' janichStructure.face j = janichStructure.face j := by
  fin_cases j
  · show slideSq '' face0 = face0
    ext y
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · left
        show slide (tc x) = 0
        rw [show tc x = 0 from hx, slide_zero]
      · right
        show slide (tc x) = 1
        rw [show tc x = 1 from hx, slide_one]
    · intro hy
      refine ⟨slideSq.symm y, ?_, slideSq.apply_symm_apply y⟩
      rcases hy with hy | hy
      · left
        exact (slideInv_eq_iff (tc y)).1.2 hy
      · right
        exact (slideInv_eq_iff (tc y)).2.2 hy
  · show slideSq '' face1 = face1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨slideSq.symm y, hy, slideSq.apply_symm_apply y⟩

def slideJanich : ChartedSpace.JanichStructure.Diffeomorph janichStructure janichStructure where
  toDiffeomorph := slideSq
  image_face := image_face_slideSq


def sgn (u : unitInterval) : ℝ := if (u : ℝ) < 1 then 1 else -1

theorem hasDerivAt_chartCoord (u : unitInterval) (r : ℝ) :
    HasDerivAt (chartCoord u) (sgn u) r := by
  by_cases h : (u : ℝ) < 1
  · have e : chartCoord u = fun r => r := funext fun r => if_pos h
    rw [e, sgn, if_pos h]
    exact hasDerivAt_id' r
  · have e : chartCoord u = fun r => 1 - r := funext fun r => if_neg h
    rw [e, sgn, if_neg h]
    exact (hasDerivAt_id' r).const_sub 1

theorem chartCoord_invol (u : unitInterval) (r : ℝ) : chartCoord u (chartCoord u r) = r := by
  unfold chartCoord
  split_ifs <;> ring

theorem slide_lt_one_iff (t : unitInterval) : (slide t : ℝ) < 1 ↔ (t : ℝ) < 1 := by
  have h2 : (0 : ℝ) < 2 - t := by linarith [t.2.2]
  change (t : ℝ) / (2 - t) < 1 ↔ _
  rw [div_lt_one h2]
  constructor <;> intro h <;> linarith

theorem chartSigns_slideSq (x : Sq) : chartSigns (slideSq x) = chartSigns x := by
  funext i
  fin_cases i
  · rfl
  · show chartSign (slide (tc x)) = chartSign (tc x)
    unfold chartSign
    rw [if_congr (slide_lt_one_iff (tc x)) rfl rfl]

def slideCoord (x : Sq) (r : ℝ) : ℝ :=
  chartCoord (tc (slideSq x)) (chartCoord (tc x) r / (2 - chartCoord (tc x) r))

def slideLocal (x : Sq) (w : ℝ²) : ℝ² := WithLp.toLp 2 ![w 0, slideCoord x (w 1)]

def slideSlope (x : Sq) : ℝ :=
  sgn (tc (slideSq x)) * (((1 * (2 - tc x) - tc x * (0 - 1)) / (2 - tc x) ^ 2) * sgn (tc x))

theorem hasDerivAt_slideCoord (x : Sq) :
    HasDerivAt (slideCoord x) (slideSlope x) (chartCoord (tc x) (tc x)) := by
  have hr : chartCoord (tc x) (chartCoord (tc x) (tc x)) = tc x := chartCoord_invol _ _
  have h2 : (2 : ℝ) - tc x ≠ 0 := by linarith [(tc x).2.2]
  have hi : HasDerivAt (fun r : ℝ => r) 1 (tc x) := hasDerivAt_id _
  have hq : HasDerivAt (fun r : ℝ => r / (2 - r))
      ((1 * (2 - tc x) - tc x * (0 - 1)) / (2 - tc x) ^ 2) (tc x) :=
    HasDerivAt.div hi (HasDerivAt.sub (hasDerivAt_const _ (2 : ℝ)) hi) h2
  rw [← hr] at hq
  have := HasDerivAt.comp _ (hasDerivAt_chartCoord (tc (slideSq x)) _)
    (HasDerivAt.comp _ hq (hasDerivAt_chartCoord (tc x) (chartCoord (tc x) (tc x))))
  rw [hr] at this
  exact this

theorem slideSlope_pos (x : Sq) : 0 < slideSlope x := by
  have h2 : (0 : ℝ) < 2 - tc x := by linarith [(tc x).2.2]
  have hq : 0 < (1 * (2 - tc x) - tc x * (0 - 1)) / (2 - (tc x : ℝ)) ^ 2 := by
    apply div_pos _ (by positivity)
    linarith
  have hs : sgn (tc (slideSq x)) * sgn (tc x) = 1 := by
    unfold sgn
    show (if (slide (tc x) : ℝ) < 1 then (1 : ℝ) else -1) * _ = 1
    rw [if_congr (slide_lt_one_iff (tc x)) rfl rfl]
    split_ifs <;> norm_num
  unfold slideSlope
  nlinarith

theorem writtenInExtChartAt_slideSq (x : Sq) :
    writtenInExtChartAt (𝓠 2) (𝓠 2) x slideSq =ᶠ[𝓝[range (𝓠 2)] (extChartAt (𝓠 2) x x)]
      slideLocal x := by
  have hr : range (𝓠 2) = {y : ℝ² | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  have hopen : IsOpen {w : ℝ² | w 0 < 1 ∧ w 1 < 1} :=
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (𝓠 2) x ∈ {w : ℝ² | w 0 < 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    exact ⟨chartCoord_self_lt_one _, chartCoord_self_lt_one _⟩
  filter_upwards [inter_mem_nhdsWithin (range (𝓠 2)) (hopen.mem_nhds hz),
    self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.1.le hw.2.2.le, extend_chartAt_apply]
  ext i
  fin_cases i
  · simp only [sc_slideSq]
    simp [slideLocal, sc, pt, chartCoord_invol]
  · simp [slideLocal, slideCoord, tc, pt]
    rfl

theorem hasFDerivWithinAt_slideLocal (x : Sq) :
    HasFDerivWithinAt (slideLocal x) (diagonalMap ![1, slideSlope x]) (range (𝓠 2))
      (extChartAt (𝓠 2) x x) := by
  have hz : extChartAt (𝓠 2) x x 1 = chartCoord (tc x) (tc x) := by
    show (chartAt (EuclideanQuadrant 2) x).extend (𝓠 2) x 1 = _
    rw [extend_chartAt_apply]
    simp
  refine hasFDerivWithinAt_euclidean.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine HasFDerivWithinAt.congr_fderiv (f' := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) ?_ ?_
    · exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.hasFDerivWithinAt
    · exact ContinuousLinearMap.ext fun w => by simp [diagonalMap_apply]
  · have hd := hasDerivAt_slideCoord x
    rw [← hz] at hd
    have := HasDerivAt.comp_hasFDerivAt (extChartAt (𝓠 2) x x) hd
      (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt
    refine HasFDerivWithinAt.congr_fderiv this.hasFDerivWithinAt ?_
    exact ContinuousLinearMap.ext fun w => by simp [diagonalMap_apply]

theorem mfderiv_slideSq (x : Sq) :
    (mfderiv (𝓠 2) (𝓠 2) slideSq x : ℝ² →L[ℝ] ℝ²) = diagonalMap ![1, slideSlope x] := by
  have hmd : MDifferentiableAt (𝓠 2) (𝓠 2) slideSq x :=
    slideSq.contMDiff.mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hc := writtenInExtChartAt_slideSq x
  exact ((hasFDerivWithinAt_slideLocal x).congr_of_eventuallyEq hc
    (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((𝓠 2).uniqueDiffOn _ (mem_range_self _))

theorem det_diagonalMap (d : ℝ) (b : Fin 2 → ℝ²) :
    stdBasis.det (fun i => diagonalMap ![1, d] (b i)) = d * stdBasis.det b := by
  rw [det_stdBasis, det_stdBasis]
  simp [diagonalMap_apply]
  ring

theorem isPreservedBy_slideSq :
    ColouredUnitSquare.orientation.IsPreservedBy ColouredUnitSquare.orientation slideSq := by
  intro x b b' hb
  let c : Module.Basis (Fin 2) ℝ ℝ² := stdBasis.unitsSMul (chartSigns x)
  have h1 : ColouredUnitSquare.orientation.toFun x = c.orientation := rfl
  have h2 : ColouredUnitSquare.orientation.toFun (slideSq x) = c.orientation := by
    show (stdBasis.unitsSMul (chartSigns (slideSq x))).orientation = _
    rw [chartSigns_slideSq]
  rw [h1, h2]
  let bb : Module.Basis (Fin 2) ℝ ℝ² := b
  let bb' : Module.Basis (Fin 2) ℝ ℝ² := b'
  change bb.orientation = c.orientation ↔ bb'.orientation = c.orientation
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, eq_comm,
    Module.Basis.orientation_eq_iff_det_pos]
  have hb' : ⇑bb' = fun i => diagonalMap ![1, slideSlope x] (bb i) := funext fun i => by
    rw [← mfderiv_slideSq x]
    exact hb i
  show 0 < (stdBasis.unitsSMul (chartSigns x)).det bb ↔
    0 < (stdBasis.unitsSMul (chartSigns x)).det bb'
  rw [hb', Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
    det_diagonalMap, smul_eq_mul, smul_eq_mul]
  have hd := slideSlope_pos x
  rw [show ∀ k s : ℝ, k * (slideSlope x * s) = slideSlope x * (k * s) from fun k s => by ring]
  exact ⟨fun h => mul_pos hd h, fun h => pos_of_mul_pos_right h hd.le⟩


theorem colouring_eq_of_sc {S : Type} (a b : S) (x y : janichStructure.face 1)
    (h : sc (y : Sq) = sc (x : Sq)) :
    (square a b).colouring (.mk y) = (square a b).colouring (.mk x) := by
  show (if continuous_side.connectedComponentsLift (.mk y) then a else b) =
    (if continuous_side.connectedComponentsLift (.mk x) then a else b)
  rw [show (ConnectedComponents.mk y) = ((y : janichStructure.face 1) :
      ConnectedComponents (janichStructure.face 1)) from rfl,
    show (ConnectedComponents.mk x) = ((x : janichStructure.face 1) :
      ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe, Continuous.connectedComponentsLift_apply_coe]
  have hs : side y = side x := by
    unfold side
    rw [h]
  rw [hs]

theorem equivalent_slide {S : Type} (a b : S) :
    (square a b).Equivalent (square a b) blackEdges blackChart blackChart := by
  refine ⟨slideJanich, isPreservedBy_slideSq, ?_, ?_⟩
  · funext p
    show slideSq (blackChart p) = blackChart p
    have hp := p.2.1
    refine ext_coord rfl ?_
    rw [tc_slideSq]
    rcases hp with hp | hp
    · simp [blackChart, tc, pt, hp]
    · simp [blackChart, tc, pt, hp]
      norm_num
  · intro x y hxy
    exact colouring_eq_of_sc a b x y (by rw [hxy]; rfl)

theorem boolSquare_equivalent :
    boolSquare.Equivalent boolSquare blackEdges blackChart blackChart ∧
      slideJanich.toDiffeomorph (pt 0 half) ≠ pt 0 half :=
  ⟨equivalent_slide true false, slideSq_half.2⟩

theorem boolSquare_not_equivalent_swap :
    ¬ boolSquare.Equivalent (square false true) blackEdges blackChart blackChart :=
  not_equivalent_swap (a := true) (b := false) (by decide)

end SlidSquareEquivalence
