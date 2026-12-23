/-
The flip at the outgoing end of a surface with circles.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.FlipChart
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.FlipCurve
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.FieldTheoryResults.RTDefect.CurveFigure

/-!
# The flip

The cylinder over a surface with circles joins the surface marked with the negative sign to the
surface marked with the positive sign: over each circle a coupon coloured by the copairing lies in
the band of the circle, and its two legs, framed across the circle, run into the two marked
points.  The map of this graph takes values at an outgoing end from one sign to the other.

## Main definitions

* `FieldTheoryResults.RTDefect.IsFlipGraph`: the graphs of the flip, by their figures.
* `FieldTheoryResults.RTDefect.flipMap`: the map of the flip.

## Main results

* `FieldTheoryResults.RTDefect.exists_isFlipGraph`, `FieldTheoryResults.RTDefect.flipMap_eq`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FrobeniusNetwork
open RibbonGraphB (level outward unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)

/-- The leg of the flip over a circle towards the outgoing (`true`) or the incoming end. -/
def flipStrand (b : Fin P.count × Bool) (s : ℝ) : (BordismB.cylinder S.surface).carrier :=
  bandPoint P b.1 (flipHeight b.2 s, flipTurn s, 0)

/-- Its framing across the circle. -/
def flipFraming (b : Fin P.count × Bool) (s : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  bandFrame P b.1 (flipHeight b.2 s) (flipTurn s)

/-- The square of the coupon in space. -/
def flipBox (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (19 / 40 + q.1 / 20, (q.2 - 1) / 10, 0)

/-- The square of the coupon over a circle. -/
def flipSquare (a : Fin P.count) (q : ℝ × ℝ) : (BordismB.cylinder S.surface).carrier :=
  bandPoint P a (flipBox q)

/-- A graph of the flip: its figure consists, over every circle, of the two legs and of the coupon
coloured by the copairing. -/
def IsFlipGraph (G : CobordismGraph (S := P.marked false) (S' := P.marked true)
    (BordismB.cylinder S.surface)) : Prop :=
  G.figure = (⋃ b : Fin P.count × Bool, curveFigure (𝓡∂ (2 + 1)) (flipStrand P b)
      (flipFraming P b) (P.algebra b.1).obj (Ico 0 1),
    {w | ∃ a, w.2 = Arrow.mk (fan (P.algebra a).obj 1) ∧
      IsSameCoupon (unitSquare.domRestrict (flipSquare P a)) w.1})

/-! ### The square -/

/-- The square of the coupon is at heights inside the cylinder. -/
theorem flipBox_fst_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (flipBox q).1 ∈ Icc (19 / 40 : ℝ) (21 / 40) := by
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  constructor <;> simp only [flipBox] <;> linarith

/-- The square of the coupon is strictly inside. -/
theorem flipBox_fst_mem_Ioo {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (flipBox q).1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := flipBox_fst_mem hq
  constructor <;> linarith

/-- The derivative of the square in space. -/
theorem hasFDerivAt_flipBox (q : ℝ × ℝ) : HasFDerivAt flipBox
    (((20 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((10 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => 19 / 40 + p.1 / 20)
      ((20 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simp only [div_eq_mul_inv]
    exact ((hasFDerivAt_fst (p := q)).mul_const _).const_add _
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - 1) / 10)
      ((10 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simp only [div_eq_mul_inv]
    exact ((hasFDerivAt_snd (p := q)).sub_const 1).mul_const _
  exact h1.prodMk (h2.prodMk (hasFDerivAt_const (0 : ℝ) q))

/-- The differential of the square of the coupon. -/
theorem mfderiv_flipSquare (a : Fin P.count) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (flipSquare P a) q v : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) (flipBox q)
        (((20 : ℝ)⁻¹ * v.1, (10 : ℝ)⁻¹ * v.2, (0 : ℝ))) := by
  refine (mfderiv_comp_apply q (g := bandPoint P a) (f := flipBox)
    ((contMDiffAt_bandPoint P a (flipBox_fst_mem_Ioo hq)).mdifferentiableAt (by simp))
    (hasFDerivAt_flipBox q).differentiableAt.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_flipBox q).fderiv]
  rfl

/-- Angles closer than a full turn with the same point of the circle agree. -/
theorem eq_of_circleExp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) (h' : |x - y| ≤ 2) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  have hπ := Real.pi_gt_three
  have hm1 : m < 1 := by
    by_contra! hc
    have : (1 : ℝ) ≤ m := by exact_mod_cast hc
    nlinarith
  have hm2 : -1 < m := by
    by_contra! hc
    have : (m : ℝ) ≤ -1 := by exact_mod_cast hc
    nlinarith
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- The squares of the coupons are embedded and apart. -/
theorem flipSquare_inj {a a' : Fin P.count} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : flipSquare P a q = flipSquare P a' q') : a = a' ∧ q = q' := by
  obtain ⟨ha, h1, h2, -⟩ := bandPoint_inj P (Ioo_subset_Icc_self (flipBox_fst_mem_Ioo hq))
    (Ioo_subset_Icc_self (flipBox_fst_mem_Ioo hq')) h
  obtain ⟨-, hy0, hy1⟩ := hq
  obtain ⟨-, hy0', hy1'⟩ := hq'
  have h3 := eq_of_circleExp_eq h2 (abs_le.2 (by simp only [flipBox]; constructor <;> linarith))
  simp only [flipBox] at h1 h3
  exact ⟨ha, Prod.ext (by linarith) (by linarith)⟩

/-! ### The legs -/

/-- The legs of the flip are embedded and apart. -/
theorem flipStrand_inj {b b' : Fin P.count × Bool} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : flipStrand P b s = flipStrand P b' s') : b = b' ∧ s = s' := by
  obtain ⟨ha, h1, h2, -⟩ :=
    bandPoint_inj P (flipHeight_mem_Icc b.2 hs.2) (flipHeight_mem_Icc b'.2 hs'.2) h
  obtain ⟨w0, w1⟩ := flipTurn_mem_Icc ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨w0', w1'⟩ := flipTurn_mem_Icc ⟨by linarith [hs'.1], hs'.2⟩
  obtain ⟨hb, hss⟩ := flipHeight_inj hs.2 hs'.2 h1
    (eq_of_circleExp_eq h2 (abs_le.2 ⟨by linarith, by linarith⟩))
  exact ⟨Prod.ext ha hb, hss⟩

/-- A leg meets a square only at its foot on the top base. -/
theorem flipStrand_eq_square {b : Fin P.count × Bool} {a : Fin P.count} {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : flipStrand P b s = flipSquare P a q) :
    b.1 = a ∧ s = 0 ∧ q.2 = 1 := by
  obtain ⟨ha, h1, h2, -⟩ := bandPoint_inj P (flipHeight_mem_Icc b.2 hs.2)
    (Ioo_subset_Icc_self (flipBox_fst_mem_Ioo hq)) h
  have w0 := flipTurn_nonneg hs.1
  obtain ⟨-, w1⟩ := flipTurn_mem_Icc ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨-, hy0, hy1⟩ := id hq
  have h3 := eq_of_circleExp_eq h2 (abs_le.2 (by simp only [flipBox]; constructor <;> linarith))
  simp only [flipBox] at h3
  have hw : flipTurn s = 0 := by linarith
  rcases eq_zero_or_of_flipTurn_eq_zero hw with hz | hz
  · exact ⟨ha, hz, by linarith⟩
  · obtain ⟨m0, m1⟩ := flipBox_fst_mem hq
    rw [← show flipHeight b.2 s = (flipBox q).1 from h1] at m0 m1
    exact absurd (show flipHeight b.2 s ∈ Icc (37 / 80 : ℝ) (43 / 80) from
      ⟨by linarith, by linarith⟩)
      (flipHeight_notMem_of_flipTurn_le b.2 (by linarith) hs.2 (by linarith))

/-- The height along a leg is smooth. -/
theorem contMDiffOn_flipHeight (side : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (flipHeight side) (Icc 0 1) :=
  fun _ hs => (contDiffAt_flipHeight side hs.2).contMDiffAt.contMDiffWithinAt

/-- A leg is smooth. -/
theorem contMDiffOn_flipStrand (b : Fin P.count × Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (flipStrand P b) (Icc 0 1) :=
  contMDiffOn_bandCurve P b.1 (contMDiffOn_flipHeight b.2) (fun _ hs => flipHeight_mem_Icc b.2 hs.2)
    contDiff_flipTurn.contMDiff

/-- Within the unit interval the velocity of a leg before its end is its velocity. -/
theorem mfderivWithin_flipStrand (b : Fin P.count × Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : s ≠ 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (flipStrand P b) (Icc 0 1) s (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      curveVel (𝓡∂ (2 + 1)) (flipStrand P b) s := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (flipStrand P b) s :=
    ((contMDiffAt_bandPoint P b.1 (p := (flipHeight b.2 s, flipTurn s, 0))
      (flipHeight_mem_Ioo b.2 (lt_of_le_of_ne hs.2 hne))).comp
      (f := fun u => (flipHeight b.2 u, flipTurn u, (0 : ℝ)))
      s ((contDiffAt_flipHeight b.2 hs.2).prodMk (contDiff_flipTurn.contDiffAt.prodMk
        contDiffAt_const)).contMDiffAt).mdifferentiableAt (by simp)
  exact DFunLike.congr_fun (mfderivWithin_eq_mfderiv
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)) hd) (1 : ℝ)

/-- The velocity and the framing of a leg are independent. -/
theorem linearIndependent_flipStrand (b : Fin P.count × Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (flipStrand P b) (Icc 0 1) s (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))), flipFraming P b s] := by
  have hT := ((contDiffAt_flipHeight b.2 hs.2).differentiableAt (by simp)).hasDerivAt
  have hW := (contDiff_flipTurn.differentiable (by simp) s).hasDerivAt
  exact linearIndependent_bandFrame P b.1 (contMDiffOn_flipHeight b.2)
    (fun _ h => flipHeight_mem_Icc b.2 h.2) contDiff_flipTurn.contMDiff hs hT hW
    (deriv_flip_ne_zero b.2 hs.2)

/-- A leg leaves the top base of its coupon across it, framed on the front. -/
theorem flipStrand_leg (a : Fin P.count) (side : Bool) :
    let x : ℝ := if side then 3 / 4 else 1 / 4
    flipStrand P (a, side) 0 = flipSquare P a (x, 1) ∧
    ∃ (α : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
      v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (flipSquare P a) (x, 1) ((1 : ℝ), (0 : ℝ)) ∧
      v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (flipSquare P a) (x, 1) ((0 : ℝ), (1 : ℝ)) ∧
      0 < β ∧
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (flipStrand P (a, side)) (Icc 0 1) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))) = α • v₁ + β • v₂ ∧
      ∃ φ : ℝ × ℝ × ℝ → (BordismB.cylinder S.surface).carrier,
        φ 0 = flipStrand P (a, side) 0 ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
          (BordismB.cylinder S.surface).orientation φ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
          flipFraming P (a, side) 0 := by
  intro x
  have hx : x ∈ Icc (0 : ℝ) 1 := by cases side <;> constructor <;> simp [x] <;> norm_num
  have hq : ((x, 1) : ℝ × ℝ) ∈ unitSquare := ⟨hx, zero_le_one, le_rfl⟩
  set p : ℝ × ℝ × ℝ := (flipHeight side 0, flipTurn 0, 0) with hpdef
  have hp : flipBox (x, 1) = p := by simp [hpdef, flipBox, flipHeight_zero, x]
  have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := hp ▸ flipBox_fst_mem_Ioo hq
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) p
  have hbp := (contMDiffAt_bandPoint P a hp1).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hv : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (flipSquare P a) (x, 1) v :
      EuclideanSpace ℝ (Fin (2 + 1))) = L ((20 : ℝ)⁻¹ * v.1, (10 : ℝ)⁻¹ * v.2, 0) := fun v => by
    rw [mfderiv_flipSquare P a hq v, hp]
    rfl
  have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (flipStrand P (a, side)) (Icc 0 1) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))) = L (0, 1, 0) := by
    have hγ : HasFDerivAt (fun u => (flipHeight side u, flipTurn u, (0 : ℝ)))
        ((ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ)))) (0 : ℝ) :=
      ((hasDerivAt_flipHeight_zero side).prodMk
        ((hasDerivAt_flipTurn (by norm_num : (0 : ℝ) < 7 / 10)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).hasFDerivAt
    have h := (HasMFDerivAt.comp (g := bandPoint P a) (0 : ℝ) hbp.hasMFDerivAt
      hγ.hasMFDerivAt).hasMFDerivWithinAt.mfderivWithin
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
          (uniqueDiffOn_Icc zero_lt_one (0 : ℝ) ⟨le_rfl, zero_le_one⟩)) (s := Icc (0 : ℝ) 1)
    refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
    show L (ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  refine ⟨congrArg (bandPoint P a) hp.symm, 0, 10, _, _, rfl, rfl, by norm_num, ?_, ?_⟩
  · rw [hvel, hv, hv, zero_smul, zero_add, ← map_smul]
    refine congrArg L ?_
    norm_num
  have hdet : 0 < RibbonGraphB.det3 ((20 : ℝ)⁻¹, (0 : ℝ), (0 : ℝ)) (0, (10 : ℝ)⁻¹, 0)
      (0, 0, 1) := by
    simp [RibbonGraphB.det3]
  set f := RibbonGraphB.frameMap ((20 : ℝ)⁻¹, (0 : ℝ), (0 : ℝ)) (0, (10 : ℝ)⁻¹, 0) (0, 0, 1) with hf
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => p + f u
  have hA0 : A 0 = p := by simp [A]
  have hA : HasFDerivAt A f 0 := f.hasFDerivAt.const_add p
  have hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) (A 0) := hA0.symm ▸ hbp
  have hd : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a ∘ A) 0 u = L (f u) :=
    fun u => by
    rw [mfderiv_comp_apply 0 hP hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hA.fderiv, hA0]
    rfl
  refine ⟨bandPoint P a ∘ A, congrArg (bandPoint P a) hA0,
    hP.comp 0 hA.differentiableAt.mdifferentiableAt,
    Manifold.Orientation.PreservesAt.comp (g := bandPoint P a) (f := A)
      (hA0.symm ▸ preservesAt_bandPoint P a hp1) (RibbonGraphB.preservesAt_add_frameMap p hdet 0)
      hP hA.differentiableAt.mdifferentiableAt, ?_, ?_, ?_⟩
  · refine (hd _).trans (Eq.trans (congrArg L ?_) (hv _).symm)
    simp [hf, RibbonGraphB.frameMap_apply]
  · refine (hd _).trans (Eq.trans (congrArg L ?_) (hv _).symm)
    simp [hf, RibbonGraphB.frameMap_apply]
  · refine (hd _).trans (Eq.trans (congrArg L ?_)
      (bandFrame_eq P a (t := p.1) hp1 (flipTurn 0)).symm)
    simp [hf, RibbonGraphB.frameMap_apply]

/-- Near its end a leg runs evenly along the collar, framed with the mark. -/
theorem flipStrand_end (b : Fin P.count × Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : |s - 1| < 1 / 5) :
    (⟨flipStrand P b s, flipFraming P b s⟩ :
        TangentBundle (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier) =
      tangentMap (𝓡 2) (𝓡∂ (2 + 1)) (fun y => (if b.2 then (BordismB.cylinder S.surface).outCollar
          else (BordismB.cylinder S.surface).inCollar) (halfLineMk (39 / 2 * |s - 1|), y))
        ⟨(P.mark b.2 b.1).pt, (P.mark b.2 b.1).vec⟩ := by
  obtain ⟨a, side⟩ := b
  rw [abs_lt] at h
  have h23 : 4 / 5 ≤ s := by linarith
  have hw : flipTurn s = 0 := flipTurn_of_ge h23
  have hd : 39 / 2 * |s - 1| = flipDepth s := by
    rw [abs_of_nonpos (by linarith [hs.2]), flipDepth_of_ge (by linarith)]
    ring
  have hu : 0 ≤ flipDepth s := (flipDepth_mem_Icc hs.2).1
  have hc : (fun y => (if side then (BordismB.cylinder S.surface).outCollar
      else (BordismB.cylinder S.surface).inCollar) (halfLineMk (39 / 2 * |s - 1|), y)) =
      CGP.cylinderPoint S.surface (flipHeight side s) := by
    funext y
    rw [hd]
    cases side
    · exact CGP.cylinder_inCollar_eq S.surface hu y
    · exact CGP.cylinder_outCollar_eq S.surface hu y
  rw [hc]
  set t := flipHeight side s
  set g : ℝ → S.surface.carrier := fun r => P.annulus a (1, r)
  have hg : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) g 0 _ :=
    ((P.isLocalDiffeomorph a).contMDiff.mdifferentiableAt
      (x := ((1 : Circle), (0 : ℝ))) (by simp)).hasMFDerivAt.comp (0 : ℝ)
        ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (1 : Circle) (0 : ℝ)).prodMk
          (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)))
  have hcp : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (CGP.cylinderPoint S.surface t) (g 0) :=
    ((cylinderDiffeomorph S.surface).symm.contMDiff.comp
      ((contMDiff_const (c := Set.projIcc (0 : ℝ) 1 zero_le_one t)).prodMk
        contMDiff_id)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show bandPoint P a (t, flipTurn s, 0) = CGP.cylinderPoint S.surface t (P.annulus a (1, 0))
    simp [bandPoint, hw]
  · show bandFrame P a t (flipTurn s) = mfderiv (𝓡 2) (𝓡∂ (2 + 1))
      (CGP.cylinderPoint S.surface t) (g 0) (P.mark side a).vec
    have hfun : (fun r => bandPoint P a (t, flipTurn s, r)) =
        CGP.cylinderPoint S.surface t ∘ g := by
      funext r
      simp [bandPoint, hw, g]
    rw [bandFrame, hfun]
    refine (mfderiv_comp_apply (0 : ℝ) hcp hg.mdifferentiableAt (1 : ℝ)).trans ?_
    exact congrArg _ (DFunLike.congr_fun hg.mfderiv (1 : ℝ))

/-! ### The graph -/

/-- The legs of the flip, numbered. -/
def flipIndex (n : ℕ) : Fin n × Bool ≃ Fin (Fintype.card (Fin n × Bool)) :=
  Fintype.equivFin _

/-- The ribbons and coupons of the flip. -/
def flipShape (n : ℕ) : RibbonGraphB where
  ribbons := Fintype.card (Fin n × Bool)
  coupons := n
  dir _ := true
  annular _ := false
  legs c top :=
    if top then [(flipIndex n (c, false), false), (flipIndex n (c, true), false)] else []
  legs_nodup c top := by cases top <;> simp
  legs_disjoint c top c' top' hne := by
    cases top <;> cases top' <;>
      simp_all [List.disjoint_left, eq_comm]
  annular_not_leg := by simp

/-- The near end of a leg is attached to the top base of its coupon. -/
theorem mem_legs_flipShape {n : ℕ} (c : Fin n) (side : Bool) :
    (flipIndex n (c, side), false) ∈ (flipShape n).legs c true := by
  cases side
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The free bases of the flip are the far ends of the legs. -/
theorem isFree_flipShape {n : ℕ} (r : Fin (Fintype.card (Fin n × Bool))) (e : Bool) :
    (flipShape n).IsFree (r, e) ↔ e = true := by
  obtain ⟨⟨c, side⟩, rfl⟩ := (flipIndex n).surjective r
  constructor
  · intro h
    by_contra he
    rw [Bool.not_eq_true] at he
    subst he
    exact h.2 c true (mem_legs_flipShape c side)
  · rintro rfl
    exact ⟨rfl, fun c' top h => by
      cases top
      · exact List.not_mem_nil h
      · rcases List.mem_cons.1 h with h | h
        · exact Bool.noConfusion (congrArg Prod.snd h)
        · exact Bool.noConfusion (congrArg Prod.snd (List.mem_singleton.1 h))⟩

/-- The colours of the flip. -/
def flipColouring : (flipShape P.count).Colouring C where
  ribbon r := (P.algebra ((flipIndex P.count).symm r).1).obj
  coupon c := eqToHom (by simp [RibbonGraphB.baseColour, flipShape, RibbonGraphB.tensorList]) ≫
    fan (P.algebra c).obj 1 ≫
    eqToHom (by simp [RibbonGraphB.baseColour, flipShape, RibbonGraphB.tensorList,
      RibbonGraphB.legColour, RibbonGraphB.upward])

/-- **The flip exists.** -/
theorem exists_isFlipGraph : ∃ G, IsFlipGraph P G := by
  set e := flipIndex P.count
  let R : DefectTQFT.BordismRibbons (P.marked false) (P.marked true)
      (BordismB.cylinder S.surface) :=
    { graph := flipShape P.count
      colouring := flipColouring P
      strand := fun r => flipStrand P (e.symm r)
      framing := fun r s => flipFraming P (e.symm r) s
      plaque := flipSquare P
      annular_eq := fun _ => rfl
      strand_contMDiffOn := fun r => contMDiffOn_flipStrand P _
      framing_contMDiffOn := fun r => contMDiffOn_bandFrame P _ (contMDiffOn_flipHeight _)
        (fun _ hs => flipHeight_mem_Icc _ hs.2) contDiff_flipTurn.contMDiff
      framing_independent := fun r s hs => linearIndependent_flipStrand P _ hs
      plaque_contMDiffOn := fun c => ⟨{q | (flipBox q).1 ∈ Ioo (0 : ℝ) 1},
        isOpen_Ioo.preimage (by unfold flipBox; fun_prop), fun _ hq => flipBox_fst_mem_Ioo hq,
        fun q hq => ((contMDiffAt_bandPoint P c hq).comp q
          (show ContDiff ℝ ∞ flipBox by
            unfold flipBox
            fun_prop).contMDiff.contMDiffAt).contMDiffWithinAt⟩
      plaque_immersion := fun c q hq v w h => by
        have h' := (bijective_mfderiv_bandPoint P c (flipBox_fst_mem_Ioo hq)).1
          ((mfderiv_flipSquare P c hq v).symm.trans (h.trans (mfderiv_flipSquare P c hq w)))
        exact Prod.ext (mul_left_cancel₀ (by norm_num) (congrArg (fun u : ℝ × ℝ × ℝ => u.1) h'))
          (mul_left_cancel₀ (by norm_num) (congrArg (fun u : ℝ × ℝ × ℝ => u.2.1) h'))
      plaque_interior := fun c q hq => bandPoint_mem_interior P c (flipBox_fst_mem_Ioo hq)
      strand_interior := fun r s hs hfree => bandPoint_mem_interior P _
        (flipHeight_mem_Ioo _
          (lt_of_le_of_ne hs.2 (hfree true ((isFree_flipShape r true).2 rfl))))
      strand_injective := fun r r' s hs s' hs' h => by
        obtain ⟨h1, h2⟩ := flipStrand_inj P hs hs' h
        exact ⟨e.symm.injective h1, h2⟩
      plaque_injective := fun c c' q hq q' hq' h => flipSquare_inj P hq hq' h
      strand_plaque := fun r c s hs q hq h => by
        obtain ⟨⟨a, side⟩, rfl⟩ := e.surjective r
        obtain ⟨h1, h2, h3⟩ := flipStrand_eq_square P hs hq h
        rw [Equiv.symm_apply_apply] at h1
        subst h1
        exact ⟨false, true, mem_legs_flipShape a side, h2, h3⟩
      legs_attached := fun c top => by
        cases top
        · exact ⟨[], List.sortedLT_iff_pairwise.2 .nil, by simp, .nil⟩
        · refine ⟨[1 / 4, 3 / 4], by simp [List.sortedLT_iff_pairwise]; norm_num,
            by simp; norm_num, ?_⟩
          have h : ∀ side : Bool, _ := fun side => flipStrand_leg P c side
          show List.Forall₂ _ [(e (c, false), false), (e (c, true), false)] _
          refine .cons ?_ (.cons ?_ .nil) <;>
          · rw [show e.symm (e _) = _ from e.symm_apply_apply _]
            obtain ⟨hpos, α, β, v₁, v₂, h1, h2, hβ, hvel, hbox⟩ := h _
            refine ⟨hpos, α, β, v₁, v₂, h1, h2, hβ, ?_, hbox⟩
            have hout : outward true = 1 ∧ -outward false = 1 := by simp [outward]
            rw [hout.1, hout.2, mul_one]
            exact (one_smul ℝ _).trans hvel
      free_end := fun b hb => by
        obtain ⟨r, f⟩ := b
        obtain rfl := (isFree_flipShape r f).1 hb
        obtain ⟨⟨a, side⟩, rfl⟩ := e.surjective r
        have hend := fun s (hs : s ∈ Icc (0 : ℝ) 1) (h : |s - 1| < 1 / 5) =>
          flipStrand_end P (a, side) hs h
        have h1 := congrArg (fun z => z.proj) (hend 1 ⟨zero_le_one, le_rfl⟩ (by norm_num))
        simp only [tangentMap, sub_self, abs_zero, mul_zero] at h1
        refine ⟨side, ?_⟩
        rw [show e.symm (e (a, side)) = (a, side) from e.symm_apply_apply _]
        simp only [level, if_true]
        cases side
        · exact ⟨P.mark false a, mem_range_self a, by simp [flipColouring, e, CircleModel.mark],
            rfl, h1, 1 / 5, by norm_num, 39 / 2, by norm_num, hend⟩
        · exact ⟨P.mark true a, mem_range_self a, by simp [flipColouring, e, CircleModel.mark],
            rfl, h1, 1 / 5, by norm_num, 39 / 2, by norm_num, hend⟩
      marks_bottom := by
        rintro _ ⟨a, rfl⟩
        have h1 := congrArg (fun z => z.proj)
          (flipStrand_end P (a, false) ⟨zero_le_one, le_rfl⟩ (s := 1) (by norm_num))
        simp only [tangentMap, sub_self, abs_zero, mul_zero] at h1
        refine ⟨(e (a, false), true), (isFree_flipShape _ _).2 rfl, ?_⟩
        simp only [Equiv.symm_apply_apply, level, if_true]
        exact h1
      marks_top := by
        rintro _ ⟨a, rfl⟩
        have h1 := congrArg (fun z => z.proj)
          (flipStrand_end P (a, true) ⟨zero_le_one, le_rfl⟩ (s := 1) (by norm_num))
        simp only [tangentMap, sub_self, abs_zero, mul_zero] at h1
        refine ⟨(e (a, true), true), (isFree_flipShape _ _).2 rfl, ?_⟩
        simp only [Equiv.symm_apply_apply, level, if_true]
        exact h1 }
  obtain ⟨G, hG, -⟩ := R.exists_cobordismGraph
  have harr : ∀ c, Arrow.mk (R.colouring.coupon c) = Arrow.mk (fan (P.algebra c).obj 1) :=
    fun c => Arrow.ext
      (show (flipShape P.count).baseColour (flipColouring P).ribbon c false = 𝟙_ C by
        simp [RibbonGraphB.baseColour, flipShape, RibbonGraphB.tensorList])
      (show (flipShape P.count).baseColour (flipColouring P).ribbon c true =
          RibbonGraphB.tensorList (List.replicate (1 + 1) (P.algebra c).obj) by
        simp [RibbonGraphB.baseColour, flipShape, flipColouring, RibbonGraphB.tensorList,
          RibbonGraphB.legColour, RibbonGraphB.upward]) rfl
  refine ⟨G, hG.trans (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩))⟩
  · rintro ⟨r, s, hs, α, hα, β, hβ, γ, hint, rfl⟩
    have hne : s ≠ 1 := by
      rintro rfl
      obtain ⟨⟨a, side⟩, rfl⟩ := e.surjective r
      refine Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hint ?_
      rw [(BordismB.cylinder S.surface).boundary_eq]
      have h1 := congrArg (fun z => z.proj)
        (flipStrand_end P (a, side) ⟨zero_le_one, le_rfl⟩ (s := 1) (by norm_num))
      simp only [tangentMap, sub_self, abs_zero, mul_zero] at h1
      show flipStrand P (e.symm (e (a, side))) 1 ∈ _
      rw [Equiv.symm_apply_apply, h1]
      cases side
      · exact Or.inl (mem_image_of_mem _ (by simp [halfLineMk]))
      · exact Or.inr (mem_image_of_mem _ (by simp [halfLineMk]))
    refine mem_iUnion.2 ⟨e.symm r, s, ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩, α, hα, β, hβ, γ, ?_⟩
    simp only [R, flipShape, flipColouring, mfderivWithin_flipStrand P _ hs hne, outward, if_true,
      mul_one, e]
    rfl
  · intro hz
    obtain ⟨b, s, hs, α, hα, β, hβ, γ, rfl⟩ := mem_iUnion.1 hz
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    obtain ⟨r, rfl⟩ := e.symm.surjective b
    refine ⟨r, s, hs', α, hα, β, hβ, γ,
      bandPoint_mem_interior P _ (flipHeight_mem_Ioo _ hs.2), ?_⟩
    simp only [R, flipShape, flipColouring, mfderivWithin_flipStrand P _ hs' hs.2.ne, outward,
      if_true, mul_one, e]
    rfl
  · rintro ⟨c, hw, hsame⟩
    exact ⟨c, hw.trans (harr c), hsame⟩
  · rintro ⟨c, hw, hsame⟩
    exact ⟨c, hw.trans (harr c).symm, hsame⟩

/-! ### The map -/

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] {D : k}

/-- The map of the flip, of weight `0`. -/
def flipMap (Z : RTTheory k θ D) (P : CircleModel θ S) :
    Z.obj (P.marked false) ⟶ Z.obj (P.marked true) :=
  Z.map ⟨BordismB.cylinder S.surface, (exists_isFlipGraph P).choose, 0⟩

/-- **Every graph of the flip has the map of the flip.** -/
theorem flipMap_eq (Z : RTTheory k θ D)
    {G : CobordismGraph (S := P.marked false) (S' := P.marked true)
      (BordismB.cylinder S.surface)} (hG : IsFlipGraph P G) :
    flipMap Z P = Z.map (S := P.marked false) (T := P.marked true)
      ⟨BordismB.cylinder S.surface, G, 0⟩ := by
  refine Z.isGraphTQFT.1.map_congr _ _ ⟨Diffeomorph.refl _ _ _,
    ⟨fun x => (BordismB.cylinder S.surface).orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, rfl⟩
  refine Eq.trans ?_ ((exists_isFlipGraph P).choose_spec.trans hG.symm)
  refine Prod.ext ?_ (Set.image_id _)
  change (fun z => _) '' _ = _
  convert Set.image_id ((exists_isFlipGraph P).choose.figure.1) using 2
  simp only [Diffeomorph.coe_refl, mfderiv_id]
  rfl

end FieldTheoryResults.RTDefect

end
