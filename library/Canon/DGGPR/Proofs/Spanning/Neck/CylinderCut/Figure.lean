/-
The coupons with legs in the balls of a cut cylinder over the sphere.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Charts
import Canon.Lemmas.DGGPR.LawsHold.Ribbons

/-!
# The figures of a cut cylinder

The drawing of a coupon with legs in a ball is shown by the chart of space as the figure
`DGGPR.Spanning.legFigure`, and on the exterior the covering carries the legs onto the vertical
ribbons over the row at the heights it covers, while no coupon meets the exterior.

## Main results

* `DGGPR.Spanning.image_eCut_legs`: the legs in the exterior go onto vertical ribbons.
* `DGGPR.Spanning.image_legFigure`: the chart shows the figure of a coupon with legs.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- The heights covered at the side `out`. -/
def sideInterval (out : Bool) : Set ℝ := if out then Ioo (1 / 5) 1 else Ioo 0 (4 / 5)

theorem sideInterval_union : sideInterval false ∪ sideInterval true = Ioo (0 : ℝ) 1 := by
  simp only [sideInterval, Bool.false_eq_true, if_false, if_true]
  exact Ioo_union_Ioo' (by norm_num) (by norm_num) |>.trans (by norm_num)

theorem openCube_subset_coneSlab : openCube ⊆ coneSlab := fun _ hp => hp.2

variable (M : CGP.UnitBall.Model) (out : Bool)

theorem ballRho_ballChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    ballRho M (ballChart M out p) = coneTime out p.2.2 ^ 2 := by
  rw [ballRho, ι_ballChart M hp]
  exact sqSum_ballCone out p

theorem ballRho_ballChart_lt_one {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    ballRho M (ballChart M out p) < 1 := by
  obtain ⟨h0, h1⟩ := coneTime_mem_Ioo (out := out) hp
  rw [ballRho_ballChart M out hp]
  exact pow_lt_one₀ h0.le h1 two_ne_zero

theorem ballChart_mem_ballShell_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    ballChart M out p ∈ ballShell M ↔ √(1 / 2) < coneTime out p.2.2 := by
  show 1 / 2 < ballRho M _ ↔ _
  rw [ballRho_ballChart M out hp,
    Real.sqrt_lt (by norm_num) (coneTime_mem_Ioo (out := out) hp).1.le]

theorem mdifferentiableAt_ballChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart M out) p :=
  ((contMDiffOn_ballChart M out).contMDiffAt (isOpen_coneSlab.mem_nhds hp)).mdifferentiableAt
    (by simp)

/-- The covering on the cone is the straight line over the point of the sphere. -/
theorem eCut_ballChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    eCut M out (ballChart M out p) =
      CGP.cylinderPoint twoSphere (sideHeight out (coneTime out p.2.2))
        (squarePoint (p.1, p.2.1)) :=
  eCut_of_eq out (coneTime_mem_Ioo (out := out) hp).1
    (by rw [ι_ballChart M hp, ballCone_eq]; rfl)

theorem spaceCone_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    spaceCone out p = spaceUnsquash out (ballCone out p) := by
  rw [← spaceSquash_spaceCone out hp, spaceUnsquash_spaceSquash]

theorem differentiableAt_spaceCone {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    DifferentiableAt ℝ (spaceCone out) p :=
  (((contDiffAt_spaceUnsquash out (ballCone_mem_ball (out := out) hp)).comp p
    (contDiff_ballCone out).contDiffAt).differentiableAt (by simp)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_coneSlab.mem_nhds hp) fun _ hq => spaceCone_eq out hq)

theorem ballChart_mem_ball_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) (r : ℝ) :
    ballChart M out p ∈ spaceChart M out '' spaceBall r ↔ spaceCone out p ∈ spaceBall r := by
  rw [← spaceChart_spaceCone M out hp, (injective_spaceChart M out).mem_set_image]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (row : List (C × Bool)) (hrow : row ≠ [])
  (φ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C))

/-- The coupon lies in the ball of radius one. -/
theorem coupon_mem_closedBall {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (legDrawing row hrow out φ).figure.2) (q : unitSquare) :
    w.1 q ∈ coneSlab ∧ ballRho M (ballChart M out (w.1 q)) ≤ 1 / 4 := by
  obtain ⟨c, rfl⟩ := hw
  have hq := q.2
  have hcube : couponSquare row.length out q ∈ coneSlab :=
    openCube_subset_coneSlab (couponSquare_mem_openCube _ _ hq)
  refine ⟨hcube, ?_⟩
  show ballRho M (ballChart M out (couponSquare row.length out q)) ≤ 1 / 4
  rw [ballRho_ballChart M _ hcube]
  have h0 := (coneTime_mem_Ioo (out := out) hcube).1
  have h1 : coneTime out (couponSquare row.length out q).2.2 ≤ 1 / 4 := by
    cases out <;> simp [coneTime, couponSquare, couponHeight] <;> linarith [hq.2.1, hq.2.2]
  nlinarith

/-- The points of the legs at one height go onto the figure over the point of the row. -/
theorem image_leg {t : ℝ} (j : Fin row.length) (ht : coneTime out t ∈ Ioo √(1 / 2) 1) :
    pushPoint (eCut M out ∘ ballChart M out) ''
        {w ∈ (legDrawing row hrow out φ).figure.1 |
          w.1 = (legPlace row.length j, 1 / 2, t)} =
      coreFigure (fun q : ℝ × twoSphere.carrier => CGP.cylinderPoint twoSphere q.1 q.2)
        (rowPoint row j)
        (sideHeight out (coneTime out t)) := by
  have hs0 := sqrt_half_mem.1
  have htt : t ∈ Ioo (0 : ℝ) 1 := by
    have hlow : 1 / 2 < coneTime out t := hs0.trans ht.1
    have hup : coneTime out t < 1 := ht.2
    cases out <;> simp [coneTime] at hlow hup ⊢ <;> constructor <;> linarith
  have hp : ((legPlace row.length j, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ coneSlab := htt
  have hs : sideHeight out (coneTime out t) ∈ Ioo (0 : ℝ) 1 := sideHeight_mem_Ioo out ht
  have hmem : ballChart M out (legPlace row.length j, 1 / 2, t) ∈ ballShell M :=
    (ballChart_mem_ballShell_iff M _ hp).2 ht.1
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_cutHeight (s := coneTime out t)
    ⟨(coneTime_mem_Ioo (out := out) hp).1, ht.2.le⟩
  have hl : HasDerivAt (fun s => sideHeight out (coneTime out s)) d t := by
    cases out
    · have h := (hder.comp t (hasDerivAt_coneTime false t)).const_sub 1
      simpa [sideHeight, outward, Function.comp_def] using h
    · have h := hder.comp t (hasDerivAt_coneTime true t)
      simpa [sideHeight, outward, Function.comp_def] using h
  refine image_at_core (legDrawing row hrow out φ)
    (Ψ := fun q : ℝ × twoSphere.carrier => CGP.cylinderPoint twoSphere q.1 q.2)
    (φ := eCut M out ∘ ballChart M out) (g := squarePoint)
    (A := fun x => (x.1, x.2.1)) (l := fun s => sideHeight out (coneTime out s))
    (γ := fun _ => (legPlace row.length j, 1 / 2)) (γ' := 0) (ν := (0, -1))
    (a := (legPlace row.length j, 1 / 2)) (v := (0, -1)) (p := rowPoint row j) (t := t)
    ?_ ?_ ?_ (by fun_prop) ?_ hl.differentiableAt (hl.deriv.symm ▸ hd) (hasDerivAt_const _ _)
    (Eventually.of_forall fun _ => rfl) ?_ ?_ (mfderiv_squarePoint row j) ?_
  · exact ((CGP.contMDiffOn_cylinderPoint twoSphere).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩)).mdifferentiableAt (by simp)
  · exact ((isLocalDiffeomorphAt_eCut out hmem).mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_ballChart M _ hp)
  · exact eventually_of_mem (isOpen_coneSlab.mem_nhds hp) fun x hx => eCut_ballChart M out hx
  · exact (contMDiff_planePoint.comp (by unfold planeOfSquare; fun_prop : ContDiff ℝ ∞
      (planeOfSquare)).contMDiff).mdifferentiable (by simp) _
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _
        ((legPlace row.length j, 1 / 2, t) : ℝ × ℝ × ℝ) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    rw [hπ.fderiv]
    simp
  · show planePoint (planeOfSquare (legPlace row.length j, 1 / 2)) = _
    rw [planeOfSquare_mk_half]
    rfl
  · -- the drawing has a point there
    set s : ℝ := if out then 4 / 3 * (t - 1 / 4) else 4 / 3 * t
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      have hlow : 1 / 2 < coneTime out t := hs0.trans ht.1
      cases out <;> simp [coneTime] at hlow <;> simp [s] <;> constructor <;>
        linarith [htt.1, htt.2]
    have hh : legHeight out s = t := by cases out <;> simp [s, legHeight] <;> ring
    refine ⟨j, s, hs', 4 / 3, by norm_num, 1, one_pos, 0, ?_⟩
    show _ = (legStrand row out j s, (4 / 3 * outward (row.get j).2) •
      deriv (legStrand row out j) s, (1 : ℝ) • ((0, -1, 0) : ℝ × ℝ × ℝ) +
        (0 : ℝ) • deriv (legStrand row out j) s, (row.get j).1)
    rw [deriv_legStrand, legStrand, hh]
    simp [rowPoint]
    ring

/-- **The legs in the exterior go onto vertical ribbons.** -/
theorem image_eCut_legs :
    pushPoint (eCut M out ∘ ballChart M out) ''
        {w ∈ (legDrawing row hrow out φ).figure.1 |
          w.1 ∈ openCube ∧ ballChart M out w.1 ∈ ballShell M} =
      ribbonsOver (fun q : ℝ × twoSphere.carrier => CGP.cylinderPoint twoSphere q.1 q.2)
        (range (rowPoint row)) (sideInterval out) := by
  ext z
  rw [mem_ribbonsOver_iff]
  constructor
  · rintro ⟨w, ⟨hw, hc, hsh⟩, rfl⟩
    obtain ⟨j, s, -, a, -, b, -, c, e⟩ := id hw
    have hw1 : w.1 = (legPlace row.length j, 1 / 2, legHeight out s) := congrArg Prod.fst e
    rw [hw1] at hc hsh
    have hp := openCube_subset_coneSlab hc
    have ht : coneTime out (legHeight out s) ∈ Ioo √(1 / 2) 1 :=
      ⟨(ballChart_mem_ballShell_iff M _ hp).1 hsh, (coneTime_mem_Ioo (out := out) hp).2⟩
    refine ⟨_, mem_range_self j, _, ?_,
      (image_leg M out row hrow φ j ht).subset (mem_image_of_mem _ ⟨hw, hw1⟩)⟩
    have h1 := (cutHeight_mem ⟨ht.1, ht.2.le⟩).1
    have h2 := cutHeight_lt_one ht
    cases out <;> simp [sideInterval, sideHeight] <;> constructor <;> linarith
  · rintro ⟨_, ⟨j, rfl⟩, v, hv, hz⟩
    obtain ⟨r, hr, hrv⟩ : ∃ r ∈ Ioo √(1 / 2) 1, sideHeight out r = v := by
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Ioo (1 / 5 : ℝ) 1, (if out then u else 1 - u) = v := by
        cases out
        · simp [sideInterval] at hv
          exact ⟨1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, by simp⟩
        · exact ⟨v, by simpa [sideInterval] using hv, rfl⟩
      obtain ⟨r, hr, rfl⟩ := surjOn_cutHeight (Ioo_subset_Ioc_self hu)
      refine ⟨r, ⟨hr.1, lt_of_le_of_ne hr.2 fun h => ?_⟩, hu'⟩
      rw [h, cutHeight_one] at hu
      exact lt_irrefl _ hu.2
    set t : ℝ := coneTime out r
    have hct : coneTime out t = r := by cases out <;> simp [t, coneTime]
    rw [← hrv, ← hct, ← image_leg M out row hrow φ j (hct.symm ▸ hr)] at hz
    obtain ⟨w, ⟨hw, hw1⟩, rfl⟩ := hz
    have htt : t ∈ Ioo (0 : ℝ) 1 := by
      have := sqrt_half_mem.1
      cases out <;> simp [t, coneTime] <;> constructor <;> linarith [hr.1, hr.2]
    have hc : w.1 ∈ openCube := by
      rw [hw1]
      exact ⟨⟨legPlace_mem_Ioo _ j, by norm_num, by norm_num⟩, htt⟩
    refine ⟨w, ⟨hw, hc, ?_⟩, rfl⟩
    rw [hw1, ballChart_mem_ballShell_iff M _ (show t ∈ Ioo (0 : ℝ) 1 from htt)]
    exact hct.symm ▸ hr.1

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  (j : M.W.carrier → X)

/-- **The chart shows the figure of the coupon with legs.** -/
theorem image_legFigure
    (hj : ∀ w, ballRho M w < 1 → MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w) :
    Figure.image (𝓡∂ (2 + 1)) (j ∘ spaceChart M out) (legFigure row hrow out φ) =
      (pushPoint (j ∘ ballChart M out) ''
          {w ∈ (legDrawing row hrow out φ).figure.1 | w.1 ∈ openCube ∧
            ballChart M out w.1 ∈ spaceChart M out '' spaceBall 4},
        {z | ∃ w ∈ (legDrawing row hrow out φ).figure.2,
          z.2 = w.2 ∧ IsSameCoupon (j ∘ ballChart M out ∘ w.1) z.1}) := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' _) = _
    rw [image_image]
    have hset : {w ∈ (legDrawing row hrow out φ).figure.1 |
        w.1 ∈ openCube ∧ spaceCone out w.1 ∈ spaceBall 4} =
        {w ∈ (legDrawing row hrow out φ).figure.1 | w.1 ∈ openCube ∧
          ballChart M out w.1 ∈ spaceChart M out '' spaceBall 4} :=
      Set.ext fun w => and_congr_right fun _ => and_congr_right fun hc =>
        (ballChart_mem_ball_iff M out (openCube_subset_coneSlab hc) 4).symm
    rw [← hset]
    refine image_congr fun w hw => ?_
    obtain ⟨-, hc, -⟩ := hw
    have hp : w.1 ∈ coneSlab := openCube_subset_coneSlab hc
    have he : (j ∘ spaceChart M out) ∘ spaceCone out =ᶠ[𝓝 w.1]
        j ∘ ballChart M out :=
      eventually_of_mem (isOpen_coneSlab.mem_nhds hp) fun x hx =>
        congrArg j (spaceChart_spaceCone M out hx)
    have hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ spaceChart M out)
        (spaceCone out w.1) := by
      refine (hj _ ?_).comp _ ((contMDiff_spaceChart M out).mdifferentiable (by simp) _)
      rw [spaceChart_spaceCone M out hp]
      exact ballRho_ballChart_lt_one M out hp
    have hd := mfderiv_comp w.1 hφ
      (differentiableAt_spaceCone out hp).mdifferentiableAt
    rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hd
    refine figurePoint_ext he.self_of_nhds ?_ ?_ _
    · exact (congrArg (fun L => L w.2.1) hd).symm
    · exact (congrArg (fun L => L w.2.2.1) hd).symm
  · ext z
    simp only [Figure.image, legFigure, Figure.map, mem_image, mem_ofPred_eq]
    have he : ∀ w ∈ (legDrawing row hrow out φ).figure.2,
        (j ∘ spaceChart M out) ∘ spaceCone out ∘ w.1 =
          j ∘ ballChart M out ∘ w.1 := fun w hw => funext fun q =>
      congrArg j (spaceChart_spaceCone M out (coupon_mem_closedBall M out row hrow φ hw q).1)
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, hw, h1, he w hw ▸ h2⟩
    · rintro ⟨w, hw, h1, h2⟩
      exact ⟨_, ⟨w, hw, rfl⟩, h1, (he w hw).symm ▸ h2⟩

end DGGPR.Spanning

end
