/-
The straight points in the slab at the seam, read back from the box.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnStrands
import Canon.Homfly.GraphBasis.Proofs.Spanning.ChartLift
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamSlab

/-!
# The box of the slab at the seam

The reading of the slab at the seam in the box is a diffeomorphism of space onto an open set,
which reverses the orientation and keeps straight points of the hexagon in the open square.

## Main results

* `FieldTheoryResults.Orbifold.det3_seamBox_neg`: the box reverses the orientation.
* `FieldTheoryResults.Orbifold.seamRead_mem_openSquare`: the hexagon is shown in the square.
* `FieldTheoryResults.Orbifold.exists_seamCoordinates`: the inverse.
-/

open Set Filter Function Topology RibbonGraphB Manifold
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPoint seamSlope screen screenTime
  screenPage seamBump plateauSum columnDepth straightPos slant)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule slots)
open SkeinStructure.GraphBasis (fderiv_planeLine)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

/-- The corrected screen of a point of space. -/
def correctedScreen (E : BookScene C) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  C.correct E.margin E.seamTime E.seamRoom E.saturation (screen n E.margin p)

/-- The correction keeps the height. -/
theorem correctedScreen_height (E : BookScene C) (p : ℝ × ℝ × ℝ) :
    (correctedScreen E p).2.2 = (1 - E.margin - p.2.2) / (1 - 2 * E.margin) :=
  rfl

theorem contDiff_correctedScreen (E : BookScene C) : ContDiff ℝ ∞ (correctedScreen E) :=
  E.contDiff_correct.comp (Coordinates.contDiff_screen n _)

/-- The place of a straight point is the corrected screen at the time zero. -/
theorem seamRead_eq_correctedScreen (E : BookScene C) (q : ℝ × ℝ) :
    seamRead E ⟨q.1, q.2⟩ =
      ((correctedScreen E (q.1, q.2, 0)).1, (correctedScreen E (q.1, q.2, 0)).2.1) :=
  seamRead_eq E _

/-- The box of the slab is the place and an affine height. -/
theorem seamBox_eq (E : BookScene C) (t₂ : ℝ) :
    seamBox E t₂ = fun y => ((seamRead E ⟨y.1, y.2.1⟩).1, (seamRead E ⟨y.1, y.2.1⟩).2,
      (E.margin - y.2.2) / (E.margin - t₂)) :=
  rfl

theorem contDiff_seamRead_pair (E : BookScene C) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩ := by
  simp only [seamRead_eq_correctedScreen]
  have h := (contDiff_correctedScreen E).comp (contDiff_fst.prodMk
    (contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ)) (E := ℝ × ℝ))))
  exact (contDiff_fst.comp h).prodMk (contDiff_fst.comp (contDiff_snd.comp h))

theorem contDiff_seamBox (E : BookScene C) (t₂ : ℝ) : ContDiff ℝ ∞ (seamBox E t₂) := by
  have h := (contDiff_seamRead_pair E).comp
    (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))))
  rw [seamBox_eq]
  exact (contDiff_fst.comp h).prodMk ((contDiff_snd.comp h).prodMk
    ((contDiff_const.sub (contDiff_snd.comp contDiff_snd)).div_const _))

/-- Distinct straight points have distinct places. -/
theorem seamRead_injective (E : BookScene C) : Injective (seamRead E) := fun z z' e => by
  have h : correctedScreen E (z.re, z.im, 0) = correctedScreen E (z'.re, z'.im, 0) := by
    rw [show z = ⟨z.re, z.im⟩ from rfl, show z' = ⟨z'.re, z'.im⟩ from rfl,
      seamRead_eq_correctedScreen E (z.re, z.im), seamRead_eq_correctedScreen E (z'.re, z'.im),
      Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext e.2 (by rw [correctedScreen_height, correctedScreen_height]))
  have h' := Coordinates.screen_injective n E.one_sub_pos.ne' (E.injective_correct h)
  exact Complex.ext (congrArg Prod.fst h') (congrArg (fun p => p.2.1) h')

theorem seamBox_injective (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin) :
    Injective (seamBox E t₂) := fun p p' e => by
  simp only [seamBox, Prod.mk.injEq] at e
  have hz := seamRead_injective E (Prod.ext e.1 e.2.1)
  have ht' := e.2.2
  rw [div_left_inj' (sub_pos.2 ht).ne'] at ht'
  exact Prod.ext (Complex.ext_iff.1 hz).1 (Prod.ext (Complex.ext_iff.1 hz).2 (by linarith))

/-- The places keep the orientation of the plane. -/
theorem area_seamRead_pos (E : BookScene C) (q : ℝ × ℝ) :
    0 < CGP.GluingExists.area (fderiv ℝ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) q (1, 0))
      (fderiv ℝ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) q (0, 1)) := by
  set p : ℝ × ℝ × ℝ := (q.1, q.2, 0) with hp
  set D := fderiv ℝ (correctedScreen E) p with hDdef
  have hD : HasFDerivAt (correctedScreen E) D p :=
    ((contDiff_correctedScreen E).differentiable (by simp) p).hasFDerivAt
  set ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) with hι
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => correctedScreen E (q.1, q.2, 0)) (D.comp ι) q :=
    hD.comp q (f := fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ)) ι.hasFDerivAt
  have hpair : HasFDerivAt (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) _ q :=
    (hcomp.fst.prodMk hcomp.snd.fst).congr_of_eventuallyEq
      (Eventually.of_forall fun q => seamRead_eq_correctedScreen E q)
  rw [hpair.fderiv]
  -- the third row of the differential
  have h3 : ∀ v : ℝ × ℝ × ℝ, (D v).2.2 = -v.2.2 / (1 - 2 * E.margin) := fun v => by
    have e : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (1 - E.margin - y.2.2) / (1 - 2 * E.margin))
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp D)) p :=
      hD.snd.snd.congr_of_eventuallyEq (Eventually.of_forall fun y =>
        (correctedScreen_height E y).symm)
    have e' : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (1 - E.margin - y.2.2) / (1 - 2 * E.margin))
        _ p := (((hasFDerivAt_snd (𝕜 := ℝ)).comp p hasFDerivAt_snd).const_sub
          (1 - E.margin)).mul_const (1 - 2 * E.margin)⁻¹
    have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L v) (e.unique e')
    simpa [div_eq_inv_mul, mul_comm] using this
  have hdet : det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) < 0 := by
    have hs := (Coordinates.contDiff_screen n E.margin).differentiable (by simp)
    rw [hDdef, show correctedScreen E = C.correct E.margin E.seamTime E.seamRoom E.saturation ∘
      screen n E.margin from rfl,
      fderiv_comp p (E.contDiff_correct.differentiable (by simp) _) (hs p)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_neg_of_pos_of_neg (E.det_correct _) (Coordinates.det3_screen_neg n E.one_sub_pos p)
  have hi : 0 < (1 - 2 * E.margin)⁻¹ := inv_pos.2 E.one_sub_pos
  simp only [det3, h3, neg_zero, zero_div, neg_div, one_div] at hdet
  simp only [CGP.GluingExists.area, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hι,
    _root_.zero_apply]
  nlinarith

/-- **The box reverses the orientation.** -/
theorem det3_seamBox_neg (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (seamBox E t₂) p (1, 0, 0)) (fderiv ℝ (seamBox E t₂) p (0, 1, 0))
      (fderiv ℝ (seamBox E t₂) p (0, 0, 1)) < 0 := by
  rw [(fderiv_planeLine (x := p) ((contDiff_seamRead_pair E).differentiable (by simp) _)
    ((show DifferentiableAt ℝ (fun t : ℝ => (E.margin - t) / (E.margin - t₂)) p.2.2 by fun_prop))
    (F := seamBox E t₂) (Eventually.of_forall fun _ => rfl)).2.2,
    (show HasDerivAt (fun t : ℝ => (E.margin - t) / (E.margin - t₂)) (-1 / (E.margin - t₂)) p.2.2
      from ((hasDerivAt_id p.2.2).const_sub E.margin).div_const _).deriv]
  exact mul_neg_of_pos_of_neg (area_seamRead_pos E _)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.2 ht))

/-- At one time at most one plateau is up, so their weighted sum is at most the largest weight. -/
theorem abs_plateauSum_le {ι : Type*} [Fintype ι] {q : ι → ℂ} {v : ι → ℝ} {ρ c : ℝ} (hρ : 0 < ρ)
    (hq : Pairwise fun i j => 3 * ρ ≤ |(q i).re - (q j).re|) (hc : 0 ≤ c) (hv : ∀ i, |v i| ≤ c)
    (y : ℝ) : |plateauSum q v ρ y| ≤ c := by
  classical
  have hnear : ∀ k, Coordinates.plateau ρ (y - (q k).re) ≠ 0 → |y - (q k).re| < 3 / 2 * ρ :=
      fun k hk => by
    by_contra h
    refine hk (Real.smoothTransition.zero_of_nonpos ?_)
    have : (3 / 2 : ℝ) ≤ |(y - (q k).re) / ρ| := by
      rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
      exact not_lt.1 h
    nlinarith [sq_abs ((y - (q k).re) / ρ)]
  rcases exists_or_forall_not (fun i => Coordinates.plateau ρ (y - (q i).re) ≠ 0) with ⟨i, hi⟩ | h
  · rw [plateauSum, Finset.sum_eq_single i (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ i) h, abs_mul, Coordinates.plateau,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hv i)
    · by_contra hne
      have := hq hj
      have := hnear j fun h => hne (by rw [h, mul_zero])
      have := hnear i hi
      linarith [abs_sub_le (q j).re y (q i).re, abs_sub_comm y (q j).re]
  · rw [plateauSum, Finset.sum_eq_zero fun i _ => by rw [not_not.1 (h i), mul_zero]]
    simpa using hc

/-- **The hexagon is shown in the square.** -/
theorem seamRead_mem_openSquare (E : BookScene C) {z : ℂ}
    (hz : z ∈ Coordinates.openHexagon n) : seamRead E z ∈ openSquare := by
  have him := Coordinates.abs_im_straightPos_lt hz
  obtain ⟨-, hY⟩ := Coordinates.screen_mem (ε := E.margin) (p := (z.re, z.im, 0)) hz
  have hs := E.seamTime_pos
  set x := screen n E.margin (z.re, z.im, 0) with hx
  have hb : seamBump E.seamTime (screenTime E.margin x) = 1 := by
    rw [hx, Coordinates.screenTime_screen n E.one_sub_pos.ne']
    exact Coordinates.seamBump_eq_one hs E.seamTime_le_quarter (by simpa using hs.le)
  have hd : ∀ u, columnDepth C.point (fun k => windowTime (bookFlips w).length k.1 0) s.slopes
      C.width C.duration (screenTime E.margin x) u = 0 := fun u => by
    rw [hx, Coordinates.screenTime_screen n E.one_sub_pos.ne']
    exact (E.depth_le 0 u).2 ⟨0, by simpa using mul_pos two_pos hs⟩
  have hsum := abs_plateauSum_le (q := fun i => seamPoint n (.inl i)) E.seamRoom_pos
    (fun i j h => E.seam_apart (Sum.inl_injective.ne h)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (fun i => Coordinates.abs_seamPoint_im_le (.inl i)) (screenPage n x).re
  have e : (correctedScreen E (z.re, z.im, 0)).1 = 1 / 2 - (straightPos n z).im +
      plateauSum (fun i => seamPoint n (.inl i)) (fun i => (seamPoint n (.inl i)).im) E.seamRoom
        (screenPage n x).re := by
    show (Coordinates.seamScreen n _ _ _ _ _ _ x).1 + _ = _
    rw [show (Coordinates.seamScreen n E.margin (fun i => seamPoint n (.inl i)) (seamSlope n)
        E.seamTime E.seamRoom E.saturation x).2.2 = x.2.2 from rfl]
    have hd' := hd
    simp only [screenTime] at hd'
    rw [hd', add_zero]
    simp only [Coordinates.seamScreen, Coordinates.seamShift, hb, one_mul, screenPage]
    simp [hx, screen, slant, straightPoint]
    ring
  obtain ⟨a₀, a₁⟩ := abs_lt.1 him
  obtain ⟨b₀, b₁⟩ := abs_le.1 hsum
  obtain ⟨c₀, c₁⟩ := abs_lt.1
    (show |(correctedScreen E (z.re, z.im, 0)).2.1 - x.2.1| < 1 / 10 from E.correct_near x)
  rw [show z = ⟨z.re, z.im⟩ from rfl, seamRead_eq_correctedScreen E (z.re, z.im)]
  refine ⟨?_, ?_⟩
  · show (correctedScreen E (z.re, z.im, 0)).1 ∈ _
    rw [e]
    constructor <;> linarith
  · exact ⟨by linarith [hY.1], by linarith [hY.2]⟩

/-- **The inverse of the box**: smooth on the open image, with negative frames. -/
theorem exists_seamCoordinates (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin) :
    IsOpen (range (seamBox E t₂)) ∧ ∃ S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiffOn ℝ ∞ S (range (seamBox E t₂)) ∧ (∀ p, S (seamBox E t₂ p) = p) ∧
      ∀ y ∈ range (seamBox E t₂), det3 (fderiv ℝ S y (1, 0, 0)) (fderiv ℝ S y (0, 1, 0))
        (fderiv ℝ S y (0, 0, 1)) < 0 := by
  have hinj := seamBox_injective E ht
  obtain ⟨ho, hS⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    (contDiff_seamBox E t₂).contDiffOn hinj.injOn fun x _ =>
      have hi := DefectTQFT.TetraSystem.injective_of_det3_ne_zero _ (det3_seamBox_neg E ht x).ne
      ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (seamBox E t₂) x).toLinearMap) hi⟩
  rw [image_univ] at ho hS
  set S := invFunOn (seamBox E t₂) univ
  have hleft : ∀ p, S (seamBox E t₂ p) = p := fun p =>
    hinj (invFunOn_eq ⟨p, trivial, rfl⟩)
  refine ⟨ho, S, hS, hleft, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hSd : DifferentiableAt ℝ S (seamBox E t₂ p) :=
    (hS.contDiffAt (ho.mem_nhds (mem_range_self p))).differentiableAt (by simp)
  set A := fderiv ℝ S (seamBox E t₂ p)
  set B := fderiv ℝ (seamBox E t₂) p
  have e : ∀ v, A (B v) = v := fun v => by
    have := (hSd.hasFDerivAt.comp p (differentiable_seamBox E t₂ p).hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall hleft))
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) this
  have h : det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) *
      det3 (B (1, 0, 0)) (B (0, 1, 0)) (B (0, 0, 1)) = 1 := by
    rw [← det3_map, e, e, e]
    simp [det3]
  nlinarith [det3_seamBox_neg E ht p]

end FieldTheoryResults.Orbifold

end
