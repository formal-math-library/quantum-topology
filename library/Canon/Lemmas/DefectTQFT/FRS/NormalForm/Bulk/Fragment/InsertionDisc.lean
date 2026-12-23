/-
The discs of the insertions in their frames.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.DiscShape
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.DiscParam
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar

/-!
# Insertion discs

A frame at a bulk insertion, read in the disc coordinates, parametrises a round disc around the
insertion of radius `24 / 5`.

## Main definitions

* `DefectTQFT.FRS.BulkFrame.insertionDisc`: the disc.

## Main results

* `DefectTQFT.FRS.BulkFrame.insertionDisc_spec`: its centre, radius, points and coordinates.
* `DefectTQFT.FRS.BulkFrame.mem_shrink_insertionDisc`: the concentric discs and circles.
-/

open CategoryTheory Set Metric Function
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The centre of the discs of insertions, in their coordinates. -/
def discCentre : Net.Plane :=
  !₂[(6 : ℝ), 0]

/-- The coordinates of a point of a frame in the disc of the insertion. -/
def insertionPoint (q : ℝ × ℝ) : Net.Plane :=
  !₂[q.1 - lineShift q.2 + 6, q.2]

/-- The point of a frame with given coordinates in the disc. -/
def discPointInv (z : Net.Plane) : ℝ × ℝ :=
  rebend (z 0 - 6, z 1)

theorem discPointInv_discPoint (q : ℝ × ℝ) : discPointInv (insertionPoint q) = q := by
  simp [discPointInv, insertionPoint, rebend]

theorem discPoint_discPointInv (z : Net.Plane) : insertionPoint (discPointInv z) = z := by
  ext i
  fin_cases i <;> simp [discPointInv, insertionPoint, rebend]

theorem contDiff_discPointInv : ContDiff ℝ ∞ discPointInv :=
  contDiff_rebend.comp (((EuclideanSpace.proj (0 : Fin 2) : Net.Plane →L[ℝ] ℝ).contDiff.sub
    contDiff_const).prodMk (EuclideanSpace.proj (1 : Fin 2) : Net.Plane →L[ℝ] ℝ).contDiff)

theorem contDiff_insertionPoint : ContDiff ℝ ∞ insertionPoint := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact ((contDiff_fst.sub (contDiff_lineShift.comp contDiff_snd)).add contDiff_const)
  · exact contDiff_snd

theorem discPoint_sub (q : ℝ × ℝ) :
    insertionPoint q - discCentre = !₂[q.1 - lineShift q.2, q.2] := by
  ext i
  fin_cases i <;> simp [insertionPoint, discCentre]

theorem dist_discPoint (q : ℝ × ℝ) : dist (insertionPoint q) discCentre = √(discSq q) := by
  rw [dist_eq_norm, discPoint_sub, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, discSq]

theorem discSq_nonneg (q : ℝ × ℝ) : 0 ≤ discSq q := by
  unfold discSq
  positivity

theorem mem_ball_discPoint {q : ℝ × ℝ} {r : ℝ} (hr : 0 < r) :
    insertionPoint q ∈ ball discCentre r ↔ discSq q < r ^ 2 := by
  rw [mem_ball, dist_discPoint, Real.sqrt_lt' hr]

theorem mem_closedBall_discPoint {q : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    insertionPoint q ∈ closedBall discCentre r ↔ discSq q ≤ r ^ 2 := by
  rw [mem_closedBall, dist_discPoint, Real.sqrt_le_left hr]

theorem mem_sphere_discPoint {q : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    insertionPoint q ∈ sphere discCentre r ↔ discSq q = r ^ 2 := by
  rw [mem_sphere, dist_discPoint, Real.sqrt_eq_iff_eq_sq (discSq_nonneg q) hr]

theorem mem_frameRect_of_discSq {q : ℝ × ℝ} (h : discSq q ≤ 25) : q ∈ frameRect := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_of_discSq_le h
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

namespace BulkFrame

variable (F : BulkFrame X b)

theorem exists_insertionDisc :
    ∃ U : Net.Disc X.carrier, U.centre = discCentre ∧ U.radius = 24 / 5 ∧
      U.chart.source = (fun z => F (discPointInv z)) '' ball discCentre 5 ∧
      U.carrier = F '' {q | discSq q ≤ 576 / 25} ∧
      U.carrier ⊆ (𝓡∂ 2).interior X.carrier ∧
      ∀ q, discSq q < 25 → U.coord (F q) = insertionPoint q := by
  have hdom : ∀ z ∈ ball discCentre 5, discPointInv z ∈ F.dom := fun z hz => by
    refine F.rect_subset (mem_frameRect_of_discSq ?_)
    rw [← discPoint_discPointInv z, mem_ball_discPoint (by norm_num)] at hz
    linarith
  have hsm : ∀ z ∈ ball discCentre 5,
      ContMDiffAt 𝓘(ℝ, Net.Plane) (𝓡∂ 2) ∞ (fun z => F (discPointInv z)) z := fun z hz =>
    (F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds (hdom z hz))).comp z
      contDiff_discPointInv.contMDiff.contMDiffAt
  obtain ⟨U, hc, hR, hs, hcar, hint, hco⟩ := Net.exists_disc_of_parametrisation
    (P := fun z => F (discPointInv z)) (c := discCentre) (R := 24 / 5) (R' := 5) (by norm_num)
    (by norm_num) (by norm_num [discCentre]) (fun z hz => (hsm z hz).contMDiffWithinAt)
    (fun z hz z' hz' e => by
      have := congrArg insertionPoint (F.injOn (hdom z hz) (hdom z' hz') e)
      rwa [discPoint_discPointInv, discPoint_discPointInv] at this)
    (fun z hz => by
      have hd : HasFDerivAt discPointInv (fderiv ℝ discPointInv z) z :=
        (contDiff_discPointInv.differentiable (by simp) z).hasFDerivAt
      have h := ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds (hdom z hz))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp z hd.hasMFDerivAt
      have h' : HasMFDerivAt 𝓘(ℝ, Net.Plane) (𝓡∂ 2) (fun z => F (discPointInv z)) z _ := h
      rw [h'.mfderiv]
      have hinv : Injective (fderiv ℝ discPointInv z) := fun v w e => by
        have h2 := ((contDiff_insertionPoint.differentiable (by simp) _).hasFDerivAt.comp z
          hd).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y => (discPoint_discPointInv y).symm)
        have e2 := h2.unique (hasFDerivAt_id z)
        have := congrArg (fderiv ℝ insertionPoint (discPointInv z)) e
        simpa [← ContinuousLinearMap.comp_apply, e2] using this
      have hb : Bijective (fderiv ℝ discPointInv z) :=
        ⟨hinv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (fderiv ℝ discPointInv z).toLinearMap) (by simp [Module.finrank_prod])).1 hinv⟩
      exact (F.bijective_diff (hdom z hz)).comp hb)
  refine ⟨U, hc, hR, hs, hcar.trans (Subset.antisymm ?_ ?_), hint, fun q hq => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨discPointInv z, ?_, rfl⟩
    rw [← discPoint_discPointInv z, mem_closedBall_discPoint (by norm_num)] at hz
    exact hz.trans_eq (by norm_num)
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨insertionPoint q, ?_, by simp only [discPointInv_discPoint]⟩
    rw [mem_closedBall_discPoint (by norm_num)]
    exact le_of_le_of_eq hq (by norm_num)
  · simpa only [discPointInv_discPoint] using
      hco (insertionPoint q)
        ((mem_ball_discPoint (by norm_num)).2 (lt_of_lt_of_eq hq (by norm_num)))

/-- **The disc of the insertion in a frame.** -/
def insertionDisc : Net.Disc X.carrier :=
  F.exists_insertionDisc.choose

theorem insertionDisc_spec :
    F.insertionDisc.centre = discCentre ∧ F.insertionDisc.radius = 24 / 5 ∧
      F.insertionDisc.carrier = F '' {q | discSq q ≤ 576 / 25} ∧
      F.insertionDisc.carrier ⊆ (𝓡∂ 2).interior X.carrier ∧
      ∀ q, discSq q < 25 → F.insertionDisc.coord (F q) = insertionPoint q := by
  obtain ⟨h1, h2, -, h3⟩ := F.exists_insertionDisc.choose_spec
  exact ⟨h1, h2, h3⟩

theorem centrePt_insertionDisc : F.insertionDisc.centrePt = X.bulkPt b := by
  obtain ⟨hc, -, -, -, hco⟩ := F.insertionDisc_spec
  have h0 : discSq (0, 0) = 0 := by simp [discSq, lineShift_of_le le_rfl]
  have hmem : F (0, 0) ∈ F.insertionDisc.chart.source := by
    have : F (0, 0) ∈ F.insertionDisc.carrier := by
      rw [F.insertionDisc_spec.2.2.1]
      exact ⟨_, show discSq (0, 0) ≤ 576 / 25 by rw [h0]; norm_num, rfl⟩
    exact this.1
  rw [← show F (0, 0) = X.bulkPt b from F.map_zero, Net.Disc.centrePt, hc,
    show discCentre = F.insertionDisc.coord (F (0, 0)) by
      rw [hco _ (by rw [h0]; norm_num)]
      ext i
      fin_cases i <;> simp [insertionPoint, discCentre, lineShift_of_le le_rfl]]
  exact F.insertionDisc.coord.left_inv (by rwa [Net.Disc.coord_source])

/-- **The concentric discs and circles**, in the coordinates of the frame. -/
theorem mem_shrink_insertionDisc {r : ℝ} (hr : 0 < r) (hle : r ≤ F.insertionDisc.radius)
    {q : ℝ × ℝ} (hq : q ∈ F.dom) :
    (F q ∈ (F.insertionDisc.shrink r hr hle).carrier ↔ discSq q ≤ r ^ 2) ∧
      (F q ∈ (F.insertionDisc.shrink r hr hle).openPart ↔ discSq q < r ^ 2) ∧
      (F q ∈ (F.insertionDisc.shrink r hr hle).rim ↔ discSq q = r ^ 2) := by
  obtain ⟨hc, hR, hcar, -, hco⟩ := F.insertionDisc_spec
  have hr' : r ^ 2 ≤ 576 / 25 := by
    rw [hR] at hle
    nlinarith
  by_cases h : discSq q ≤ 576 / 25
  · have hsrc : F q ∈ F.insertionDisc.chart.source :=
      (show F q ∈ F.insertionDisc.carrier from hcar.symm ▸ mem_image_of_mem F h).1
    have e : F.insertionDisc.coord (F q) = insertionPoint q := hco q (by linarith)
    have key : ∀ S : Set Net.Plane,
        F q ∈ F.insertionDisc.chart.source ∩ F.insertionDisc.coord ⁻¹' S ↔ insertionPoint q ∈ S :=
      fun S => ⟨fun hx => e ▸ hx.2, fun hx => ⟨hsrc, by rwa [mem_preimage, e]⟩⟩
    refine ⟨(key _).trans ?_, (key _).trans ?_, (key _).trans ?_⟩
    · rw [show (F.insertionDisc.shrink r hr hle).centre = discCentre from hc]
      exact mem_closedBall_discPoint hr.le
    · rw [show (F.insertionDisc.shrink r hr hle).centre = discCentre from hc]
      exact mem_ball_discPoint hr
    · rw [show (F.insertionDisc.shrink r hr hle).centre = discCentre from hc]
      exact mem_sphere_discPoint hr.le
  · have hne : F q ∉ (F.insertionDisc.shrink r hr hle).carrier := fun hx => by
      have := F.insertionDisc.carrier_shrink_subset hr hle hx
      rw [hcar] at this
      obtain ⟨p, hp, he⟩ := this
      exact h (F.injOn (F.rect_subset (mem_frameRect_of_discSq (by
        linarith [show discSq p ≤ 576 / 25 from hp]))) hq he ▸ hp)
    refine ⟨iff_of_false hne fun hx => h (hx.trans hr'),
      iff_of_false (fun hx => hne (Net.Disc.openPart_subset_carrier _ hx))
        fun hx => h (hx.le.trans hr'),
      iff_of_false (fun hx => hne (Net.Disc.rim_subset_carrier _ hx))
        fun hx => h (hx.le.trans hr')⟩

/-- The disc, its inside and its circle, in the coordinates of the frame. -/
theorem mem_insertionDisc {q : ℝ × ℝ} (hq : q ∈ F.dom) :
    (F q ∈ F.insertionDisc.carrier ↔ discSq q ≤ 576 / 25) ∧
      (F q ∈ F.insertionDisc.openPart ↔ discSq q < 576 / 25) ∧
      (F q ∈ F.insertionDisc.rim ↔ discSq q = 576 / 25) := by
  have h := F.mem_shrink_insertionDisc F.insertionDisc.radius_pos le_rfl hq
  rw [show F.insertionDisc.radius ^ 2 = 576 / 25 by rw [F.insertionDisc_spec.2.1]; norm_num] at h
  exact h

/-- The point with given coordinates. -/
theorem coord_symm_insertionDisc {q : ℝ × ℝ} (h : discSq q ≤ 576 / 25) :
    F.insertionDisc.coord.symm (insertionPoint q) = F q := by
  obtain ⟨-, -, hcar, -, hco⟩ := F.insertionDisc_spec
  rw [← hco q (by linarith)]
  refine F.insertionDisc.coord.left_inv ?_
  rw [Net.Disc.coord_source]
  exact (show F q ∈ F.insertionDisc.carrier from hcar.symm ▸ mem_image_of_mem F h).1

end BulkFrame

end DefectTQFT.FRS

end
