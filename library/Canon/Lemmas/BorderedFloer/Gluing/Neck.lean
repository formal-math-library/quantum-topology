/-
The closed surface glued from two bordered diagrams along their ends.
-/
import Canon.Lemmas.BorderedFloer.Gluing.ArcBody
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# The surface of two glued diagrams

The filled surfaces of two bordered diagrams are sewn in the charts at their punctures: a point
`z` of the first chart and `z'` of the second are identified when `16 z z' = 1`, on the annuli
`1/16 < ‖z‖ < 1`.  This is the conformal sewing of the library for four times the charts, and the
genus of the result is the sum of the two genera.

## Main definitions

* `BorderedFloer.Gluing.endCoordinates`: four times the chart at the puncture.
* `BorderedFloer.Gluing.GluedSurface`: the sewn surface.
* `BorderedFloer.Gluing.left`, `BorderedFloer.Gluing.right`: the two pieces in it.

## Main results

* `BorderedFloer.Gluing.left_eq_right_iff`: the identification in the neck.
* `BorderedFloer.Gluing.isOfType_gluedSurface`: the genus.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric BoundaryCoordinates FloerAnalysis.Stab HeegaardFloer

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The chart at the puncture is a chart of the maximal atlas. -/
theorem endChart_mem_maximalAtlas :
    H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn H.endChart.open_source
      H.endChart_spec.2.2.2.1)
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn H.endChart.open_target
      H.endChart_spec.2.2.2.2)

/-- Four times the chart at the puncture, the coordinate along which diagrams are glued. -/
def endCoordinates : BoundaryCoordinates H.Surface 1 where
  point _ := H.puncture
  coord _ := scaledChart H.endChart 0 (k := 4) (by norm_num)
  coord_mem _ := scaledChart_mem_maximalAtlas (endChart_mem_maximalAtlas H) 0 _
  point_mem _ := (mem_scaledChart_source _ 0 _ _).2
    ⟨H.endChart_spec.1, by simp [H.endChart_spec.2.1]⟩
  coord_point _ := by rw [scaledChart_apply]; simp [H.endChart_spec.2.1]
  closedBall_subset _ := by
    rw [scaledChart_target _ _ _ (by simp [H.endChart_spec.2.2.1])]
    exact closedBall_subset_ball (by norm_num)
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- The image of the coordinate is the disc of radius four. -/
theorem endCoordinates_target : ((endCoordinates H).coord 0).target = ball 0 4 :=
  scaledChart_target _ _ _ (by simp [H.endChart_spec.2.2.1])

/-- The coordinate has the same domain as the chart. -/
theorem endCoordinates_source : ((endCoordinates H).coord 0).source = H.endChart.source := by
  ext x
  refine (mem_scaledChart_source H.endChart 0 (k := 4) (by norm_num) x).trans
    ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := H.endChart_spec.2.2.1 ▸ H.endChart.map_source h
  rw [mem_ball_zero_iff] at this
  simp only [sub_zero, norm_mul, Complex.norm_ofNat]
  linarith

/-- The coordinate at a point is four times the chart. -/
theorem endCoordinates_apply (x : H.Surface) :
    (endCoordinates H).coord 0 x = 4 * H.endChart x := by
  show scaledChart H.endChart 0 (k := 4) (by norm_num) x = _
  rw [scaledChart_apply, sub_zero]

/-- The inverse of the coordinate. -/
theorem endCoordinates_symm {w : ℂ} (hw : w ∈ ball (0 : ℂ) 4) :
    ((endCoordinates H).coord 0).symm w = H.endChart.symm (w / 4) := by
  have hz : w / 4 ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_div, Complex.norm_ofNat,
      div_lt_one (by norm_num)]
    exact mem_ball_zero_iff.1 hw
  refine ((endCoordinates H).coord 0).injOn
    (((endCoordinates H).coord 0).map_target (endCoordinates_target H ▸ hw))
    (endCoordinates_source H ▸ H.endChart.map_target hz) ?_
  rw [((endCoordinates H).coord 0).right_inv (endCoordinates_target H ▸ hw),
    endCoordinates_apply, H.endChart.right_inv hz]
  ring

variable {l : ℕ} {Z₁ : PointedMatchedCircle k} {Z₂ : PointedMatchedCircle l}
  (H₁ : AnalyticBorderedDiagram Z₁) (H₂ : AnalyticBorderedDiagram Z₂)

/-- The closed surface glued from two bordered diagrams. -/
abbrev GluedSurface : Type :=
  ConformalSewing (endCoordinates H₁) 0 (endCoordinates H₂) 0

/-- The glued surface is a Riemann surface. -/
instance riemannSurface_gluedSurface : RiemannSurface (GluedSurface H₁ H₂) :=
  (ConformalSewing.sewnSurface (endCoordinates H₁) 0 (endCoordinates H₂) 0).2

/-- The piece of the first diagram in the glued surface. -/
def left : OpenPartialHomeomorph H₁.Surface (GluedSurface H₁ H₂) :=
  (ConformalSewing.toLeft (c := endCoordinates H₁) (i := 0) (d := endCoordinates H₂)
    (j := 0)).symm

/-- The piece of the second diagram in the glued surface. -/
def right : OpenPartialHomeomorph H₂.Surface (GluedSurface H₁ H₂) :=
  (ConformalSewing.toRight (c := endCoordinates H₁) (i := 0) (d := endCoordinates H₂)
    (j := 0)).symm

theorem image_endCoordinates_closedBall :
    ((endCoordinates H).coord 0).symm '' closedBall 0 (1 / 4) =
      H.endChart.symm '' closedBall 0 (1 / 16) := by
  have h : (closedBall 0 (1 / 4) : Set ℂ) = (fun z : ℂ => 4 * z) '' closedBall 0 (1 / 16) := by
    ext w
    refine ⟨fun hw => ⟨w / 4, ?_, by ring⟩, ?_⟩
    · rw [mem_closedBall_zero_iff] at hw ⊢
      simp only [norm_div, Complex.norm_ofNat]
      linarith
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      simp only [norm_mul, Complex.norm_ofNat]
      linarith
  rw [h, image_image]
  refine image_congr fun z hz => ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [endCoordinates_symm H (by simp only [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith),
    mul_div_cancel_left₀ z (by norm_num)]

/-- The first piece is the surface without a closed disc of radius `1/16`. -/
theorem left_source : (left H₁ H₂).source = (H₁.endChart.symm '' closedBall 0 (1 / 16))ᶜ := by
  rw [← image_endCoordinates_closedBall H₁]
  exact toLeftTarget_eq _ 0 _ 0 (endCoordinates_target H₂)

/-- The second piece is the surface without a closed disc of radius `1/16`. -/
theorem right_source : (right H₁ H₂).source = (H₂.endChart.symm '' closedBall 0 (1 / 16))ᶜ := by
  rw [← image_endCoordinates_closedBall H₂, right, OpenPartialHomeomorph.symm_source]
  simp only [ConformalSewing.toRight, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  exact toLeftTarget_eq _ 0 _ 0 (endCoordinates_target H₁)

/-- A point of the chart is in its piece exactly when its radius exceeds `1/16`. -/
theorem symm_notMem_disc_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    H.endChart.symm z ∈ (H.endChart.symm '' closedBall 0 (1 / 16))ᶜ ↔ 1 / 16 < ‖z‖ := by
  rw [mem_compl_iff, ← not_le, not_iff_not]
  refine ⟨fun ⟨w, hw, he⟩ => ?_, fun h => ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩⟩
  rw [← H.endChart_spec.2.2.1] at hz
  have hw1 : w ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1]
    exact closedBall_subset_ball (by norm_num) hw
  rw [← H.endChart.symm.injOn hw1 hz he]
  exact mem_closedBall_zero_iff.1 hw

/-- In the neck a point of the first chart is the point of the second with the inverse
coordinate. -/
theorem left_symm_eq_right {z : ℂ} (hz : 1 / 16 < ‖z‖) (hz' : ‖z‖ < 1) :
    left H₁ H₂ (H₁.endChart.symm z) = right H₁ H₂ (H₂.endChart.symm (1 / (16 * z))) := by
  set c := endCoordinates H₁
  set d := endCoordinates H₂
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz'
  have h4z : 4 * z ∈ ball (0 : ℂ) 4 := by
    simp only [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith
  have hx : H₁.endChart.symm z = (c.coord 0).symm (4 * z) := by
    rw [endCoordinates_symm H₁ h4z, mul_div_cancel_left₀ z (by norm_num)]
  have hxs : H₁.endChart.symm z ∈ (left H₁ H₂).source := by
    rw [left_source, symm_notMem_disc_iff H₁ hzb]; exact hz
  have hxc : H₁.endChart.symm z ∈ (c.coord 0).source :=
    hx ▸ (c.coord 0).map_target (endCoordinates_target H₁ ▸ h4z)
  set s := left H₁ H₂ (H₁.endChart.symm z) with hs
  have hsL : s ∈ (ConformalSewing.toLeft (c := c) (i := 0) (d := d) (j := 0)).source :=
    (left H₁ H₂).map_source hxs
  have hval : ConformalSewing.toLeft (c := c) (i := 0) (d := d) (j := 0) s = H₁.endChart.symm z :=
    (left H₁ H₂).left_inv hxs
  have hsR : s ∈ (ConformalSewing.toRight (c := c) (i := 0) (d := d) (j := 0)).source := by
    refine ⟨mem_univ _, ?_⟩
    show ConformalSewing.swap s ∈ ConformalSewing.toLeftSource
    have hs' : s = ConformalSewing.toLeftInv (H₁.endChart.symm z) := rfl
    by_cases hd : H₁.endChart.symm z ∈ c.discCompl 0
    · rw [hs', ConformalSewing.toLeftInv_of_mem hd]
      exact ConformalSewing.inr_mem_toLeftSource_iff.2 hxc
    · rw [hs', ConformalSewing.toLeftInv_of_notMem hxs hd]
      exact Or.inl ⟨_, rfl⟩
  obtain ⟨-, -, -, h⟩ := ConformalSewing.toRight_eq_symm_inv_coord ⟨hsL, hsR⟩
  rw [hval, hx, (c.coord 0).right_inv (endCoordinates_target H₁ ▸ h4z)] at h
  have hi : sewingRule (4 * z) = 4 * (1 / (16 * z)) := by rw [sewingRule]; field_simp; norm_num
  rw [hi, endCoordinates_symm H₂, mul_div_cancel_left₀ _ (by norm_num)] at h
  · rw [← h]
    exact ((ConformalSewing.toRight (c := c) (i := 0) (d := d) (j := 0)).left_inv hsR).symm
  · simp only [mem_ball_zero_iff, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    linarith

/-- The two pieces meet exactly in the neck. -/
theorem left_eq_right_iff {x : H₁.Surface} {y : H₂.Surface} (hx : x ∈ (left H₁ H₂).source)
    (hy : y ∈ (right H₁ H₂).source) :
    left H₁ H₂ x = right H₁ H₂ y ↔ ∃ z : ℂ, 1 / 16 < ‖z‖ ∧ ‖z‖ < 1 ∧
      x = H₁.endChart.symm z ∧ y = H₂.endChart.symm (1 / (16 * z)) := by
  constructor
  · intro h
    set c := endCoordinates H₁
    set d := endCoordinates H₂
    have hsL : left H₁ H₂ x ∈
        (ConformalSewing.toLeft (c := c) (i := 0) (d := d) (j := 0)).source :=
      (left H₁ H₂).map_source hx
    have hsR : left H₁ H₂ x ∈
        (ConformalSewing.toRight (c := c) (i := 0) (d := d) (j := 0)).source :=
      h.symm ▸ (right H₁ H₂).map_source hy
    obtain ⟨h1, -, -, -⟩ := ConformalSewing.toRight_eq_symm_inv_coord ⟨hsL, hsR⟩
    rw [show ConformalSewing.toLeft (c := c) (i := 0) (d := d) (j := 0) (left H₁ H₂ x) = x from
      (left H₁ H₂).left_inv hx, endCoordinates_source] at h1
    have hb := H₁.endChart_spec.2.2.1 ▸ H₁.endChart.map_source h1
    have hlo : 1 / 16 < ‖H₁.endChart x‖ := by
      rw [← symm_notMem_disc_iff H₁ hb, H₁.endChart.left_inv h1, ← left_source H₁ H₂]
      exact hx
    refine ⟨H₁.endChart x, hlo, mem_ball_zero_iff.1 hb, (H₁.endChart.left_inv h1).symm, ?_⟩
    have h2 := left_symm_eq_right H₁ H₂ hlo (mem_ball_zero_iff.1 hb)
    rw [H₁.endChart.left_inv h1, h] at h2
    refine (right H₁ H₂).injOn hy ?_ h2
    rw [right_source, symm_notMem_disc_iff H₂]
    · rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, lt_div_iff₀ (by linarith)]
      linarith [mem_ball_zero_iff.1 hb]
    · rw [mem_ball_zero_iff, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
        div_lt_one (by linarith)]
      linarith
  · rintro ⟨z, h1, h2, rfl, rfl⟩
    exact left_symm_eq_right H₁ H₂ h1 h2

/-- Every point comes from one of the pieces outside the open discs of radius `1/4`. -/
theorem exists_left_or_right (p : GluedSurface H₁ H₂) :
    (∃ x ∉ H₁.endChart.symm '' ball 0 (1 / 4), x ∈ (left H₁ H₂).source ∧ left H₁ H₂ x = p) ∨
      ∃ y ∉ H₂.endChart.symm '' ball 0 (1 / 4), y ∈ (right H₁ H₂).source ∧
        right H₁ H₂ y = p := by
  have key : ∀ {m : ℕ} {Z' : PointedMatchedCircle m} (G : AnalyticBorderedDiagram Z'),
      ∀ x ∈ (endCoordinates G).discCompl 0, x ∉ G.endChart.symm '' ball 0 (1 / 4) ∧
        x ∈ (G.endChart.symm '' closedBall 0 (1 / 16))ᶜ := by
    intro m Z' G x hx
    have hno : x ∉ G.endChart.symm '' ball 0 (1 / 4) := by
      rintro ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff] at hz
      refine hx ⟨4 * z, ?_, ?_⟩
      · simp only [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith
      · rw [endCoordinates_symm G, mul_div_cancel_left₀ z (by norm_num)]
        simp only [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith
    exact ⟨hno, fun h => hno (image_mono (closedBall_subset_ball (by norm_num)) h)⟩
  induction p using Quot.inductionOn with
  | _ a =>
    rcases a with x | y
    · refine .inl ⟨x.1, (key H₁ _ x.2).1, left_source H₁ H₂ ▸ (key H₁ _ x.2).2, ?_⟩
      exact ConformalSewing.toLeftInv_of_mem x.2
    · refine .inr ⟨y.1, (key H₂ _ y.2).1, right_source H₁ H₂ ▸ (key H₂ _ y.2).2, ?_⟩
      show ConformalSewing.swap.symm (ConformalSewing.toLeftInv y.1) = _
      rw [ConformalSewing.toLeftInv_of_mem y.2]
      rfl

/-- Both pieces are holomorphic embeddings, so smooth with injective derivatives. -/
theorem piece_regular :
    (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (left H₁ H₂) (left H₁ H₂).source ∧
      ∀ x ∈ (left H₁ H₂).source,
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (left H₁ H₂) x)) ∧
      (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (right H₁ H₂) (right H₁ H₂).source ∧
        ∀ y ∈ (right H₁ H₂).source,
          Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (right H₁ H₂) y)) := by
  have hl := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (left H₁ H₂).open_source (ConformalSewing.contMDiffOn_toLeft_symm.mdifferentiableOn (by simp))
  have hl' := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (left H₁ H₂).open_target (ConformalSewing.contMDiffOn_toLeft.mdifferentiableOn (by simp))
  have hr := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (right H₁ H₂).open_source
    (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))
  have hr' := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (right H₁ H₂).open_target (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp))
  exact ⟨⟨hl, fun x hx => ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      (e := left H₁ H₂)
      ⟨hl.mdifferentiableOn (by simp), hl'.mdifferentiableOn (by simp)⟩) hx).1⟩,
    hr, fun x hx => ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      (e := right H₁ H₂)
      ⟨hr.mdifferentiableOn (by simp), hr'.mdifferentiableOn (by simp)⟩) hx).1⟩

/-- The genus of the glued surface is the sum of the genera. -/
theorem isOfType_gluedSurface :
    Surface.IsOfType (GluedSurface H₁ H₂) (H₁.genus + H₂.genus) 0 0 := by
  obtain ⟨e₁⟩ := H₁.genus_spec
  obtain ⟨e₂⟩ := H₂.genus_spec
  exact isOfType_conformalSewing
    ((Manifold3.isOfType_frontier_handlebody _).of_homeomorph e₁.symm)
    ((Manifold3.isOfType_frontier_handlebody _).of_homeomorph e₂.symm) _ 0 _ 0

end BorderedFloer.Gluing
