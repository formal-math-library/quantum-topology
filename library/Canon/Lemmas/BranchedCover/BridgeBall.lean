/-
Bridges in the unit ball over subsets of the sphere, and homeomorphisms between them.
-/
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Bridges in the ball

Over a closed subset `A` of the unit sphere a height `h` with values in `[0, 1)` gives the set of
the points `(1 - h σ) • σ`, `σ ∈ A`, of the ball: bridges over arcs of the sphere which touch it
where `h` is zero.  Along each ray a piecewise linear change of the radius carries this set onto
the one of any other height with the same zeros, and moves no point off the open ball.  With the
radial extension, a homeomorphism of the sphere thus carries bridges to bridges over the images,
whatever the heights.

## Main definitions

* `BranchedCover.bridgeSet h A`: the bridges over `A` with height `h`.

## Main statements

* `BranchedCover.exists_homeomorph_bridgeSet`: the homeomorphism of the ball.
-/

open Set Metric Filter Topology

noncomputable section

namespace BranchedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bridges over the subset `A` of the sphere with the height `h`. -/
def bridgeSet (h : E → ℝ) (A : Set E) : Set E :=
  (fun σ => (1 - h σ) • σ) '' A

/-- The increasing change of radius which sends `a` to `b` and fixes `0` and all `s ≥ 1`. -/
def radiusChange (a b s : ℝ) : ℝ :=
  if s ≤ a then s * b / a else if s < 1 then b + (s - a) * (1 - b) / (1 - a) else s

/-- The changes of radius from `a` to `b` and from `b` to `a` are inverse to each other. -/
theorem radiusChange_radiusChange {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hab : b = 1 → a = 1) : radiusChange b a (radiusChange a b s) = s := by
  by_cases h1 : s ≤ a
  · rw [radiusChange, radiusChange, if_pos h1, if_pos ?_]
    · field_simp
    · rw [div_le_iff₀ ha]
      nlinarith
  by_cases h2 : s < 1
  · have hb' : b < 1 := hb1.lt_of_ne fun h => by linarith [hab h]
    have ha' : (0 : ℝ) < 1 - a := by linarith
    have hval : b < b + (s - a) * (1 - b) / (1 - a) := by
      have : 0 < (s - a) * (1 - b) / (1 - a) := div_pos (mul_pos (by linarith) (by linarith)) ha'
      linarith
    have hval' : b + (s - a) * (1 - b) / (1 - a) < 1 := by
      have : (s - a) * (1 - b) / (1 - a) < 1 - b := by
        rw [div_lt_iff₀ ha']
        nlinarith
      linarith
    rw [radiusChange, radiusChange, if_neg h1, if_pos h2, if_neg hval.not_ge, if_pos hval']
    have : (1 : ℝ) - b ≠ 0 := by linarith
    field_simp
    ring
  · rw [radiusChange, radiusChange, if_neg h1, if_neg h2, if_neg ?_, if_neg h2]
    intro h
    exact h1 (by linarith [hab (by linarith [not_lt.1 h2])])

/-- A change of radius moves no radius by more than the distance of `a` and `b`. -/
theorem abs_radiusChange_sub_le {a b s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    |radiusChange a b s - s| ≤ |b - a| := by
  unfold radiusChange
  split_ifs with h1 h2
  · rw [show s * b / a - s = s / a * (b - a) by field_simp, abs_mul,
      abs_of_nonneg (div_nonneg hs ha.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ha).2 h1)
  · have ha' : (0 : ℝ) < 1 - a := by linarith
    rw [show b + (s - a) * (1 - b) / (1 - a) - s = (1 - s) / (1 - a) * (b - a) by
      field_simp; ring, abs_mul, abs_of_nonneg (div_nonneg (by linarith) ha'.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ha').2 (by linarith))
  · simp

/-- A change of radius is non-negative on non-negative radii. -/
theorem radiusChange_nonneg {a b s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hs : 0 ≤ s) :
    0 ≤ radiusChange a b s := by
  unfold radiusChange
  split_ifs with h1 h2
  · positivity
  · exact add_nonneg hb (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  · exact hs

/-- The changes of radius depend continuously on all data. -/
theorem continuous_radiusChange {Z : Type*} [TopologicalSpace Z] {a b s : Z → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) (ha0 : ∀ z, 0 < a z)
    (ha1 : ∀ z, a z ≤ 1) (hs0 : ∀ z, 0 ≤ s z) (hab : ∀ z, a z = 1 → b z = 1) :
    Continuous fun z => radiusChange (a z) (b z) (s z) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rcases (ha1 z₀).lt_or_eq with hz | hz
  · -- where `a < 1` the three pieces glue
    have ha' : Continuous fun z : {z // a z < 1} => a z.1 := ha.comp continuous_subtype_val
    have hb' : Continuous fun z : {z // a z < 1} => b z.1 := hb.comp continuous_subtype_val
    have hs' : Continuous fun z : {z // a z < 1} => s z.1 := hs.comp continuous_subtype_val
    have h1' : Continuous fun _ : {z // a z < 1} => (1 : ℝ) := continuous_const
    have h := Continuous.if_le ((hs'.mul hb').div ha' fun z => (ha0 z.1).ne')
      (Continuous.if_le (hb'.add (((hs'.sub ha').mul (h1'.sub hb')).div
          (h1'.sub ha') fun z => sub_ne_zero.2 z.2.ne')) hs' hs' h1'
        fun z e => by
          have : (1 : ℝ) - a z.1 ≠ 0 := sub_ne_zero.2 z.2.ne'
          simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, e]
          field_simp
          ring)
      hs' ha' fun z e => by
        have := (ha0 z.1).ne'
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
        rw [if_pos (e.le.trans z.2.le), e, sub_self, zero_mul, zero_div, add_zero]
        field_simp
    have hc : ContinuousOn (fun z => radiusChange (a z) (b z) (s z)) {z | a z < 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine h.congr fun z => ?_
      simp only [Set.domRestrict_apply, radiusChange]
      by_cases h1 : s z.1 ≤ a z.1
      · simp [h1]
      · rcases lt_trichotomy (s z.1) 1 with h2 | h2 | h2
        · simp [h1, h2, h2.le, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
        · have : (1 : ℝ) - a z.1 ≠ 0 := sub_ne_zero.2 z.2.ne'
          simp [h2, h2 ▸ h1]
          field_simp
          ring
        · simp [h1, h2.not_ge, h2.le.not_gt]
    exact hc.continuousAt ((isOpen_lt ha continuous_const).mem_nhds hz)
  · -- where `a = 1` the change is close to the identity
    have hb1 := hab z₀ hz
    have h0 : radiusChange (a z₀) (b z₀) (s z₀) = s z₀ := by
      have := abs_radiusChange_sub_le (b := b z₀) (ha0 z₀) (hs0 z₀)
      rw [hb1, hz, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
      rwa [hb1, hz]
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun z => norm_nonneg _)
      (fun z => (norm_sub_le_norm_sub_add_norm_sub _ (s z) _).trans
        (add_le_add (abs_radiusChange_sub_le (b := b z) (ha0 z) (hs0 z)) le_rfl))
      (((hb.sub ha).abs.add (hs.sub continuous_const).norm).tendsto' z₀ 0 ?_)
    simp [hb1, hz]

/-- A point other than the origin moves along its ray by the change of radius at its direction. -/
def radialShift (h h' : E → ℝ) (x : E) : E :=
  radiusChange (1 - h (‖x‖⁻¹ • x)) (1 - h' (‖x‖⁻¹ • x)) ‖x‖ • (‖x‖⁻¹ • x)

variable {h h' : E → ℝ}

/-- The norm of a shifted point. -/
theorem norm_radialShift (hh : ∀ σ, h σ < 1) (h'0 : ∀ σ, 0 ≤ h' σ) (h'1 : ∀ σ, h' σ < 1) (x : E) :
    ‖radialShift h h' x‖ = radiusChange (1 - h (‖x‖⁻¹ • x)) (1 - h' (‖x‖⁻¹ • x)) ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialShift, radiusChange, (hh _).le]
  · rw [radialShift, norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), mul_one, Real.norm_of_nonneg]
    exact radiusChange_nonneg (by linarith [hh (‖x‖⁻¹ • x)]) (by linarith [h'1 (‖x‖⁻¹ • x)])
      (by linarith [h'0 (‖x‖⁻¹ • x)]) (norm_nonneg x)

/-- The shifts there and back are inverse to each other. -/
theorem radialShift_radialShift (h1 : ∀ σ, h σ < 1) (h'0 : ∀ σ, 0 ≤ h' σ) (h'1 : ∀ σ, h' σ < 1)
    (hzero : ∀ σ ∈ sphere (0 : E) 1, h' σ = 0 → h σ = 0) (x : E) :
    radialShift h' h (radialShift h h' x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialShift]
  set σ := ‖x‖⁻¹ • x with hσ
  have hσ1 : ‖σ‖ = 1 := by
    rw [hσ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  set r := radiusChange (1 - h σ) (1 - h' σ) ‖x‖ with hr
  have ha : 0 < 1 - h σ := by linarith [h1 σ]
  have hb : 0 < 1 - h' σ := by linarith [h'1 σ]
  have hrev : radiusChange (1 - h' σ) (1 - h σ) r = ‖x‖ :=
    radiusChange_radiusChange ha hb (by linarith [h'0 σ]) fun e => by
      linarith [hzero σ (mem_sphere_zero_iff_norm.2 hσ1) (by linarith)]
  have hr0 : r ≠ 0 := fun e => by
    rw [e] at hrev
    simp [radiusChange, hb.le] at hrev
    exact hx (norm_eq_zero.1 hrev.symm)
  have hrpos : 0 < r :=
    (radiusChange_nonneg ha hb.le (by linarith [h'0 σ]) (norm_nonneg x)).lt_of_ne (Ne.symm hr0)
  have hn : ‖radialShift h h' x‖ = r := norm_radialShift h1 h'0 h'1 x
  have hdir : ‖radialShift h h' x‖⁻¹ • radialShift h h' x = σ := by
    rw [hn, radialShift, ← hσ, ← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  rw [radialShift, hdir, hn, hrev, hσ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- The shift is continuous. -/
theorem continuous_radialShift (hc : Continuous h) (hc' : Continuous h') {M : ℝ} (hM : M < 1)
    (h0 : ∀ σ, 0 ≤ h σ) (hhM : ∀ σ, h σ ≤ M) (h'0 : ∀ σ, 0 ≤ h' σ) (h'1 : ∀ σ, h' σ < 1)
    (hzero : ∀ σ ∈ sphere (0 : E) 1, h σ = 0 → h' σ = 0) : Continuous (radialShift h h') := by
  have hh : ∀ σ, h σ < 1 := fun σ => (hhM σ).trans_lt hM
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [ContinuousAt, show radialShift h h' (0 : E) = 0 by simp [radialShift],
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_
      ((continuous_norm.mul (continuous_const (y := 1 / (1 - M)))).tendsto' (0 : E) 0 (by simp))
    filter_upwards [ball_mem_nhds (0 : E) (show (0 : ℝ) < 1 - M by linarith)] with x hx
    rw [mem_ball_zero_iff] at hx
    set σ := ‖x‖⁻¹ • x
    have h1 : 1 - M ≤ 1 - h σ := by linarith [hhM σ]
    rw [norm_radialShift hh h'0 h'1, radiusChange, if_pos (by linarith), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
    exact div_le_div₀ zero_le_one (by linarith [h'0 σ]) (by linarith) h1
  have hcont : Continuous fun y : {y : E // y ≠ 0} => ‖y.1‖⁻¹ • y.1 :=
    (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul continuous_subtype_val
  have hmain : ContinuousOn (radialShift h h') {y | y ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_radiusChange (continuous_const.sub (hc.comp hcont))
      (continuous_const.sub (hc'.comp hcont)) continuous_subtype_val.norm
      (fun y => sub_pos.2 (hh _)) (fun y => sub_le_self _ (h0 _)) (fun y => norm_nonneg _)
      fun y e => ?_).smul hcont
    have hy : ‖y.1‖⁻¹ • y.1 ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2)]
    have := hzero _ hy (sub_eq_self.1 e)
    simp [this]
  exact hmain.continuousAt (isOpen_ne.mem_nhds hx₀)

/-- The shift moves no point off the open ball. -/
theorem radialShift_of_one_le (h0 : ∀ σ, 0 ≤ h σ)
    (hzero : ∀ σ ∈ sphere (0 : E) 1, h σ = 0 → h' σ = 0) {x : E} (hx : 1 ≤ ‖x‖) :
    radialShift h h' x = x := by
  have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; linarith
  set σ := ‖x‖⁻¹ • x with hσ
  have hσ1 : σ ∈ sphere (0 : E) 1 := by
    rw [hσ, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  have hr : radiusChange (1 - h σ) (1 - h' σ) ‖x‖ = ‖x‖ := by
    unfold radiusChange
    split_ifs with h1 h2
    · have e : h σ = 0 := le_antisymm (by linarith) (h0 σ)
      rw [e, hzero σ hσ1 e]
      simp
    · linarith
    · rfl
  rw [radialShift, ← hσ, hr, hσ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]

omit [NormedSpace ℝ E] in
/-- A height on a closed subset of the sphere extends with values in `[0, M]`, `M < 1`, and no
zero off the subset. -/
theorem exists_height_extension {A : Set E} (hA : IsClosed A) (hne : A.Nonempty) {h : E → ℝ}
    (hc : ContinuousOn h A) {M : ℝ} (hM : ∀ σ ∈ A, h σ ∈ Icc 0 M) {M' : ℝ} (hMM' : M < M') :
    ∃ H : E → ℝ, Continuous H ∧ (∀ σ, H σ ∈ Icc 0 M') ∧ EqOn H h A ∧ ∀ σ ∉ A, H σ ≠ 0 := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA
    (⟨A.domRestrict h, continuousOn_iff_continuous_domRestrict.1 hc⟩ : C(A, ℝ))
  have hgA : ∀ σ ∈ A, g σ = h σ := fun σ hσ => congrFun (congrArg DFunLike.coe hg) ⟨σ, hσ⟩
  have hM'0 : 0 < M' := by
    obtain ⟨σ, hσ⟩ := hne
    linarith [(hM σ hσ).1, (hM σ hσ).2]
  refine ⟨fun σ => min M' (max 0 (g σ) + infDist σ A), ?_, fun σ => ⟨le_min hM'0.le ?_,
    min_le_left _ _⟩, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · exact continuous_const.min ((continuous_const.max g.continuous).add (continuous_infDist_pt A))
  · exact add_nonneg (le_max_left _ _) infDist_nonneg
  · simp only [hgA σ hσ, infDist_zero_of_mem hσ, add_zero, max_eq_right (hM σ hσ).1,
      min_eq_right ((hM σ hσ).2.trans hMM'.le)]
  · have hd : 0 < infDist σ A := (hA.notMem_iff_infDist_pos hne).1 hσ
    exact (lt_min hM'0 (add_pos_of_nonneg_of_pos (le_max_left _ _) hd)).ne'

/-- **Bridges to bridges.**  A homeomorphism `ψ` of the unit sphere extends to a homeomorphism of
the space which keeps the ball and carries the bridges over `A` of a height `h` to those over
`ψ '' A` of a height `h'`, when the zeros of the heights correspond. -/
theorem exists_homeomorph_bridgeSet (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    {A : Set (sphere (0 : E) 1)} (hA : IsCompact A) (hc : ContinuousOn h (Subtype.val '' A))
    (hh : ∀ σ ∈ A, h (σ : E) ∈ Ico (0 : ℝ) 1) (hc' : ContinuousOn h' (Subtype.val '' (ψ '' A)))
    (hh' : ∀ σ ∈ A, h' (ψ σ : E) ∈ Ico (0 : ℝ) 1)
    (hzero : ∀ σ ∈ A, h (σ : E) = 0 ↔ h' (ψ σ : E) = 0) :
    ∃ Φ : E ≃ₜ E, (∀ x, ‖Φ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (∀ x, ‖Φ x‖ = 1 ↔ ‖x‖ = 1) ∧
      (∀ σ : sphere (0 : E) 1, Φ σ = ψ σ) ∧
      (∀ σ ∈ A, Φ ((1 - h (σ : E)) • (σ : E)) = (1 - h' (ψ σ : E)) • (ψ σ : E)) ∧
      Φ '' bridgeSet h (Subtype.val '' A) = bridgeSet h' (Subtype.val '' (ψ '' A)) := by
  set R := Homeomorph.radialExtension ψ
  have hRn : ∀ x, ‖R x‖ = ‖x‖ := Homeomorph.norm_radialExtension ψ
  have himg : ∀ (Φ : E ≃ₜ E),
      (∀ σ ∈ A, Φ ((1 - h (σ : E)) • (σ : E)) = (1 - h' (ψ σ : E)) • (ψ σ : E)) →
      Φ '' bridgeSet h (Subtype.val '' A) = bridgeSet h' (Subtype.val '' (ψ '' A)) := fun Φ hΦ => by
    simp only [bridgeSet, image_image]
    exact image_congr hΦ
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨R, fun x => by rw [hRn], fun x => by rw [hRn],
      Homeomorph.radialExtension_of_mem_sphere ψ, fun σ hσ => hσ.elim, himg R fun σ hσ => hσ.elim⟩
  set B : Set E := Subtype.val '' (ψ '' A)
  have hB : IsCompact B := (hA.image ψ.continuous).image continuous_subtype_val
  have hBne : B.Nonempty := (hne.image _).image _
  -- the height of the radial image and the second height, extended
  set g : E → ℝ := fun x => h (R.symm x)
  have hgψ : ∀ σ : sphere (0 : E) 1, g (ψ σ : E) = h (σ : E) := fun σ => by
    simp only [g, R, ← Homeomorph.radialExtension_of_mem_sphere ψ σ, Homeomorph.symm_apply_apply]
  have hgc : ContinuousOn g B := hc.comp R.symm.continuous.continuousOn (by
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, by
      simp only [R, ← Homeomorph.radialExtension_of_mem_sphere ψ σ, Homeomorph.symm_apply_apply]⟩)
  have hbound : ∀ f : E → ℝ, ContinuousOn f B → (∀ σ ∈ A, f (ψ σ : E) ∈ Ico (0 : ℝ) 1) →
      ∃ M < 1, ∀ x ∈ B, f x ∈ Icc (0 : ℝ) M := by
    intro f hf hf1
    obtain ⟨_, ⟨_, ⟨σ₀, hσ₀, rfl⟩, rfl⟩, hmax⟩ := hB.exists_isMaxOn hBne hf
    refine ⟨f (ψ σ₀ : E), (hf1 σ₀ hσ₀).2, ?_⟩
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨(hf1 σ hσ).1, hmax ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩⟩
  obtain ⟨M₁, hM₁, hb₁⟩ := hbound g hgc fun σ hσ => by rw [hgψ]; exact hh σ hσ
  obtain ⟨M₂, hM₂, hb₂⟩ := hbound h' hc' hh'
  obtain ⟨H, hH, hHb, hHe, hHz⟩ := exists_height_extension hB.isClosed hBne hgc hb₁
    (show M₁ < (max M₁ M₂ + 1) / 2 by linarith [le_max_left M₁ M₂])
  obtain ⟨H', hH', hHb', hHe', hHz'⟩ := exists_height_extension hB.isClosed hBne hc' hb₂
    (show M₂ < (max M₁ M₂ + 1) / 2 by linarith [le_max_right M₁ M₂, max_lt hM₁ hM₂])
  have hM : (max M₁ M₂ + 1) / 2 < 1 := by linarith [max_lt hM₁ hM₂]
  have hlt : ∀ σ, H σ < 1 := fun σ => (hHb σ).2.trans_lt hM
  have hlt' : ∀ σ, H' σ < 1 := fun σ => (hHb' σ).2.trans_lt hM
  have hiff : ∀ σ, H σ = 0 ↔ H' σ = 0 := fun σ => by
    by_cases hσ : σ ∈ B
    · rw [hHe hσ, hHe' hσ]
      obtain ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩ := hσ
      rw [hgψ]
      exact hzero τ hτ
    · exact iff_of_false (hHz σ hσ) (hHz' σ hσ)
  set S : E ≃ₜ E :=
    { toFun := radialShift H H'
      invFun := radialShift H' H
      left_inv := radialShift_radialShift hlt (fun σ => (hHb' σ).1) hlt' fun σ _ => (hiff σ).2
      right_inv := radialShift_radialShift hlt' (fun σ => (hHb σ).1) hlt fun σ _ => (hiff σ).1
      continuous_toFun := continuous_radialShift hH hH' hM (fun σ => (hHb σ).1)
        (fun σ => (hHb σ).2) (fun σ => (hHb' σ).1) hlt' fun σ _ => (hiff σ).1
      continuous_invFun := continuous_radialShift hH' hH hM (fun σ => (hHb' σ).1)
        (fun σ => (hHb' σ).2) (fun σ => (hHb σ).1) hlt fun σ _ => (hiff σ).2 }
  have hSfix : ∀ x, 1 ≤ ‖x‖ → S x = x := fun x =>
    radialShift_of_one_le (fun σ => (hHb σ).1) fun σ _ => (hiff σ).1
  have hSlt : ∀ x, 1 ≤ ‖S x‖ ↔ 1 ≤ ‖x‖ := fun x => by
    refine ⟨fun hx => ?_, fun hx => by rwa [hSfix x hx]⟩
    rwa [← S.injective (hSfix (S x) hx)]
  have hSeq : ∀ x, ‖S x‖ = 1 ↔ ‖x‖ = 1 := fun x => by
    refine ⟨fun hx => ?_, fun hx => by rw [hSfix x hx.ge, hx]⟩
    rwa [hSfix x ((hSlt x).1 hx.ge)] at hx
  have hpt : ∀ σ ∈ A, (R.trans S) ((1 - h (σ : E)) • (σ : E)) =
      (1 - h' (ψ σ : E)) • (ψ σ : E) := fun σ hσ => by
    have hσ0 : (0 : ℝ) < 1 - h (σ : E) := by linarith [(hh σ hσ).2]
    have hn : ‖(σ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 σ.2
    have hnψ : ‖(ψ σ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 (ψ σ).2
    have hR : R ((1 - h (σ : E)) • (σ : E)) = (1 - h (σ : E)) • (ψ σ : E) := by
      have hne : (1 - h (σ : E)) • (σ : E) ≠ 0 := smul_ne_zero hσ0.ne' fun e => by simp [e] at hn
      show Homeomorph.radialFun ψ _ = _
      rw [Homeomorph.radialFun, dif_neg hne, norm_smul, Real.norm_of_nonneg hσ0.le, hn, mul_one]
      congr 2
      apply Subtype.ext
      simp [Homeomorph.unitDir, norm_smul, hn, abs_of_pos hσ0, smul_smul, hσ0.ne']
    have hd : ‖(1 - h (σ : E)) • (ψ σ : E)‖⁻¹ • ((1 - h (σ : E)) • (ψ σ : E)) = (ψ σ : E) := by
      rw [norm_smul, Real.norm_of_nonneg hσ0.le, hnψ, mul_one, smul_smul,
        inv_mul_cancel₀ hσ0.ne', one_smul]
    have hmem : (ψ σ : E) ∈ B := ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    show radialShift H H' (R _) = _
    rw [hR, radialShift, hd, hHe hmem, hgψ, hHe' hmem, norm_smul, Real.norm_of_nonneg hσ0.le, hnψ,
      mul_one, radiusChange, if_pos le_rfl, mul_div_cancel_left₀ _ hσ0.ne']
  refine ⟨R.trans S, fun x => ?_, fun x => ?_, fun σ => ?_, hpt, himg _ hpt⟩
  · show ‖S (R x)‖ ≤ 1 ↔ _
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hSeq, ← not_le, hSlt, not_le, hRn]
  · show ‖S (R x)‖ = 1 ↔ _
    rw [hSeq, hRn]
  · have hn : ‖(ψ σ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 (ψ σ).2
    show S (R σ) = _
    rw [show R (σ : E) = (ψ σ : E) from Homeomorph.radialExtension_of_mem_sphere ψ σ,
      hSfix _ hn.ge]

end BranchedCover
