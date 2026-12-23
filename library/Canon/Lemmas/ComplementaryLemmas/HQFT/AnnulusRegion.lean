/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.OddRow

/-!
# Half-open discs in the annulus

The annulus `ℝ / ℤ × [0, 1]` is cut open along the segment of angle `1 / 2`.  A collar of one of its
ends, without a neighbourhood of the segment, is a half-open disc.

## Main definitions

* `ComplementaryLemmas.AnnulusRegion.point`: the point with given angle and height.
* `ComplementaryLemmas.AnnulusRegion.angle`: the angle of a point, between `1 / 2` and `3 / 2`.
* `ComplementaryLemmas.AnnulusRegion.region`: a collar of an end without a neighbourhood of the segment.
* `ComplementaryLemmas.AnnulusRegion.regionHomeo`: this region is a half-open disc.
-/

open Canon.Models.Annulus Set Topology

noncomputable section

namespace ComplementaryLemmas.AnnulusRegion

/-- The point of the annulus with the given angle and height. -/
def point (u t : ℝ) : Ann := ((u : Circ), projIcc 0 1 zero_le_one t)

/-- The angle of a point, between `1 / 2` and `3 / 2`. -/
def angle (p : Ann) : ℝ := L (1 / 2) p.1

/-- The point depends continuously on its angle and its height. -/
@[fun_prop]
theorem continuous_point {Y : Type*} [TopologicalSpace Y] {f g : Y → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun y => point (f y) (g y) :=
  ((AddCircle.continuous_mk' 1).comp hf).prodMk (continuous_projIcc.comp hg)

/-- The angle of a point counts modulo one. -/
theorem point_add_one (u t : ℝ) : point (u + 1) t = point u t :=
  Prod.ext (AddCircle.coe_add_period 1 u) rfl

/-- The height of a point. -/
theorem snd_point (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((point u t).2 : ℝ) = t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ht)

/-- The angle of a point. -/
theorem angle_point {u : ℝ} (hu : u ∈ Ico (1 / 2 : ℝ) (3 / 2)) (t : ℝ) : angle (point u t) = u :=
  AddCircle.equivIco_coe_of_mem (by norm_num at hu ⊢; exact hu)

/-- The angle is between `1 / 2` and `3 / 2`. -/
theorem angle_mem (p : Ann) : angle p ∈ Ico (1 / 2 : ℝ) (3 / 2) := by
  have h := L_mem (1 / 2) p.1
  norm_num at h ⊢
  exact h

/-- A point is determined by its angle and its height. -/
theorem point_angle (p : Ann) : point (angle p) p.2 = p :=
  Prod.ext (coe_L _ _) (projIcc_val zero_le_one p.2)

/-- The angle is `1 / 2` on the segment only. -/
theorem angle_eq_iff {p : Ann} : angle p = 1 / 2 ↔ p.1 = ((1 / 2 : ℝ) : Circ) := by
  refine ⟨fun h => (coe_L (1 / 2) p.1).symm.trans (congrArg _ h), fun h => ?_⟩
  refine (congrArg (L (1 / 2)) h).trans (AddCircle.equivIco_coe_of_mem ?_)
  norm_num

/-- The angle is continuous outside the segment. -/
theorem continuousOn_angle : ContinuousOn angle {p | angle p ≠ 1 / 2} := fun _ hp =>
  ((continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 _
    (mt angle_eq_iff.2 hp))).comp continuous_fst.continuousAt).continuousWithinAt

/-- The segment of angle `1 / 2` is closed. -/
theorem isOpen_angle_ne : IsOpen {p : Ann | angle p ≠ 1 / 2} := by
  simp only [ne_eq, angle_eq_iff]
  exact isOpen_ne_fun continuous_fst continuous_const

/-- A collar of an end of the annulus without the points whose angle differs from that of the
segment by at most `w`, where `w` depends on the distance to the end. -/
def region (w : ℝ → ℝ) (b : Bool) : Set Ann :=
  {p | fs b p.2 < 1 / 2 ∧ 1 / 2 + w (fs b p.2) < angle p ∧ angle p < 3 / 2 - w (fs b p.2)}

/-- The half-open disc. -/
abbrev halfDisc : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

variable {w : ℝ → ℝ}

/-- The points of a collar outside a neighbourhood of the segment are not on the segment. -/
theorem angle_ne_of_mem (h₀ : ∀ t, 0 ≤ w t) {b : Bool} {p : Ann} (hp : p ∈ region w b) :
    angle p ≠ 1 / 2 := by
  have := h₀ (fs b p.2)
  exact (lt_of_le_of_lt (by linarith) hp.2.1).ne'

/-- The distance to an end depends continuously on the height. -/
theorem continuous_fs (b : Bool) : Continuous (fs b) := by
  cases b
  · exact continuous_id.congr fun s => (fs_false s).symm
  · exact (continuous_const.sub continuous_id).congr fun s => (fs_true s).symm

/-- The distance of a point to an end is continuous. -/
theorem continuous_fs_snd (b : Bool) : Continuous fun p : Ann => fs b p.2 :=
  (continuous_fs b).comp (continuous_subtype_val.comp continuous_snd)

/-- A collar without a neighbourhood of the segment is open. -/
theorem isOpen_region (hw : Continuous w) (h₀ : ∀ t, 0 ≤ w t) (b : Bool) :
    IsOpen (region w b) := by
  have hc : ContinuousOn (fun p : Ann => (fs b p.2, angle p)) {p | angle p ≠ 1 / 2} :=
    (continuous_fs_snd b).continuousOn.prodMk continuousOn_angle
  have ho : IsOpen {q : ℝ × ℝ | q.1 < 1 / 2 ∧ 1 / 2 + w q.1 < q.2 ∧ q.2 < 3 / 2 - w q.1} :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))
  convert hc.isOpen_inter_preimage isOpen_angle_ne ho using 1
  exact (inter_eq_right.2 fun p => angle_ne_of_mem h₀).symm

/-- The point of a collar with the given coordinates in the half-open disc. -/
def regionPoint (w : ℝ → ℝ) (b : Bool) (q : ℝ × ℝ) : Ann :=
  point (1 / 2 + w (q.1 / 2) + q.2 * (1 - 2 * w (q.1 / 2))) (fs b (q.1 / 2))

/-- The distance of a point of a collar to the end. -/
theorem fs_regionPoint (b : Bool) {q : ℝ × ℝ} (hq : q ∈ halfDisc) :
    fs b (regionPoint w b q).2 = q.1 / 2 := by
  obtain ⟨⟨hr₀, hr₁⟩, -⟩ := hq
  rw [regionPoint, snd_point _ (fs_mem ⟨by linarith, by linarith⟩), fs_fs]

/-- The angle of a point of a collar. -/
theorem angle_regionPoint (h₀ : ∀ t, 0 ≤ w t) (h₁ : ∀ t, w t < 1 / 2) (b : Bool) {q : ℝ × ℝ}
    (hq : q ∈ halfDisc) : 1 / 2 + w (q.1 / 2) < angle (regionPoint w b q) ∧
      angle (regionPoint w b q) < 3 / 2 - w (q.1 / 2) ∧
      angle (regionPoint w b q) = 1 / 2 + w (q.1 / 2) + q.2 * (1 - 2 * w (q.1 / 2)) := by
  obtain ⟨-, hv₀, hv₁⟩ := hq
  have h₀' := h₀ (q.1 / 2)
  have h₁' := h₁ (q.1 / 2)
  have h₂ : 0 < q.2 * (1 - 2 * w (q.1 / 2)) := mul_pos hv₀ (by linarith)
  have h₃ : q.2 * (1 - 2 * w (q.1 / 2)) < 1 - 2 * w (q.1 / 2) :=
    mul_lt_of_lt_one_left (by linarith) hv₁
  rw [regionPoint, angle_point ⟨by linarith, by linarith⟩]
  exact ⟨by linarith, by linarith, rfl⟩

/-- A collar without a neighbourhood of the segment is a half-open disc. -/
def regionHomeo (hw : Continuous w) (h₀ : ∀ t, 0 ≤ w t) (h₁ : ∀ t, w t < 1 / 2) (b : Bool) :
    region w b ≃ₜ halfDisc where
  toFun p := ⟨(2 * fs b p.1.2, (angle p - 1 / 2 - w (fs b p.1.2)) / (1 - 2 * w (fs b p.1.2))), by
    obtain ⟨p, hp₁, hp₂, hp₃⟩ := p
    have h := fs_mem (b := b) p.2.2
    have h₁' := h₁ (fs b p.2)
    refine ⟨⟨by linarith [h.1], by linarith⟩, div_pos (by linarith) (by linarith), ?_⟩
    exact (div_lt_one (by linarith)).2 (by linarith)⟩
  invFun q := ⟨regionPoint w b q, by
    obtain ⟨h₂, h₃, -⟩ := angle_regionPoint h₀ h₁ b q.2
    have h := fs_regionPoint (w := w) b q.2
    refine ⟨h ▸ by linarith [q.2.1.2], ?_, ?_⟩ <;> rwa [h]⟩
  left_inv := by
    rintro ⟨p, hp₁, hp₂, hp₃⟩
    have h₁' := h₁ (fs b p.2)
    refine Subtype.ext ?_
    dsimp only [regionPoint]
    rw [mul_div_cancel_left₀ _ two_ne_zero, div_mul_cancel₀ _ (by linarith), fs_fs]
    convert point_angle p using 2
    ring
  right_inv q := by
    have h₁' := h₁ (q.1.1 / 2)
    refine Subtype.ext (Prod.ext ?_ ?_) <;> dsimp only <;> rw [fs_regionPoint b q.2]
    · ring
    · rw [(angle_regionPoint h₀ h₁ b q.2).2.2, div_eq_iff (by linarith)]
      ring
  continuous_toFun := by
    have h₂ := (continuous_fs_snd b).comp (continuous_subtype_val (p := (· ∈ region w b)))
    have h₃ : Continuous fun p : region w b => angle p :=
      continuousOn_angle.comp_continuous continuous_subtype_val fun p => angle_ne_of_mem h₀ p.2
    refine ((continuous_const.mul h₂).prodMk (((h₃.sub continuous_const).sub (hw.comp h₂)).div₀
      (continuous_const.sub (continuous_const.mul (hw.comp h₂))) fun p => ?_)).subtype_mk _
    have h := h₁ (fs b p.1.2)
    exact (sub_pos.2 (show 2 * w (fs b p.1.2) < 1 by linarith)).ne'
  continuous_invFun := by
    have h₂ := continuous_fs b
    refine (continuous_point ?_ ?_).subtype_mk _ <;> fun_prop

/-- A connected open part of a set is a component if the rest is open too. -/
theorem connectedComponentIn_eq {Y : Type*} [TopologicalSpace Y] {F U U' : Set Y} (hF : F = U ∪ U')
    (hU : IsOpen U) (hU' : IsOpen U') (hd : Disjoint U U') (hc : IsPreconnected U) {y : Y}
    (hy : y ∈ U) : connectedComponentIn F y = U := by
  have hUF : U ⊆ F := hF ▸ subset_union_left
  refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hU' hd ?_
    ⟨y, mem_connectedComponentIn (hUF hy), hy⟩).antisymm (hc.subset_connectedComponentIn hy hUF)
  exact (connectedComponentIn_subset F y).trans hF.subset

/-- A half-open disc is connected. -/
theorem isPreconnected_region (hw : Continuous w) (h₀ : ∀ t, 0 ≤ w t) (h₁ : ∀ t, w t < 1 / 2)
    (b : Bool) : IsPreconnected (region w b) := by
  have : PreconnectedSpace halfDisc := Subtype.preconnectedSpace
    (isPreconnected_Ico.prod isPreconnected_Ioo)
  rw [← Subtype.range_coe (s := region w b), ← (regionHomeo hw h₀ h₁ b).symm.surjective.range_comp]
  exact isPreconnected_range (continuous_subtype_val.comp (regionHomeo hw h₀ h₁ b).symm.continuous)

/-- If the rest of a set is open, then a collar of an end without a neighbourhood of the segment is
a component of the set, and it is a half-open disc that meets the boundary of the annulus in its own
boundary. -/
theorem exists_homeo (hw : Continuous w) (h₀ : ∀ t, 0 ≤ w t) (h₁ : ∀ t, w t < 1 / 2) (b : Bool)
    {F U : Set Ann} (hF : F = region w b ∪ U) (hU : IsOpen U) (hd : Disjoint (region w b) U)
    {p : Ann} (hp : p ∈ region w b) : ∃ h : connectedComponentIn F p ≃ₜ halfDisc,
      ∀ q : connectedComponentIn F p, ((q : Ann).2 : ℝ) = 0 ∨ ((q : Ann).2 : ℝ) = 1 ↔
        (h q : ℝ × ℝ).1 = 0 := by
  have he := connectedComponentIn_eq hF (isOpen_region hw h₀ b) hU hd
    (isPreconnected_region hw h₀ h₁ b) hp
  refine ⟨(Homeomorph.setCongr he).trans (regionHomeo hw h₀ h₁ b), fun q => ?_⟩
  have hq : fs b (q : Ann).2 < 1 / 2 := (he.subset q.2).1
  change _ ↔ 2 * fs b (q : Ann).2 = 0
  cases b
  · rw [fs_false] at hq ⊢
    exact ⟨fun h => by rcases h with h | h <;> linarith, fun h => .inl (by linarith)⟩
  · rw [fs_true] at hq ⊢
    exact ⟨fun h => by rcases h with h | h <;> linarith, fun h => .inr (by linarith)⟩

end ComplementaryLemmas.AnnulusRegion
