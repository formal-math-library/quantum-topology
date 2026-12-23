/-
Radial levels near the back of a handle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.Rescale

/-!
# Radial levels near the back of a handle

A map `f` into the handle is changed so that over `1 / 2 ≤ ‖b‖ ≤ 1` it is the product of its
restriction to `‖b‖ = 1` with the radial levels: it is squeezed into `‖b‖ ≤ 1 / 2` and continued
radially. This is defined where the part continued radially lies in the back, and pieces that fill
the handle still do so.
-/

open Set Metric

namespace DiscEmbedding

noncomputable section

variable {X Y : Type*} {f : X × ℂ → ℂ × ℂ} {g : Y × ℂ → ℂ × ℂ}

/-- The radius of the level of a fibre coordinate. -/
def levelRadius (b : ℂ) : ℝ := max (1 / 2) ‖b‖

theorem levelRadius_pos (b : ℂ) : 0 < levelRadius b :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem continuous_levelRadius : Continuous levelRadius := continuous_const.max continuous_norm

/-- The point of the fibre from which a level is continued. -/
def levelBase (b : ℂ) : ℂ := (levelRadius b)⁻¹ • b

theorem norm_levelBase_le (b : ℂ) : ‖levelBase b‖ ≤ 1 := by
  rw [levelBase, norm_smul, norm_inv, Real.norm_of_nonneg (levelRadius_pos b).le,
    inv_mul_le_one₀ (levelRadius_pos b)]
  exact le_max_right _ _

theorem smul_levelBase (b : ℂ) : levelRadius b • levelBase b = b :=
  smul_inv_smul₀ (levelRadius_pos b).ne' b

theorem levelRadius_smul {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 / 2 ≤ r) :
    levelRadius (r • e) = r := by
  rw [levelRadius, norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith), max_eq_right hr]

/-- The map squeezed into `‖b‖ ≤ 1 / 2` and continued radially. -/
def levels (f : X × ℂ → ℂ × ℂ) (z : X × ℂ) : ℂ × ℂ :=
  ((f (z.1, levelBase z.2)).1, levelRadius z.2 • (f (z.1, levelBase z.2)).2)

theorem continuous_levels [TopologicalSpace X] (hf : Continuous f) : Continuous (levels f) := by
  have h : Continuous fun z : X × ℂ => f (z.1, levelBase z.2) :=
    hf.comp (continuous_fst.prodMk (((continuous_levelRadius.comp continuous_snd).inv₀
      fun z => (levelRadius_pos z.2).ne').smul continuous_snd))
  exact h.fst.prodMk ((continuous_levelRadius.comp continuous_snd).smul h.snd)

/-- On the radial part the map is a product with the levels. -/
theorem levels_smul (f : X × ℂ → ℂ × ℂ) (x : X) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ}
    (hr : 1 / 2 ≤ r) : levels f (x, r • e) = ((f (x, e)).1, r • (f (x, e)).2) := by
  have hb : levelBase (r • e) = e := by
    rw [levelBase, levelRadius_smul he hr, inv_smul_smul₀ (by linarith : r ≠ 0)]
  simp only [levels, hb, levelRadius_smul he hr]

/-- Where the map is defined: radially continued points come from the back. -/
def levelsDomain (f : X × ℂ → ℂ × ℂ) (A : Set X) : Set (X × ℂ) :=
  {z | z.1 ∈ A ∧ ‖z.2‖ ≤ 1 ∧ (1 / 2 < ‖z.2‖ → ‖(f (z.1, levelBase z.2)).2‖ = 1)}

variable {A : Set X} {B : Set Y}

theorem levels_mem (hf : MapsTo f (A ×ˢ closedBall 0 1) (closedBall 0 1)) {z : X × ℂ}
    (hz : z ∈ levelsDomain f A) : levels f z ∈ closedBall 0 1 := by
  obtain ⟨h1, h2, -⟩ := hz
  have h : ‖f (z.1, levelBase z.2)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (hf ⟨h1, mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩)
  rw [mem_closedBall_zero_iff, levels, Prod.norm_mk, norm_smul,
    Real.norm_of_nonneg (levelRadius_pos _).le]
  exact max_le ((norm_fst_le _).trans h) (mul_le_one₀ (max_le (by norm_num) h2) (norm_nonneg _)
    ((norm_snd_le _).trans h))

/-- The level of a point is that of its image. -/
theorem levelRadius_levels (hf : MapsTo f (A ×ˢ closedBall 0 1) (closedBall 0 1)) {z : X × ℂ}
    (hz : z ∈ levelsDomain f A) : levelRadius (levels f z).2 = levelRadius z.2 := by
  obtain ⟨h1, -, h3⟩ := hz
  have hr := levelRadius_pos z.2
  rw [levels, levelRadius, norm_smul, Real.norm_of_nonneg hr.le]
  rcases le_or_gt ‖z.2‖ (1 / 2) with h | h
  · have hs : ‖(f (z.1, levelBase z.2)).2‖ ≤ 1 := (norm_snd_le _).trans
      (mem_closedBall_zero_iff.1 (hf ⟨h1, mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩))
    rw [show levelRadius z.2 = 1 / 2 from max_eq_left h]
    exact max_eq_left (mul_le_of_le_one_right (by norm_num) hs)
  · rw [h3 h, mul_one]
    exact max_eq_right (le_max_left _ _)

/-- Equal images come from equal images before the change, in equal levels. -/
theorem eq_of_levels_eq (hf : MapsTo f (A ×ˢ closedBall 0 1) (closedBall 0 1))
    (hg : MapsTo g (B ×ˢ closedBall 0 1) (closedBall 0 1)) {z : X × ℂ} {w : Y × ℂ}
    (hz : z ∈ levelsDomain f A) (hw : w ∈ levelsDomain g B) (h : levels f z = levels g w) :
    levelRadius z.2 = levelRadius w.2 ∧ f (z.1, levelBase z.2) = g (w.1, levelBase w.2) := by
  have hr : levelRadius z.2 = levelRadius w.2 := by
    rw [← levelRadius_levels hf hz, h, levelRadius_levels hg hw]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [levels, hr] at h1 h2
  exact ⟨hr, Prod.ext h1 (smul_right_injective ℂ (levelRadius_pos w.2).ne' h2)⟩

theorem injOn_levels (hf : MapsTo f (A ×ˢ closedBall 0 1) (closedBall 0 1))
    (hi : InjOn f (A ×ˢ closedBall 0 1)) : InjOn (levels f) (levelsDomain f A) := by
  intro z hz w hw h
  obtain ⟨hr, he⟩ := eq_of_levels_eq hf hf hz hw h
  have := hi (x₁ := (z.1, levelBase z.2)) (x₂ := (w.1, levelBase w.2))
    ⟨hz.1, mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩
    ⟨hw.1, mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩ he
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 (by rw [← smul_levelBase z.2, hr, this.2, smul_levelBase])

/-- A piece whose back comes only from its own back still covers, after the change, every point
of the handle over what it covered. -/
theorem mem_image_levels (hback : ∀ x ∈ A, ∀ e : ℂ, ‖e‖ ≤ 1 → ‖(f (x, e)).2‖ = 1 → ‖e‖ = 1)
    {w : ℂ × ℂ} (hw : ‖w.2‖ ≤ 1) (h : (w.1, levelBase w.2) ∈ f '' (A ×ˢ closedBall 0 1)) :
    w ∈ levels f '' levelsDomain f A := by
  obtain ⟨⟨x, e⟩, ⟨hx, he⟩, hfe⟩ := h
  rw [mem_closedBall_zero_iff] at he
  rcases le_or_gt ‖w.2‖ (1 / 2) with hle | hlt
  · have hR : levelRadius w.2 = 1 / 2 := max_eq_left hle
    have hn : ‖(1 / 2 : ℝ) • e‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) he
    have hb : levelRadius ((1 / 2 : ℝ) • e) = 1 / 2 := max_eq_left hn
    refine ⟨(x, (1 / 2 : ℝ) • e), ⟨hx, hn.trans (by norm_num),
      fun h' => absurd (h'.trans_le hn) (lt_irrefl _)⟩, ?_⟩
    have hbase : levelBase ((1 / 2 : ℝ) • e) = e := by
      rw [levelBase, hb, inv_smul_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    simp only [levels, hbase, hb, hfe]
    rw [← hR, smul_levelBase]
  · have hR : levelRadius w.2 = ‖w.2‖ := max_eq_right hlt.le
    have h1 : ‖levelBase w.2‖ = 1 := by
      rw [levelBase, hR, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hsnd : ‖(f (x, e)).2‖ = 1 := by rw [hfe]; exact h1
    have he1 := hback x hx e he hsnd
    have hb : levelBase (‖w.2‖ • e) = e := by
      rw [levelBase, levelRadius_smul he1 hlt.le, inv_smul_smul₀ (by linarith : ‖w.2‖ ≠ 0)]
    refine ⟨(x, ‖w.2‖ • e), ⟨hx, ?_, fun _ => by rw [hb]; exact hsnd⟩, ?_⟩
    · rw [norm_smul, norm_norm, he1, mul_one]
      exact hw
    · rw [levels_smul f x he1 hlt.le, hfe]
      refine Prod.ext rfl ?_
      show ‖w.2‖ • levelBase w.2 = w.2
      rw [← hR, smul_levelBase]

end

end DiscEmbedding
