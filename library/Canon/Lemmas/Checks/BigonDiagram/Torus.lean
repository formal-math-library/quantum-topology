/-
The regions of a horizontal circle and a wave around it on a torus.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.Checks.BigonDiagram.Wave
import Canon.Lemmas.HeegaardFloer.CliffordTorus

/-!
# A diagram with two bigons on a torus

On a torus with the plane as its universal cover a horizontal line and the graph of the wave give
two circles that cross in two points. They cut the torus into two bigons and an annulus.

## Main definitions and results

* `Checks.BigonDiagram.IsBigonDiagram`: two such circles on a torus.
* `Checks.BigonDiagram.IsBigonDiagram.region_bigon`: the bigons are regions.
* `Checks.BigonDiagram.IsBigonDiagram.mem_range_iff`: the crossings.
-/

open Set Complex Topology HeegaardFloer

noncomputable section

namespace Checks.BigonDiagram

/-- The coordinates at a crossing in which the two circles are the axes. -/
def frame (c σ : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨c + (z.re + σ * z.im) / 8, z.im / 8⟩
  invFun z := ⟨8 * (z.re - c) - σ * (8 * z.im), 8 * z.im⟩
  left_inv z := Complex.ext (by ring) (by ring)
  right_inv z := Complex.ext (by ring) (by ring)
  continuous_toFun := continuous_complex_mk (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_complex_mk (by fun_prop) (by fun_prop)

/-! ### The covering of the torus -/

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} {P : ℂ → Y}

/-- The plane covers the torus `S`, and the periods are the integral points. -/
structure IsTorusCovering (S : Set Y) (P : ℂ → Y) : Prop where
  /-- The covering is continuous. -/
  continuous : Continuous P
  /-- It is onto the torus. -/
  range_eq : range P = S
  /-- Its fibres are the translates of the lattice. -/
  eq_iff : ∀ z w, P z = P w ↔ ∃ k l : ℤ, z.re = w.re + k ∧ z.im = w.im + l

namespace IsTorusCovering

/-- The covering has its values in the torus. -/
theorem mem (h : IsTorusCovering S P) (z : ℂ) : P z ∈ S := h.range_eq ▸ mem_range_self z

/-- Points at small distance are separated. -/
theorem eq_of_eq (h : IsTorusCovering S P) {z w : ℂ} (he : P z = P w) (h₁ : |z.re - w.re| < 1)
    (h₂ : |z.im - w.im| < 1) : z = w := by
  obtain ⟨k, l, hk, hl⟩ := (h.eq_iff z w).1 he
  rw [hk, add_sub_cancel_left, abs_lt] at h₁
  rw [hl, add_sub_cancel_left, abs_lt] at h₂
  obtain rfl := int_eq_zero h₁.1 h₁.2
  obtain rfl := int_eq_zero h₂.1 h₂.2
  exact Complex.ext (by simpa using hk) (by simpa using hl)

/-- Every point of the torus has coordinates in the unit square. -/
theorem exists_mem_Icc (h : IsTorusCovering S P) {y : Y} (hy : y ∈ S) :
    ∃ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, P z = y := by
  obtain ⟨z, rfl⟩ := h.range_eq.symm ▸ hy
  refine ⟨⟨Int.fract z.re, Int.fract z.im⟩, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (h.eq_iff _ _).2 ⟨-⌊z.re⌋, -⌊z.im⌋, ?_, ?_⟩⟩ <;>
  push_cast <;> simp [Int.fract, sub_eq_add_neg]

variable [T2Space Y]

/-- The covering is open. -/
theorem isOpenMap (h : IsTorusCovering S P) : IsOpenMap fun z => (⟨P z, h.mem z⟩ : S) := by
  have hc : Continuous fun z => (⟨P z, h.mem z⟩ : S) := h.continuous.subtype_mk _
  have : CompactSpace ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)
  have hq : IsQuotientMap ((fun z => (⟨P z, h.mem z⟩ : S)) ∘
      (Subtype.val : ↥(Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) → ℂ)) :=
    (hc.comp continuous_subtype_val).isClosedMap.isQuotientMap (hc.comp continuous_subtype_val)
      fun y => by
        obtain ⟨z, hz, hy⟩ := h.exists_mem_Icc y.2
        exact ⟨⟨z, hz⟩, Subtype.ext hy⟩
  intro U hU
  rw [← (IsQuotientMap.of_comp continuous_subtype_val hc hq).isOpen_preimage]
  have hU' : (fun z => (⟨P z, h.mem z⟩ : S)) ⁻¹' ((fun z => (⟨P z, h.mem z⟩ : S)) '' U) =
      ⋃ (k : ℤ) (l : ℤ), (fun z : ℂ => z + (⟨k, l⟩ : ℂ)) ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨k, l, hk, hl⟩ := (h.eq_iff _ _).1 (congrArg Subtype.val he)
      exact ⟨k, l, (Complex.ext hk.symm hl.symm : z + (⟨k, l⟩ : ℂ) = w) ▸ hw⟩
    · rintro ⟨k, l, hz⟩
      exact ⟨_, hz, Subtype.ext ((h.eq_iff _ _).2 ⟨k, l, rfl, rfl⟩)⟩
  rw [hU']
  exact isOpen_iUnion fun k => isOpen_iUnion fun l => hU.preimage (continuous_add_const _)

/-- An injective piece of the plane is embedded as an open subset. -/
theorem isOpenEmbedding (h : IsTorusCovering S P) {Q : Set ℂ} (hQ : IsOpen Q) (hi : InjOn P Q) :
    IsOpenEmbedding fun z : Q => (⟨P z, h.mem z⟩ : S) :=
  .of_continuous_injective_isOpenMap ((h.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun z w he => Subtype.ext (hi z.2 w.2 (congrArg Subtype.val he)))
    (h.isOpenMap.comp hQ.isOpenMap_subtype_val)

omit [T2Space Y] in
/-- The coordinates at a crossing are injective on the unit disc. -/
theorem injOn_frame (h : IsTorusCovering S P) (c : ℝ) {σ : ℝ} (hσ : |σ| ≤ 1) :
    InjOn (fun z => P (frame c σ z)) (Metric.ball 0 1) := fun z hz w hw he => by
  rw [mem_ball_zero_iff] at hz hw
  obtain ⟨a₁, a₂⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  obtain ⟨b₁, b₂⟩ := abs_lt.1 ((abs_re_le_norm w).trans_lt hw)
  obtain ⟨c₁, c₂⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  obtain ⟨d₁, d₂⟩ := abs_lt.1 ((abs_im_le_norm w).trans_lt hw)
  obtain ⟨e₁, e₂⟩ := abs_le.1 hσ
  refine (frame c σ).injective (h.eq_of_eq he (abs_lt.2 ?_) (abs_lt.2 ?_))
  · show -1 < c + (z.re + σ * z.im) / 8 - (c + (w.re + σ * w.im) / 8) ∧
      c + (z.re + σ * z.im) / 8 - (c + (w.re + σ * w.im) / 8) < 1
    constructor <;> nlinarith
  · show -1 < z.im / 8 - w.im / 8 ∧ z.im / 8 - w.im / 8 < 1
    constructor <;> linarith

/-- The chart with the coordinates at a crossing. -/
theorem exists_chart (h : IsTorusCovering S P) (c : ℝ) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∃ C : OpenPartialHomeomorph S ℂ, C.target = Metric.ball 0 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ((C.symm z : S) : Y) = P (frame c σ z) := by
  let B : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hB : Nonempty B := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  let e : B → S := fun z => ⟨P (frame c σ z), h.mem _⟩
  have he : IsOpenEmbedding e := .of_continuous_injective_isOpenMap
    ((h.continuous.comp ((frame c σ).continuous.comp continuous_subtype_val)).subtype_mk _)
    (fun z w hzw => Subtype.ext (h.injOn_frame c hσ z.2 w.2 (congrArg Subtype.val hzw)))
    (h.isOpenMap.comp ((frame c σ).isOpenMap.comp B.2.isOpenMap_subtype_val))
  refine ⟨(he.toOpenPartialHomeomorph e).symm.trans (B.openPartialHomeomorphSubtypeCoe hB),
    ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  · have h1 : (B.openPartialHomeomorphSubtypeCoe hB).symm z = ⟨z, hz⟩ :=
      (B.openPartialHomeomorphSubtypeCoe hB).left_inv (x := ⟨z, hz⟩) (mem_univ _)
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply, h1]
    rfl

end IsTorusCovering

/-- The lower circle is a horizontal line on the torus, and the upper circle is the wave around
it. -/
structure IsBigonDiagram (S : Set Y) (P : ℂ → Y) (a b : Fin 1 × Circle → Y) : Prop extends
    IsTorusCovering S P where
  /-- The lower circle lies on the torus. -/
  lower_subset : range a ⊆ S
  /-- The upper circle lies on the torus. -/
  upper_subset : range b ⊆ S
  /-- The lower circle is the horizontal line. -/
  lower_iff : ∀ z, P z ∈ range a ↔ ∃ l : ℤ, z.im = l
  /-- The upper circle is the wave. -/
  upper_iff : ∀ z, P z ∈ range b ↔ ∃ l : ℤ, z.im = wave z.re + l

/-- The bigon above the line for `ε = 1`, and that below it for `ε = -1`. -/
def bigon (ε : ℝ) : Set ℂ :=
  {z | 0 < ε * z.im ∧ ε * z.im < ε * z.re ∧ ε * z.im < 1 / 2 - ε * z.re}

/-- The region between the line and the wave from above. -/
def annulus : Set ℂ := {z | max 0 (wave z.re) < z.im ∧ z.im < 1 + min 0 (wave z.re)}

/-- The bigons are convex. -/
theorem convex_bigon (ε : ℝ) : Convex ℝ (bigon ε) := by
  have h (u v w : ℝ) : Convex ℝ {z : ℂ | u < v * z.re + w * z.im} :=
    convex_halfSpace_gt (IsLinearMap.mk (fun x y => by simp; ring) fun k x => by simp; ring) u
  have e : bigon ε = ({z | 0 < 0 * z.re + ε * z.im} ∩ {z | 0 < ε * z.re + (-ε) * z.im}) ∩
      {z | -(1 / 2) < (-ε) * z.re + (-ε) * z.im} := by
    ext z
    simp only [bigon, mem_ofPred_eq, mem_inter_iff, and_assoc]
    refine and_congr (by rw [zero_mul, zero_add]) (and_congr ?_ ?_) <;> constructor <;> intro h <;>
      linarith
  rw [e]
  exact ((h _ _ _).inter (h _ _ _)).inter (h _ _ _)

/-- The bigons are open. -/
theorem isOpen_bigon (ε : ℝ) : IsOpen (bigon ε) := by
  have h₁ : IsOpen {z : ℂ | 0 < ε * z.im} := isOpen_lt (by fun_prop) (by fun_prop)
  have h₂ : IsOpen {z : ℂ | ε * z.im < ε * z.re} := isOpen_lt (by fun_prop) (by fun_prop)
  have h₃ : IsOpen {z : ℂ | ε * z.im < 1 / 2 - ε * z.re} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h₁.inter (h₂.inter h₃)

/-- The region of the base point is connected. -/
theorem isPreconnected_annulus : IsPreconnected annulus := by
  have h : annulus = (fun x : ℝ × ℝ => (⟨x.1, (1 - x.2) * max 0 (wave x.1) +
      x.2 * (1 + min 0 (wave x.1))⟩ : ℂ)) '' (univ ×ˢ Ioo 0 1) := by
    ext z
    have hw := abs_le.1 (abs_wave_le z.re)
    have hlt : 0 < 1 + min 0 (wave z.re) - max 0 (wave z.re) := by
      rcases le_total 0 (wave z.re) with h | h
      · rw [min_eq_left h, max_eq_right h]; linarith
      · rw [min_eq_right h, max_eq_left h]; linarith
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨(z.re, (z.im - max 0 (wave z.re)) / (1 + min 0 (wave z.re) - max 0 (wave z.re))),
        ⟨mem_univ _, div_pos (by linarith) hlt, (div_lt_one hlt).2 (by linarith)⟩,
        Complex.ext rfl ?_⟩
      field_simp
      ring
    · rintro ⟨⟨x, t⟩, ⟨-, h₁, h₂⟩, rfl⟩
      dsimp only at h₁ h₂ hlt ⊢
      constructor <;> dsimp only <;> nlinarith
  rw [h]
  refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  have := continuous_wave
  exact continuous_complex_mk (by fun_prop) (by fun_prop)

namespace IsBigonDiagram

variable {a b : Fin 1 × Circle → Y}

/-- An integer that differs from a number between zero and one. -/
theorem int_ne_of_mem {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) (l : ℤ) : x ≠ l := by
  rintro rfl
  rw [int_eq_zero (by linarith) h₁, Int.cast_zero] at h₀
  exact lt_irrefl 0 h₀

/-- The bigons lie off the circles. -/
theorem notMem_of_mem_bigon (h : IsBigonDiagram S P a b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ}
    (hz : z ∈ bigon ε) : P z ∉ range a ∪ range b := by
  obtain ⟨h₁, h₂, h₃⟩ := hz
  have hw := wave_side hε 0 (x := ε * z.re) (by linarith) (by linarith)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [← mul_assoc, hε2, one_mul, Fin.val_zero, Nat.cast_zero, zero_div, zero_add, sign, if_pos rfl,
    one_mul] at hw
  have hlt : ε * z.im < min (ε * z.re) (1 / 2 - ε * z.re) := lt_min h₂ h₃
  have hle : min (ε * z.re) (1 / 2 - ε * z.re) ≤ 1 / 4 := by
    rcases le_total (ε * z.re) (1 / 4) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rintro (hz | hz)
  · obtain ⟨l, hl⟩ := (h.lower_iff z).1 hz
    rcases hε with rfl | rfl
    · exact int_ne_of_mem h₁ (by linarith) l (by rw [one_mul, hl])
    · exact int_ne_of_mem h₁ (by linarith) (-l) (by rw [hl]; push_cast; ring)
  · obtain ⟨l, hl⟩ := (h.upper_iff z).1 hz
    rw [hw] at hl
    rcases hε with rfl | rfl
    · exact int_ne_of_mem (sub_pos.2 hlt) (by linarith) (-l) (by rw [hl]; push_cast; ring)
    · exact int_ne_of_mem (sub_pos.2 hlt) (by linarith) l (by rw [hl]; ring)

/-- The region of the base point lies off the circles. -/
theorem notMem_of_mem_annulus (h : IsBigonDiagram S P a b) {z : ℂ} (hz : z ∈ annulus) :
    P z ∉ range a ∪ range b := by
  obtain ⟨h₁, h₂⟩ := hz
  rw [max_lt_iff] at h₁
  have h₃ := min_le_left 0 (wave z.re)
  have h₄ := min_le_right 0 (wave z.re)
  rintro (hz | hz)
  · obtain ⟨l, hl⟩ := (h.lower_iff z).1 hz
    exact int_ne_of_mem h₁.1 (by linarith) l hl
  · obtain ⟨l, hl⟩ := (h.upper_iff z).1 hz
    exact int_ne_of_mem (sub_pos.2 h₁.2) (by linarith) l (by rw [hl]; ring)

/-- The points off the circles lie in the two bigons and the region of the base point. -/
theorem exists_mem (h : IsBigonDiagram S P a b) {z : ℂ} (hz : P z ∉ range a ∪ range b) :
    ∃ w, P w = P z ∧ (w ∈ annulus ∨ w ∈ bigon 1 ∨ w ∈ bigon (-1)) := by
  rw [mem_union, not_or, h.lower_iff, h.upper_iff] at hz
  have hf : 0 < Int.fract z.im := lt_of_le_of_ne (Int.fract_nonneg _) fun e =>
    hz.1 ⟨⌊z.im⌋, by linarith [Int.self_sub_floor z.im]⟩
  have hf' := Int.fract_lt_one z.im
  have he : Int.fract z.im = z.im - ⌊z.im⌋ := (Int.self_sub_floor z.im).symm
  have hP (k l : ℤ) : P ⟨z.re + k, z.im + l⟩ = P z := (h.eq_iff _ _).2 ⟨k, l, rfl, rfl⟩
  rcases lt_trichotomy (wave z.re) 0 with hw | hw | hw
  · rcases lt_trichotomy (Int.fract z.im) (1 + wave z.re) with hy | hy | hy
    · refine ⟨_, hP 0 (-⌊z.im⌋), Or.inl ⟨?_, ?_⟩⟩ <;> simp only [Int.cast_zero, add_zero]
      · rw [max_eq_left hw.le]; push_cast; linarith
      · rw [min_eq_right hw.le]; push_cast; linarith
    · exact absurd ⟨⌊z.im⌋ + 1, by push_cast; linarith⟩ hz.2
    · have hp : 0 < wave (z.re + 1 / 2) := by rw [wave_add_half]; linarith
      obtain ⟨n, h₁, h₂⟩ := exists_of_wave_pos hp
      have hv := wave_add_intCast (z.re + 1 / 2 - n) n
      rw [sub_add_cancel, wave_add_half, wave_of_mem h₁.le h₂.le] at hv
      have h₃ := min_le_left (z.re + 1 / 2 - n) (1 / 2 - (z.re + 1 / 2 - n))
      have h₄ := min_le_right (z.re + 1 / 2 - n) (1 / 2 - (z.re + 1 / 2 - n))
      refine ⟨_, hP (-n) (-(⌊z.im⌋ + 1)), Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩ <;> dsimp only <;>
        push_cast <;> linarith
  · refine ⟨_, hP 0 (-⌊z.im⌋), Or.inl ⟨?_, ?_⟩⟩ <;> simp only [Int.cast_zero, add_zero, hw] <;>
      push_cast <;> simp <;> linarith
  · rcases lt_trichotomy (Int.fract z.im) (wave z.re) with hy | hy | hy
    · obtain ⟨n, h₁, h₂⟩ := exists_of_wave_pos hw
      have hv := wave_add_intCast (z.re - n) n
      rw [sub_add_cancel, wave_of_mem h₁.le h₂.le] at hv
      have h₃ := min_le_left (z.re - n) (1 / 2 - (z.re - n))
      have h₄ := min_le_right (z.re - n) (1 / 2 - (z.re - n))
      refine ⟨_, hP (-n) (-⌊z.im⌋), Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;> dsimp only <;>
        push_cast <;> linarith
    · exact absurd ⟨⌊z.im⌋, by linarith⟩ hz.2
    · refine ⟨_, hP 0 (-⌊z.im⌋), Or.inl ⟨?_, ?_⟩⟩ <;> simp only [Int.cast_zero, add_zero]
      · rw [max_eq_right hw.le]; push_cast; linarith
      · rw [min_eq_left hw.le]; push_cast; linarith

/-- The covering is injective on the bigons. -/
theorem injOn_bigon (h : IsBigonDiagram S P a b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    InjOn P (bigon ε) := by
  rintro z ⟨h₁, h₂, h₃⟩ w ⟨h₄, h₅, h₆⟩ he
  refine h.eq_of_eq he (abs_lt.2 ?_) (abs_lt.2 ?_) <;> rcases hε with rfl | rfl <;>
    constructor <;> linarith

/-- In the coordinates at a crossing the two circles are the axes. -/
theorem frame_mem_range (h : IsBigonDiagram S P a b) (p : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) :
    (P (frame (p / 2) (sign p) z) ∈ range a ↔ z.im = 0) ∧
      (P (frame (p / 2) (sign p) z) ∈ range b ↔ z.re = 0) := by
  obtain ⟨x₁, x₂⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  obtain ⟨y₁, y₂⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  have hσ : sign p * sign p = 1 := by rcases sign_eq p with h | h <;> rw [h] <;> norm_num
  have hw : wave (frame (p / 2) (sign p) z).re = sign p * ((z.re + sign p * z.im) / 8) :=
    wave_crossing p (by rcases sign_eq p with h | h <;> rw [h, abs_le] <;> constructor <;> linarith)
  have hi : (frame (p / 2) (sign p) z).im = z.im / 8 := rfl
  have hint {x : ℝ} {l : ℤ} (hx : x = l) (h1 : -1 < x) (h2 : x < 1) : l = 0 :=
    int_eq_zero (hx ▸ h1) (hx ▸ h2)
  rw [h.lower_iff, h.upper_iff, hw, hi]
  constructor <;> constructor
  · rintro ⟨l, hl⟩
    rw [hint hl (by linarith) (by linarith), Int.cast_zero] at hl
    linarith
  · intro h0
    exact ⟨0, by simp [h0]⟩
  · rintro ⟨l, hl⟩
    have hl' : -(sign p * z.re / 8) = l := by linear_combination hl + z.im / 8 * hσ
    have h0 : l = 0 := hint hl' (by rcases sign_eq p with h | h <;> rw [h] <;> linarith)
      (by rcases sign_eq p with h | h <;> rw [h] <;> linarith)
    rw [h0, Int.cast_zero] at hl'
    rcases sign_eq p with h | h <;> rw [h] at hl' <;> linarith
  · intro h0
    exact ⟨0, by rw [h0]; push_cast; linear_combination (-z.im / 8) * hσ⟩

/-- The common points of the two circles are the crossings. -/
theorem mem_range_iff (h : IsBigonDiagram S P a b) (y : Y) :
    y ∈ range (fun p : Fin 2 => P ⟨p / 2, 0⟩) ↔ y ∈ range a ∧ y ∈ range b := by
  constructor
  · rintro ⟨p, rfl⟩
    have h0 := h.frame_mem_range p (z := 0) (by simp)
    have h1 : frame (p / 2) (sign p) 0 = ⟨p / 2, 0⟩ := Complex.ext (by simp [frame]) (by simp [frame])
    rw [h1] at h0
    exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨z, rfl⟩ := h.range_eq.symm ▸ h.lower_subset ha
    obtain ⟨l, hl⟩ := (h.lower_iff z).1 ha
    obtain ⟨m, hm⟩ := (h.upper_iff z).1 hb
    have hw := abs_le.1 (abs_wave_le z.re)
    obtain rfl : l = m := sub_eq_zero.1 (int_eq_zero (by push_cast; linarith) (by push_cast; linarith))
    obtain ⟨p, n, hp⟩ := exists_of_wave_eq_zero (x := z.re) (by linarith)
    exact ⟨p, (h.eq_iff _ _).2 ⟨-n, -l, by simp [hp], by simp [hl]⟩⟩

variable [T2Space Y]

/-- The bigons are regions. -/
theorem region_bigon (h : IsBigonDiagram S P a b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {y : Y}
    (hy : y ∈ P '' bigon ε) : region S (range a ∪ range b) y = P '' bigon ε := by
  obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 (h.isOpenMap _ (isOpen_bigon ε))
  have hUS : U ∩ S = P '' bigon ε := by
    ext v
    constructor
    · rintro ⟨hvU, hvS⟩
      have h2 : (⟨v, hvS⟩ : S) ∈ Subtype.val ⁻¹' U := hvU
      rw [hU'] at h2
      obtain ⟨z, hz, hz'⟩ := h2
      exact ⟨z, hz, congrArg Subtype.val hz'⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, h.mem z⟩
      have h2 : (⟨P z, h.mem z⟩ : S) ∈ Subtype.val ⁻¹' U := by
        rw [hU']
        exact ⟨z, hz, rfl⟩
      exact h2
  have hK : IsCompact ({z : ℂ | 0 ≤ ε * z.im} ∩ {z | ε * z.im ≤ ε * z.re} ∩
      {z | ε * z.im ≤ 1 / 2 - ε * z.re}) := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).reProdIm (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.of_isClosed_subset (((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))).inter
        (isClosed_le (by fun_prop) (by fun_prop))) ?_
    rintro z ⟨⟨h₁, h₂⟩, h₃⟩
    simp only [mem_ofPred_eq] at h₁ h₂ h₃
    rcases hε with rfl | rfl <;> constructor <;> constructor <;> linarith
  refine connectedComponentIn_eq_image_of_isOpen h.continuous hU hUS h.mem
    (convex_bigon ε).isPreconnected hK (fun z hz => ⟨⟨hz.1.le, hz.2.1.le⟩, hz.2.2.le⟩)
    (fun z hz => h.notMem_of_mem_bigon hε hz) (fun z hz hz' => ?_) hy
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
  simp only [mem_ofPred_eq] at h₁ h₂ h₃
  by_cases h₀ : z.im = 0
  · exact Or.inl ((h.lower_iff z).2 ⟨0, by simp [h₀]⟩)
  · have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h₁' : 0 < ε * z.im := lt_of_le_of_ne h₁ fun e => h₀ (by
      rcases hε with rfl | rfl <;> linarith)
    have hw := wave_side hε 0 (x := ε * z.re) (by linarith) (by linarith)
    rw [← mul_assoc, hε2, one_mul, Fin.val_zero, Nat.cast_zero, zero_div, zero_add, sign,
      if_pos rfl, one_mul] at hw
    refine Or.inr ((h.upper_iff z).2 ⟨0, ?_⟩)
    have he : ε * z.im = min (ε * z.re) (1 / 2 - ε * z.re) :=
      le_antisymm (le_min h₂ h₃) (not_lt.1 fun hlt => hz' ⟨h₁', (lt_min_iff.1 hlt).1,
        (lt_min_iff.1 hlt).2⟩)
    rw [hw, ← he, ← mul_assoc, hε2]
    simp

/-- The bigons are open discs. -/
theorem nonempty_homeomorph_bigon (h : IsBigonDiagram S P a b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Nonempty (↥(P '' bigon ε) ≃ₜ ↥(Metric.ball (0 : ℂ) 1)) := by
  have hemb : IsEmbedding fun z : bigon ε => P z := IsEmbedding.subtypeVal.comp
    (h.isOpenEmbedding (isOpen_bigon ε) (h.injOn_bigon hε)).isEmbedding
  have hrange : range (fun z : bigon ε => P z) = P '' bigon ε := by
    ext y
    exact ⟨fun ⟨z, h⟩ => ⟨z, z.2, h⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_bigon ε)
    (by
      rw [(isOpen_bigon ε).interior_eq]
      refine ⟨⟨ε / 4, ε / 8⟩, ?_, ?_, ?_⟩ <;> rcases hε with rfl | rfl <;> norm_num)
    (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).reProdIm
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isBounded.subset fun z ⟨h₁, h₂, h₃⟩ => by
        rcases hε with rfl | rfl <;> constructor <;> constructor <;> linarith)
  rw [(isOpen_bigon ε).interior_eq] at he
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image _).trans (Homeomorph.setCongr he))⟩

omit [T2Space Y] in
/-- The region of the base point is connected. -/
theorem image_annulus_subset (h : IsBigonDiagram S P a b) {y : Y} (hy : y ∈ P '' annulus) :
    P '' annulus ⊆ region S (range a ∪ range b) y :=
  (isPreconnected_annulus.image _ h.continuous.continuousOn).subset_connectedComponentIn hy <| by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨h.mem z, h.notMem_of_mem_annulus hz⟩

end IsBigonDiagram

end Checks.BigonDiagram

end
