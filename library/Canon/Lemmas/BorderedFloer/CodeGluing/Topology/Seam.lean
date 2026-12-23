/-
The closed surface sewn from two surfaces with a distinguished chart each.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.LoopCode

/-!
# Sewn surfaces

Two closed surfaces, each with a chart at an extra point, are mapped into one space without their
extra points, so that near them the two images run out to one circle: the radius `s` in direction
`u` of the first chart meets the radius in direction `I * conj u` of the second, so that the end
`k` meets the end `1 - k` and the corner `j` the corner `-j`.  The images and the circle make up a
closed surface, on which the images are open and a neighbourhood of the circle is a band.

## Main definitions

* `BorderedFloer.CodeGluing.centre`, `BorderedFloer.CodeGluing.radial`: the extra point and the
  disc about it.
* `BorderedFloer.CodeGluing.IsSeam`: the two maps and the band.
* `BorderedFloer.CodeGluing.sewn`: the surface.

## Main results

* `BorderedFloer.CodeGluing.IsSeam.symm`: the two sides may be exchanged.
* `BorderedFloer.CodeGluing.IsSeam.isCompact_sewn`: the surface is compact.
* `BorderedFloer.CodeGluing.IsSeam.exists_isOpen_left`,
  `BorderedFloer.CodeGluing.IsSeam.exists_isOpen_neck`: the open parts.
* `BorderedFloer.CodeGluing.IsSeam.exists_chart_left`: charts carried to the surface.
-/

noncomputable section

open Set Metric Topology ComplexConjugate

namespace BorderedFloer.CodeGluing

variable {M₁ M₂ Y : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y]

/-- The centre of a chart. -/
def centre {S : Set M₁} (c : OpenPartialHomeomorph S ℂ) : M₁ :=
  ((c.symm 0 : S) : M₁)

/-- The disc about the centre of a chart, with twice its coordinate. -/
def radial {S : Set M₁} (c : OpenPartialHomeomorph S ℂ) (z : ℂ) : M₁ :=
  ((c.symm (z / 2) : S) : M₁)

/-- The direction on the other side. -/
def turnSide (u : Circle) : Circle :=
  ⟨Complex.I * conj (u : ℂ), mem_sphere_zero_iff_norm.2 (by simp [Circle.norm_coe])⟩

/-- The exchange of directions undoes itself. -/
theorem turnSide_turnSide (u : Circle) : turnSide (turnSide u) = u :=
  Circle.ext (by simp [turnSide, ← mul_assoc, Complex.I_mul_I])

/-- The exchange of directions is continuous. -/
theorem continuous_turnSide : Continuous turnSide :=
  (continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)).subtype_mk _

/-- The maps `σ₁`, `σ₂` and the band `N` sew the surfaces `S₁`, `S₂` at the centres of `c₁` and
`c₂`. -/
structure IsSeam (S₁ : Set M₁) (c₁ : OpenPartialHomeomorph S₁ ℂ) (S₂ : Set M₂)
    (c₂ : OpenPartialHomeomorph S₂ ℂ) (σ₁ : M₁ → Y) (σ₂ : M₂ → Y) (N : Circle × ℝ → Y) :
    Prop where
  /-- The first surface is compact. -/
  isCompact_left : IsCompact S₁
  /-- The second surface is compact. -/
  isCompact_right : IsCompact S₂
  /-- The first chart maps onto the unit disc. -/
  target_left : c₁.target = ball 0 1
  /-- The second chart maps onto the unit disc. -/
  target_right : c₂.target = ball 0 1
  /-- The first map is continuous off the centre. -/
  continuousOn_left : ContinuousOn σ₁ (S₁ \ {centre c₁})
  /-- It is injective there. -/
  injOn_left : InjOn σ₁ (S₁ \ {centre c₁})
  /-- The second map is continuous off the centre. -/
  continuousOn_right : ContinuousOn σ₂ (S₂ \ {centre c₂})
  /-- It is injective there. -/
  injOn_right : InjOn σ₂ (S₂ \ {centre c₂})
  /-- The band is continuous. -/
  continuousOn_neck : ContinuousOn N (univ ×ˢ Icc (-1) 1)
  /-- Its middle circle is embedded. -/
  injective_middle : Function.Injective fun u => N (u, 0)
  /-- Below the middle it is the first disc. -/
  neck_neg : ∀ (u : Circle), ∀ t ∈ Ico (-1 : ℝ) 0, N (u, t) = σ₁ (radial c₁ ((-t : ℝ) * (u : ℂ)))
  /-- Above the middle it is the second disc, turned. -/
  neck_pos : ∀ (u : Circle), ∀ t ∈ Ioc (0 : ℝ) 1,
    N (u, t) = σ₂ (radial c₂ ((t : ℝ) * (turnSide u : ℂ)))
  /-- The two images are disjoint. -/
  disjoint_images : Disjoint (σ₁ '' (S₁ \ {centre c₁})) (σ₂ '' (S₂ \ {centre c₂}))
  /-- The middle circle is off both. -/
  middle_notMem : ∀ u, N (u, 0) ∉ σ₁ '' (S₁ \ {centre c₁}) ∪ σ₂ '' (S₂ \ {centre c₂})

/-- The sewn surface. -/
def sewn {S₁ : Set M₁} (c₁ : OpenPartialHomeomorph S₁ ℂ) {S₂ : Set M₂}
    (c₂ : OpenPartialHomeomorph S₂ ℂ) (σ₁ : M₁ → Y) (σ₂ : M₂ → Y) (N : Circle × ℝ → Y) : Set Y :=
  σ₁ '' (S₁ \ {centre c₁}) ∪ σ₂ '' (S₂ \ {centre c₂}) ∪ range fun u => N (u, 0)

section Radial

variable {S : Set M₁} {c : OpenPartialHomeomorph S ℂ} (hc : c.target = ball 0 1)

include hc

/-- The disc of radius less than two lies in the chart. -/
theorem half_mem_target {z : ℂ} (hz : ‖z‖ < 2) : z / 2 ∈ c.target := by
  rw [hc, mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
  linarith

/-- The disc is injective. -/
theorem injOn_radial : InjOn (radial c) (ball 0 2) := fun _ hz _ hw h =>
  (div_left_inj' (two_ne_zero' ℂ)).1 (c.symm.injOn (half_mem_target hc (mem_ball_zero_iff.1 hz))
    (half_mem_target hc (mem_ball_zero_iff.1 hw)) (Subtype.ext h))

/-- Off the origin the disc misses the centre. -/
theorem radial_mem_diff {z : ℂ} (hz : ‖z‖ < 2) (h0 : z ≠ 0) : radial c z ∈ S \ {centre c} :=
  ⟨(c.symm (z / 2)).2, fun h => h0 (injOn_radial hc (mem_ball_zero_iff.2 hz)
    (mem_ball_self two_pos) (h.trans (by simp [radial, centre])))⟩

/-- The disc is continuous. -/
theorem continuousOn_radial : ContinuousOn (radial c) (ball 0 2) :=
  continuous_subtype_val.comp_continuousOn (c.continuousOn_symm.comp
    (continuous_id.div_const 2).continuousOn fun _ hz =>
      half_mem_target hc (mem_ball_zero_iff.1 hz))

/-- An open part of the disc is open in the surface. -/
theorem isOpen_preimage_image_radial {V : Set ℂ} (hV : IsOpen V) (hsub : V ⊆ ball 0 2) :
    IsOpen (Subtype.val ⁻¹' (radial c '' V) : Set S) := by
  have h : (Subtype.val ⁻¹' (radial c '' V) : Set S) = c.symm '' ((fun z => z / 2) '' V) := by
    rw [image_image, show radial c = Subtype.val ∘ fun z => c.symm (z / 2) from rfl, image_comp,
      preimage_image_eq _ Subtype.val_injective]
  rw [h]
  refine c.symm.isOpen_image_of_subset_source ?_ ?_
  · have := (Homeomorph.mulRight₀ (2⁻¹ : ℂ) (by norm_num)).isOpenMap V hV
    simpa [div_eq_mul_inv] using this
  · rintro _ ⟨z, hz, rfl⟩
    exact half_mem_target hc (mem_ball_zero_iff.1 (hsub hz))

omit hc in
/-- A point of the closed disc, its centre excepted, has a radius and a direction. -/
theorem exists_polar {x : M₁} (hx : x ∈ radial c '' closedBall 0 1) (hne : x ≠ centre c) :
    ∃ (u : Circle) (s : ℝ), s ∈ Ioc (0 : ℝ) 1 ∧ x = radial c ((s : ℂ) * u) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have h0 : z ≠ 0 := fun h => hne (by simp [h, radial, centre])
  refine ⟨⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [h0])⟩, ‖z‖,
    ⟨norm_pos_iff.2 h0, mem_closedBall_zero_iff.1 hz⟩, congrArg _ ?_⟩
  exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))).symm

end Radial

namespace IsSeam

variable {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
  {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y}
  (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N)

include h

/-- The two sides may be exchanged. -/
theorem symm : IsSeam S₂ c₂ S₁ c₁ σ₂ σ₁ fun p => N (turnSide p.1, -p.2) where
  isCompact_left := h.isCompact_right
  isCompact_right := h.isCompact_left
  target_left := h.target_right
  target_right := h.target_left
  continuousOn_left := h.continuousOn_right
  injOn_left := h.injOn_right
  continuousOn_right := h.continuousOn_left
  injOn_right := h.injOn_left
  continuousOn_neck := h.continuousOn_neck.comp
    ((continuous_turnSide.comp continuous_fst).prodMk continuous_snd.neg).continuousOn
    fun p hp => ⟨mem_univ _, neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩
  injective_middle u v huv := by
    have := h.injective_middle (show N (turnSide u, 0) = N (turnSide v, 0) by simpa using huv)
    rw [← turnSide_turnSide u, this, turnSide_turnSide]
  neck_neg u t ht := by
    show N (turnSide u, -t) = _
    rw [h.neck_pos _ _ ⟨neg_pos.2 ht.2, neg_le.1 ht.1⟩, turnSide_turnSide]
  neck_pos u t ht := by
    show N (turnSide u, -t) = _
    rw [h.neck_neg _ _ ⟨neg_le_neg ht.2, neg_lt_zero.2 ht.1⟩, neg_neg]
  disjoint_images := h.disjoint_images.symm
  middle_notMem u := by
    show N (turnSide u, -0) ∉ _
    rw [neg_zero, union_comm]
    exact h.middle_notMem _

omit [TopologicalSpace Y] h in
/-- The exchanged data sew the same surface. -/
theorem sewn_symm : sewn c₂ c₁ σ₂ σ₁ (fun p => N (turnSide p.1, -p.2)) = sewn c₁ c₂ σ₁ σ₂ N := by
  rw [sewn, sewn, union_comm (σ₂ '' _)]
  refine congrArg _ (Set.ext fun y => ?_)
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨turnSide u, by simp⟩
  · rintro ⟨u, rfl⟩
    exact ⟨turnSide u, by simp [turnSide_turnSide]⟩

/-- A point below the middle of the band is in the first image. -/
theorem neck_mem_left (u : Circle) {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 0) :
    (-t : ℝ) * (u : ℂ) ∈ ball (0 : ℂ) 2 ∧
      radial c₁ ((-t : ℝ) * (u : ℂ)) ∈ S₁ \ {centre c₁} ∧
      N (u, t) ∈ σ₁ '' (S₁ \ {centre c₁}) := by
  have hn : ‖((-t : ℝ) : ℂ) * (u : ℂ)‖ = -t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    linarith [ht.2]
  have hlt : ‖((-t : ℝ) : ℂ) * (u : ℂ)‖ < 2 := by rw [hn]; linarith [ht.1]
  have hmem := radial_mem_diff h.target_left hlt
    (norm_ne_zero_iff.1 (by rw [hn]; linarith [ht.2]))
  exact ⟨mem_ball_zero_iff.2 hlt, hmem, h.neck_neg u t ht ▸ mem_image_of_mem _ hmem⟩

/-- The band lies in the surface. -/
theorem neck_mem_sewn {p : Circle × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    N p ∈ sewn c₁ c₂ σ₁ σ₂ N := by
  obtain ⟨u, t⟩ := p
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact .inl (.inl (h.neck_mem_left u ⟨hp.1, ht⟩).2.2)
  · exact .inr ⟨u, rfl⟩
  · have := (h.symm.neck_mem_left (turnSide u) (t := -t) ⟨by linarith [hp.2], by linarith⟩).2.2
    simp only [neg_neg, turnSide_turnSide] at this
    exact .inl (.inr this)

/-- A point of the band in the first image is below the middle. -/
theorem neck_neg_of_mem_left {p : Circle × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (hm : N p ∈ σ₁ '' (S₁ \ {centre c₁})) : p.2 < 0 := by
  obtain ⟨u, t⟩ := p
  by_contra hlt
  rcases (not_lt.1 hlt).eq_or_lt with h0 | hpos
  · obtain rfl : t = 0 := h0.symm
    exact h.middle_notMem u (.inl hm)
  · have := (h.symm.neck_mem_left (turnSide u) (t := -t) ⟨by linarith [hp.2], by linarith⟩).2.2
    simp only [neg_neg, turnSide_turnSide] at this
    exact disjoint_left.1 h.disjoint_images hm this

/-- The band is embedded. -/
theorem injOn_neck : InjOn N (univ ×ˢ Icc (-1) 1) := by
  have hneg : ∀ {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
      {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y},
      IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N → ∀ {u v : Circle} {s t : ℝ}, s ∈ Ico (-1 : ℝ) 0 →
      t ∈ Ico (-1 : ℝ) 0 → N (u, s) = N (v, t) → u = v ∧ s = t := by
    intro S₁ c₁ S₂ c₂ σ₁ σ₂ N h u v s t hs ht e
    rw [h.neck_neg u s hs, h.neck_neg v t ht] at e
    have e' := injOn_radial h.target_left (h.neck_mem_left u hs).1 (h.neck_mem_left v ht).1
      (h.injOn_left (h.neck_mem_left u hs).2.1 (h.neck_mem_left v ht).2.1 e)
    have hst : s = t := by
      have := congrArg norm e'
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (neg_nonneg.2 hs.2.le), Real.norm_of_nonneg (neg_nonneg.2 ht.2.le)]
        at this
      linarith
    subst hst
    exact ⟨Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [hs.2])) e'), rfl⟩
  rintro ⟨u, s⟩ hs ⟨v, t⟩ ht e
  rcases lt_trichotomy s 0 with h1 | h1 | h1
  · have ht' : t < 0 := h.neck_neg_of_mem_left ht.2
      (e ▸ (h.neck_mem_left u ⟨hs.2.1, h1⟩).2.2)
    obtain ⟨rfl, rfl⟩ := hneg h ⟨hs.2.1, h1⟩ ⟨ht.2.1, ht'⟩ e
    rfl
  · subst h1
    rcases lt_trichotomy t 0 with h2 | h2 | h2
    · exact absurd (h.neck_neg_of_mem_left hs.2 (e.symm ▸ (h.neck_mem_left v ⟨ht.2.1, h2⟩).2.2))
        (lt_irrefl 0)
    · subst h2
      rw [h.injective_middle e]
    · have := (h.symm.neck_mem_left (turnSide v) (t := -t) ⟨by linarith [ht.2.2], by linarith⟩).2.2
      simp only [neg_neg, turnSide_turnSide, ← e] at this
      exact absurd (.inr this) (h.middle_notMem u)
  · have hu := h.symm.neck_mem_left (turnSide u) (t := -s) ⟨by linarith [hs.2.2], by linarith⟩
    simp only [neg_neg, turnSide_turnSide] at hu
    have ht' : 0 < t := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with h2 | h2
      · exact h.middle_notMem v (.inr (h2 ▸ e ▸ hu.2.2))
      · exact disjoint_left.1 h.disjoint_images (h.neck_mem_left v ⟨ht.2.1, h2⟩).2.2 (e ▸ hu.2.2)
    have e' : N (turnSide (turnSide u), - -s) = N (turnSide (turnSide v), - -t) := by
      simpa [turnSide_turnSide] using e
    have := h.symm
    rw [h.neck_pos u s ⟨h1, hs.2.2⟩, h.neck_pos v t ⟨ht', ht.2.2⟩] at e
    have hv := h.symm.neck_mem_left (turnSide v) (t := -t) ⟨by linarith [ht.2.2], by linarith⟩
    simp only [neg_neg] at hv
    have e'' := injOn_radial h.target_right hu.1 hv.1 (h.injOn_right hu.2.1 hv.2.1 e)
    have hst : s = t := by
      have := congrArg norm e''
      simpa [Circle.norm_coe, abs_of_pos h1, abs_of_pos ht'] using this
    subst hst
    have := Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h1.ne') e'')
    rw [← turnSide_turnSide u, this, turnSide_turnSide]

/-- The first surface is its part off the open disc and the disc. -/
theorem image_left_eq : σ₁ '' (S₁ \ {centre c₁}) =
    σ₁ '' (S₁ \ radial c₁ '' ball 0 1) ∪ N '' (univ ×ˢ Ico (-1) 0) := by
  refine subset_antisymm ?_ (union_subset (image_mono fun x hx => ⟨hx.1, fun e => hx.2 ?_⟩) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hd : x ∈ radial c₁ '' ball 0 1
    · obtain ⟨u, s, hs, rfl⟩ :=
        exists_polar (image_mono ball_subset_closedBall hd) hx.2
      refine .inr ⟨(u, -s), ⟨mem_univ _, by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [h.neck_neg u (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_neg]
    · exact .inl ⟨x, ⟨hx.1, hd⟩, rfl⟩
  · exact ⟨0, mem_ball_self one_pos, by rw [e]; simp [radial, centre]⟩
  · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    exact (h.neck_mem_left u ht).2.2

variable [T2Space Y]

omit [T2Space Y] in
/-- The band is closed. -/
theorem isCompact_band {A : Set (Circle × ℝ)} (hA : IsClosed A) (hsub : A ⊆ univ ×ˢ Icc (-1) 1) :
    IsCompact (N '' A) :=
  ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset hA hsub).image_of_continuousOn
    (h.continuousOn_neck.mono hsub)

omit [T2Space Y] in
/-- The image of a closed part of the first surface off the open disc is compact. -/
theorem isCompact_image_left {A : Set M₁} (hA : IsCompact A)
    (hsub : A ⊆ S₁ \ radial c₁ '' ball 0 1) : IsCompact (σ₁ '' A) :=
  hA.image_of_continuousOn (h.continuousOn_left.mono fun x hx => ⟨(hsub hx).1, fun e =>
    (hsub hx).2 ⟨0, mem_ball_self one_pos, by rw [e]; simp [radial, centre]⟩⟩)

omit [T2Space Y] in
/-- The first surface off the open disc is compact. -/
theorem isCompact_diff_disc : IsCompact (S₁ \ radial c₁ '' ball 0 1) := by
  obtain ⟨O, hO, he⟩ :=
    isOpen_induced_iff.1 (isOpen_preimage_image_radial h.target_left isOpen_ball
      (ball_subset_ball one_le_two))
  have : S₁ \ radial c₁ '' ball 0 1 = S₁ \ O :=
    Set.ext fun x => and_congr_right fun hx =>
      not_congr (iff_of_eq (congrArg (fun A : Set S₁ => (⟨x, hx⟩ : S₁) ∈ A) he.symm))
  rw [this]
  exact h.isCompact_left.diff hO

omit [T2Space Y] in
/-- The sewn surface is compact. -/
theorem isCompact_sewn : IsCompact (sewn c₁ c₂ σ₁ σ₂ N) := by
  have he : sewn c₁ c₂ σ₁ σ₂ N = σ₁ '' (S₁ \ radial c₁ '' ball 0 1) ∪
      σ₂ '' (S₂ \ radial c₂ '' ball 0 1) ∪ N '' (univ ×ˢ Icc (-1) 1) := by
    refine subset_antisymm ?_ ?_
    · rw [sewn, h.image_left_eq, h.symm.image_left_eq]
      rintro _ (((⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)) | ⟨u, rfl⟩)
      · exact .inl (.inl ⟨x, hx, rfl⟩)
      · exact .inr ⟨p, ⟨hp.1, hp.2.1, hp.2.2.le.trans zero_le_one⟩, rfl⟩
      · exact .inl (.inr ⟨x, hx, rfl⟩)
      · exact .inr ⟨(turnSide p.1, -p.2), ⟨mem_univ _, by linarith [hp.2.2],
          by linarith [hp.2.1]⟩, rfl⟩
      · exact .inr ⟨(u, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    · refine union_subset (union_subset ?_ ?_) ?_
      · exact fun y hy => .inl (.inl (h.image_left_eq.ge (.inl hy)))
      · exact fun y hy => .inl (.inr (h.symm.image_left_eq.ge (.inl hy)))
      · rintro _ ⟨p, hp, rfl⟩
        exact h.neck_mem_sewn hp.2
  rw [he]
  exact ((h.isCompact_image_left h.isCompact_diff_disc subset_rfl).union
    (h.symm.isCompact_image_left h.symm.isCompact_diff_disc subset_rfl)).union
    (h.isCompact_band (isClosed_univ.prod isClosed_Icc) subset_rfl)

/-- The image of an open part of the first surface is open in the sewn surface. -/
theorem exists_isOpen_left {V : Set M₁} (hV : IsOpen V) :
    ∃ O, IsOpen O ∧
      σ₁ '' ((S₁ \ {centre c₁}) ∩ V) = O ∩ sewn c₁ c₂ σ₁ σ₂ N := by
  set E := S₁ \ radial c₁ '' ball 0 1
  set B : Set (Circle × ℝ) := univ ×ˢ Ico (-1) 0 ∩
    (fun p => radial c₁ ((-p.2 : ℝ) * (p.1 : ℂ))) ⁻¹' Vᶜ
  -- what is left of the surface is compact
  have hB : IsCompact (N '' (B ∪ univ ×ˢ Icc 0 1)) := by
    refine h.isCompact_band ?_ (union_subset (fun p hp => ⟨hp.1.1, hp.1.2.1, hp.1.2.2.le.trans
      zero_le_one⟩) fun p hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩)
    have hcont : ContinuousOn (fun p : Circle × ℝ => radial c₁ ((-p.2 : ℝ) * (p.1 : ℂ)))
        (univ ×ˢ Icc (-1) 0) := by
      refine (continuousOn_radial h.target_left).comp (by fun_prop) fun p hp => ?_
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (neg_nonneg.2 hp.2.2)]
      linarith [hp.2.1]
    have hcl := hcont.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc)
      hV.isClosed_compl
    convert hcl.union (isClosed_univ.prod (isClosed_Icc (a := (0 : ℝ)) (b := 1))) using 1
    ext ⟨u, t⟩
    simp only [B, mem_union, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ico, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      exacts [.inl ⟨⟨h1.1, h1.2.le⟩, h2⟩, .inr h1]
    · rintro (⟨h1, h2⟩ | h1)
      · rcases h1.2.lt_or_eq with h0 | h0
        exacts [.inl ⟨⟨h1.1, h0⟩, h2⟩, .inr ⟨h0.ge, h0.le.trans zero_le_one⟩]
      · exact .inr h1
  have hK := ((h.isCompact_image_left (h.isCompact_diff_disc.diff hV) sdiff_subset).union
    (h.symm.isCompact_image_left h.symm.isCompact_diff_disc subset_rfl)).union hB
  refine ⟨_, hK.isClosed.isOpen_compl, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx, hxV⟩, rfl⟩
    refine ⟨?_, .inl (.inl (mem_image_of_mem _ hx))⟩
    rintro ((⟨x', hx', e⟩ | ⟨x', hx', e⟩) | ⟨⟨u, t⟩, hp, e⟩)
    · exact hx'.2 (h.injOn_left ⟨hx'.1.1, fun e' => hx'.1.2
        ⟨0, mem_ball_self one_pos, by rw [e']; simp [radial, centre]⟩⟩ hx e ▸ hxV)
    · exact disjoint_left.1 h.disjoint_images (mem_image_of_mem _ hx)
        (e ▸ mem_image_of_mem _ ⟨hx'.1, fun e' => hx'.2
          ⟨0, mem_ball_self one_pos, by rw [e']; simp [radial, centre]⟩⟩)
    · rcases hp with ⟨⟨-, hp⟩, hpV⟩ | ⟨-, hp⟩
      · rw [h.neck_neg u t hp] at e
        exact hpV (mem_of_eq_of_mem (h.injOn_left (h.neck_mem_left u hp).2.1 hx e) hxV)
      · exact (h.neck_neg_of_mem_left ⟨by linarith [hp.1], hp.2⟩
          (e ▸ mem_image_of_mem _ hx)).not_ge hp.1
  · rintro y ⟨hy, hyS⟩
    rcases hyS with (hy' | hy') | ⟨u, rfl⟩
    · rw [h.image_left_eq] at hy'
      rcases hy' with ⟨x, hx, rfl⟩ | ⟨⟨u, t⟩, hp, rfl⟩
      · refine ⟨x, ⟨⟨hx.1, fun e' => hx.2 ⟨0, mem_ball_self one_pos,
          by rw [e']; simp [radial, centre]⟩⟩, by_contra fun hxV => hy ?_⟩, rfl⟩
        exact .inl (.inl ⟨x, ⟨hx, hxV⟩, rfl⟩)
      · refine ⟨_, ⟨(h.neck_mem_left u hp.2).2.1, by_contra fun hxV => hy ?_⟩,
          (h.neck_neg u t hp.2).symm⟩
        exact .inr ⟨(u, t), .inl ⟨hp, hxV⟩, rfl⟩
    · rw [h.symm.image_left_eq] at hy'
      rcases hy' with hy' | ⟨⟨u, t⟩, hp, rfl⟩
      · exact absurd (.inl (.inr hy')) hy
      · exact absurd (.inr ⟨(turnSide u, -t), .inr ⟨mem_univ _, by linarith [hp.2.2],
          by linarith [hp.2.1]⟩, rfl⟩) hy
    · exact absurd (.inr ⟨(u, 0), .inr ⟨mem_univ _, le_rfl, zero_le_one⟩, rfl⟩) hy

/-- An open part of the inside of the band is open in the sewn surface. -/
theorem exists_isOpen_neck {W : Set (Circle × ℝ)} (hW : IsOpen W) :
    ∃ O, IsOpen O ∧ N '' (univ ×ˢ Ioo (-1) 1 ∩ W) = O ∩ sewn c₁ c₂ σ₁ σ₂ N := by
  set A : Set (Circle × ℝ) := univ ×ˢ Icc (-1) 1 \ (univ ×ˢ Ioo (-1) 1 ∩ W)
  have hA : IsClosed A :=
    (isClosed_univ.prod isClosed_Icc).sdiff ((isOpen_univ.prod isOpen_Ioo).inter hW)
  have hK := ((h.isCompact_image_left h.isCompact_diff_disc subset_rfl).union
    (h.symm.isCompact_image_left h.symm.isCompact_diff_disc subset_rfl)).union
    (h.isCompact_band hA sdiff_subset)
  refine ⟨_, hK.isClosed.isOpen_compl, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨u, t⟩, ⟨⟨-, ht⟩, hp⟩, rfl⟩
    refine ⟨?_, h.neck_mem_sewn ⟨ht.1.le, ht.2.le⟩⟩
    rintro ((⟨x, hx, e⟩ | ⟨x, hx, e⟩) | ⟨q, hq, e⟩)
    · have hm : N (u, t) ∈ σ₁ '' (S₁ \ {centre c₁}) :=
        e ▸ h.image_left_eq.ge (.inl (mem_image_of_mem _ hx))
      have ht0 := h.neck_neg_of_mem_left ⟨ht.1.le, ht.2.le⟩ hm
      obtain ⟨hz, hmem, -⟩ := h.neck_mem_left u (t := t) ⟨ht.1.le, ht0⟩
      rw [h.neck_neg u t ⟨ht.1.le, ht0⟩] at e
      refine hx.2 (h.injOn_left ⟨hx.1, fun e' => hx.2 ⟨0, mem_ball_self one_pos,
        by rw [e']; simp [radial, centre]⟩⟩ hmem e ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 ?_))
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (neg_nonneg.2 ht0.le)]
      linarith [ht.1]
    · have e2 : σ₂ x = N (turnSide (turnSide u), - -t) := by simpa [turnSide_turnSide] using e
      have hm : N (turnSide (turnSide u), - -t) ∈ σ₂ '' (S₂ \ {centre c₂}) :=
        e2 ▸ h.symm.image_left_eq.ge (.inl (mem_image_of_mem _ hx))
      have ht0 : -t < 0 := h.symm.neck_neg_of_mem_left (p := (turnSide u, -t))
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ hm
      obtain ⟨hz, hmem, -⟩ :=
        h.symm.neck_mem_left (turnSide u) (t := -t) ⟨by linarith [ht.2], ht0⟩
      rw [h.symm.neck_neg (turnSide u) (-t) ⟨by linarith [ht.2], ht0⟩] at e2
      refine hx.2 (h.injOn_right ⟨hx.1, fun e' => hx.2 ⟨0, mem_ball_self one_pos,
        by rw [e']; simp [radial, centre]⟩⟩ hmem e2 ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 ?_))
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (neg_nonneg.2 ht0.le)]
      linarith [ht.2]
    · exact hq.2 (h.injOn_neck hq.1 ⟨mem_univ _, ht.1.le, ht.2.le⟩ e ▸
        ⟨⟨mem_univ _, ht⟩, hp⟩)
  · rintro y ⟨hy, hyS⟩
    have hin : ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → y = N p →
        y ∈ N '' (univ ×ˢ Ioo (-1) 1 ∩ W) := fun p hp e =>
      ⟨p, by_contra fun hpW => hy (.inr ⟨p, ⟨⟨mem_univ _, hp⟩, hpW⟩, e.symm⟩), e.symm⟩
    rcases hyS with (hy' | hy') | ⟨u, rfl⟩
    · rw [h.image_left_eq] at hy'
      rcases hy' with hy' | ⟨⟨u, t⟩, hp, rfl⟩
      · exact absurd (.inl (.inl hy')) hy
      · exact hin (u, t) ⟨hp.2.1, hp.2.2.le.trans zero_le_one⟩ rfl
    · rw [h.symm.image_left_eq] at hy'
      rcases hy' with hy' | ⟨⟨u, t⟩, hp, rfl⟩
      · exact absurd (.inl (.inr hy')) hy
      · exact hin (turnSide u, -t) ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩ rfl
    · exact hin (u, 0) (by norm_num) rfl

/-- **A chart of the first surface carried to the sewn surface.**  It is the chart shrunk until
it misses the centre. -/
theorem exists_chart_left [T1Space M₁] {c : OpenPartialHomeomorph S₁ ℂ}
    (hc : c.target = ball 0 1) (hne : centre c ≠ centre c₁) :
    ∃ (ε : ℝ) (c' : OpenPartialHomeomorph (sewn c₁ c₂ σ₁ σ₂ N) ℂ),
      ε ∈ Ioc (0 : ℝ) 1 ∧ c'.target = ball 0 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
        ((c.symm ((ε : ℂ) * z) : S₁) : M₁) ∈ S₁ \ {centre c₁} ∧
        ((c'.symm z : sewn c₁ c₂ σ₁ σ₂ N) : Y) = σ₁ ((c.symm ((ε : ℂ) * z) : S₁) : M₁) := by
  classical
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' {centre c₁}ᶜ : Set S₁)) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target
      (isOpen_compl_singleton.preimage continuous_subtype_val)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO 0 ⟨by rw [hc]; exact mem_ball_self one_pos, hne⟩
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  have hscale : ∀ z ∈ ball (0 : ℂ) 1, (ε : ℂ) * z ∈ c.target ∧
      ((c.symm ((ε : ℂ) * z) : S₁) : M₁) ∈ S₁ \ {centre c₁} := by
    intro z hz
    have hlt : ‖(ε : ℂ) * z‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact lt_of_lt_of_le
        (mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hz)) (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hball (mem_ball_zero_iff.2 hlt)
    exact ⟨h1, (c.symm _).2, h2⟩
  let g : ℂ → sewn c₁ c₂ σ₁ σ₂ N := fun z =>
    if hz : z ∈ ball (0 : ℂ) 1 then
      ⟨σ₁ ((c.symm ((ε : ℂ) * z) : S₁) : M₁), .inl (.inl (mem_image_of_mem _ (hscale z hz).2))⟩
    else ⟨N (1, 0), .inr ⟨1, rfl⟩⟩
  have hg : ∀ z ∈ ball (0 : ℂ) 1,
      (g z : Y) = σ₁ ((c.symm ((ε : ℂ) * z) : S₁) : M₁) := fun z hz => by simp only [g, dif_pos hz]
  have hgi : InjOn g (ball 0 1) := fun z hz w hw e => by
    have e' := congrArg Subtype.val e
    rw [hg z hz, hg w hw] at e'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (c.symm.injOn (hscale z hz).1
      (hscale w hw).1 (Subtype.ext (h.injOn_left (hscale z hz).2 (hscale w hw).2 e')))
  have hgc : ContinuousOn g (ball 0 1) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hg
    exact h.continuousOn_left.comp (continuous_subtype_val.comp_continuousOn
      (c.continuousOn_symm.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => (hscale z hz).1)) fun z hz => (hscale z hz).2
  have hgo : IsOpenMap ((ball (0 : ℂ) 1).domRestrict g) := by
    intro V hV
    have hVo : IsOpen (Subtype.val '' V) := isOpen_ball.isOpenMap_subtype_val V hV
    have hsub : Subtype.val '' V ⊆ ball (0 : ℂ) 1 := Subtype.coe_image_subset _ _
    have hW : IsOpen (c.symm '' ((fun z => (ε : ℂ) * z) '' (Subtype.val '' V))) := by
      refine c.symm.isOpen_image_of_subset_source
        ((Homeomorph.mulLeft₀ (ε : ℂ) (Complex.ofReal_ne_zero.2 hε.ne')).isOpenMap _ hVo) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hscale z (hsub hz)).1
    obtain ⟨W, hW', he⟩ := isOpen_induced_iff.1 hW
    obtain ⟨O, hO', hOe⟩ := h.exists_isOpen_left hW'
    refine isOpen_induced_iff.2 ⟨O, hO', ?_⟩
    ext ⟨y, hy⟩
    constructor
    · intro (hyO : y ∈ O)
      obtain ⟨x, ⟨hx, hxW⟩, rfl⟩ := hOe.ge ⟨hyO, hy⟩
      obtain ⟨_, ⟨z, ⟨v, hv, rfl⟩, rfl⟩, hzx⟩ := he.le (show (⟨x, hx.1⟩ : S₁) ∈ _ from hxW)
      exact ⟨v, hv, Subtype.ext (by rw [domRestrict_apply, hg v v.2, hzx])⟩
    · rintro ⟨v, hv, e⟩
      have e' : σ₁ ((c.symm ((ε : ℂ) * v) : S₁) : M₁) = y := by
        rw [← hg v v.2]; exact congrArg Subtype.val e
      exact (hOe.le ⟨_, ⟨(hscale v v.2).2, he.ge ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩⟩, e'⟩).1
  refine ⟨ε, (OpenPartialHomeomorph.ofContinuousOpenRestrict hgi.toPartialEquiv hgc hgo
    isOpen_ball).symm, ⟨hε, min_le_right _ _⟩, rfl, fun z hz => ⟨(hscale z hz).2, hg z hz⟩⟩

end IsSeam

end BorderedFloer.CodeGluing
