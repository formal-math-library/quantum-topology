/-
Pushed arcs near their ends.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Seam
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Pushed arcs

The arc clause of a cell code asks for a square whose lower side is an arc of the curves and whose
other lines run off the curves between two corners.  Near the crossing at one of its ends such a
square stays in the chart there, and it may be cut at a short segment which starts on the end and
otherwise lies in the corner.

## Main definitions

* `BorderedFloer.CodeGluing.IsPushedArc`: an arc with its pushed copies.
* `BorderedFloer.CodeGluing.EndsAt`: what is known of a pushed arc near one end.

## Main results

* `BorderedFloer.CodeGluing.exists_cut`: the cut near an end.
* `BorderedFloer.CodeGluing.EndsAt.exists_small`: the ends in smaller charts.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer

namespace BorderedFloer.CodeGluing

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The square `h` is an arc of `K` that misses `Pts` and runs from the end `k` at the centre of
`c` to the end `k'` at that of `c'`, with its pushed copies on the side of the corner `k`. -/
def IsPushedArc (K Pts : Set M) (c : OpenPartialHomeomorph S ℂ) (k : ZMod 4)
    (c' : OpenPartialHomeomorph S ℂ) (k' : ZMod 4) (h : ℝ → ℝ → M) : Prop :=
  ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧ h 0 0 = centre c ∧ h 1 0 = centre c' ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ K ∧ h t 0 ∉ Pts) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = ((c.symm (r * Complex.I ^ k.val) : S) : M)) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = ((c'.symm (r * Complex.I ^ k'.val) : S) : M)) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet c k ∧ h 1 s ∈ cornerSet c' (k' - 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ K

/-- The square `f` ends at the centre of `c` along the ray `k`, its pushed copies in the corner
`i` there and off `K`. -/
def EndsAt (K : Set M) (c : OpenPartialHomeomorph S ℂ) (k i : ZMod 4) (f : ℝ → ℝ → M) : Prop :=
  ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 1) ∧ f 1 0 = centre c ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, f t 0 ∈ K) ∧
    (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      f t 0 = ((c.symm (r * Complex.I ^ k.val) : S) : M)) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, f 1 s ∈ cornerSet c i ∧ ∀ t ∈ Icc (0 : ℝ) 1, f t s ∈ S \ K

/-- A turn by one quarter. -/
theorem neg_I_pow_val (k : ZMod 4) :
    (-Complex.I) ^ k.val = (-Complex.I) ^ (k - 1).val * -Complex.I := by
  rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl
  · rw [show ((0 : ZMod 4) - 1).val = 3 from rfl, show (0 : ZMod 4).val = 0 from rfl]
    simp [pow_succ]
  all_goals rfl

/-- Seen from the end `k`, the corner `k - 1` is below and the corner `k` above. -/
theorem turned_mem_quadrant {k : ZMod 4} {z : ℂ} :
    (z ∈ sector (k - 1) → 0 < (z * (-Complex.I) ^ k.val).re ∧ (z * (-Complex.I) ^ k.val).im < 0) ∧
    (z ∈ sector k → 0 < (z * (-Complex.I) ^ k.val).re ∧ 0 < (z * (-Complex.I) ^ k.val).im) := by
  refine ⟨fun hz => ?_, fun hz => hz.2⟩
  rw [neg_I_pow_val k, ← mul_assoc]
  exact ⟨by simpa using hz.2.2, by simpa using hz.2.1⟩

variable {c : OpenPartialHomeomorph S ℂ}

/-- A small disc of a chart is the trace of an open set. -/
theorem exists_isOpen_disc (hc : c.target = ball 0 1) (ρ : ℝ) :
    ∃ O : Set M, IsOpen O ∧ ∀ x : S, (x : M) ∈ O ↔ x ∈ c.symm '' (ball 0 ρ ∩ ball 0 1) := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.1 (c.symm.isOpen_image_of_subset_source
    (isOpen_ball.inter isOpen_ball) (s := ball 0 ρ ∩ ball 0 1) fun z hz => hc.symm.subset hz.2)
  exact ⟨O, hO, fun x => iff_of_eq (congrArg (fun A : Set S => x ∈ A) he)⟩

/-- The centre lies in a small disc. -/
theorem centre_mem_disc {ρ : ℝ} (hρ : 0 < ρ) {O : Set M}
    (hO : ∀ x : S, (x : M) ∈ O ↔ x ∈ c.symm '' (ball 0 ρ ∩ ball 0 1)) : centre c ∈ O :=
  (hO _).2 ⟨0, ⟨mem_ball_self hρ, mem_ball_self one_pos⟩, rfl⟩

/-- **Near an end a pushed arc is cut by a short segment in the chart.** -/
theorem exists_cut (hc : c.target = ball 0 1) {K : Set M} (hKS : K ⊆ S)
    (haxes : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 → ((c.symm z : S) : M) ∈ K)
    {f : ℝ → ℝ → M} {k i : ZMod 4} (H : EndsAt K c k i f)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ z : ℝ → ℂ, ContinuousOn z (Icc 0 δ) ∧
      (∀ s ∈ Icc (0 : ℝ) δ, z s ∈ ball (0 : ℂ) ρ ∩ ball 0 1 ∧
        f t₁ s = ((c.symm (z s) : S) : M)) ∧
      (∃ r ∈ Ioo (0 : ℝ) 1, z 0 = r * Complex.I ^ k.val) ∧
      ∀ s ∈ Ioc (0 : ℝ) δ, z s ∈ sector i := by
  classical
  obtain ⟨hf, h1, hin, hray, hpush⟩ := H
  obtain ⟨O, hO, hOe⟩ := exists_isOpen_disc hc ρ
  obtain ⟨ε, hε, hray⟩ := hray
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hf O hO
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU ((1 : ℝ), (0 : ℝ))
    (hUe.subset (show ((1 : ℝ), (0 : ℝ)) ∈ _ from
      ⟨show f 1 0 ∈ O from h1 ▸ centre_mem_disc hρ hOe, h10⟩)).1
  set γ := min (min η ε) 1 / 2
  have hγ : 0 < γ := half_pos (lt_min (lt_min hη hε) one_pos)
  have hγη : γ < η := (half_lt_self (lt_min (lt_min hη hε) one_pos)).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hγε : γ < ε := (half_lt_self (lt_min (lt_min hη hε) one_pos)).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hγ1 : γ ≤ 1 / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  set B : Set (ℝ × ℝ) := Icc (1 - γ) 1 ×ˢ Icc 0 γ
  have hB : B ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2.1, by linarith [hp.2.2]⟩
  -- the box runs in the small disc
  have hS : ∀ p ∈ B, Function.uncurry f p ∈ S := by
    rintro ⟨t, s⟩ hp
    rcases hp.2.1.eq_or_lt with hs | hs
    · obtain rfl : s = 0 := hs.symm
      rcases hp.1.2.eq_or_lt with ht | ht
      · obtain rfl : t = 1 := ht
        show f 1 0 ∈ S
        rw [h1]
        exact (c.symm 0).2
      · exact hKS (hin t ⟨by linarith [hp.1.1], ht⟩)
    · exact ((hpush s ⟨hs, (hB hp).2.2⟩).2 t (hB hp).1).1
  have hmem : ∀ p ∈ B, ∃ z ∈ ball (0 : ℂ) ρ ∩ ball 0 1,
      Function.uncurry f p = ((c.symm z : S) : M) := by
    rintro ⟨t, s⟩ hp
    have hin' : ((t, s) : ℝ × ℝ) ∈ ball ((1 : ℝ), (0 : ℝ)) η := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1],
        by linarith [hp.2.2]⟩
    have hm : Function.uncurry f (t, s) ∈ O :=
      (hUe.symm.subset (show (t, s) ∈ U ∩ _ from ⟨hball hin', hB hp⟩)).1
    obtain ⟨z, hz, he⟩ := (hOe ⟨_, hS _ hp⟩).1 hm
    exact ⟨z, hz, congrArg Subtype.val he.symm⟩
  let F : B → S := fun p => ⟨Function.uncurry f p.1, hS p.1 p.2⟩
  have hsrc : ∀ p, F p ∈ c.source ∧ c (F p) ∈ ball (0 : ℂ) ρ ∩ ball 0 1 ∧
      (F p : M) = ((c.symm (c (F p)) : S) : M) := fun p => by
    obtain ⟨z, hz, he⟩ := hmem p.1 p.2
    have he' : F p = c.symm z := Subtype.ext he
    have hzt : z ∈ c.target := hc.symm.subset hz.2
    rw [he', c.right_inv hzt]
    exact ⟨c.map_target hzt, hz, rfl⟩
  have hFc : Continuous fun p => c (F p) :=
    c.continuousOn.comp_continuous
      ((hf.mono hB).domRestrict.subtype_mk fun p => hS p.1 p.2) fun p => (hsrc p).1
  let Z : ℝ × ℝ → ℂ := fun p => if hp : p ∈ B then c (F ⟨p, hp⟩) else 0
  have hZ : ContinuousOn Z B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hFc.congr fun p => by simp only [domRestrict_apply, Z, dif_pos p.2]
  have hZmem : ∀ p ∈ B, Z p ∈ ball (0 : ℂ) ρ ∩ ball 0 1 ∧
      Function.uncurry f p = ((c.symm (Z p) : S) : M) := fun p hp => by
    simp only [Z, dif_pos hp]
    exact (hsrc ⟨p, hp⟩).2
  have hinj : ∀ {z w : ℂ}, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
      ((c.symm z : S) : M) = c.symm w → z = w := fun hz hw e =>
    c.symm.injOn (hc.symm.subset hz) (hc.symm.subset hw) (Subtype.ext e)
  have hseg : MapsTo (fun s => ((1 - γ, s) : ℝ × ℝ)) (Icc 0 γ) B := fun s hs =>
    ⟨⟨le_rfl, by linarith⟩, hs⟩
  refine ⟨1 - γ, ⟨by linarith, by linarith⟩, γ, ⟨hγ, by linarith⟩, fun s => Z (1 - γ, s),
    hZ.comp (continuous_const.prodMk continuous_id).continuousOn hseg,
    fun s hs => hZmem _ (hseg hs), ?_, fun s hs => ?_⟩
  · obtain ⟨r, hr, he⟩ := hray (1 - γ) ⟨by linarith, by linarith⟩
    have hb : ((r : ℂ) * Complex.I ^ k.val) ∈ ball (0 : ℂ) 1 := by
      simpa [abs_of_pos hr.1] using hr.2
    obtain ⟨h2, h3⟩ := hZmem _ (hseg (left_mem_Icc.2 hγ.le))
    exact ⟨r, hr, hinj h2.2 hb (h3.symm.trans he)⟩
  -- off the curves the box is one quarter
  set G : Set ℂ := Z '' (Icc (1 - γ) 1 ×ˢ Ioc 0 γ)
  have hsub : Icc (1 - γ) 1 ×ˢ Ioc 0 γ ⊆ B := prod_mono subset_rfl Ioc_subset_Icc_self
  have hG : IsPreconnected G :=
    (isPreconnected_Icc.prod isPreconnected_Ioc).image _ (hZ.mono hsub)
  have hoff : ∀ z ∈ G, z ∈ ball (0 : ℂ) 1 ∧ z.re ≠ 0 ∧ z.im ≠ 0 := by
    rintro _ ⟨⟨t, u⟩, hp, rfl⟩
    obtain ⟨h2, h3⟩ := hZmem _ (hsub hp)
    have hK : f t u ∉ K := ((hpush u ⟨hp.2.1, (hB (hsub hp)).2.2⟩).2 t (hB (hsub hp)).1).2
    exact ⟨h2.2, fun e => hK (mem_of_eq_of_mem (show f t u = _ from h3) (haxes _ h2.2 (.inr e))),
      fun e => hK (mem_of_eq_of_mem (show f t u = _ from h3) (haxes _ h2.2 (.inl e)))⟩
  have hend : ((1 : ℝ), γ) ∈ Icc (1 - γ) 1 ×ˢ Ioc 0 γ :=
    ⟨⟨by linarith, le_rfl⟩, hγ, le_rfl⟩
  obtain ⟨w, hw, he⟩ := (hpush γ ⟨hγ, by linarith⟩).1
  obtain ⟨h2, h3⟩ := hZmem _ (hsub hend)
  have hwi : Z (1, γ) ∈ sector i :=
    hinj h2.2 (Manifold3.sector_subset_ball i hw) (h3.symm.trans he.symm) ▸ hw
  exact Manifold3.subset_sector_of_isPreconnected hG (fun z hz => (hoff z hz).1)
    (fun z hz => (hoff z hz).2.1) (fun z hz => (hoff z hz).2.2) (mem_image_of_mem _ hend) hwi
    (mem_image_of_mem _ (show ((1 - γ, s) : ℝ × ℝ) ∈ _ from ⟨⟨le_rfl, by linarith⟩, hs⟩))

/-- **For a short push, an end of a pushed arc lies in a smaller disc.** -/
theorem EndsAt.exists_small {K : Set M} {f : ℝ → ℝ → M} {k i : ZMod 4} (H : EndsAt K c k i f)
    (hc : c.target = ball 0 1) (hKS : K ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ioc (0 : ℝ) δ, ∃ z ∈ sector i, ‖z‖ < ε ∧ f 1 s = ((c.symm z : S) : M)) ∧
      ∀ t ∈ Ioo (1 - δ) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, r < ε ∧
        f t 0 = ((c.symm (r * Complex.I ^ k.val) : S) : M) := by
  obtain ⟨hf, h1, hin, ⟨ε₁, hε₁, hray⟩, hpush⟩ := H
  obtain ⟨O, hO, hOe⟩ := exists_isOpen_disc hc ε
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hf O hO
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU ((1 : ℝ), (0 : ℝ))
    (hUe.subset (show ((1 : ℝ), (0 : ℝ)) ∈ _ from
      ⟨show f 1 0 ∈ O from h1 ▸ centre_mem_disc hε hOe, h10⟩)).1
  refine ⟨min (min (η / 2) ε₁) 1, ⟨lt_min (lt_min (half_pos hη) hε₁) one_pos, min_le_right _ _⟩,
    fun s hs => ?_, fun t ht => ?_⟩
  all_goals have hle : min (min (η / 2) ε₁) 1 ≤ η / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  · have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
    have hsη : s < η := by linarith [hs.2]
    obtain ⟨z, hz, he⟩ := (hpush s ⟨hs.1, hs1⟩).1
    have hm : f 1 s ∈ O := (hUe.symm.subset (show ((1 : ℝ), s) ∈ U ∩ _ from
      ⟨hball (by simpa [Prod.dist_eq, abs_of_pos hs.1, hη] using hsη),
        right_mem_Icc.2 zero_le_one, hs.1.le, hs1⟩)).1
    obtain ⟨v, hv, hev⟩ := (hOe ⟨_, ((hpush s ⟨hs.1, hs1⟩).2 1
      (right_mem_Icc.2 zero_le_one)).1⟩).1 hm
    have hvz : v = z := c.symm.injOn (hc.symm.subset hv.2)
      (hc.symm.subset (Manifold3.sector_subset_ball i hz))
      (Subtype.ext ((congrArg Subtype.val hev).trans he.symm))
    exact ⟨z, hz, hvz ▸ mem_ball_zero_iff.1 hv.1, he.symm⟩
  · have ht0 : 0 < t := by linarith [ht.1, min_le_right (min (η / 2) ε₁) 1]
    have hε₂ : min (min (η / 2) ε₁) 1 ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨r, hr, he⟩ := hray t ⟨by linarith [ht.1], ht.2⟩
    have hm : f t 0 ∈ O := (hUe.symm.subset (show (t, (0 : ℝ)) ∈ U ∩ _ from
      ⟨hball (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_zero,
          abs_lt]
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hη⟩), ⟨ht0.le, ht.2.le⟩,
        left_mem_Icc.2 zero_le_one⟩)).1
    obtain ⟨v, hv, hev⟩ := (hOe ⟨_, hKS (hin t ⟨ht0, ht.2⟩)⟩).1 hm
    have hb : ((r : ℂ) * Complex.I ^ k.val) ∈ ball (0 : ℂ) 1 := by
      simpa [abs_of_pos hr.1] using hr.2
    have hvr : v = r * Complex.I ^ k.val := c.symm.injOn (hc.symm.subset hv.2)
      (hc.symm.subset hb) (Subtype.ext ((congrArg Subtype.val hev).trans he))
    exact ⟨r, hr, by simpa [hvr, abs_of_pos hr.1] using hv.1, he⟩

namespace IsPushedArc

variable {K Pts : Set M} {c' : OpenPartialHomeomorph S ℂ} {k k' : ZMod 4} {h : ℝ → ℝ → M}

/-- A pushed arc near its second end. -/
theorem endsAt (H : IsPushedArc K Pts c k c' k' h) : EndsAt K c' k' (k' - 1) h :=
  ⟨H.1, H.2.2.1, fun t ht => (H.2.2.2.1 t ht).1, H.2.2.2.2.2.1,
    fun s hs => (H.2.2.2.2.2.2 s hs).2⟩

/-- A pushed arc run backwards, near its first end. -/
theorem endsAt_reverse (H : IsPushedArc K Pts c k c' k' h) :
    EndsAt K c k k fun t s => h (1 - t) s := by
  obtain ⟨hf, h0, -, hin, ⟨ε, hε, hray⟩, -, hpush⟩ := H
  refine ⟨hf.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩,
    (congrArg (fun x => h x 0) (sub_self 1)).trans h0,
    fun t ht => (hin _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1,
    ⟨ε, hε, fun t ht => hray _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
    fun s hs => ⟨mem_of_eq_of_mem (congrArg (fun x => h x s) (sub_self 1)) (hpush s hs).1,
      fun t ht => (hpush s hs).2.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩⟩

end IsPushedArc

end BorderedFloer.CodeGluing
