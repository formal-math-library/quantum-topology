/-
The picture of a flat tangle in the plane, with vertical half lines at its ends.
-/
import Canon.Lemmas.FlatTangle.Comp
import Canon.Lemmas.FlatTangle.EndsJoined
import Canon.Lemmas.FlatTangle.SliceDrawings
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.GeneralPosition

/-!
# Flat tangles in the plane

A flat tangle is continued below and above the strip by vertical half lines.  Near its ends it is
vertical, so this gives a smooth curve in the plane, which a vertical motion turns into a drawing of
a list of cups and caps.

## Main definitions

* `FlatTangle.thread K`: the subset `K` of the strip with vertical half lines at its points on the
  two boundary lines.

## Main results

* `FlatTangleEmbedding.eventually_vertical`: the arcs of a flat tangle are vertical in a strip of
  positive height along each boundary line.
* `FlatTangleEmbedding.isCurveAt_thread`: the arcs, continued by half lines, form a smooth curve.
-/

open Set Filter Topology
open scoped ContDiff

namespace FlatTangle

/-- The subset `K` of the strip, with vertical half lines below its points of height `0` and above
its points of height `1`. -/
def thread (K : Set (ℝ × ℝ)) : Set ℂ :=
  {z | (z.re, max 0 (min z.im 1)) ∈ K}

variable {K : Set (ℝ × ℝ)} {z : ℂ}

/-- In the strip nothing is changed. -/
theorem mem_thread (h₀ : 0 ≤ z.im) (h₁ : z.im ≤ 1) : z ∈ thread K ↔ (z.re, z.im) ∈ K := by
  rw [thread, mem_ofPred_eq, min_eq_left h₁, max_eq_right h₀]

/-- Below the strip there are half lines. -/
theorem mem_thread_of_nonpos (h : z.im ≤ 0) : z ∈ thread K ↔ (z.re, (0 : ℝ)) ∈ K := by
  rw [thread, mem_ofPred_eq, max_eq_left ((min_le_left _ _).trans h)]

/-- Above the strip there are half lines. -/
theorem mem_thread_of_one_le (h : 1 ≤ z.im) : z ∈ thread K ↔ (z.re, (1 : ℝ)) ∈ K := by
  rw [thread, mem_ofPred_eq, min_eq_right h, max_eq_right zero_le_one]

/-- The map of the plane to the strip is continuous. -/
theorem continuous_strip : Continuous fun z : ℂ => (z.re, max 0 (min z.im 1)) := by
  fun_prop

/-- A closed set stays closed. -/
theorem isClosed_thread (hK : IsClosed K) : IsClosed (thread K) :=
  hK.preimage continuous_strip

/-- A connected set stays connected. -/
theorem isPreconnected_thread (hK : IsPreconnected K) (h : ∀ x ∈ K, x.2 ∈ Icc (0 : ℝ) 1) :
    IsPreconnected (thread K) := by
  rcases (thread K).eq_empty_or_nonempty with h₀ | ⟨z₀, hz₀⟩
  · rw [h₀]
    exact isPreconnected_empty
  let f : ℝ × ℝ → ℂ := fun x => ⟨x.1, x.2⟩
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous
  have hfK : f '' K ⊆ thread K := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_thread (h x hx).1 (h x hx).2).2 hx
  have hseg : ∀ z ∈ thread K, ∃ C ⊆ thread K, IsPreconnected C ∧ f '' K ⊆ C ∧ z ∈ C := by
    intro z hz
    let y := max 0 (min z.im 1)
    let g : ℝ → ℂ := fun u => ⟨z.re, u⟩
    have hg : Continuous g := hf.comp (continuous_const.prodMk continuous_id)
    have h₁ : g '' uIcc y z.im ⊆ thread K := by
      rintro _ ⟨u, hu, rfl⟩
      have h₂ : max 0 (min u 1) = y := by
        rcases le_total z.im 0 with h₃ | h₃
        · have h₄ : y = 0 := max_eq_left ((min_le_left _ _).trans h₃)
          rw [h₄, uIcc_of_ge h₃] at hu
          rw [h₄, max_eq_left ((min_le_left _ _).trans hu.2)]
        rcases le_total z.im 1 with h₄ | h₄
        · have h₅ : y = z.im := by
            show max 0 (min z.im 1) = z.im
            rw [min_eq_left h₄, max_eq_right h₃]
          rw [h₅, uIcc_self] at hu
          rw [mem_singleton_iff.1 hu]
        · have h₅ : y = 1 := by
            show max 0 (min z.im 1) = 1
            rw [min_eq_right h₄, max_eq_right zero_le_one]
          rw [h₅, uIcc_of_le h₄] at hu
          rw [h₅, min_eq_right hu.1, max_eq_right zero_le_one]
      show (z.re, max 0 (min u 1)) ∈ K
      rw [h₂]
      exact hz
    refine ⟨f '' K ∪ g '' uIcc y z.im, union_subset hfK h₁, ?_, subset_union_left,
      Or.inr ⟨z.im, right_mem_uIcc, rfl⟩⟩
    exact (hK.image f hf.continuousOn).union (g y) ⟨(z.re, y), hz, rfl⟩ ⟨y, left_mem_uIcc, rfl⟩
      (isPreconnected_uIcc.image g hg.continuousOn)
  obtain ⟨C₀, h₁, h₂, h₃, h₄⟩ := hseg z₀ hz₀
  refine isPreconnected_of_forall z₀ fun z hz => ?_
  obtain ⟨C, h₅, h₆, h₇, h₈⟩ := hseg z hz
  obtain ⟨x, hx⟩ : K.Nonempty := ⟨_, hz₀⟩
  exact ⟨C₀ ∪ C, union_subset h₁ h₅, Or.inl h₄, Or.inr h₈,
    h₂.union (f x) (h₃ ⟨x, hx, rfl⟩) (h₇ ⟨x, hx, rfl⟩) h₆⟩

/-! ### Vertical ends -/

/-- An arc over the bottom line, with vertical germs at its ends, is vertical in a strip of positive
height along this line. -/
theorem exists_vertical_of_arc {γ : ℝ → ℝ × ℝ} {ε : ℝ} (hγ : Continuous γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).2) (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).2) (hε : 0 < ε)
    (hv : ∀ s ∈ Icc 0 ε, (γ s).1 = (γ 0).1 ∧ (γ (1 - s)).1 = (γ 1).1) :
    ∃ δ > 0, ∀ x y : ℝ, 0 ≤ y → y ≤ δ →
      ((x, y) ∈ γ '' Icc 0 1 ↔ (x, (0 : ℝ)) ∈ γ '' Icc 0 1) := by
  have hγ₂ : Continuous fun s => (γ s).2 := continuous_snd.comp hγ
  wlog hε' : ε ≤ 1 / 2 generalizing ε
  · exact this (ε := 1 / 2) (by norm_num) (fun s hs => hv s ⟨hs.1, hs.2.trans (not_le.1 hε').le⟩)
      le_rfl
  -- the middle part of the arc, with the ends that do not lie on the line
  obtain ⟨a, ha₀, ha, ha'⟩ : ∃ a, 0 ≤ a ∧ ((γ 0).2 = 0 → a = ε) ∧ ((γ 0).2 ≠ 0 → a = 0) := by
    by_cases h₀ : (γ 0).2 = 0
    · exact ⟨ε, hε.le, fun _ => rfl, fun h₁ => absurd h₀ h₁⟩
    · exact ⟨0, le_rfl, fun h₁ => absurd h₁ h₀, fun _ => rfl⟩
  obtain ⟨b, hb₁, hb, hb'⟩ : ∃ b, b ≤ 1 ∧ ((γ 1).2 = 0 → b = 1 - ε) ∧ ((γ 1).2 ≠ 0 → b = 1) := by
    by_cases h₀ : (γ 1).2 = 0
    · exact ⟨1 - ε, by linarith, fun _ => rfl, fun h₁ => absurd h₀ h₁⟩
    · exact ⟨1, le_rfl, fun h₁ => absurd h₁ h₀, fun _ => rfl⟩
  have haε : a ≤ ε := by
    by_cases h₀ : (γ 0).2 = 0
    · exact (ha h₀).le
    · exact (ha' h₀).le.trans hε.le
  have hbε : 1 - ε ≤ b := by
    by_cases h₀ : (γ 1).2 = 0
    · exact (hb h₀).ge
    · exact (sub_le_self _ hε.le).trans (hb' h₀).ge
  have hmid : ∀ s ∈ Icc a b, 0 < (γ s).2 := by
    intro s hs
    have hs₀ := ha₀.trans hs.1
    have hs₁ := hs.2.trans hb₁
    refine lt_of_le_of_ne (h s ⟨hs₀, hs₁⟩) fun h₀ => ?_
    rcases hs₀.eq_or_lt with rfl | hs₀
    · have h₁ := ha h₀.symm
      linarith [hs.1]
    rcases hs₁.eq_or_lt with rfl | hs₁
    · have h₁ := hb h₀.symm
      linarith [hs.2]
    · exact (hpos s ⟨hs₀, hs₁⟩).ne h₀
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : a ≤ b))
    hγ₂.continuousOn
  refine ⟨(γ s₀).2 / 2, half_pos (hmid s₀ hs₀), fun x y hy₀ hy => ?_⟩
  have hlow : ∀ s ∈ Icc a b, y < (γ s).2 := fun s hs =>
    lt_of_le_of_lt hy ((half_lt_self (hmid s₀ hs₀)).trans_le (hmin hs))
  constructor
  · rintro ⟨s, hs, hsxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsxy
    by_cases hsa : s < a
    · have h₀ : (γ 0).2 = 0 := by_contra fun h₀ => (hsa.trans_eq (ha' h₀)).not_ge hs.1
      refine ⟨0, left_mem_Icc.2 zero_le_one, Prod.ext ?_ h₀⟩
      exact (hv s ⟨hs.1, hsa.le.trans haε⟩).1.symm
    · have hsb : b < s := lt_of_not_ge fun hsb => lt_irrefl _ (hlow s ⟨not_lt.1 hsa, hsb⟩)
      have h₀ : (γ 1).2 = 0 := by_contra fun h₀ => (hsb.trans_eq' (hb' h₀)).not_ge hs.2
      refine ⟨1, right_mem_Icc.2 zero_le_one, Prod.ext ?_ h₀⟩
      have h₁ := (hv (1 - s) ⟨by linarith [hs.2], by linarith⟩).2
      rw [sub_sub_cancel] at h₁
      exact h₁.symm
  · rintro ⟨s, hs, hsx⟩
    obtain ⟨rfl, h₀⟩ := Prod.ext_iff.1 hsx
    have h₀ : (γ s).2 = 0 := h₀
    rcases hs.1.eq_or_lt with rfl | hs₀'
    · -- the first end
      obtain ⟨u, hu, huy⟩ := intermediate_value_Icc hε.le hγ₂.continuousOn
        (show y ∈ Icc (γ 0).2 (γ ε).2 from ⟨h₀.trans_le hy₀, (hlow ε ⟨haε, by linarith⟩).le⟩)
      exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, Prod.ext (hv u hu).1 huy⟩
    rcases hs.2.eq_or_lt with rfl | hs₁'
    · -- the last end
      obtain ⟨u, hu, huy⟩ := intermediate_value_Icc' (sub_le_self 1 hε.le) hγ₂.continuousOn
        (show y ∈ Icc (γ 1).2 (γ (1 - ε)).2 from
          ⟨h₀.trans_le hy₀, (hlow (1 - ε) ⟨by linarith, hbε⟩).le⟩)
      refine ⟨u, ⟨by linarith [hu.1], hu.2⟩, Prod.ext ?_ huy⟩
      have h₁ := (hv (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
      rwa [sub_sub_cancel] at h₁
    · exact absurd h₀ (hpos s ⟨hs₀', hs₁'⟩).ne'

end FlatTangle

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- **The arcs of a flat tangle are vertical in a strip along each boundary line**, of any height
that is small enough. -/
theorem eventually_vertical : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (i : Fin p.nA) (z : ℂ),
    (z.im ≤ δ → (z ∈ thread (p.arc i '' Icc 0 1) ↔ (z.re, (0 : ℝ)) ∈ p.arc i '' Icc 0 1)) ∧
      (1 - δ ≤ z.im →
        (z ∈ thread (p.arc i '' Icc 0 1) ↔ (z.re, (1 : ℝ)) ∈ p.arc i '' Icc 0 1)) := by
  refine eventually_all.2 fun i => ?_
  have hγ := (p.smooth_arc i).continuous
  obtain ⟨ε, hε, hv⟩ := p.vertical i
  obtain ⟨δ₀, hδ₀, h₀⟩ := exists_vertical_of_arc hγ (fun s hs => (p.arc_snd_mem_Icc i hs).1)
    (fun s hs => (p.arc_mem i s hs).1) hε hv
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_vertical_of_arc (γ := fun s => ((p.arc i s).1, 1 - (p.arc i s).2))
    (by fun_prop) (fun s hs => sub_nonneg.2 (p.arc_snd_mem_Icc i hs).2)
    (fun s hs => sub_pos.2 (p.arc_mem i s hs).2) hε hv
  have key : ∀ x y : ℝ, (x, y) ∈ (fun s => ((p.arc i s).1, 1 - (p.arc i s).2)) '' Icc 0 1 ↔
      (x, 1 - y) ∈ p.arc i '' Icc 0 1 := fun x y => by
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr_right fun _ => ⟨fun h => by simp only at h ⊢; linarith,
      fun h => by simp only at h ⊢; linarith⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (lt_min hδ₁ one_pos))] with δ hδ z
  obtain ⟨hδ₂, hδ₃, hδ₄⟩ := lt_min_iff.1 hδ.2 |>.imp_right lt_min_iff.1
  constructor
  · intro hz
    rcases le_total z.im 0 with hz₀ | hz₀
    · exact mem_thread_of_nonpos hz₀
    · exact (mem_thread hz₀ (hz.trans hδ₄.le)).trans (h₀ _ _ hz₀ (hz.trans hδ₂.le))
  · intro hz
    rcases le_total 1 z.im with hz₀ | hz₀
    · exact mem_thread_of_one_le hz₀
    · have h₂ := h₁ z.re (1 - z.im) (by linarith) (by linarith)
      rw [key, key, sub_sub_cancel, sub_zero] at h₂
      exact (mem_thread (by linarith) hz₀).trans h₂

/-- The arcs of a flat tangle, without its circles. -/
def arcs : Set (ℝ × ℝ) :=
  ⋃ i, p.arc i '' Icc 0 1

/-- A point of the arcs on a boundary line is a marked point. -/
theorem mem_markedPoints_of_mem_arcs {x : ℝ × ℝ} (hx : x ∈ p.arcs) (h : x.2 = 0 ∨ x.2 = 1) :
    x ∈ markedPoints m n := by
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
  rcases h with h | h
  · obtain ⟨l, hl, h₁⟩ := p.arc_eq_of_snd_eq_zero i hs h
    exact ⟨l, Or.inl ⟨hl, h₁⟩⟩
  · obtain ⟨l, hl, h₁⟩ := p.arc_eq_of_snd_eq_one i hs h
    exact ⟨l, Or.inr ⟨hl, h₁⟩⟩

end FlatTangleEmbedding

namespace FlatTangle

/-- There are finitely many marked points. -/
theorem finite_markedPoints (m n : ℕ) : (markedPoints m n).Finite := by
  refine (((finite_lt_nat (2 * n)).image fun k : ℕ => ((k : ℝ) + 1, (0 : ℝ))).union
    ((finite_lt_nat (2 * m)).image fun k : ℕ => ((k : ℝ) + 1, (1 : ℝ)))).subset ?_
  rintro _ ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
  exacts [Or.inl ⟨k, hk, rfl⟩, Or.inr ⟨k, hk, rfl⟩]

/-- A set that is a vertical line near a point is a smooth curve there. -/
theorem isCurveAt_of_vertical {S : Set ℂ} {z : ℂ} (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.re = z.re) : FurtherNotions.PlanarIsotopy.IsCurveAt S z := by
  have h₁ := FurtherNotions.PlanarIsotopy.map_graph_im (g := fun _ => z.re) contDiff_const hz h
  have h₂ : HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
    have h₃ := ((hasDerivAt_id z.im).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ)
    simp only [Complex.ofReal_one, one_mul] at h₃
    exact h₃.congr_of_eventuallyEq (Eventually.of_forall fun y => Complex.mk_eq_add_mul_I _ _)
  exact ⟨_, z.im, FurtherNotions.PlanarIsotopy.contDiff_mk contDiff_const contDiff_id,
    h₂.deriv.trans_ne Complex.I_ne_zero, rfl, h₁⟩

end FlatTangle

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- Inside the strip the arcs are smooth curves. -/
theorem isCurveAt_of_mem_Ioo {z : ℂ} (hz : z ∈ thread p.arcs) (h : z.im ∈ Ioo (0 : ℝ) 1) :
    FurtherNotions.PlanarIsotopy.IsCurveAt (thread p.arcs) z := by
  have hstrip {w : ℂ} (hw : w.im ∈ Ioo (0 : ℝ) 1) := mem_thread (K := p.arcs) hw.1.le hw.2.le
  obtain ⟨i, s₀, hs₀, hz'⟩ := mem_iUnion.1 ((hstrip h).1 hz)
  obtain ⟨hre, him⟩ := Prod.ext_iff.1 hz'
  have hre : (p.arc i s₀).1 = z.re := hre
  have him : (p.arc i s₀).2 = z.im := him
  have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 := by
    have h₁ (h₂ : p.arc i s₀ ∈ markedPoints m n) : False := by
      rcases snd_eq_of_mem_markedPoints h₂ with h₃ | h₃
      · exact h.1.ne (h₃.symm.trans him)
      · exact h.2.ne (him.symm.trans h₃)
    refine ⟨lt_of_le_of_ne hs₀.1 ?_, lt_of_le_of_ne hs₀.2 ?_⟩
    · rintro rfl
      exact h₁ (p.arc_zero_mem i)
    · rintro rfl
      exact h₁ (p.arc_one_mem i)
  let c : ℝ → ℂ := fun s => ⟨(p.arc i s).1, (p.arc i s).2⟩
  have hc : ContDiff ℝ ∞ c := FurtherNotions.PlanarIsotopy.contDiff_mk
    (contDiff_fst.comp (p.smooth_arc i)) (contDiff_snd.comp (p.smooth_arc i))
  have hcz : c s₀ = z := Complex.ext hre him
  refine ⟨c, s₀, hc, fun hd => ?_, hcz, le_antisymm ?_ fun V hV => ?_⟩
  · have h₁ : HasDerivAt c 0 s₀ := hd ▸ (hc.differentiable (by simp) s₀).hasDerivAt
    have h₂ : HasDerivAt (fun s => (p.arc i s).1) 0 s₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ h₁
    have h₃ : HasDerivAt (fun s => (p.arc i s).2) 0 s₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ h₁
    exact (p.immersion_arc i s₀ hs₀).elim (fun h => h h₂.deriv) fun h => h h₃.deriv
  · refine tendsto_nhdsWithin_iff.2 ⟨hcz ▸ hc.continuous.continuousAt, ?_⟩
    filter_upwards [Ioo_mem_nhds hs₀'.1 hs₀'.2] with s hs
    exact (hstrip (w := c s) (p.arc_mem i s hs)).2
      (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩)
  · obtain ⟨J, hJ, hJo, hJs⟩ := mem_nhds_iff.1 hV
    have h₁ : IsClosed (p.arc i '' (Icc 0 1 \ J) ∪
        ⋃ i' ∈ ({i}ᶜ : Set (Fin p.nA)), p.arc i' '' Icc 0 1) :=
      ((isCompact_Icc.diff hJo).image (p.smooth_arc i).continuous).isClosed.union
        ((toFinite _).isClosed_biUnion fun i' _ =>
          (isCompact_Icc.image (p.smooth_arc i').continuous).isClosed)
    have h₂ : (z.re, z.im) ∉ p.arc i '' (Icc 0 1 \ J) ∪
        ⋃ i' ∈ ({i}ᶜ : Set (Fin p.nA)), p.arc i' '' Icc 0 1 := by
      rintro (⟨s, hs, h₃⟩ | h₃)
      · exact hs.2 ((p.arc_inj i i s hs.1 s₀ hs₀ (h₃.trans hz'.symm)).2 ▸ hJs)
      · obtain ⟨i', hi', s, hs, h₃⟩ := mem_iUnion₂.1 h₃
        exact hi' (p.arc_inj i' i s hs s₀ hs₀ (h₃.trans hz'.symm)).1
    have h₃ : Continuous fun w : ℂ => (w.re, w.im) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((h₁.isOpen_compl.preimage h₃).mem_nhds h₂),
      nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds h),
      self_mem_nhdsWithin] with w h₄ h₅ h₆
    obtain ⟨i', s, hs, h₇⟩ := mem_iUnion.1 ((hstrip h₅).1 h₆)
    by_cases hi : i' = i
    · subst hi
      have hsJ : s ∈ J := by_contra fun hsJ => h₄ (Or.inl ⟨s, ⟨hs, hsJ⟩, h₇⟩)
      obtain ⟨h₈, h₉⟩ := Prod.ext_iff.1 h₇
      exact (Complex.ext h₈ h₉ : c s = w) ▸ hJ hsJ
    · exact (h₄ (Or.inr (mem_iUnion₂.2 ⟨i', hi, s, hs, h₇⟩))).elim

/-- **The arcs of a flat tangle, continued by vertical half lines, are smooth curves.** -/
theorem isCurveAt_thread {z : ℂ} (hz : z ∈ thread p.arcs) :
    FurtherNotions.PlanarIsotopy.IsCurveAt (thread p.arcs) z := by
  obtain ⟨δ, hδ, hδ₀⟩ := (p.eventually_vertical.and self_mem_nhdsWithin).exists
  have hδ₀ : 0 < δ := hδ₀
  have hthread {w : ℂ} : w ∈ thread p.arcs ↔ ∃ i, w ∈ thread (p.arc i '' Icc 0 1) := mem_iUnion
  -- near a marked point there is a vertical line
  have key : ∀ y : ℝ, y = 0 ∨ y = 1 → (z.re, y) ∈ p.arcs →
      (∀ᶠ w in 𝓝 z, w ∈ thread p.arcs ↔ (w.re, y) ∈ p.arcs) →
      FurtherNotions.PlanarIsotopy.IsCurveAt (thread p.arcs) z := by
    intro y hy hzy h
    refine isCurveAt_of_vertical hz ?_
    have h₁ : ({x : ℝ | (x, y) ∈ p.arcs} \ {z.re}).Finite := by
      refine ((finite_markedPoints m n).preimage (Prod.mk_left_injective y).injOn).subset ?_
      exact fun x hx => p.mem_markedPoints_of_mem_arcs hx.1 hy
    filter_upwards [h, Complex.continuous_re.continuousAt
      (h₁.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with w hw hw'
    refine hw.trans ⟨fun h₂ => by_contra fun h₃ => hw' ⟨h₂, h₃⟩, fun h₂ => h₂ ▸ hzy⟩
  rcases lt_or_ge z.im δ with h | h
  · have h₁ : ∀ w : ℂ, w.im < δ → (w ∈ thread p.arcs ↔ (w.re, (0 : ℝ)) ∈ p.arcs) := fun w hw =>
      hthread.trans ((exists_congr fun i => (hδ i w).1 hw.le).trans mem_iUnion.symm)
    refine key 0 (Or.inl rfl) ((h₁ z h).1 hz) ?_
    filter_upwards [(isOpen_Iio.preimage Complex.continuous_im).mem_nhds h] using h₁
  rcases lt_or_ge (1 - δ) z.im with h' | h'
  · have h₁ : ∀ w : ℂ, 1 - δ < w.im → (w ∈ thread p.arcs ↔ (w.re, (1 : ℝ)) ∈ p.arcs) :=
      fun w hw => hthread.trans ((exists_congr fun i => (hδ i w).2 hw.le).trans mem_iUnion.symm)
    refine key 1 (Or.inr rfl) ((h₁ z h').1 hz) ?_
    filter_upwards [(isOpen_Ioi.preimage Complex.continuous_im).mem_nhds h'] using h₁
  · exact p.isCurveAt_of_mem_Ioo hz ⟨hδ₀.trans_le h, h'.trans_lt (sub_lt_self 1 hδ₀)⟩

end FlatTangleEmbedding
