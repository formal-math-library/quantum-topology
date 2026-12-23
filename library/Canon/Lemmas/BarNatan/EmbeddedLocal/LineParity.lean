/-
The line sum of a line does not change when the line is changed near one sheet of the surface.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.EndBox
import Canon.Lemmas.BarNatan.EmbeddedLocal.TouchingLine

/-!
# Changing a line near one sheet

The line sum of a line does not change when the line is changed in a small region in which the
surface is one sheet, however often the line crosses this sheet before and after the change.  If
both lines cross the sheet, each is cut at a crossing, and the parts are changed near an end only.
If none does, one line can be moved to the other.  If one line crosses the sheet and the other does
not, both are cut at the crossings next to the region, and what is left is a line between two
neighbouring crossings that is pushed through the sheet.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_of_box`: lines that differ near one sheet only.
* `RefinedNotions.EmbeddedLocal.TubeTheory.exists_lineSum_eq_of_sheet`: the same near every point and
  direction that does not cross the surface.
-/

open Set Function Filter Metric Topology FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] {l : ℂ × ℝ →L[ℝ] ℝ} {a b : ℝ}
  {p q : ℂ × ℝ} {γ γ' : ℝ → ℂ × ℝ} {F F' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}

/-- Lines that agree outside a box, and are near one sheet of the surface in it, without meeting it,
have the same line sum. -/
theorem TubeTheory.lineSum_eq_of_notMem (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {e r c d : ℝ} (hS : IsSheetChart Ω U l e r Φ Ψ)
    (hγ : IsLine U Ω l a b p q γ) (hγ' : ContDiff ℝ ∞ γ') (hl' : ∀ t, l (γ' t) = t)
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, t ∉ Ioo c d → γ' t = γ t ∧ deriv γ' t = deriv γ t)
    (hN : ∀ t ∈ Icc c d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) r ∧ Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) r)
    (h' : ∀ t ∈ Icc c d, γ t ∉ U ∧ γ' t ∉ U) (hc : γ' c = γ c)
    (hF : AlongOn Ω U γ a b F m) (hF' : AlongOn Ω U γ' a b F' m') :
    L.lineSum F U m = L.lineSum F' U m' := by
  refine L.lineSum_eq_of_sheetChart hU hS hγ.contDiff hγ.apply_apply hγ' hl' contDiff_id
    (fun t => by simp) surjective_id hab (fun t ht => ?_) hF hF'
  by_cases htc : t ∈ Ioo c d
  · have hcd := Ioo_subset_Icc_self htc
    refine Or.inr ⟨(hN t hcd).1, (hN t hcd).2, Or.inl ?_⟩
    by_contra! hle
    have hk : Continuous fun t => (Ψ (γ t)).2 * (Ψ (γ' t)).2 :=
      (hS.contDiff_inv.comp hγ.contDiff).continuous.snd.mul
        (hS.contDiff_inv.comp hγ').continuous.snd
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' htc.1.le hk.continuousOn
      ⟨hle, by simpa only [hc] using mul_self_nonneg (Ψ (γ c)).2⟩
    have hu' : u ∈ Icc c d := ⟨hu.1, hu.2.trans htc.2.le⟩
    rcases mul_eq_zero.1 hu0 with h1 | h1
    · exact (h' u hu').1 ((hS.mem_iff_inv (hN u hu').1).2 h1)
    · exact (h' u hu').2 ((hS.mem_iff_inv (hN u hu').2).2 h1)
  · exact Or.inl ⟨hγ.mem t ht, hγ.crossesAt t ht, h t ht htc⟩

/-- Lines that agree outside a box, and are near one sheet of the surface in it, have the same line
sum if one of them does not meet the sheet. -/
theorem TubeTheory.lineSum_eq_of_forall_notMem (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {e r c d : ℝ} (hS : IsSheetChart Ω U l e r Φ Ψ) (hr : 0 < r)
    (hγ : IsLine U Ω l a b p q γ) (hγ' : IsLine U Ω l a b p q γ') (hac : a < c) (hcd : c < d)
    (hdb : d < b) (h : ∀ t ∈ Icc a b, t ∉ Ioo c d → γ' t = γ t ∧ deriv γ' t = deriv γ t)
    (hN : ∀ t ∈ Icc c d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hN' : ∀ t ∈ Icc c d, Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) (r / 2)) (ht : ∀ t ∈ Icc c d, γ' t ∉ U)
    (hF : AlongOn Ω U γ a b F m) (hF' : AlongOn Ω U γ' a b F' m') :
    L.lineSum F U m = L.lineSum F' U m' := by
  have hsub : ball (0 : ℂ × ℝ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
  have hc : γ' c = γ c := (h c ⟨hac.le, (hcd.trans hdb).le⟩ fun h => h.1.false).1
  have hd : γ' d = γ d := (h d ⟨(hac.trans hcd).le, hdb.le⟩ fun h => h.2.false).1
  have hcc : c ∈ Icc c d := left_mem_Icc.2 hcd.le
  have hdd : d ∈ Icc c d := right_mem_Icc.2 hcd.le
  by_cases htU : ∃ t ∈ Icc c d, γ t ∈ U
  swap
  · push Not at htU
    exact L.lineSum_eq_of_notMem hU hS hγ hγ'.contDiff hγ'.apply_apply
      (hac.trans (hcd.trans hdb)).le h (fun t ht => ⟨hsub (hN t ht), hsub (hN' t ht)⟩)
      (fun t h1 => ⟨htU t h1, ht t h1⟩) hc hF hF'
  -- the neighbouring crossings
  have hUc := (L.isClosed hU).preimage hγ'.contDiff.continuous
  obtain ⟨a', ⟨ha', haU⟩, hmax⟩ := (isCompact_Icc.inter_right hUc).exists_isGreatest
    ⟨a, left_mem_Icc.2 hac.le, hF'.apply_mem.1⟩
  obtain ⟨b', ⟨hb', hbU⟩, hmin⟩ := (isCompact_Icc.inter_right hUc).exists_isLeast
    ⟨b, right_mem_Icc.2 hdb.le, hF'.apply_mem.2⟩
  have hac' : a' < c := ha'.2.lt_of_ne fun h => ht c hcc (h ▸ haU)
  have hdb' : d < b' := hb'.1.lt_of_ne fun h => ht d hdd (h ▸ hbU)
  have hab : a' < b' := hac'.trans (hcd.trans hdb')
  have haγ : γ a' ∈ U := by
    rw [← (h a' ⟨ha'.1, hab.le.trans hb'.2⟩ fun h => h.1.not_ge ha'.2).1]
    exact haU
  have hbγ : γ b' ∈ U := by
    rw [← (h b' ⟨ha'.1.trans hab.le, hb'.2⟩ fun h => h.2.not_ge hb'.1).1]
    exact hbU
  obtain ⟨G₁, j₁, K, k, hG₁, hK, h1⟩ := hF.exists_lineSum_eq_add L hγ.apply_apply
    ⟨ha'.1, hab.le.trans hb'.2⟩ haγ
  obtain ⟨G₂, j₂, G₃, j₃, hG₂, hG₃, h2⟩ := hK.exists_lineSum_eq_add L hγ.apply_apply
    ⟨hab.le, hb'.2⟩ hbγ
  obtain ⟨G₁', j₁', K', k', hG₁', hK', h1'⟩ := hF'.exists_lineSum_eq_add L hγ'.apply_apply
    ⟨ha'.1, hab.le.trans hb'.2⟩ haU
  obtain ⟨G₂', j₂', G₃', j₃', hG₂', hG₃', h2'⟩ := hK'.exists_lineSum_eq_add L hγ'.apply_apply
    ⟨hab.le, hb'.2⟩ hbU
  rw [h1, h2, h1', h2']
  have hpt : ∀ s ∈ Icc c d, γ' s = γ s → ∀ t ∈ Icc s s, γ t ∉ U ∧ γ' t ∉ U := by
    intro s hs hss t h1
    obtain rfl : t = s := h1.2.antisymm h1.1
    exact ⟨hss ▸ ht t hs, ht t hs⟩
  have hpN : ∀ s ∈ Icc c d, ∀ t ∈ Icc s s, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) r ∧
      Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) r := fun s hs t h1 => by
    obtain rfl : t = s := h1.2.antisymm h1.1
    exact ⟨hsub (hN t hs), hsub (hN' t hs)⟩
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · exact L.lineSum_eq_of_notMem hU hS (hγ.part le_rfl (hab.le.trans hb'.2)) hγ'.contDiff
      hγ'.apply_apply ha'.1 (fun t h1 _ => h t ⟨h1.1, h1.2.trans (hab.le.trans hb'.2)⟩
        fun h => h.1.not_ge (h1.2.trans ha'.2)) (hpN c hcc) (hpt c hcc hc) hc hG₁ hG₁'
  · refine L.lineSum_eq_of_touch hU hS hr (hγ.part ha'.1 hb'.2) ?_ hac' hcd hdb'
      (fun t h1 h2 => (h t ⟨ha'.1.trans h1.1, h1.2.trans hb'.2⟩ h2).1.symm) hN hN' htU
      (fun t h1 h2 => ?_) hG₂ hG₂'
    · rw [← (h a' ⟨ha'.1, hab.le.trans hb'.2⟩ fun h => h.1.not_ge ha'.2).1,
        ← (h b' ⟨ha'.1.trans hab.le, hb'.2⟩ fun h => h.2.not_ge hb'.1).1]
      exact hγ'.part ha'.1 hb'.2
    · rcases le_total t c with h3 | h3
      · exact h1.1.not_ge (hmax ⟨⟨ha'.1.trans h1.1.le, h3⟩, h2⟩)
      · rcases le_total t d with h4 | h4
        · exact ht t ⟨h3, h4⟩ h2
        · exact h1.2.not_ge (hmin ⟨⟨h4, h1.2.le.trans hb'.2⟩, h2⟩)
  · exact L.lineSum_eq_of_notMem hU hS (hγ.part (ha'.1.trans hab.le) le_rfl) hγ'.contDiff
      hγ'.apply_apply hb'.2 (fun t h1 _ => h t ⟨ha'.1.trans (hab.le.trans h1.1), h1.2⟩
        fun h => h.2.not_ge (hb'.1.trans h1.1)) (hpN d hdd) (hpt d hdd hd) hd hG₃ hG₃'

/-- **The box.**  Two lines agree outside a box, and are near one sheet of the surface in it.  Then
they have the same line sum. -/
theorem TubeTheory.lineSum_eq_of_box (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {e r c d : ℝ} (hS : IsSheetChart Ω U l e r Φ Ψ) (hr : 0 < r)
    (hγ : IsLine U Ω l a b p q γ) (hγ' : IsLine U Ω l a b p q γ') (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (h : ∀ t ∈ Icc a b, t ∉ Ioo c d → γ t = γ' t)
    (hN : ∀ t ∈ Icc c d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hN' : ∀ t ∈ Icc c d, Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hF : AlongOn Ω U γ a b F m) (hF' : AlongOn Ω U γ' a b F' m') :
    L.lineSum F U m = L.lineSum F' U m' := by
  have hl : EqOn γ γ' (Icc a c) := fun t ht => h t ⟨ht.1, ht.2.trans (hcd.le.trans hdb)⟩
    fun h => h.1.not_ge ht.2
  have hr' : EqOn γ γ' (Icc d b) := fun t ht => h t ⟨hac.trans (hcd.le.trans ht.1), ht.2⟩
    fun h => h.2.not_ge ht.1
  rcases hac.eq_or_lt with rfl | hac
  · exact L.lineSum_eq_of_firstBox hU hS hr hγ hγ' hcd.le hcd.le hdb hr' hN hN' hF hF'
  rcases hdb.eq_or_lt with rfl | hdb
  · exact L.lineSum_eq_of_lastBox hU hS hr hγ hγ' hcd.le hcd.le hac.le hl hN hN' hF hF'
  have hd : ∀ t ∈ Icc a b, t ∉ Ioo c d → deriv γ t = deriv γ' t := fun t ht htc => by
    rcases le_or_gt t c with h1 | h1
    · exact deriv_eq_of_eqOn_Icc hγ.contDiff hγ'.contDiff hac hl ⟨ht.1, h1⟩
    · exact deriv_eq_of_eqOn_Icc hγ.contDiff hγ'.contDiff hdb hr'
        ⟨not_lt.1 fun h2 => htc ⟨h1, h2⟩, ht.2⟩
  by_cases h1 : ∀ t ∈ Icc c d, γ' t ∉ U
  · exact L.lineSum_eq_of_forall_notMem hU hS hr hγ hγ' hac hcd hdb
      (fun t ht htc => ⟨(h t ht htc).symm, (hd t ht htc).symm⟩) hN hN' h1 hF hF'
  by_cases h2 : ∀ t ∈ Icc c d, γ t ∉ U
  · exact (L.lineSum_eq_of_forall_notMem hU hS hr hγ' hγ hac hcd hdb
      (fun t ht htc => ⟨h t ht htc, hd t ht htc⟩) hN' hN h2 hF' hF).symm
  push Not at h1 h2
  obtain ⟨s', hs', hsU'⟩ := h1
  obtain ⟨s, hs, hsU⟩ := h2
  obtain ⟨G₁, j₁, G₂, j₂, hG₁, hG₂, h3⟩ := hF.exists_lineSum_eq_add L hγ.apply_apply
    ⟨hac.le.trans hs.1, hs.2.trans hdb.le⟩ hsU
  obtain ⟨G₁', j₁', G₂', j₂', hG₁', hG₂', h3'⟩ := hF'.exists_lineSum_eq_add L hγ'.apply_apply
    ⟨hac.le.trans hs'.1, hs'.2.trans hdb.le⟩ hsU'
  rw [h3, h3']
  have h4 : IsLine U Ω l a s' (γ a) (γ' s') γ' := by
    rw [hl ⟨le_rfl, hac.le⟩]
    exact hγ'.part le_rfl (hs'.2.trans hdb.le)
  have h5 : IsLine U Ω l s' b (γ' s') (γ b) γ' := by
    rw [hr' ⟨hdb.le, le_rfl⟩]
    exact hγ'.part (hac.le.trans hs'.1) le_rfl
  exact congrArg₂ _
    (L.lineSum_eq_of_lastBox hU hS hr (hγ.part le_rfl (hs.2.trans hdb.le)) h4 hs.1 hs'.1 hac.le hl
      (fun t ht => hN t ⟨ht.1, ht.2.trans hs.2⟩) (fun t ht => hN' t ⟨ht.1, ht.2.trans hs'.2⟩)
      hG₁ hG₁')
    (L.lineSum_eq_of_firstBox hU hS hr (hγ.part (hac.le.trans hs.1) le_rfl) h5 hs.2 hs'.2 hdb.le hr'
      (fun t ht => hN t ⟨hs.1.trans ht.1, ht.2⟩) (fun t ht => hN' t ⟨hs'.1.trans ht.1, ht.2⟩)
      hG₂ hG₂')

/-- **Changing a line near a sheet.**  Near a point of the surface and a direction that does not
cross it, a line may be changed: the line sum stays the same. -/
theorem TubeTheory.exists_lineSum_eq_of_sheet (L : TubeTheory Ω V) (hU : L.IsSurface U)
    {x v : ℂ × ℝ} (hxΩ : x ∈ Ω) (hxU : x ∈ U) (hv : l v = 1) (h : ¬ CrossesAt U v x) :
    ∃ N ∈ 𝓝 x, ∀ {a b c d : ℝ} {p q : ℂ × ℝ} {f f' : ℝ → ℂ × ℝ}, IsLine U Ω l a b p q f →
      IsLine U Ω l a b p q f' → a ≤ c → c < d → d ≤ b →
      (∀ t ∈ Icc a b, t ∉ Ioo c d → f t = f' t) → (∀ t ∈ Icc c d, f t ∈ N ∧ f' t ∈ N) →
      ∀ {F F' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}, AlongOn Ω U f a b F m → AlongOn Ω U f' a b F' m' →
        L.lineSum F U m = L.lineSum F' U m' := by
  obtain ⟨Φ, Ψ, r, hr, hS, hn⟩ := exists_isSheetChart L.isOpen hxΩ hxU
    (L.isSurfaceAt hU x ⟨hxU, hxΩ⟩) hv h
  exact ⟨_, hn (r / 2) (half_pos hr), fun {a b c d p q f f'} hf hf' hac hcd hdb hff' hN
    {F F' m m'} hF hF' => L.lineSum_eq_of_box hU hS hr hf hf' hac hcd hdb hff'
      (fun t ht => (hN t ht).1) (fun t ht => (hN t ht).2) hF hF'⟩

end RefinedNotions.EmbeddedLocal
