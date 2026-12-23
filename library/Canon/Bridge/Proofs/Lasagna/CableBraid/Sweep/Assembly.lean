/-
The pair stretch of a sweep from its contacts and passages.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.TangencyStretch
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.TripleCases

/-!
# The stretch of a pair from birth to death

Let two moving links with one shadow be in general position except at a birth, a death and an
even number of passages between, and reverse nothing before and after.  Then their reversed pair
is born with different parities, keeps or flips them at each passage and so has different ones at
the death, so one pair stretch leads over the whole time, with nothing reversed at the ends.

## Main results

* `LinkCobordism.exists_hasPairStretch_unswitched`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'}
  {F F' : CurveFamily} {e : Fin F.numComponents ≃ Fin F'.numComponents}

/-- The drawn links at two times of general position are joined by a pair stretch that keeps a
pair and its parities. -/
private theorem exists_kept_pair (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    (he : F.IsShadowTwin F' e) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (htt : t < t')
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, t ≤ τ → τ ≤ t' → (F.link hτ).IsGeneric)
    {D D' : LinkDiagram} (V : D.Drawing (F.link ht)) (V' : D'.Drawing (F.link ht'))
    {x y : Fin D.numCrossings} (hxy : x ≠ y)
    (hV : V.reversedCrossings (F'.link ht) e = {x, y}) (odd : Fin D.numCrossings → Bool) :
    ∃ x' y', x' ≠ y' ∧ ∃ hV' : V'.reversedCrossings (F'.link ht') e = {x', y'},
      ∃ odd' : Fin D'.numCrossings → Bool, (odd' x' ≠ odd' y' ↔ odd x ≠ odd y) ∧
        HasPairStretch T T' t t' (V.reversedSwitching (he.shadow_eq _) hV)
          (V'.reversedSwitching (he.shadow_eq _) hV') odd odd' := by
  obtain ⟨R, hR, hst⟩ := exists_hasPairStretch_regular hT hT' he htt
    (Icc_subset_Icc ht.1 ht'.2) (fun τ hτ => hgen τ _ hτ.1 hτ.2) V V'
  have hV' : V'.reversedCrossings (F'.link ht') e = {R.crossing x, R.crossing y} := by
    rw [hR, hV, Finset.map_insert, Finset.map_singleton]
    rfl
  exact ⟨_, _, R.crossing.injective.ne hxy, hV', fun z => odd (R.crossing.symm z),
    by simp only [Equiv.symm_apply_apply], hst hV hV' odd _ fun c _ => by
      simp only [Equiv.symm_apply_apply]⟩

/-- **One pair stretch over a sweep**: two moving links with one shadow with a birth, a death and
evenly many passages between, and nothing reversed outside, have a pair stretch over the whole
time between any drawings of the ends, at which nothing is switched. -/
theorem exists_hasPairStretch_unswitched
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    (he : F.IsShadowTwin F' e) {ub ud : ℝ} {P : Finset ℝ} (hub : 0 < ub) (hbd : ub < ud)
    (hud : ud < 1) (hP : ∀ p ∈ P, p ∈ Ioo ub ud) (hPe : Even P.card)
    (hgen : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ ub → u ≠ ud → u ∉ P → (F.link hu).IsGeneric)
    (hbirth : ∀ δ > 0, ∃ t t', ub - δ < t ∧ t < ub ∧ ub < t' ∧ t' < ub + δ ∧
      HasContact T T' he t t')
    (hdeath : ∀ δ > 0, ∃ t t', ud - δ < t ∧ t < ud ∧ ud < t' ∧ t' < ud + δ ∧
      HasContact T T' he t t')
    (hpass : ∀ p ∈ P, ∀ δ > 0, ∃ t t', p - δ < t ∧ t < p ∧ p < t' ∧ t' < p + δ ∧
      HasPassage T T' he t t')
    (hfree : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u < ub ∨ ud < u → ∀ (D : LinkDiagram)
      (V : D.Drawing (F.link hu)), V.reversedCrossings (F'.link hu) e = ∅)
    {D₀ D₁ : LinkDiagram}
    (V₀ : D₀.Drawing (F.link (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1)))
    (V₁ : D₁.Drawing (F.link (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Icc 0 1))) :
    ∃ hV₀ : V₀.reversedCrossings (F'.link (left_mem_Icc.2 zero_le_one)) e = ∅,
      ∃ hV₁ : V₁.reversedCrossings (F'.link (right_mem_Icc.2 zero_le_one)) e = ∅,
        ∃ odd odd', HasPairStretch T T' 0 1 (V₀.reversedSwitching (he.shadow_eq _) hV₀)
          (V₁.reversedSwitching (he.shadow_eq _) hV₁) odd odd' := by
  have hV₀ := hfree 0 (left_mem_Icc.2 zero_le_one) (.inl hub) _ V₀
  have hV₁ := hfree 1 (right_mem_Icc.2 zero_le_one) (.inr hud) _ V₁
  let odd₀ : Fin D₀.numCrossings → Bool := fun _ => false
  -- between the events the pair is carried, with parities by the number of passages before
  have main : ∀ n t, ∀ ht : t ∈ Icc (0 : ℝ) 1, ub < t → t < ud → t ∉ P →
      (P.filter (· < t)).card = n → ∀ (D : LinkDiagram) (V : D.Drawing (F.link ht)),
        ∃ x y, x ≠ y ∧ ∃ hV : V.reversedCrossings (F'.link ht) e = {x, y},
          ∃ odd : Fin D.numCrossings → Bool, (odd x ≠ odd y ↔ Even n) ∧
            HasPairStretch T T' 0 t (V₀.reversedSwitching (he.shadow_eq _) hV₀)
              (V.reversedSwitching (he.shadow_eq _) hV) odd₀ odd := by
    intro n
    induction n with
    | zero =>
      intro t ht hbt htd htP hcard D V
      have hnone : ∀ q ∈ P, t < q := fun q hq =>
        (lt_or_gt_of_ne (fun hqt : q = t => htP (hqt ▸ hq))).resolve_left fun hqt =>
          Finset.notMem_empty q (Finset.card_eq_zero.1 hcard ▸ Finset.mem_filter.2 ⟨hq, hqt⟩)
      obtain ⟨s, s', hs₁, hs₂, hs₃, hs₄, hs, hs', K, K', W, W', hb, -⟩ :=
        hbirth (min ub (t - ub)) (lt_min hub (sub_pos.2 hbt))
      have hs0 : 0 < s := by linarith [min_le_left ub (t - ub)]
      have hs't : s' < t := by linarith [min_le_right ub (t - ub)]
      obtain ⟨R, -, hst⟩ := exists_hasPairStretch_regular hT hT' he hs0
        (Icc_subset_Icc le_rfl hs.2)
        (fun τ hτ => hgen τ _ (hτ.2.trans_lt hs₂).ne ((hτ.2.trans_lt hs₂).trans hbd).ne
          fun hq => ((hP τ hq).1.trans_le hτ.2).not_gt hs₂) V₀ W
      obtain ⟨x, y, hxy, hW', odd', hne, hstb⟩ := hb (hfree s hs (.inl hs₂) _ W) (fun _ => false)
      obtain ⟨x', y', hxy', hV, odd'', hiff, hst'⟩ := exists_kept_pair hT hT' he hs' ht hs't
        (fun τ hτ h₁ h₂ => hgen τ hτ (hs₃.trans_le h₁).ne' (h₂.trans_lt htd).ne
          fun hq => (hnone τ hq).not_ge h₂) W' V hxy hW' odd'
      exact ⟨x', y', hxy', hV, odd'', iff_of_true (hiff.2 hne) Even.zero,
        ((hst hV₀ (hfree s hs (.inl hs₂) _ W) odd₀ _ fun _ _ => rfl).trans hstb).trans hst'⟩
    | succ n ih =>
      intro t ht hbt htd htP hcard D V
      obtain ⟨p, hp, hmax⟩ := (P.filter (· < t)).exists_max_image id
        (Finset.card_pos.1 (by omega))
      obtain ⟨hpP, hpt⟩ := Finset.mem_filter.1 hp
      obtain ⟨hbp, hpd⟩ := hP p hpP
      -- the time before the passage follows the earlier events
      obtain ⟨l, hbl, hlp, hl⟩ : ∃ l, ub ≤ l ∧ l < p ∧ ∀ q ∈ P, q < p → q ≤ l := by
        obtain ⟨l, hl, hlm⟩ := (insert ub (P.filter (· < p))).exists_max_image id
          (Finset.insert_nonempty _ _)
        refine ⟨l, hlm ub (Finset.mem_insert_self _ _), ?_, fun q hq hqp =>
          hlm q (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hq, hqp⟩))⟩
        rcases Finset.mem_insert.1 hl with rfl | hl'
        exacts [hbp, (Finset.mem_filter.1 hl').2]
      obtain ⟨s, s', hs₁, hs₂, hs₃, hs₄, hs, hs', K, K', W, W', hpp⟩ :=
        hpass p hpP (min (p - l) (t - p)) (lt_min (sub_pos.2 hlp) (sub_pos.2 hpt))
      have hls : l < s := by linarith [min_le_left (p - l) (t - p)]
      have hs't : s' < t := by linarith [min_le_right (p - l) (t - p)]
      have hcs : (P.filter (· < s)).card = n := by
        have herase : P.filter (· < s) = (P.filter (· < t)).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hq, hqs⟩ => ⟨(hqs.trans hs₂).ne, hq, (hqs.trans hs₂).trans hpt⟩,
            fun ⟨hne, hq, hqt⟩ => ⟨hq, lt_of_le_of_lt (hl q hq (lt_of_le_of_ne
              (hmax q (Finset.mem_filter.2 ⟨hq, hqt⟩)) hne)) hls⟩⟩
        rw [herase, Finset.card_erase_of_mem hp, hcard, Nat.add_sub_cancel]
      obtain ⟨x, y, hxy, hW, odd, hodd, hst⟩ := ih s hs (hbl.trans_lt hls) (hs₂.trans hpd)
        (fun hq => (hl s hq hs₂).not_gt hls) hcs K W
      obtain ⟨x₁, y₁, hxy₁, hW', odd₁, hflip, hst₁⟩ := hpp x y hxy hW odd
      obtain ⟨x', y', hxy', hV, odd', hiff, hst'⟩ := exists_kept_pair hT hT' he hs' ht hs't
        (fun τ hτ h₁ h₂ => hgen τ hτ ((hbp.trans hs₃).trans_le h₁).ne' (h₂.trans_lt htd).ne
          fun hq => (hmax τ (Finset.mem_filter.2
            ⟨hq, lt_of_le_of_ne h₂ fun hτt => htP (hτt ▸ hq)⟩)).not_gt (hs₃.trans_le h₁))
        W' V hxy₁ hW' odd₁
      exact ⟨x', y', hxy', hV, odd', hiff.trans
        ((not_congr hflip).trans ((not_congr hodd).trans Nat.even_add_one.symm)),
        (hst.trans hst₁).trans hst'⟩
  -- the death
  obtain ⟨l, hbl, hld, hl⟩ : ∃ l, ub ≤ l ∧ l < ud ∧ ∀ q ∈ P, q ≤ l := by
    obtain ⟨l, hl, hlm⟩ := (insert ub P).exists_max_image id (Finset.insert_nonempty _ _)
    refine ⟨l, hlm ub (Finset.mem_insert_self _ _), ?_,
      fun q hq => hlm q (Finset.mem_insert_of_mem hq)⟩
    rcases Finset.mem_insert.1 hl with rfl | hl'
    exacts [hbd, (hP l hl').2]
  obtain ⟨s, s', hs₁, hs₂, hs₃, hs₄, hs, hs', K, K', W, W', -, hd⟩ :=
    hdeath (min (ud - l) (1 - ud)) (lt_min (sub_pos.2 hld) (sub_pos.2 hud))
  have hls : l < s := by linarith [min_le_left (ud - l) (1 - ud)]
  have hs'1 : s' < 1 := by linarith [min_le_right (ud - l) (1 - ud)]
  obtain ⟨x, y, -, hW, odd, hodd, hst⟩ := main P.card s hs (hbl.trans_lt hls) hs₂
    (fun hq => (hl s hq).not_gt hls)
    (congrArg Finset.card (Finset.filter_true_of_mem fun q hq => (hl q hq).trans_lt hls)) K W
  have hW' := hfree s' hs' (.inr hs₃) _ W'
  obtain ⟨R, -, hst'⟩ := exists_hasPairStretch_regular hT hT' he hs'1
    (Icc_subset_Icc hs'.1 le_rfl)
    (fun τ hτ => hgen τ _ (hbd.trans (hs₃.trans_le hτ.1)).ne' (hs₃.trans_le hτ.1).ne'
      fun hq => ((hP τ hq).2.trans hs₃).not_ge hτ.1) W' V₁
  exact ⟨hV₀, hV₁, odd₀, fun _ => false, (hst.trans (hd x y hW hW' odd (hodd.2 hPe)
    fun _ => false)).trans (hst' hW' hV₁ _ _ fun _ _ => rfl)⟩

end LinkCobordism

end Canon

end
