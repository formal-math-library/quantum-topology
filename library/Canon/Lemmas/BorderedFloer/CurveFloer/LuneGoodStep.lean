/-
Every lune with more than one step has an interior step with an empty gap.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneFace
import Mathlib.Order.Interval.Finset.Nat

/-!
# Steps with an empty gap

A meander walk without an interior step with an empty gap is a spiral or a double spiral: from an
end whose step has a gap that is not empty all steps run in one direction.  In such a walk every
backward step can only be under a forward one if there is no backward step.  Lunes have backward
steps, so in a lune some interior step has an empty gap.

## Main results

* `BorderedFloer.CurveFloer.IsMeanderWalk.stepForward_iff_of_not_gapFree`
* `BorderedFloer.CurveFloer.IsLune.exists_gapFree`
-/

namespace BorderedFloer.CurveFloer

variable {w : ℕ → ℝ} {i j : ℕ}

namespace IsMeanderWalk

/-- Under every step lies an innermost one of its parity. -/
theorem exists_innermost (hw : IsMeanderWalk w i j) {a : ℕ} (ha : i ≤ a) (ha' : a < j) :
    ∃ b, i ≤ b ∧ b < j ∧ Even (a + b) ∧ (∀ v, InGap w b v → InGap w a v) ∧
      ∀ c, i ≤ c → c < j → Even (a + c) → ¬InGap w b (w c) ∧ ¬InGap w b (w (c + 1)) := by
  classical
  induction hn : ((Finset.Icc i j).filter (fun v => InGap w a (w v))).card
    using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    subst hn
    by_cases h : ∃ c, i ≤ c ∧ c < j ∧ Even (a + c) ∧ InGap w a (w c)
    · obtain ⟨c, hc, hc', hac, hg⟩ := h
      have hne : a ≠ c := fun e => not_inGap_left w a (e ▸ hg)
      have hsub : ∀ v, InGap w c v → InGap w a v := fun v hv =>
        hv.mono (Or.inl hg) (Or.inl ((hw.noncrossing a c ha ha' hc hc' hne hac).1 hg))
      obtain ⟨b, h₁, h₂, h₃, h₄, h₅⟩ := ih _ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (fun v hv => by
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, hsub _ hv.2⟩)).2
        ⟨c, by simp [hg, hc, hc'.le], by simp [not_inGap_left]⟩)) hc hc' rfl
      rw [Nat.even_iff] at hac h₃
      refine ⟨b, h₁, h₂, Nat.even_iff.2 (by omega), fun v hv => hsub v (h₄ v hv),
        fun d hd hd' had => h₅ d hd hd' ?_⟩
      rw [Nat.even_iff] at had ⊢
      omega
    · push Not at h
      refine ⟨a, ha, ha', ⟨a, rfl⟩, fun v hv => hv, fun c hc hc' hac => ⟨h c hc hc' hac, fun hg => ?_⟩⟩
      have hne : a ≠ c := fun e => not_inGap_right w a (e ▸ hg)
      exact h c hc hc' hac ((hw.noncrossing a c ha ha' hc hc' hne hac).2 hg)

/-- Without an interior step with an empty gap every step with a non-empty gap has an end of the
walk in it: the last place if the step has the parity of the first one, and else the first. -/
theorem inGap_ends (hw : IsMeanderWalk w i j)
    (hno : ¬∃ t, i < t ∧ t + 1 < j ∧ GapFree w i j t) (hfirst : ¬GapFree w i j i)
    (hlast : ¬GapFree w i j (j - 1)) {a : ℕ} (ha : i ≤ a) (ha' : a < j) :
    InGap w a (w i) ∧ ¬Even (a + i) ∨ InGap w a (w j) ∧ ¬Even (a + (j - 1)) := by
  obtain ⟨b, hb, hb', hab, hsub, hin⟩ := hw.exists_innermost ha ha'
  have hfree : ¬GapFree w i j b := by
    rcases hb.eq_or_lt with rfl | hlt
    · exact hfirst
    rcases (Nat.lt_iff_add_one_le.1 hb').eq_or_lt with e | hlt'
    · rwa [show b = j - 1 by omega]
    · exact fun h => hno ⟨b, hlt, hlt', h⟩
  simp only [GapFree, not_forall, not_not] at hfree
  obtain ⟨v, hv, hv', hg⟩ := hfree
  rcases hv.eq_or_lt with rfl | hlt
  · exact Or.inl ⟨hsub _ hg, fun he => (hin i le_rfl (by omega) he).1 hg⟩
  rcases hv'.eq_or_lt with rfl | hlt'
  · refine Or.inr ⟨hsub _ hg, fun he => (hin (v - 1) (by omega) (by omega) he).2 ?_⟩
    rwa [show v - 1 + 1 = v by omega]
  · exfalso
    by_cases he : Even (a + v)
    · exact (hin v hv hlt' he).1 hg
    · refine (hin (v - 1) (by omega) (by omega) ?_).2 (by rwa [show v - 1 + 1 = v by omega])
      rw [Nat.even_iff] at he ⊢
      omega

/-- Without an interior step with an empty gap the last gap is empty if the first is not. -/
theorem gapFree_last (hw : IsMeanderWalk w i j) (hij : i + 2 ≤ j)
    (hno : ¬∃ t, i < t ∧ t + 1 < j ∧ GapFree w i j t) (hfirst : ¬GapFree w i j i) :
    GapFree w i j (j - 1) := by
  by_contra hlast
  have key := fun a ha ha' => hw.inGap_ends (a := a) hno hfirst hlast ha ha'
  have hi : InGap w i (w j) := by
    rcases key i le_rfl (by omega) with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd ⟨i, rfl⟩ h
    · exact h
  have hj : InGap w (j - 1) (w i) := by
    rcases key (j - 1) (by omega) (by omega) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd ⟨j - 1, rfl⟩ h
  obtain ⟨M, hM, hmax⟩ := (Finset.Icc i j).exists_max_image w ⟨i, by simp; omega⟩
  obtain ⟨m, hm, hmin⟩ := (Finset.Icc i j).exists_min_image w ⟨i, by simp; omega⟩
  simp only [Finset.mem_Icc] at hM hm hmax hmin
  have ext_not : ∀ a v, i ≤ a → a < j → (v = M ∨ v = m) → ¬InGap w a (w v) := by
    intro a v ha ha' hv hg
    have := hmax a ⟨ha, ha'.le⟩
    have := hmax (a + 1) ⟨by omega, ha'⟩
    have := hmin a ⟨ha, ha'.le⟩
    have := hmin (a + 1) ⟨by omega, ha'⟩
    rcases hv with rfl | rfl <;> rcases hg with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have int : ∀ v, i ≤ v → v ≤ j → (v = M ∨ v = m) → i < v ∧ v < j := fun v hv hv' h =>
    ⟨hv.lt_of_ne fun e => ext_not (j - 1) v (by omega) (by omega) h (e ▸ hj),
      hv'.lt_of_ne fun e => ext_not i v le_rfl (by omega) h (e ▸ hi)⟩
  obtain ⟨hM₁, hM₂⟩ := int M hM.1 hM.2 (Or.inl rfl)
  obtain ⟨hm₁, hm₂⟩ := int m hm.1 hm.2 (Or.inr rfl)
  have hMm : M ≠ m := by
    rintro rfl
    have e₁ : w i = w M := le_antisymm (hmax i ⟨le_rfl, by omega⟩) (hmin i ⟨le_rfl, by omega⟩)
    exact hw.ne le_rfl (by omega) hM.1 hM.2 hM₁.ne e₁
  -- the steps of each parity at the two extremes coincide
  have joined : ∀ p, ∃ a, i ≤ a ∧ a < j ∧ Even (a + p) ∧ (M = a ∨ M = a + 1) ∧
      (m = a ∨ m = a + 1) := by
    intro p
    have stepAt : ∀ v, i < v → v < j → ∃ a, i ≤ a ∧ a < j ∧ Even (a + p) ∧ (v = a ∨ v = a + 1) := by
      intro v hv hv'
      by_cases he : Even (v + p)
      · exact ⟨v, hv.le, hv', he, Or.inl rfl⟩
      · refine ⟨v - 1, by omega, by omega, ?_, Or.inr (by omega)⟩
        rw [Nat.even_iff] at he ⊢
        omega
    obtain ⟨a, ha, ha', hap, haM⟩ := stepAt M hM₁ hM₂
    obtain ⟨b, hb, hb', hbp, hbm⟩ := stepAt m hm₁ hm₂
    suffices a = b by subst this; exact ⟨a, ha, ha', hap, haM, hbm⟩
    by_contra hne
    rw [Nat.even_iff] at hap hbp
    have heab : Even (a + b) := Nat.even_iff.2 (by omega)
    obtain ⟨z, hza, hzb⟩ : ∃ z, InGap w a z ∧ InGap w b z := by
      rcases key a ha ha' with ⟨h₁, g₁⟩ | ⟨h₁, g₁⟩ <;> rcases key b hb hb' with ⟨h₂, g₂⟩ | ⟨h₂, g₂⟩
      · exact ⟨_, h₁, h₂⟩
      · exfalso
        rcases key i le_rfl (by omega) with ⟨-, g₃⟩ | ⟨-, g₃⟩
        · exact g₃ ⟨i, rfl⟩
        · rw [Nat.even_iff] at g₁ g₂ g₃; omega
      · exfalso
        rcases key i le_rfl (by omega) with ⟨-, g₃⟩ | ⟨-, g₃⟩
        · exact g₃ ⟨i, rfl⟩
        · rw [Nat.even_iff] at g₁ g₂ g₃; omega
      · exact ⟨_, h₁, h₂⟩
    have hn := hw.noncrossing a b ha ha' hb hb' hne heab
    have e₁ := hw.ne ha ha'.le hb hb'.le hne
    have e₂ : w (a + 1) ≠ w b := hw.ne (by omega) ha' hb hb'.le (by omega)
    have e₃ : w a ≠ w (b + 1) := hw.ne ha ha'.le (by omega) hb' (by omega)
    have e₄ : w (a + 1) ≠ w (b + 1) := hw.ne (by omega) ha' (by omega) hb' (by omega)
    have := hmax b ⟨hb, hb'.le⟩
    have := hmax (b + 1) ⟨by omega, hb'⟩
    have := hmin a ⟨ha, ha'.le⟩
    have := hmin (a + 1) ⟨by omega, ha'⟩
    simp only [InGap] at hza hzb hn
    rcases haM with rfl | rfl <;> rcases hbm with rfl | rfl <;> grind
  obtain ⟨a, -, -, hap, hMa, hma⟩ := joined 0
  obtain ⟨b, -, -, hbp, hMb, hmb⟩ := joined 1
  rw [Nat.even_iff] at hap hbp
  omega

/-- Next to an end step with an empty gap, a gap that does not contain the inner end of that step
does not contain the outer one. -/
theorem inGap_inner (hw : IsMeanderWalk w i j) (hlast : GapFree w i j (j - 1)) {a : ℕ}
    (ha : i ≤ a) (ha' : a + 2 < j) (hg : InGap w a (w j)) :
    InGap w a (w (j - 1)) := by

  have g₁ := hlast a ha (by omega)
  have g₂ := hlast (a + 1) (by omega) (by omega)
  have e₁ := hw.ne (a := a) (b := j - 1) ha (by omega) (by omega) (by omega) (by omega)
  have e₂ := hw.ne (a := a + 1) (b := j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [InGap, show j - 1 + 1 = j by omega] at g₁ g₂ hg ⊢
  grind

/-- Without an interior step with an empty gap all steps run in the direction of the first if the
gap of the first is not empty. -/
theorem stepForward_iff_of_not_gapFree (hw : IsMeanderWalk w i j) (s : Bool)
    (hno : ¬∃ t, i < t ∧ t + 1 < j ∧ GapFree w i j t) (hfirst : ¬GapFree w i j i) :
    ∀ a, i ≤ a → a < j → (StepForward w s a ↔ StepForward w s i) := by
  induction j with
  | zero => intro a _ ha; omega
  | succ j ih =>
    intro a ha ha'
    rcases Nat.lt_or_ge j (i + 1) with hsmall | hbig
    · rw [show a = i by omega]
    have hlast : GapFree w i (j + 1) j := by
      simpa using hw.gapFree_last (by omega) hno hfirst
    have hinner : ∀ c, i ≤ c → c + 1 < j → InGap w c (w (j + 1)) → InGap w c (w j) := by
      intro c hc hc' hg
      simpa using hw.inGap_inner (by simpa using hlast) hc (by omega) hg
    have hrest : ¬∃ t, i < t ∧ t + 1 < j ∧ GapFree w i j t := by
      rintro ⟨t, ht, ht', hfree⟩
      refine hno ⟨t, ht, by omega, fun v hv hv' hg => ?_⟩
      rcases hv'.eq_or_lt with rfl | hlt
      · exact hfree j (by omega) le_rfl (hinner t ht.le ht' hg)
      · exact hfree v hv (by omega) hg
    have hfirst' : i + 1 < j → ¬GapFree w i j i := by
      intro hij hfree
      refine hfirst fun v hv hv' hg => ?_
      rcases hv'.eq_or_lt with rfl | hlt
      · exact hfree j (by omega) le_rfl (hinner i le_rfl hij hg)
      · exact hfree v hv (by omega) hg
    have hdir : StepForward w s j ↔ StepForward w s (j - 1) := by
      have hgap : InGap w (j - 1) (w (j + 1)) := by
        have hnot : ¬GapFree w i (j + 1) (j - 1) := by
          rcases hbig.eq_or_lt with e | hlt
          · rwa [show j - 1 = i by omega]
          · exact fun h => hno ⟨j - 1, by omega, by omega, h⟩
        have hin : GapFree w i j (j - 1) ∨ i + 1 = j := by
          rcases hbig.eq_or_lt with e | hlt
          · exact Or.inr e
          · exact Or.inl ((hw.mono le_rfl (Nat.le_succ j)).gapFree_last (by omega) hrest
              (hfirst' hlt))
        simp only [GapFree, not_forall, not_not] at hnot
        obtain ⟨v, hv, hv', hg⟩ := hnot
        rcases hv'.eq_or_lt with rfl | hlt
        · exact hg
        rcases hin with hin | e
        · exact absurd hg (hin v hv (by omega))
        · subst e
          rcases (show v = i ∨ v = i + 1 by omega) with rfl | rfl
          · exact absurd (by simpa using hg) (not_inGap_left w v)
          · exact absurd (by simpa using hg) (not_inGap_right w i)
      have hside := sideAt_succ s (j - 1)
      rw [show j - 1 + 1 = j by omega] at hside
      simp only [InGap, show j - 1 + 1 = j by omega] at hgap
      simp only [StepForward, hside, show j - 1 + 1 = j by omega]
      rcases hgap with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases sideAt s (j - 1) <;>
        simp [Forward, h₁, h₂, h₁.not_gt, h₂.not_gt, (h₁.trans h₂).not_gt, h₁.trans h₂]
    have hall : ∀ c, i ≤ c → c < j → (StepForward w s c ↔ StepForward w s i) := by
      intro c hc hc'
      rcases Nat.lt_or_ge (i + 1) j with hlt | hge
      · exact ih (hw.mono le_rfl (Nat.le_succ j)) hrest (hfirst' hlt) c hc hc'
      · rw [show c = i by omega]
    rcases (Nat.lt_succ_iff.1 ha').eq_or_lt with rfl | hlt
    · exact hdir.trans (hall _ (by omega) (by omega))
    · exact hall a ha hlt

/-- The walk read backwards. -/
theorem inGap_reverse {a : ℕ} (ha : a < i + j) {v : ℝ} :
    InGap (fun k => w (i + j - k)) a v ↔ InGap w (i + j - 1 - a) v := by
  simp only [InGap, show i + j - 1 - a + 1 = i + j - a by omega,
    show i + j - (a + 1) = i + j - 1 - a by omega]
  tauto

/-- The walk read backwards is a meander walk. -/
theorem reverse (hw : IsMeanderWalk w i j) : IsMeanderWalk (fun k => w (i + j - k)) i j where
  injOn a ha b hb h := by
    have := hw.injOn (x₁ := i + j - a) (x₂ := i + j - b) ⟨by have := ha.2; omega, by have := ha.1; omega⟩
      ⟨by have := hb.2; omega, by have := hb.1; omega⟩ h
    have := ha.2; have := hb.2
    omega
  noncrossing a b ha ha' hb hb' hab he := by
    rw [inGap_reverse (by omega), inGap_reverse (by omega),
      show i + j - b = i + j - 1 - b + 1 by omega, show i + j - (b + 1) = i + j - 1 - b by omega]
    refine (hw.noncrossing _ _ (by omega) (by omega) (by omega) (by omega) (by omega) ?_).symm
    rw [Nat.even_iff] at he ⊢
    omega

/-- Without an interior step with an empty gap all steps are forward if every backward step is
under a forward one of its parity. -/
theorem stepForward_of_not_exists_gapFree (hw : IsMeanderWalk w i j) (s : Bool)
    (hno : ¬∃ t, i < t ∧ t + 1 < j ∧ GapFree w i j t)
    (hu : ∀ a, i ≤ a → a < j → ¬StepForward w s a →
      ∃ b, i ≤ b ∧ b < j ∧ Even (a + b) ∧ StepForward w s b ∧ InGap w b (w a)) :
    ∀ a, i ≤ a → a < j → StepForward w s a := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    subst hn
    intro a ha ha'
    by_contra hback
    by_cases hfirst : GapFree w i j i
    · by_cases hlast : GapFree w i j (j - 1)
      · -- the rest after either end has forward steps only
        rcases Nat.lt_or_ge (i + 2) j with hlong | hshort
        · rcases ha.eq_or_lt with rfl | hlt
          · refine hback (ih (j - 1 - i) (by omega) (hw.mono le_rfl (by omega)) ?_ ?_ rfl i le_rfl
              (by omega))
            · rintro ⟨t, ht, ht', hfree⟩
              refine hno ⟨t, ht, by omega, fun v hv hv' hg => ?_⟩
              rcases hv'.eq_or_lt with rfl | hlt
              · exact hfree (v - 1) (by omega) le_rfl
                  (hw.inGap_inner hlast ht.le (by omega) hg)
              · exact hfree v hv (by omega) hg
            · intro c hc hc' hbc
              obtain ⟨b, hb, hb', hcb, hfb, hg⟩ := hu c hc (by omega) hbc
              refine ⟨b, hb, lt_of_le_of_ne (by omega) fun e => ?_, hcb, hfb, hg⟩
              exact hlast c hc (by omega) (e ▸ hg)
          · refine hback (ih (j - (i + 1)) (by omega) (hw.mono (by omega) le_rfl) ?_ ?_ rfl a hlt ha')
            · rintro ⟨t, ht, ht', hfree⟩
              refine hno ⟨t, by omega, ht', fun v hv hv' hg => ?_⟩
              rcases hv.eq_or_lt with rfl | hlt'
              · have hg' : InGap (fun k => w (i + j - k)) (i + j - 1 - t) (w i) := by
                  rw [inGap_reverse (by omega), show i + j - 1 - (i + j - 1 - t) = t by omega]
                  exact hg
                have hfree₀ : GapFree (fun k => w (i + j - k)) i j (j - 1) := by
                  intro u hu₁ hu₂ hgu
                  rw [inGap_reverse (by omega), show i + j - 1 - (j - 1) = i by omega] at hgu
                  exact hfirst (i + j - u) (by omega) (by omega) hgu
                have := hw.reverse.inGap_inner hfree₀ (a := i + j - 1 - t) (by omega)
                  (by omega) (by simpa [show i + j - j = i by omega] using hg')
                rw [inGap_reverse (by omega), show i + j - 1 - (i + j - 1 - t) = t by omega] at this
                exact hfree (i + 1) le_rfl (by omega)
                  (by simpa [show i + j - (j - 1) = i + 1 by omega] using this)
              · exact hfree v hlt' hv' hg
            · intro c hc hc' hbc
              obtain ⟨b, hb, hb', hcb, hfb, hg⟩ := hu c (by omega) hc' hbc
              refine ⟨b, lt_of_le_of_ne hb fun e => ?_, hb', hcb, hfb, hg⟩
              exact hfirst c (by omega) hc'.le (e ▸ hg)
        · obtain ⟨b, hb, hb', hab, hfb, -⟩ := hu a ha ha' hback
          rw [Nat.even_iff] at hab
          exact hback ((show a = b by omega) ▸ hfb)
      · -- from the last step all run in its direction
        have hno' : ¬∃ t, i < t ∧ t + 1 < j ∧ GapFree (fun k => w (i + j - k)) i j t := by
          rintro ⟨t, ht, ht', hfree⟩
          refine hno ⟨i + j - 1 - t, by omega, by omega, fun v hv hv' hg => ?_⟩
          refine hfree (i + j - v) (by omega) (by omega) ?_
          rw [inGap_reverse (by omega)]
          simpa [show i + j - (i + j - v) = v by omega] using hg
        have hlast' : ¬GapFree (fun k => w (i + j - k)) i j i := by
          refine fun h => hlast fun v hv hv' hg => h (i + j - v) (by omega) (by omega) ?_
          rw [inGap_reverse (by omega)]
          simpa [show i + j - (i + j - v) = v by omega, show i + j - 1 - i = j - 1 by omega] using hg
        have hrev : ∀ c, i ≤ c → c < j →
            (StepForward (fun k => w (i + j - k)) (!sideAt s (i + j - 1)) c ↔
              StepForward w s (i + j - 1 - c)) := by
          intro c hc hc'
          have hside : sideAt (!sideAt s (i + j - 1)) c = !sideAt s (i + j - 1 - c) := by
            have e : Even (i + j - 1 - c) ↔ (Even (i + j - 1) ↔ Even c) := by
              simp only [Nat.even_iff]; omega
            by_cases h₁ : Even (i + j - 1) <;> by_cases h₂ : Even c <;> simp [sideAt, e, h₁, h₂]
          rw [StepForward, StepForward, hside, forward_not_iff]
          simp only [Forward, show i + j - (c + 1) = i + j - 1 - c by omega,
            show i + j - 1 - c + 1 = i + j - c by omega]
        have hmono := fun c hc hc' =>
          hw.reverse.stepForward_iff_of_not_gapFree (!sideAt s (i + j - 1)) hno' hlast' c hc hc'
        obtain ⟨b, hb, hb', -, hfb, -⟩ := hu a ha ha' hback
        have h₁ := hmono (i + j - 1 - a) (by omega) (by omega)
        have h₂ := hmono (i + j - 1 - b) (by omega) (by omega)
        rw [hrev _ (by omega) (by omega), hrev i le_rfl (by omega)] at h₁ h₂
        simp only [show i + j - 1 - (i + j - 1 - a) = a by omega,
          show i + j - 1 - (i + j - 1 - b) = b by omega] at h₁ h₂
        exact hback (h₁.2 (h₂.1 hfb))
    · obtain ⟨b, hb, hb', -, hfb, -⟩ := hu a ha ha' hback
      have h₁ := hw.stepForward_iff_of_not_gapFree s hno hfirst a ha ha'
      have h₂ := hw.stepForward_iff_of_not_gapFree s hno hfirst b hb hb'
      exact hback (h₁.2 (h₂.1 hfb))

end IsMeanderWalk

/-- In a lune with more than one step some interior step has an empty gap. -/
theorem IsLune.exists_gapFree {up : Bool} (h : IsLune w up i j) (hw : IsMeanderWalk w i j)
    (hij : i + 1 < j) : ∃ t, i < t ∧ t + 1 < j ∧ GapFree w i j t := by
  by_contra hno
  have hall := hw.stepForward_of_not_exists_gapFree (sideAt up i) hno h.exists_forward_around
  obtain ⟨S, hS⟩ := isLune_iff_exists_isFace.1 h
  obtain ⟨P, hP, -, hP₂⟩ := hS.peak
  obtain ⟨b, hb, hib, -, -⟩ := hS.child i hS.first_mem hij
  obtain ⟨c, hc, hcP⟩ : ∃ c ∈ S, c ≠ P := by
    by_cases e : i = P
    · exact ⟨b, hb, by omega⟩
    · exact ⟨i, hS.first_mem, e⟩
  have h₁ := hP₂ c hc hcP
  have h₂ := hall c (hS.bounds c hc).1 (hS.bounds c hc).2
  rw [StepForward, sideAt_eq_of_even_add (hS.even_add hc),
    show sideAt (sideAt up i) i = up by by_cases he : Even i <;> simp [sideAt, he]] at h₂
  cases up <;> simp only [Forward, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;> linarith

end BorderedFloer.CurveFloer
