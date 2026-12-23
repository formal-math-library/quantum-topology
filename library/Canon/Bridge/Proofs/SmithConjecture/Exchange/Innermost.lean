/-
Innermost candidates exist.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Cost

/-!
# Innermost candidates

A candidate of least cost among those of both patterns selects no crossing off its locus. If it
selected a crossing of another locus, a colour of that locus could be chosen to select only what
the candidate selects, and not the gaps next to the first locus; it would be a cheaper candidate.

## Main results

* `SmithConjecture.Exchange.Setting.selection_eq`: the product of the complement of a colour with
  a colour of a locus it selects is a multiple of the colour.
* `SmithConjecture.Exchange.exists_isInnermost`: innermost candidates exist.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ γ' : Finset (ArcPair V)} {f f' : Finset V × ℤ → ZMod 2}
  {c d : ArcPair V}

/-- A colour shifted by a constant takes shifted values before crossings. -/
theorem before_add_const (κ : ZMod 2) (J : ArcPair V → ZMod 2) (c : ArcPair V) :
    before P t Q s (fun x => f x + κ) J c = before P t Q s f J c + κ := by
  simp only [before]
  abel

/-- The value before a crossing is the first of its arc or that after another crossing. -/
theorem Setting.before_cases (h : Setting P t Q s) (c : ArcPair V) :
    (∀ g J, before P t Q s g J c = g c.2.1) ∨
      ∃ e ∈ crossings P t Q s, ∀ g J, before P t Q s g J c = before P t Q s g J e + J e := by
  classical
  set S := {e ∈ onChord P t Q s c.1 c.2.1 | meetParam P t Q s e < meetParam P t Q s c} with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl fun g J => by rw [before, ← hS, h0, Finset.sum_empty, add_zero]
  obtain ⟨e, he, hmax⟩ := S.exists_max_image (meetParam P t Q s) hne
  obtain ⟨heS, hlt⟩ := Finset.mem_filter.1 he
  obtain ⟨hec, heF, hex⟩ := mem_onChord.1 heS
  have herase : S.erase e =
      {b ∈ onChord P t Q s c.1 c.2.1 | meetParam P t Q s b < meetParam P t Q s e} := by
    ext b
    simp only [Finset.mem_erase, hS, Finset.mem_filter]
    refine ⟨fun hb => ⟨hb.2.1, (hmax b (Finset.mem_filter.2 hb.2)).lt_of_ne fun eq => hb.1 ?_⟩,
      fun hb => ⟨fun eq => hb.2.ne (congrArg _ eq), hb.1, hb.2.trans hlt⟩⟩
    obtain ⟨hbc, hbF, hbx⟩ := mem_onChord.1 hb.2.1
    exact h.meetParam_inj hbc hec (hbF.trans heF.symm) (hbx.trans hex.symm) eq
  refine Or.inr ⟨e, hec, fun g J => ?_⟩
  rw [before, before, ← hS, ← Finset.sum_erase_add S J he, herase, heF, hex, add_assoc]

/-- Away from its jumps a colour is alike on a locus. -/
theorem Setting.before_eq_on (h : Setting P t Q s) (hγ : IsMateClosed P t Q s γ)
    (hγ' : IsLocus P t Q s γ') (hdisj : ∀ e ∈ γ', e ∉ γ) (hf : IsColour P t Q s f (jumpOf γ))
    (hc : c ∈ γ') (hd : d ∈ γ') :
    before P t Q s f (jumpOf γ) d = before P t Q s f (jumpOf γ) c := by
  refine hγ'.const (before P t Q s f (jumpOf γ)) (fun e he T hT heT => ?_) hc hd
  have hec := hγ'.isMateClosed.subset he
  obtain ⟨⟨hC, hxC⟩, -⟩ := curves_at hT hec heT
  refine h.before_at_mate hT hC hf.isStep (fun b hb => ?_)
    (Finset.mem_filter.2 ⟨hec, heT, hxC⟩) (if_neg (hdisj e he))
  obtain ⟨hbc, hbT, -⟩ := Finset.mem_filter.1 hb
  exact h.jumpOf_mate hγ hT hbc hbT

/-- **Selections.** If a colour is one before every crossing of another locus and a colour of
that locus is `κ` on the first, then `(1 + f) f' + κ f` is `κ` at all points and before all
crossings. -/
theorem Setting.selection_eq (h : Setting P t Q s) (hf : IsColour P t Q s f (jumpOf γ))
    (hf' : IsColour P t Q s f' (jumpOf γ')) (hsub : γ' ⊆ crossings P t Q s) (hne : γ'.Nonempty)
    (hdisj : ∀ e ∈ γ', e ∉ γ) (hone : ∀ e ∈ γ', before P t Q s f (jumpOf γ) e = 1) {κ : ZMod 2}
    (hκ : ∀ e ∈ γ, before P t Q s f' (jumpOf γ') e = κ) :
    (∀ x ∈ P.pts, (1 + f x) * f' x + κ * f x = κ) ∧
      ∀ c ∈ crossings P t Q s,
        (1 + before P t Q s f (jumpOf γ) c) * before P t Q s f' (jumpOf γ') c +
          κ * before P t Q s f (jumpOf γ) c = κ := by
  classical
  have hstep : ∀ F x (r : ℝ),
      (1 + (f x + ∑ e ∈ onChord P t Q s F x with meetParam P t Q s e < r, jumpOf γ e)) *
            (f' x + ∑ e ∈ onChord P t Q s F x with meetParam P t Q s e < r, jumpOf γ' e) +
          κ * (f x + ∑ e ∈ onChord P t Q s F x with meetParam P t Q s e < r, jumpOf γ e) =
        (1 + f x) * f' x + κ * f x := by
    intro F x r
    set S := {e ∈ onChord P t Q s F x | meetParam P t Q s e < r} with hS
    have hkey : Set.InjOn (meetParam P t Q s) S := fun a ha b hb e => by
      obtain ⟨ha, aF, ax⟩ := mem_onChord.1 (Finset.mem_filter.1 ha).1
      obtain ⟨hb, bF, bx⟩ := mem_onChord.1 (Finset.mem_filter.1 hb).1
      exact h.meetParam_inj ha hb (aF.trans bF.symm) (ax.trans bx.symm) e
    have hsum := sum_mul_step S (meetParam P t Q s) hkey (jumpOf γ) (jumpOf γ') (1 + f x) (f' x)
    have hterm : ∀ e ∈ S,
        ((1 + f x + ∑ b ∈ S with meetParam P t Q s b < meetParam P t Q s e, jumpOf γ b) +
              jumpOf γ e) *
            ((f' x + ∑ b ∈ S with meetParam P t Q s b < meetParam P t Q s e, jumpOf γ' b) +
              jumpOf γ' e) +
          (1 + f x + ∑ b ∈ S with meetParam P t Q s b < meetParam P t Q s e, jumpOf γ b) *
            (f' x + ∑ b ∈ S with meetParam P t Q s b < meetParam P t Q s e, jumpOf γ' b) =
        κ * jumpOf γ e := by
      intro e he
      obtain ⟨hec, heF, hex⟩ := mem_onChord.1 (Finset.mem_filter.1 he).1
      have hfil : {b ∈ S | meetParam P t Q s b < meetParam P t Q s e} =
          {b ∈ onChord P t Q s F x | meetParam P t Q s b < meetParam P t Q s e} := by
        ext b
        simp only [hS, Finset.mem_filter]
        exact ⟨fun hb => ⟨hb.1.1, hb.2⟩,
          fun hb => ⟨⟨hb.1, hb.2.trans (Finset.mem_filter.1 he).2⟩, hb.2⟩⟩
      have hBe : before P t Q s f (jumpOf γ) e = f x +
          ∑ b ∈ S with meetParam P t Q s b < meetParam P t Q s e, jumpOf γ b := by
        rw [before, heF, hex, hfil]
      have hBe' : before P t Q s f' (jumpOf γ') e = f' x +
          ∑ b ∈ S with meetParam P t Q s b < meetParam P t Q s e, jumpOf γ' b := by
        rw [before, heF, hex, hfil]
      rw [add_assoc 1 (f x), ← hBe, ← hBe']
      by_cases h₁ : e ∈ γ
      · have h₂ : e ∉ γ' := fun h' => hdisj e h' h₁
        simp only [jumpOf, if_pos h₁, if_neg h₂, hκ e h₁]
        have solve : ∀ B k : ZMod 2, (1 + B + 1) * (k + 0) + (1 + B) * k = k * 1 := by decide
        exact solve _ _
      by_cases h₂ : e ∈ γ'
      · simp only [jumpOf, if_neg h₁, if_pos h₂, hone e h₂]
        have solve : ∀ B k : ZMod 2, (1 + 1 + 0) * (B + 1) + (1 + 1) * B = k * 0 := by decide
        exact solve _ _
      simp only [jumpOf, if_neg h₁, if_neg h₂]
      have solve : ∀ A B k : ZMod 2, (1 + A + 0) * (B + 0) + (1 + A) * B = k * 0 := by decide
      exact solve _ _ _
    have hsum' := hsum.trans ((Finset.sum_congr rfl hterm).trans (Finset.mul_sum _ _ _).symm)
    generalize ∑ e ∈ S, jumpOf γ e = A at hsum' ⊢
    generalize ∑ e ∈ S, jumpOf γ' e = A' at hsum' ⊢
    have solve : ∀ a b A A' k : ZMod 2, (1 + a + A) * (b + A') + (1 + a) * b = k * A →
        (1 + (a + A)) * (b + A') + k * (a + A) = (1 + a) * b + k * a := by decide
    exact solve _ _ _ _ _ hsum'
  have hbefore : ∀ c, (1 + before P t Q s f (jumpOf γ) c) * before P t Q s f' (jumpOf γ') c +
      κ * before P t Q s f (jumpOf γ) c = (1 + f c.2.1) * f' c.2.1 + κ * f c.2.1 := fun c =>
    hstep c.1 c.2.1 (meetParam P t Q s c)
  -- the value does not jump, so it is constant
  have hcol : IsColour P t Q s (fun x => (1 + f x) * f' x + κ * f x) fun _ => 0 := by
    intro F x hx
    have htop : {e ∈ onChord P t Q s F x | meetParam P t Q s e < 1} = onChord P t Q s F x :=
      Finset.filter_true_of_mem fun e he => (h.meet_spec (mem_onChord.1 he).1).1.2
    have e := hstep F x 1
    rw [htop] at e
    simp only [Finset.sum_const_zero, add_zero, hf F x hx, hf' F x hx, e]
  have hzero : IsColour P t Q s (fun _ => 0) fun _ => 0 := fun F x _ => by simp
  obtain ⟨q, hq⟩ := hzero.exists_const h.left_connected hcol
  obtain ⟨d, hd⟩ := hne
  have hval := hbefore d
  rw [hone d hd, hq _ (mem_crossings.1 (hsub hd)).1.2.1, zero_add] at hval
  have hqκ : q = κ := by
    have solve : ∀ B k q : ZMod 2, (1 + 1) * B + k * 1 = q → q = k := by decide
    exact solve _ _ _ hval
  refine ⟨fun x hx => by rw [hq x hx, zero_add, hqκ], fun c hc => ?_⟩
  rw [hbefore, hq _ (mem_crossings.1 hc).1.2.1, zero_add, hqκ]

/-- A colour that selects less, and fewer gaps, costs less. -/
theorem Setting.colourCost_lt (h : Setting P t Q s) {J J' : ArcPair V → ZMod 2}
    (hpts : ∀ x ∈ P.pts, f' x = 1 → f x = 1)
    (hafter : ∀ c ∈ crossings P t Q s, before P t Q s f' J' c + J' c = 1 →
      before P t Q s f J c + J c = 1)
    (hlt : (∃ q ∈ P.arcs, f q.2 = 1 ∧ f' q.2 ≠ 1) ∨ ∃ c ∈ crossings P t Q s,
      before P t Q s f J c + J c = 1 ∧ before P t Q s f' J' c + J' c ≠ 1) :
    colourCost P t Q s f' J' < colourCost P t Q s f J := by
  classical
  have hF : ∀ q ∈ P.arcs, q.2 ∈ P.pts := fun q hq => (isIncidence_of_mem_arcs hq).2.1
  have hw : colourWeight P f' ≤ colourWeight P f :=
    Finset.card_le_card (Finset.monotone_filter_right _ hpts)
  have hE : colourEnergy P t Q s f' J' ≤ colourEnergy P t Q s f J := by
    refine add_le_add (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_
      (chordLength_nonneg _ _ _)) ?_
    · refine add_le_add ?_ (Finset.sum_le_sum fun c hc => ?_)
      · have : 0 ≤ firstGap P t Q s q.1 q.2 := Finset.le_min' _ _ _ fun r hr => by
          rcases Finset.mem_insert.1 hr with rfl | hr
          · exact zero_le_one
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
          exact (h.meet_spec (mem_onChord.1 hc).1).1.1.le
        split_ifs with h₁ h₂
        exacts [le_rfl, absurd (hpts _ (hF q hq) h₁) h₂, this, le_rfl]
      · have hcc := (mem_onChord.1 hc).1
        have : meetParam P t Q s c ≤ nextGap P t Q s c := Finset.le_min' _ _ _ fun r hr => by
          rcases Finset.mem_insert.1 hr with rfl | hr
          · exact (h.meet_spec hcc).1.2.le
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
          exact (Finset.mem_filter.1 hb).2.le
        split_ifs with h₁ h₂
        exacts [le_rfl, absurd (hafter c hcc h₁) h₂, sub_nonneg.2 this, le_rfl]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ hpts)
        fun x hx _ => ?_
      have hx := (Finset.mem_filter.1 hx).1
      have := sub_pos.2 (h.left_placing.lt_one x hx)
      have := h.left_placing.pos x hx
      unfold barrier
      positivity
  have hG : colourGaps P t Q s f' J' < colourGaps P t Q s f J := by
    have s₁ : {q ∈ P.arcs | f' q.2 = 1} ⊆ {q ∈ P.arcs | f q.2 = 1} :=
      Finset.monotone_filter_right _ fun q hq => hpts _ (hF q hq)
    have s₂ := Finset.monotone_filter_right _ hafter
    rcases hlt with ⟨q, hq, h₁, h₂⟩ | ⟨c, hc, h₁, h₂⟩
    · refine Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card ((Finset.ssubset_iff_of_subset s₁).2
        ⟨q, Finset.mem_filter.2 ⟨hq, h₁⟩, fun hh => h₂ (Finset.mem_filter.1 hh).2⟩))
        (Finset.card_le_card s₂)
    · refine Nat.add_lt_add_of_le_of_lt (Finset.card_le_card s₁)
        (Finset.card_lt_card ((Finset.ssubset_iff_of_subset s₂).2
          ⟨c, Finset.mem_filter.2 ⟨hc, h₁⟩, fun hh => h₂ (Finset.mem_filter.1 hh).2⟩))
  refine Prod.Lex.toLex_lt_toLex.2 (hw.lt_or_eq.imp id fun e => ⟨e, ?_⟩)
  exact Prod.Lex.toLex_lt_toLex.2 (hE.lt_or_eq.imp id fun e => ⟨e, hG⟩)

/-- **A selected crossing off the locus gives a cheaper candidate.** -/
theorem IsCandidate.exists_lt (hc : IsCandidate P t Q s γ f) (h : Setting P t Q s)
    (hP : ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F) (hd : d ∈ crossings P t Q s)
    (hdγ : d ∉ γ) (hB : before P t Q s f (jumpOf γ) d = 1) :
    ∃ γ' f', IsCandidate P t Q s γ' f' ∧
      colourCost P t Q s f' (jumpOf γ') < colourCost P t Q s f (jumpOf γ) := by
  classical
  obtain ⟨γ', hγ', hdγ'⟩ := h.exists_isLocus hd
  have hγ := hc.isLocus.isMateClosed
  have hdisj : ∀ e ∈ γ', e ∉ γ := fun e he heγ =>
    hdγ (hγ'.subset_of_meets γ hγ ⟨e, he, heγ⟩ hdγ')
  have hdisj' : ∀ e ∈ γ, e ∉ γ' := fun e he he' => hdisj e he' he
  have hone : ∀ e ∈ γ', before P t Q s f (jumpOf γ) e = 1 := fun e he =>
    (h.before_eq_on hγ hγ' hdisj hc.isColour hdγ' he).trans hB
  obtain ⟨c₀, hc₀⟩ := hc.isLocus.nonempty
  obtain ⟨g, hg⟩ := h.exists_colour hγ'.isMateClosed
  -- a colour of the other locus that vanishes on the first
  obtain ⟨f', hf', hzero⟩ : ∃ f', IsCandidate P t Q s γ' f' ∧
      ∀ e ∈ γ, before P t Q s f' (jumpOf γ') e = 0 := by
    by_cases hb : ∀ e ∈ γ', ¬ K.IsBoundaryTriangle e.1
    · have hJ : ∀ e ∈ crossings P t Q s, K.IsBoundaryTriangle e.1 → jumpOf γ' e = 0 :=
        fun e _ he => if_neg fun he' => hb e he' he
      obtain ⟨k, hk⟩ :=
        hg.exists_const_rim h.isPseudoManifold h.left_connected h.left_acyclic hJ
      have hrim : ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → g x + k = 0 :=
        fun F x hi hF => by rw [hk F x hi hF, CharTwo.add_self_eq_zero]
      refine ⟨fun x => g x + k, ⟨hγ', hg.add_const k, fun _ => hrim⟩, ?_⟩
      have hsame : ∀ e ∈ γ, before P t Q s (fun x => g x + k) (jumpOf γ') e =
          before P t Q s (fun x => g x + k) (jumpOf γ') c₀ := fun e he =>
        h.before_eq_on hγ'.isMateClosed hc.isLocus hdisj' (hg.add_const k) hc₀ he
      by_cases hbγ : ∀ e ∈ γ, ¬ K.IsBoundaryTriangle e.1
      · intro e he
        obtain ⟨F, x, hi, hF⟩ := hP
        have key := (h.selection_eq hc.isColour (hg.add_const k) hγ'.isMateClosed.subset
          hγ'.nonempty hdisj hone hsame).1 x hi.2.1
        rw [hc.rim hbγ F x hi hF, hrim F x hi hF, mul_zero, mul_zero, add_zero] at key
        exact (hsame e he).trans key.symm
      · push Not at hbγ
        obtain ⟨b, hbγ, hbF⟩ := hbγ
        have hbc := hγ.subset hbγ
        have h0 : before P t Q s (fun x => g x + k) (jumpOf γ') b = 0 := by
          rw [before, hrim _ _ (mem_crossings.1 hbc).1 hbF, zero_add]
          refine Finset.sum_eq_zero fun e he => ?_
          obtain ⟨hec, heF, -⟩ := mem_onChord.1 (Finset.mem_filter.1 he).1
          exact hJ e hec (heF.symm ▸ hbF)
        intro e he
        exact (hsame e he).trans ((hsame b hbγ).symm.trans h0)
    · refine ⟨fun x => g x + before P t Q s g (jumpOf γ') c₀,
        ⟨hγ', hg.add_const _, fun h' => absurd h' hb⟩, fun e he => ?_⟩
      rw [before_add_const, h.before_eq_on hγ'.isMateClosed hc.isLocus hdisj' hg hc₀ he,
        CharTwo.add_self_eq_zero]
  obtain ⟨hpts, hbef⟩ := h.selection_eq hc.isColour hf'.isColour hγ'.isMateClosed.subset
    hγ'.nonempty hdisj hone hzero
  simp only [zero_mul, add_zero] at hpts hbef
  refine ⟨γ', f', hf', h.colourCost_lt (fun x hx e => ?_) (fun b hb e => ?_) ?_⟩
  · have := hpts x hx
    rw [e, mul_one] at this
    have solve : ∀ a : ZMod 2, 1 + a = 0 → a = 1 := by decide
    exact solve _ this
  · have := hbef b hb
    by_cases h₁ : b ∈ γ
    · simp [jumpOf, hdisj' b h₁, hzero b h₁] at e
    by_cases h₂ : b ∈ γ'
    · simp [jumpOf, h₁, hone b h₂]
    simp only [jumpOf, if_neg h₁, if_neg h₂, add_zero] at e ⊢
    rw [e, mul_one] at this
    have solve : ∀ a : ZMod 2, 1 + a = 0 → a = 1 := by decide
    exact solve _ this
  · have hc₀c := hγ.subset hc₀
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (before P t Q s f (jumpOf γ) c₀) with e | e
    · exact Or.inr ⟨c₀, hc₀c, by simp [jumpOf, hc₀, e],
        by simp [jumpOf, hdisj' c₀ hc₀, hzero c₀ hc₀]⟩
    rcases h.before_cases c₀ with hfirst | ⟨b, hb, hlast⟩
    · rw [hfirst] at e
      have e' := hzero c₀ hc₀
      rw [hfirst] at e'
      exact Or.inl ⟨(c₀.1, c₀.2.1), (mem_crossings.1 hc₀c).2.2.1, e, by simp [e']⟩
    · rw [hlast] at e
      have e' := hzero c₀ hc₀
      rw [hlast] at e'
      exact Or.inr ⟨b, hb, e, by simp [e']⟩

/-- Candidates exist at every locus. -/
theorem Setting.exists_candidate (h : Setting P t Q s) (hγ : IsLocus P t Q s γ) :
    ∃ f, IsCandidate P t Q s γ f := by
  classical
  obtain ⟨g, hg⟩ := h.exists_colour hγ.isMateClosed
  by_cases hb : ∀ e ∈ γ, ¬ K.IsBoundaryTriangle e.1
  · obtain ⟨k, hk⟩ := hg.exists_const_rim h.isPseudoManifold h.left_connected h.left_acyclic
      fun e _ he => if_neg fun he' => hb e he' he
    exact ⟨_, hγ, hg.add_const k, fun _ F x hi hF => by
      rw [hk F x hi hF, CharTwo.add_self_eq_zero]⟩
  · exact ⟨g, hγ, hg, fun h' => absurd h' hb⟩

/-- The cost of a colour depends only on its values at the points. -/
theorem colourCost_congr (e : ∀ x ∈ P.pts, f x = f' x) (J : ArcPair V → ZMod 2) :
    colourCost P t Q s f J = colourCost P t Q s f' J := by
  have hw : {x ∈ P.pts | f x = 1} = {x ∈ P.pts | f' x = 1} :=
    Finset.filter_congr fun x hx => by rw [e x hx]
  have ha : ∀ q ∈ P.arcs, f q.2 = f' q.2 := fun q hq => e _ (isIncidence_of_mem_arcs hq).2.1
  have hb : ∀ c ∈ crossings P t Q s, before P t Q s f J c = before P t Q s f' J c := fun c hc => by
    rw [before, before, e _ (mem_crossings.1 hc).1.2.1]
  have hL : colourLength P t Q s f J = colourLength P t Q s f' J :=
    Finset.sum_congr rfl fun q hq => by
      rw [ha q hq, Finset.sum_congr rfl fun c hc => by rw [hb c (mem_onChord.1 hc).1]]
  simp only [colourCost, colourWeight, colourEnergy, colourGaps, hw, hL]
  rw [Finset.filter_congr (s := P.arcs) (q := fun q => f' q.2 = 1) fun q hq => by rw [ha q hq],
    Finset.filter_congr (s := crossings P t Q s)
      (q := fun c => before P t Q s f' J c + J c = 1) fun c hc => by rw [hb c hc]]

variable (P t Q s) in
/-- There are finitely many costs of candidates. -/
theorem finite_candidateCost :
    Set.Finite {m | ∃ γ f, IsCandidate P t Q s γ f ∧ colourCost P t Q s f (jumpOf γ) = m} := by
  classical
  refine (((crossings P t Q s).powerset ×ˢ P.pts.powerset).image fun p =>
    colourCost P t Q s (fun x => if x ∈ p.2 then 1 else 0) (jumpOf p.1)).finite_toSet.subset ?_
  rintro m ⟨γ, f, hf, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(γ, {x ∈ P.pts | f x = 1}),
    Finset.mem_product.2 ⟨Finset.mem_powerset.2 hf.isLocus.isMateClosed.subset,
      Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩, colourCost_congr (fun x hx => ?_) _⟩)
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f x) with e | e <;> simp [hx, e]

/-- A candidate no dearer than any other of both patterns is innermost. -/
theorem IsCandidate.isInnermost (hc : IsCandidate P t Q s γ f) (h : Setting P t Q s)
    (hP : ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F)
    (hleast : ∀ γ' f', IsCandidate P t Q s γ' f' →
      colourCost P t Q s f (jumpOf γ) ≤ colourCost P t Q s f' (jumpOf γ'))
    (hother : ∀ γ' b, IsCandidate Q s P t γ' b →
      colourCost P t Q s f (jumpOf γ) ≤ colourCost Q s P t b (jumpOf γ')) :
    IsInnermost Q s P t (γ.image flipPair) f := by
  have hflip : (γ.image flipPair).image flipPair = γ := by
    rw [Finset.image_image]
    exact Finset.image_id'
  refine ⟨h.isLocus_flip hc.isLocus, hflip.symm ▸ hc, fun b hb => ?_, fun d hd hdn => ?_⟩
  · rw [hflip]
    exact hother _ b hb
  · rw [hflip]
    refine ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_right fun e => ?_
    obtain ⟨γ', f', hf', hlt⟩ := hc.exists_lt h hP (h.symm.flipPair_mem_crossings.2 hd)
      (fun hm => hdn (Finset.mem_image.2 ⟨_, hm, rfl⟩)) e
    exact absurd (hleast γ' f' hf') hlt.not_ge

/-- **Innermost candidates exist.** -/
theorem exists_isInnermost (h : Setting P t Q s) (hne : (crossings P t Q s).Nonempty)
    (hP : ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F)
    (hQ : ∃ F x, Q.IsIncidence F x ∧ K.IsBoundaryTriangle F) :
    (∃ γ b, IsInnermost P t Q s γ b) ∨ ∃ γ b, IsInnermost Q s P t γ b := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨γ₀, hγ₀, -⟩ := h.exists_isLocus hc
  obtain ⟨f₀, hf₀⟩ := h.exists_candidate hγ₀
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id
    ((finite_candidateCost P Q t s).union (finite_candidateCost Q P s t))
    ⟨_, Or.inl ⟨γ₀, f₀, hf₀, rfl⟩⟩
  have leastP := fun γ' f' (h' : IsCandidate P t Q s γ' f') =>
    hmin _ (Or.inl ⟨γ', f', h', rfl⟩)
  have leastQ := fun γ' f' (h' : IsCandidate Q s P t γ' f') =>
    hmin _ (Or.inr ⟨γ', f', h', rfl⟩)
  rcases hm with ⟨γ, f, hf, rfl⟩ | ⟨γ, f, hf, rfl⟩
  · exact Or.inr ⟨_, f, hf.isInnermost h hP leastP leastQ⟩
  · exact Or.inl ⟨_, f, hf.isInnermost h.symm hQ leastQ leastP⟩

end SmithConjecture.Exchange
