/-
Removing extrema without moving a regular middle level.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Extremum

/-!
# Removing extrema on both sides of a middle level

Let the zero level of the height of a pair hold no zero of the field, and let every component of
either side of it reach its end.  A source below zero is cancelled inside the window below zero
against a saddle that lies there too.  Once there is none, the saddle that joins a source to the
bottom end is above zero and the window above zero serves.  So the sources, and by symmetry the
sinks, are removed while every point keeps its side.

## Main definitions

* `Sutured.EndFlow.IsSplit ι v f`: the condition on the middle level.
* `Sutured.EndFlow.SameSides f f'`: two heights have the same two sides of zero.

## Main results

* `Sutured.EndFlow.IsEndPair.exists_no_extremum_split`: all extrema are removed.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v v' : M → EuclideanSpace ℝ (Fin 3)} {f f' f'' : M → ℝ}

/-- The zero level of the height holds no zero of the field, and every component of either side
of it has a point at its end. -/
structure IsSplit (ι : P → M) (v : M → EuclideanSpace ℝ (Fin 3)) (f : M → ℝ) : Prop where
  /-- No zero has height zero. -/
  height_ne_zero : ∀ y, pullField ι v y = 0 → f (ι y) ≠ 0
  /-- Below zero every component reaches the bottom end. -/
  low : ∀ z, f z < 0 → ∃ b ∈ connectedComponentIn {x | f x < 0} z, f b = -1
  /-- Above zero every component reaches the top end. -/
  high : ∀ z, 0 < f z → ∃ b ∈ connectedComponentIn {x | 0 < f x} z, f b = 1

/-- The two heights are negative at the same points and positive at the same points. -/
def SameSides (f f' : M → ℝ) : Prop :=
  ∀ q, (f' q < 0 ↔ f q < 0) ∧ (0 < f' q ↔ 0 < f q)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Having the same sides is transitive. -/
theorem SameSides.trans (h : SameSides f f') (h' : SameSides f' f'') : SameSides f f'' :=
  fun q => ⟨(h' q).1.trans (h q).1, (h' q).2.trans (h q).2⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The opposite heights have the same sides. -/
theorem SameSides.neg (h : SameSides f f') : SameSides (fun q => -f q) fun q => -f' q :=
  fun q => ⟨by simpa using (h q).2, by simpa using (h q).1⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
/-- The opposite pair of a split pair is split. -/
theorem IsSplit.neg (hι : IsInteriorModel (n := 3) ι) (hs : IsSplit ι v f) :
    IsSplit ι (fun q => -v q) fun q => -f q := by
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hι.pullField_neg, neg_eq_zero] at hy
    simpa using hs.height_ne_zero y hy
  · obtain ⟨b, hb, hfb⟩ := hs.high z (by linarith)
    exact ⟨b, by simpa using hb, by rw [hfb]⟩
  · obtain ⟨b, hb, hfb⟩ := hs.low z (by linarith)
    exact ⟨b, by simpa using hb, by rw [hfb, neg_neg]⟩

omit [IsManifold (𝓡 3) ∞ P] in
/-- A change that keeps the sides keeps a pair split. -/
theorem IsSplit.of_sameSides (h : IsEndPair ι v f) (hs : IsSplit ι v f)
    (hc : IsChange ι v f v' f') (hsame : SameSides f f') : IsSplit ι v' f' := by
  obtain ⟨K, -, hK⟩ := hc.exists_compact
  have hend : ∀ b r, f b = r → |r| = 1 → f' b = r := fun b r hb hr => by
    rw [(hK b fun ⟨y, _, hy⟩ => (h.abs_lt y).ne (by rw [hy, hb, hr])).2, hb]
  have h1 : {x | f' x < 0} = {x | f x < 0} := Set.ext fun x => (hsame x).1
  have h2 : {x | 0 < f' x} = {x | 0 < f x} := Set.ext fun x => (hsame x).2
  refine ⟨fun y hy h0 => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rcases lt_or_gt_of_ne (hs.height_ne_zero y (hc.of_zero y hy).1) with hlt | hgt
    · exact absurd ((hsame (ι y)).1.2 hlt) (by rw [h0]; exact lt_irrefl 0)
    · exact absurd ((hsame (ι y)).2.2 hgt) (by rw [h0]; exact lt_irrefl 0)
  · obtain ⟨b, hb, hfb⟩ := hs.low z ((hsame z).1.1 hz)
    exact ⟨b, h1 ▸ hb, hend b _ hfb (by norm_num)⟩
  · obtain ⟨b, hb, hfb⟩ := hs.high z ((hsame z).2.1 hz)
    exact ⟨b, h2 ▸ hb, hend b _ hfb abs_one⟩

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

omit [IsManifold (𝓡 3) ∞ P] [T2Space M] [T2Space P] in
/-- A change made below zero that keeps the heights of the remaining zeros keeps the lower side. -/
theorem lt_zero_of_isChange (h' : IsEndPair ι v' f') (hc : IsChange ι v f v' f')
    (hout : ∀ z, 0 ≤ f z → f' z = f z) (hzero : ∀ y, pullField ι v' y = 0 → f' (ι y) = f (ι y))
    {z : M} (hz : f z < 0) : f' z < 0 := by
  by_contra hcon
  obtain ⟨m, hm, hmax⟩ := (isClosed_le h.contMDiff_height.continuous
    continuous_const).isCompact.exists_isMaxOn ⟨z, show f z ≤ (0 : ℝ) from hz.le⟩
    h'.contMDiff_height.continuous.continuousOn
  have hm0 : 0 ≤ f' m := (not_lt.1 hcon).trans (hmax (show f z ≤ 0 from hz.le))
  obtain ⟨K, -, hK⟩ := hc.exists_compact
  rcases (show f m ≤ 0 from hm).lt_or_eq with hlt | heq
  · by_cases hmK : m ∈ ι '' K
    swap
    · rw [(hK m hmK).2] at hm0
      linarith
    obtain ⟨y, -, rfl⟩ := hmK
    have hloc : IsLocalExtr f' (ι y) :=
      Or.inr ((hmax.on_subset fun x (hx : f x < 0) => hx.le).isLocalMax
        ((isOpen_lt h.contMDiff_height.continuous continuous_const).mem_nhds hlt))
    have hcrit := Canon.isCriticalPoint_of_isLocalExtr h'.contMDiff_height
      (h.isInteriorModel.mem_interior y) hloc
    have hy0 : pullField ι v' y = 0 := by
      by_contra hne
      have hpos := h'.increases (ι y) fun h0 =>
        hne ((h.isInteriorModel.pullField_eq_zero_iff v' y).2 h0)
      rw [hcrit.2] at hpos
      exact lt_irrefl (0 : ℝ) hpos
    rw [hzero y hy0] at hm0
    linarith
  · -- the maximum is on the level, so it is zero, and the point is interior to the side
    have hm' : f' m = 0 := by rw [hout m heq.ge, heq]
    have hzm : f' z = 0 := le_antisymm (hm' ▸ hmax (show f z ≤ 0 from hz.le)) (not_lt.1 hcon)
    by_cases hzK : z ∈ ι '' K
    swap
    · rw [(hK z hzK).2] at hzm
      linarith
    obtain ⟨y, -, rfl⟩ := hzK
    have hloc : IsLocalExtr f' (ι y) := by
      refine Or.inr (Filter.eventually_of_mem
        ((isOpen_lt h.contMDiff_height.continuous continuous_const).mem_nhds hz) fun x hx => ?_)
      show f' x ≤ f' (ι y)
      rw [hzm, ← hm']
      exact hmax (show f x ≤ 0 from (show f x < 0 from hx).le)
    have hcrit := Canon.isCriticalPoint_of_isLocalExtr h'.contMDiff_height
      (h.isInteriorModel.mem_interior y) hloc
    have hy0 : pullField ι v' y = 0 := by
      by_contra hne
      have hpos := h'.increases (ι y) fun h0 =>
        hne ((h.isInteriorModel.pullField_eq_zero_iff v' y).2 h0)
      rw [hcrit.2] at hpos
      exact lt_irrefl (0 : ℝ) hpos
    rw [hzero y hy0] at hzm
    linarith

/-- A change made below zero or made above zero, which keeps the heights of the remaining zeros,
keeps both sides. -/
theorem sameSides_of_isChange (h' : IsEndPair ι v' f') (hc : IsChange ι v f v' f')
    (hout : (∀ z, 0 ≤ f z → f' z = f z) ∨ ∀ z, f z ≤ 0 → f' z = f z)
    (hzero : ∀ y, pullField ι v' y = 0 → f' (ι y) = f (ι y)) : SameSides f f' := by
  have hι := h.isInteriorModel
  intro q
  rcases hout with hout | hout
  · rcases lt_or_ge (f q) 0 with hq | hq
    · have := h.lt_zero_of_isChange h' hc hout hzero hq
      exact ⟨iff_of_true this hq, iff_of_false this.not_gt hq.not_gt⟩
    · rw [hout q hq]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · rcases lt_or_ge 0 (f q) with hq | hq
    · have h0 : -f' q < 0 := h.neg.lt_zero_of_isChange h'.neg (hc.neg hι)
        (fun z hz => neg_inj.2 (hout z (by linarith)))
        (fun y hy => by
          rw [hι.pullField_neg, neg_eq_zero] at hy
          exact neg_inj.2 (hzero y hy))
        (neg_neg_iff_pos.2 hq)
      have hpos : 0 < f' q := neg_neg_iff_pos.1 h0
      exact ⟨iff_of_false hpos.not_gt hq.not_gt, iff_of_true hpos hq⟩
    · rw [hout q hq]
      exact ⟨Iff.rfl, Iff.rfl⟩

/-- A source of a split pair is removed, with a saddle, so that every point keeps its side. -/
theorem exists_cancel_source_split (hlo : HasLowBranches ι v f)
    (hhi : HasLowBranches ι (fun q => -v q) fun q => -f q) (hs : IsSplit ι v f) (hb : ReachesEnd f (-1))
    {p₀ : P} (hp₀ : IsLinearZero (pullField ι v) p₀ 0) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧ SameSides f f' ∧
      {y | pullField ι v' y = 0}.ncard < {y | pullField ι v y = 0}.ncard := by
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hfin : ∀ {v' f' p q}, IsEndPair ι v' f' → IsChange ι v f v' f' → SameSides f f' →
      IsLinearZero (pullField ι v) p 0 →
      (∀ y, pullField ι v' y = 0 ↔ pullField ι v y = 0 ∧ y ≠ p ∧ y ≠ q) →
      ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧ SameSides f f' ∧
        {y | pullField ι v' y = 0}.ncard < {y | pullField ι v y = 0}.ncard := by
    intro v' f' p q h' hc hside hp hiff
    refine ⟨v', f', h', hc, hside, Set.ncard_lt_ncard ⟨fun y hy => ((hiff y).1 hy).1, fun hsub => ?_⟩
      h.finite_zero⟩
    exact ((hiff p).1 (hsub (pullField_eq_zero_of_isLinearZero hp))).2.1 rfl
  by_cases hbelow : ∃ p, IsLinearZero (pullField ι v) p 0 ∧ f (ι p) < 0
  · -- a source below zero
    obtain ⟨p₁, hp₁, hp₁0⟩ := hbelow
    obtain ⟨p, q, x, x', hp, hq, hq0, hne, hxp, hxq, hx'q, hx'b⟩ :=
      hF.exists_saddle_to_bottom h hlo hhi hs.low hp₁ hp₁0
    obtain ⟨T, hT⟩ :=
      (hx'b.eventually (eventually_lt_nhds (_root_.abs_lt.1 (h.abs_lt p)).1)).exists
    obtain ⟨v', f', h', hc, -, ⟨hout, hzero⟩, hiff⟩ :=
      h.exists_cancel_between hF hp hq hxp hxq hx'q hne hT isClosed_empty (by simp)
        (notMem_empty p) (notMem_empty q) (_root_.abs_lt.1 (h.abs_lt _)).1 hq0
    exact hfin h' hc (h.sameSides_of_isChange h' hc
      (Or.inl fun z hz => (hout z fun hI => hI.2.not_ge hz).2) hzero) hp hiff
  -- all sources are above zero
  push Not at hbelow
  have hu : {x | f x < 2} = univ :=
    eq_univ_of_forall fun x => (_root_.abs_le.1 (h.abs_le x)).2.trans_lt one_lt_two
  obtain ⟨p, q, x, x', hp, hq, -, hne, hxp, hxq, hx'q, hx'b⟩ :=
    hF.exists_saddle_to_bottom h hlo hhi (c := 2)
      (fun z _ => by rw [hu, connectedComponentIn_univ]; exact hb z) hp₀
      (hu.superset (mem_univ (ι p₀)))
  have hp0 : 0 < f (ι p) := (hbelow p hp).lt_of_ne'
    (hs.height_ne_zero p (pullField_eq_zero_of_isLinearZero hp))
  have hcont : Continuous fun t => f (ι (φ t x')) := h.contMDiff_comp.continuous.comp
    (hF.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const))
  have hpq : f (ι p) ≤ f (ι q) :=
    le_trans ((hF.monotone_comp h x).le_of_tendsto ((h.contMDiff_comp.continuous.tendsto p).comp hxp) 0)
      ((hF.monotone_comp h x).ge_of_tendsto ((h.contMDiff_comp.continuous.tendsto q).comp hxq) 0)
  obtain ⟨t₁, ht₁⟩ := (hx'b.eventually
    (eventually_lt_nhds (show (-1 : ℝ) < f (ι p) / 2 by linarith))).exists
  obtain ⟨t₂, ht₂⟩ := (((h.contMDiff_comp.continuous.tendsto q).comp hx'q).eventually
    (eventually_gt_nhds (show f (ι p) / 2 < f (ι q) by linarith))).exists
  obtain ⟨T, hT⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t₁, ht₁.le⟩ ⟨t₂, ht₂.le⟩
  have hT' : f (ι (φ T x')) = f (ι p) / 2 := hT
  obtain ⟨v', f', h', hc, -, ⟨hout, hzero⟩, hiff⟩ :=
    h.exists_cancel_between hF hp hq hxp hxq hx'q hne (T := T) (by rw [hT']; linarith) isClosed_empty
      (by simp) (notMem_empty p) (notMem_empty q) (c₀ := 0) (by rw [hT']; linarith)
      (_root_.abs_lt.1 (h.abs_lt q)).2
  exact hfin h' hc (h.sameSides_of_isChange h' hc
    (Or.inr fun z hz => (hout z fun hI => hI.1.not_ge hz).2) hzero) hp hiff

/-- When every component reaches both ends, a split pair can be changed on a compact part of the
interior so that every point keeps its side, all zeros have index one or two and all their
branches run to the ends. -/
theorem exists_no_extremum_split (hs : IsSplit ι v f) (hb : ReachesEnd f (-1))
    (ht : ReachesEnd f 1) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧ SameSides f f' ∧
      HasLowBranches ι v' f' ∧ HasLowBranches ι (fun q => -v' q) (fun q => -f' q) ∧
      ∀ y, pullField ι v' y = 0 →
        IsLinearZero (pullField ι v') y 1 ∨ IsLinearZero (pullField ι v') y 2 := by
  have hι := h.isInteriorModel
  induction hn : {y | pullField ι v y = 0}.ncard using Nat.strong_induction_on
    generalizing v f with
  | _ n ih =>
  obtain ⟨v₁, h₁, hc₁, hlo, hhi⟩ := h.exists_branches_to_ends
  have hs₁ : IsSplit ι v₁ f := hs.of_sameSides h hc₁ fun _ => ⟨Iff.rfl, Iff.rfl⟩
  have hn₁ : {y | pullField ι v₁ y = 0}.ncard ≤ n :=
    hn ▸ Set.ncard_le_ncard (fun y hy => (hc₁.of_zero y hy).1) h.finite_zero
  have hrec : ∀ v₂ f₂, IsEndPair ι v₂ f₂ → IsChange ι v₁ f v₂ f₂ → SameSides f f₂ →
      {y | pullField ι v₂ y = 0}.ncard < {y | pullField ι v₁ y = 0}.ncard →
      ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧ SameSides f f' ∧
        HasLowBranches ι v' f' ∧ HasLowBranches ι (fun q => -v' q) (fun q => -f' q) ∧
        ∀ y, pullField ι v' y = 0 →
          IsLinearZero (pullField ι v') y 1 ∨ IsLinearZero (pullField ι v') y 2 := by
    intro v₂ f₂ h₂ hc₂ hside hlt
    have hb₂ := ReachesEnd.of_isChange h (hc₁.trans hc₂) (r := -1) (by norm_num) hb
    have ht₂ := ReachesEnd.of_isChange h (hc₁.trans hc₂) (r := 1) (by norm_num) ht
    obtain ⟨v', f', h', hc', hside', hrest⟩ :=
      ih _ (hlt.trans_le hn₁) h₂ (hs₁.of_sameSides h₁ hc₂ hside) hb₂ ht₂ rfl
    exact ⟨v', f', h', (hc₁.trans hc₂).trans hc', hside.trans hside', hrest⟩
  by_cases h0 : ∃ p₀, IsLinearZero (pullField ι v₁) p₀ 0
  · obtain ⟨p₀, hp₀⟩ := h0
    obtain ⟨v₂, f₂, h₂, hc₂, hside, hlt⟩ := h₁.exists_cancel_source_split hlo hhi hs₁ hb hp₀
    exact hrec v₂ f₂ h₂ hc₂ hside hlt
  have hn' : ∀ w : M → EuclideanSpace ℝ (Fin 3),
      pullField ι (fun q => -w q) = fun y => -pullField ι w y :=
    fun w => funext fun y => hι.pullField_neg w y
  by_cases h3 : ∃ p₀, IsLinearZero (pullField ι v₁) p₀ 3
  · obtain ⟨p₀, hp₀⟩ := h3
    obtain ⟨v₂, f₂, h₂, hc₂, hside, hlt⟩ := h₁.neg.exists_cancel_source_split hhi
      (by simpa using hlo) (hs₁.neg hι)
      (fun z => by obtain ⟨b, hb, hfb⟩ := ht z; exact ⟨b, hb, by simp [hfb]⟩)
      (p₀ := p₀) (by rw [hn']; simpa using hp₀.neg)
    exact hrec _ _ h₂.neg (by simpa using hc₂.neg hι) (by simpa using hside.neg)
      (by simpa [hn'] using hlt)
  refine ⟨v₁, f, h₁, hc₁, fun _ => ⟨Iff.rfl, Iff.rfl⟩, hlo, hhi, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := h₁.linear y hy
  have hi3 := hi.1
  interval_cases i
  · exact absurd ⟨y, hi⟩ h0
  · exact Or.inl hi
  · exact Or.inr hi
  · exact absurd ⟨y, hi⟩ h3

end IsEndPair

end Sutured.EndFlow
