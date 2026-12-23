/-
A pair between two ends without sources and sinks.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Cancel
import Canon.Bridge.Proofs.Sutured.EndFlow.LowGraph

/-!
# Removing all extrema

If every component reaches both ends, sources are cancelled against saddles of index one that
have a branch from the bottom end, and sinks likewise, after the branches have been pushed each
time.  Each round removes two zeros, so in the end all zeros have index one or two and every
branch runs to an end.  All of this can be done off a protected set, as the branches of its
saddles are whole orbits in it that miss the extrema.

## Main results

* `Sutured.EndFlow.IsEndPair.exists_no_extremum_off`: off a protected set.
* `Sutured.EndFlow.IsEndPair.exists_no_extremum`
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
  {v v' : M → EuclideanSpace ℝ (Fin 3)} {f f' : M → ℝ}

/-- Every component of the manifold has a point at the end `r`. -/
def ReachesEnd (f : M → ℝ) (r : ℝ) : Prop := ∀ z : M, ∃ b ∈ connectedComponent z, f b = r

omit [IsManifold (𝓡 3) ∞ P] in
/-- A change keeps the components that reach an end. -/
theorem ReachesEnd.of_isChange (h : IsEndPair ι v f) (hc : IsChange ι v f v' f') {r : ℝ}
    (hr : |r| = 1) (hb : ReachesEnd f r) : ReachesEnd f' r := fun z => by
  obtain ⟨b, hb, hfb⟩ := hb z
  obtain ⟨K, -, hK⟩ := hc.exists_compact
  refine ⟨b, hb, ?_⟩
  rw [(hK b fun ⟨y, _, hy⟩ => (h.abs_lt y).ne (by rw [hy, hfb, hr])).2, hfb]

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

/-- A source is removed, with a saddle, off a protected set, if the branches end properly. -/
theorem exists_cancel_source (hlo : HasLowBranches ι v f)
    (hhi : HasLowBranches ι (fun q => -v q) fun q => -f q) (hb : ReachesEnd f (-1)) {p₀ : P}
    (hp₀ : IsLinearZero (pullField ι v) p₀ 0) {K : Set P} (hK : IsProtected ι v f K) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      (EqOn (pullField ι v') (pullField ι v) K ∧ EqOn (f' ∘ ι) (f ∘ ι) K) ∧
      {y | pullField ι v' y = 0}.ncard < {y | pullField ι v y = 0}.ncard := by
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hu : {x | f x < 2} = univ :=
    eq_univ_of_forall fun x => (_root_.abs_le.1 (h.abs_le x)).2.trans_lt one_lt_two
  obtain ⟨p, q, x, x', hp, hq, -, hne, hxp, hxq, hx'q, hx'b⟩ :=
    hF.exists_saddle_to_bottom h hlo hhi (c := 2)
      (fun z _ => by rw [hu, connectedComponentIn_univ]; exact hb z) hp₀
      (hu.superset (mem_univ (ι p₀)))
  obtain ⟨T, hT⟩ := (hx'b.eventually (eventually_lt_nhds (_root_.abs_lt.1 (h.abs_lt p)).1)).exists
  have hpK : p ∉ K := fun hpK => (hK.index p hpK (pullField_eq_zero_of_isLinearZero hp)).elim
    (fun h' => absurd (h'.1.unique hp) (by norm_num))
    fun h' => absurd (h'.1.unique hp) (by norm_num)
  have hqK : q ∉ K := fun hqK => by
    have hne' : x ≠ q := fun e => by
      have hlim : Tendsto (fun _ : ℝ => q) atBot (𝓝 p) :=
        hxp.congr fun t => by rw [e, hF.flow_eq_self h (pullField_eq_zero_of_isLinearZero hq)]
      rw [← tendsto_nhds_unique tendsto_const_nhds hlim] at hp
      exact zero_ne_one (hp.unique hq)
    have hxK := (hK.low Θ φ hF q hqK hq x hne' hxq).1
    exact hpK (hK.isClosed.mem_of_tendsto hxp
      (Eventually.of_forall fun t => hK.invariant Θ φ hF t x hxK))
  obtain ⟨v', f', h', hc, hKe, hiff⟩ := h.exists_cancel_off hF hp hq hxp hxq hx'q hne hT
    hK.isClosed (hK.invariant Θ φ hF) hpK hqK
  refine ⟨v', f', h', hc, hKe, Set.ncard_lt_ncard ⟨fun y hy => ((hiff y).1 hy).1, fun hsub => ?_⟩
    h.finite_zero⟩
  exact ((hiff p).1 (hsub (pullField_eq_zero_of_isLinearZero hp))).2.1 rfl

/-- When every component reaches both ends the pair can be changed on a compact part of the
interior off a protected set so that all zeros have index one or two and all their branches run
to the ends. -/
theorem exists_no_extremum_off (hb : ReachesEnd f (-1)) (ht : ReachesEnd f 1) {K : Set P}
    (hK : IsProtected ι v f K) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      (EqOn (pullField ι v') (pullField ι v) K ∧ EqOn (f' ∘ ι) (f ∘ ι) K) ∧
      HasLowBranches ι v' f' ∧
      HasLowBranches ι (fun q => -v' q) (fun q => -f' q) ∧
      ∀ y, pullField ι v' y = 0 →
        IsLinearZero (pullField ι v') y 1 ∨ IsLinearZero (pullField ι v') y 2 := by
  have hι := h.isInteriorModel
  induction hn : {y | pullField ι v y = 0}.ncard using Nat.strong_induction_on
    generalizing v f with
  | _ n ih =>
  obtain ⟨v₁, h₁, hc₁, hK₁, hlo, hhi⟩ := h.exists_branches_to_ends_off hK
  have hK' := hK.of_isChange h h₁ hc₁ hK₁ (fun _ _ => rfl)
  have hn₁ : {y | pullField ι v₁ y = 0}.ncard ≤ n :=
    hn ▸ Set.ncard_le_ncard (fun y hy => (hc₁.of_zero y hy).1) h.finite_zero
  have hrec : ∀ v₂ f₂, IsEndPair ι v₂ f₂ → IsChange ι v₁ f v₂ f₂ →
      {y | pullField ι v₂ y = 0}.ncard < {y | pullField ι v₁ y = 0}.ncard →
      EqOn (pullField ι v₂) (pullField ι v₁) K → EqOn (f₂ ∘ ι) (f ∘ ι) K →
      ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
        (EqOn (pullField ι v') (pullField ι v) K ∧ EqOn (f' ∘ ι) (f ∘ ι) K) ∧
        HasLowBranches ι v' f' ∧
        HasLowBranches ι (fun q => -v' q) (fun q => -f' q) ∧
        ∀ y, pullField ι v' y = 0 →
          IsLinearZero (pullField ι v') y 1 ∨ IsLinearZero (pullField ι v') y 2 := by
    intro v₂ f₂ h₂ hc₂ hlt hv₂ hf₂
    have hb₂ := ReachesEnd.of_isChange h (hc₁.trans hc₂) (r := -1) (by norm_num) hb
    have ht₂ := ReachesEnd.of_isChange h (hc₁.trans hc₂) (r := 1) (by norm_num) ht
    obtain ⟨v', f', h', hc', ⟨hv', hf'⟩, hrest⟩ :=
      ih _ (hlt.trans_le hn₁) h₂ hb₂ ht₂ (hK'.of_isChange h₁ h₂ hc₂ hv₂ hf₂) rfl
    exact ⟨v', f', h', (hc₁.trans hc₂).trans hc',
      ⟨fun y hy => ((hv' hy).trans (hv₂ hy)).trans (hK₁ hy), hf'.trans hf₂⟩, hrest⟩
  by_cases h0 : ∃ p₀, IsLinearZero (pullField ι v₁) p₀ 0
  · obtain ⟨p₀, hp₀⟩ := h0
    obtain ⟨v₂, f₂, h₂, hc₂, ⟨hv₂, hf₂⟩, hlt⟩ := h₁.exists_cancel_source hlo hhi hb hp₀ hK'
    exact hrec v₂ f₂ h₂ hc₂ hlt hv₂ hf₂
  have hn' : ∀ w : M → EuclideanSpace ℝ (Fin 3),
      pullField ι (fun q => -w q) = fun y => -pullField ι w y :=
    fun w => funext fun y => hι.pullField_neg w y
  by_cases h3 : ∃ p₀, IsLinearZero (pullField ι v₁) p₀ 3
  · obtain ⟨p₀, hp₀⟩ := h3
    obtain ⟨v₂, f₂, h₂, hc₂, ⟨hv₂, hf₂⟩, hlt⟩ := h₁.neg.exists_cancel_source hhi
      (by simpa using hlo) (fun z => by obtain ⟨b, hb, hfb⟩ := ht z; exact ⟨b, hb, by simp [hfb]⟩)
      (p₀ := p₀) (by rw [hn']; simpa using hp₀.neg) (hK'.neg h₁)
    refine hrec _ _ h₂.neg (by simpa using hc₂.neg hι) (by simpa [hn'] using hlt)
      (fun y hy => by rw [hι.pullField_neg, hv₂ hy, hι.pullField_neg, neg_neg]) fun y hy => ?_
    show -f₂ (ι y) = f (ι y)
    rw [show f₂ (ι y) = -f (ι y) from hf₂ hy, neg_neg]
  refine ⟨v₁, f, h₁, hc₁, ⟨hK₁, fun _ _ => rfl⟩, hlo, hhi, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := h₁.linear y hy
  have hi3 := hi.1
  interval_cases i
  · exact absurd ⟨y, hi⟩ h0
  · exact Or.inl hi
  · exact Or.inr hi
  · exact absurd ⟨y, hi⟩ h3

/-- When every component reaches both ends the pair can be changed on a compact part of the
interior so that all zeros have index one or two and all their branches run to the ends. -/
theorem exists_no_extremum (hb : ReachesEnd f (-1)) (ht : ReachesEnd f 1) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧ HasLowBranches ι v' f' ∧
      HasLowBranches ι (fun q => -v' q) (fun q => -f' q) ∧
      ∀ y, pullField ι v' y = 0 →
        IsLinearZero (pullField ι v') y 1 ∨ IsLinearZero (pullField ι v') y 2 := by
  obtain ⟨v', f', h', hc, -, hrest⟩ := h.exists_no_extremum_off hb ht IsProtected.empty
  exact ⟨v', f', h', hc, hrest⟩

end IsEndPair

end Sutured.EndFlow
