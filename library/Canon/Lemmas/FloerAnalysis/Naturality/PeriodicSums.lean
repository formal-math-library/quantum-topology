/-
Sums of doubly periodic domains are triply periodic domains.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer

/-!
# Doubly and triply periodic domains

A periodic domain of two crossing families has one jump along each circle: at a crossing the jumps
on the two sides differ by the alternating sum of the four quarters, which is zero.  It does not
jump across a third family.  So a sum of periodic domains of the pairs of three families has a
combination of whole circles as its boundary: it is a triply periodic domain.

## Main results

* `FloerAnalysis.exists_hasJump_of_isPeriodicDomain`: the jump along a circle.
* `FloerAnalysis.hasPeriodicBoundary_sum`: the boundary of a sum of doubly periodic domains.
* `FloerAnalysis.isTriplyPeriodicDomain_sum`: sums of doubly periodic domains.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily DomainBoundary
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {O : Set S} {f f₁ f₂ f₃ : S → ℤ}

/-- **A periodic domain has one jump along each circle** of the first family. -/
theorem exists_hasJump_of_isPeriodicDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hf : IsPeriodicDomain univ (circleSet a) (circleSet b) O f) (i : Fin d) :
    ∃ n, ∀ θ, a i (Circle.exp θ) ∉ circleSet b → HasJump f (a i) θ n := by
  classical
  have hreg := eq_on_regions_of_isPeriodicDomain hf
  set J : ℝ → ℤ := fun θ => if h : ∃ n, HasJump f (a i) θ n then h.choose else 0 with hJd
  have hJ : ∀ {θ n}, HasJump f (a i) θ n → J θ = n := fun {θ n} h => by
    have he : ∃ n, HasJump f (a i) θ n := ⟨n, h⟩
    simp only [hJd, dif_pos he]
    exact he.choose_spec.unique h
  have hloc : ∀ θ, ∃ n, (∀ᶠ t in 𝓝[≠] θ, J t = n) ∧
      (a i (Circle.exp θ) ∉ circleSet b → HasJump f (a i) θ n) := fun θ => by
    by_cases hθ : a i (Circle.exp θ) ∈ circleSet b
    · obtain ⟨j, u, hju⟩ := mem_iUnion.1 hθ
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing (n := 1)
        one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hju.symm (U := univ) univ_mem
      have hsum := alternatingSum_eq_zero hf ⟨mem_iUnion.2 ⟨i, _, rfl⟩, hθ⟩
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
      obtain ⟨hR, hL⟩ := eventually_hasJump_crossing ha hb hreg hΨ hr hpar hax
      refine ⟨f (quadrantPoint (CornerChart.onUniv Ψ) 1) -
        f (quadrantPoint (CornerChart.onUniv Ψ) 2), ?_, fun h => absurd hθ h⟩
      rw [punctured_nhds_eq_nhdsWithin_sup_nhdsWithin, eventually_sup]
      refine ⟨hL.mono fun t h => hJ h, hR.mono fun t h => (hJ h).trans ?_⟩
      simp only [CornerChart.alternatingSum] at hsum
      omega
    · obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
        (ha.velocity_ne_zero i) (mem_chart_source ℂ (a i (Circle.exp θ)))
        (eventually_locallyConstant ha hb hreg hθ)
      exact ⟨n, nhdsWithin_le_nhds (hn.mono fun t h => hJ h.1), fun _ => hn.self_of_nhds.1⟩
  obtain ⟨n, hn⟩ := exists_eq_of_eventually_punctured fun θ =>
    (hloc θ).imp fun m hm => ⟨hm.1, fun h => hJ (hm.2 h)⟩
  refine ⟨n, fun θ hθ => ?_⟩
  obtain ⟨m, -, hm⟩ := hloc θ
  rw [← hn θ hθ, hJ (hm hθ)]
  exact hm hθ

/-- A periodic domain does not jump across a curve off the two families. -/
theorem hasJump_zero_of_isPeriodicDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hf : IsPeriodicDomain univ (circleSet a) (circleSet b) O f) (γ : Circle → S) {θ : ℝ}
    (h₁ : γ (Circle.exp θ) ∉ circleSet a) (h₂ : γ (Circle.exp θ) ∉ circleSet b) :
    HasJump f γ θ 0 := by
  have hev := eventually_eq_of_regions (isClosed_curves ha) (isClosed_curves hb)
    (eq_on_regions_of_isPeriodicDomain hf) fun h => h.elim h₁ h₂
  have ht := tendsto_sidePoint γ θ
  filter_upwards [(ht.eventually hev).filter_mono nhdsWithin_le_nhds,
    ((ht.comp (continuous_neg.tendsto' 0 0 neg_zero)).eventually hev).filter_mono
      nhdsWithin_le_nhds] with ε h h'
  exact sub_eq_zero.2 (h.trans h'.symm)

/-- **The boundary of a sum of doubly periodic domains** of the pairs of three families, from the
jumps of each of them across the two families of its pair. -/
theorem hasPeriodicBoundary_sum (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (h₁ : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f₁)
    (h₂ : IsPeriodicDomain univ (circleSet b) (circleSet c) {z} f₂)
    (h₃ : IsPeriodicDomain univ (circleSet a) (circleSet c) {z} f₃) {a₁ b₁ b₂ c₂ a₃ c₃ : Fin d → ℤ}
    (ha₁ : ∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump f₁ (a i) θ (a₁ i))
    (hb₁ : ∀ i θ, b i (Circle.exp θ) ∉ circleSet a → HasJump f₁ (b i) θ (b₁ i))
    (hb₂ : ∀ i θ, b i (Circle.exp θ) ∉ circleSet c → HasJump f₂ (b i) θ (b₂ i))
    (hc₂ : ∀ i θ, c i (Circle.exp θ) ∉ circleSet b → HasJump f₂ (c i) θ (c₂ i))
    (ha₃ : ∀ i θ, a i (Circle.exp θ) ∉ circleSet c → HasJump f₃ (a i) θ (a₃ i))
    (hc₃ : ∀ i θ, c i (Circle.exp θ) ∉ circleSet a → HasJump f₃ (c i) θ (c₃ i)) :
    HasPeriodicBoundary a b c z (f₁ + f₂ + f₃) (a₁ + a₃) (b₁ + b₂) (c₂ + c₃) := by
  have key : ∀ {γ : Circle → S} {T : Set S} {k : ℤ},
      (∀ θ, γ (Circle.exp θ) ∉ T → HasJump (f₁ + f₂ + f₃) γ θ k) →
        HasCircleJump (f₁ + f₂ + f₃) T γ k := fun h s hs => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    filter_upwards [h θ hs] with ε hε
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hε
  refine ⟨fun x hx y hy => ?_, ?_, fun i => key fun θ hθ => ?_,
    fun i => key fun θ hθ => ?_, fun i => key fun θ hθ => ?_⟩
  · have hsub : ∀ {A B : Set S} {f : S → ℤ}, IsPeriodicDomain univ A B {z} f →
        A ∪ B ⊆ circleSet a ∪ circleSet b ∪ circleSet c → f y = f x := fun h hAB =>
      eq_on_regions_of_isPeriodicDomain h x (fun h' => hx (hAB h')) y
        (connectedComponentIn_mono x (compl_subset_compl.2 hAB) hy)
    simp only [Pi.add_apply]
    rw [hsub h₁ subset_union_left, hsub h₂ (union_subset (subset_union_right.trans
      subset_union_left) subset_union_right), hsub h₃ (union_subset_union_left _ subset_union_left)]
  · simp only [Pi.add_apply, h₁.2.1 z rfl, h₂.2.1 z rfl, h₃.2.1 z rfl, add_zero]
  · have := ((ha₁ i θ fun h => hθ (.inl (.inl h))).add
      (hasJump_zero_of_isPeriodicDomain hb hc h₂ (a i) (fun h => hθ (.inl (.inl h)))
        fun h => hθ (.inl (.inr h)))).add (ha₃ i θ fun h => hθ (.inl (.inr h)))
    rwa [add_zero] at this
  · have := ((hb₁ i θ fun h => hθ (.inl (.inl h))).add (hb₂ i θ fun h => hθ (.inl (.inr h)))).add
      (hasJump_zero_of_isPeriodicDomain ha hc h₃ (b i) (fun h => hθ (.inl (.inl h)))
        fun h => hθ (.inl (.inr h)))
    rwa [add_zero] at this
  · have := ((hasJump_zero_of_isPeriodicDomain ha hb h₁ (c i) (fun h => hθ (.inl (.inl h)))
      fun h => hθ (.inl (.inr h))).add (hc₂ i θ fun h => hθ (.inl (.inr h)))).add
        (hc₃ i θ fun h => hθ (.inl (.inl h)))
    rwa [zero_add] at this

/-- **A sum of doubly periodic domains is triply periodic.** -/
theorem isTriplyPeriodicDomain_sum (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c)
    (h₁ : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f₁)
    (h₂ : IsPeriodicDomain univ (circleSet b) (circleSet c) {z} f₂)
    (h₃ : IsPeriodicDomain univ (circleSet a) (circleSet c) {z} f₃) :
    IsTriplyPeriodicDomain a b c z (f₁ + f₂ + f₃) := by
  choose a₁ ha₁ using exists_hasJump_of_isPeriodicDomain ha hb hab h₁
  choose b₁ hb₁ using exists_hasJump_of_isPeriodicDomain hb ha (MOV.crosses_symm hab)
    (isPeriodicDomain_swap h₁)
  choose b₂ hb₂ using exists_hasJump_of_isPeriodicDomain hb hc hbc h₂
  choose c₂ hc₂ using exists_hasJump_of_isPeriodicDomain hc hb (MOV.crosses_symm hbc)
    (isPeriodicDomain_swap h₂)
  choose a₃ ha₃ using exists_hasJump_of_isPeriodicDomain ha hc hac h₃
  choose c₃ hc₃ using exists_hasJump_of_isPeriodicDomain hc ha (MOV.crosses_symm hac)
    (isPeriodicDomain_swap h₃)
  exact ⟨_, _, _, hasPeriodicBoundary_sum ha hb hc h₁ h₂ h₃ ha₁ hb₁ hb₂ hc₂ ha₃ hc₃⟩

end FloerAnalysis
