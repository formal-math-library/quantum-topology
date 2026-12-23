/-
Developing maps and holonomies of hyperbolic structures as analytic continuations of a chart.
-/
import Canon.Hyperbolic.HolonomyGroup
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence

/-!
# Analytic continuation of a chart along a path

Purcell defines the developing map of a hyperbolic structure by continuing a chart `φ₀` along the
paths `α` from a base point: for times `0 = t₀ < t₁ < … < tₙ₊₁ = 1` and charts `φᵢ` defined on
`α([tᵢ, tᵢ₊₁])`, with transition maps `γᵢ` such that `φᵢ = γᵢ ∘ φᵢ₊₁` near `α(tᵢ₊₁)`, the
continuation is `γ₀ γ₁ ⋯ γₙ₋₁ ∘ φₙ`.  Its value at the end of `α` is the value of the developing map
at the point of the universal cover that `α` represents.  For a loop it is `g ∘ φ₀` near the base
point, and `g` is the holonomy of the loop.  This file proves that these are the developing maps of
`DevelopingPair` and the elements of its holonomy group.

## Main definitions

All names are in the namespace `Checks.AnalyticContinuation`.

* `ChartChain H α n`: charts `φ₀, …, φₙ` of the hyperbolic structure `H` along the path `α`.
* `ChartChain.continuation`: the function `γ₀ γ₁ ⋯ γₙ₋₁ ∘ φₙ` to which they continue `φ₀`.
* `IsLoopHolonomy H φ₀ α g`: the chart `φ₀` continues along the loop `α` to `g ∘ φ₀`.

## Main results

* `ChartChain.exists_chart_zero_eq`: every chart continues along every path.
* `exists_developingPair_dev_eq_iff`: a map on the universal cover is the developing map of a
  developing pair and starts with the chart `φ₀` exactly when it is given by analytic continuation
  of `φ₀`.
* `hasHolonomyGroup_iff`: the holonomy group consists of the holonomies of the loops.
-/

open Filter Hyperbolic Topology

noncomputable section

namespace Checks.AnalyticContinuation

variable {X : Type*} [TopologicalSpace X] {H : HyperbolicStructure X} {x y : X} {α : Path x y}
  {n : ℕ}

/-- Charts `φ₀, …, φₙ` of the hyperbolic structure `H` along the path `α`: there are times
`0 = t₀ < t₁ < … < tₙ₊₁ = 1` such that the chart `φᵢ` is defined at the points `α(s)` with
`tᵢ ≤ s ≤ tᵢ₊₁`, and `γᵢ` is the isometry with `φᵢ = γᵢ ∘ φᵢ₊₁` near `α(tᵢ₊₁)`. -/
structure ChartChain (H : HyperbolicStructure X) (α : Path x y) (n : ℕ) where
  /-- The times at which the charts change. -/
  time : ℕ → unitInterval
  /-- The first chart begins at the start of the path. -/
  time_zero : time 0 = 0
  /-- The last chart ends at the end of the path. -/
  time_last : time (n + 1) = 1
  /-- The times increase. -/
  time_lt : ∀ i ≤ n, time i < time (i + 1)
  /-- The charts. -/
  chart : ℕ → OpenPartialHomeomorph X UpperHalfSpace
  /-- They are charts of the structure. -/
  chart_mem : ∀ i ≤ n, chart i ∈ H.atlas
  /-- Each chart is defined on its part of the path. -/
  mem_source : ∀ i ≤ n, ∀ s ∈ Set.Icc (time i) (time (i + 1)), α s ∈ (chart i).source
  /-- The transition maps. -/
  transition : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace
  /-- Each chart is the next one followed by the transition map. -/
  chart_eq : ∀ i < n, ∀ᶠ z in 𝓝 (α (time (i + 1))), chart i z = transition i (chart (i + 1) z)

namespace ChartChain

/-- The product `γ₀ γ₁ ⋯ γᵢ₋₁` of the first `i` transition maps. -/
def transitionProd (C : ChartChain H α n) (i : ℕ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  ((List.range i).map C.transition).prod

/-- The function `γ₀ γ₁ ⋯ γₙ₋₁ ∘ φₙ`, defined near the end of the path, to which the charts of the
chain continue the first one. -/
def continuation (C : ChartChain H α n) (z : X) : UpperHalfSpace :=
  C.transitionProd n (C.chart n z)

/-- The next product of transition maps. -/
theorem transitionProd_succ (C : ChartChain H α n) (i : ℕ) :
    C.transitionProd (i + 1) = C.transitionProd i * C.transition i := by
  simp [transitionProd, List.range_succ]

/-- Every chart at the start of a path continues along the path. -/
theorem exists_chart_zero_eq (H : HyperbolicStructure X) (α : Path x y)
    {φ₀ : OpenPartialHomeomorph X UpperHalfSpace} (hφ₀ : φ₀ ∈ H.atlas) (hx : x ∈ φ₀.source) :
    ∃ (n : ℕ) (C : ChartChain H α n), C.chart 0 = φ₀ := by
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (s := Set.univ)
    (c := fun φ : H.atlas => α ⁻¹' φ.1.source) isCompact_univ
    (fun φ => φ.1.open_source.preimage α.continuous) fun s _ => by
      obtain ⟨φ, hφ, hs⟩ := H.exists_mem_atlas (α s)
      exact Set.mem_iUnion.2 ⟨⟨φ, hφ⟩, hs⟩
  have h0 : α ⁻¹' φ₀.source ∈ 𝓝 (0 : unitInterval) :=
    (φ₀.open_source.preimage α.continuous).mem_nhds (by rwa [Set.mem_preimage, α.source])
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ hδ')
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  -- the times `i / (n + 1)`
  let t : ℕ → unitInterval := fun i => Set.projIcc 0 1 zero_le_one (i / ((n : ℝ) + 1))
  have ht : ∀ i ≤ n + 1, (t i : ℝ) = i / ((n : ℝ) + 1) := fun i hi => by
    have h1 : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one hn0).2 h1⟩)
  have hdist : ∀ i ≤ n, ∀ s ∈ Set.Icc (t i) (t (i + 1)), dist s (t i) < min δ δ' := by
    intro i hi s hs
    have h1 : (t i : ℝ) ≤ s := hs.1
    have h2 : (s : ℝ) ≤ t (i + 1) := hs.2
    rw [ht i (by lia)] at h1
    rw [ht (i + 1) (by lia)] at h2
    refine lt_of_le_of_lt ?_ hn
    rw [Subtype.dist_eq, Real.dist_eq, ht i (by lia), abs_of_nonneg (by linarith)]
    push_cast at h2
    rw [add_div] at h2
    linarith
  choose ψ hψ using fun i : ℕ => hcov (t i) trivial
  let φ : ℕ → OpenPartialHomeomorph X UpperHalfSpace := fun i => if i = 0 then φ₀ else (ψ i).1
  have hφ : ∀ i, φ i ∈ H.atlas := fun i => by
    by_cases h : i = 0
    · simpa [φ, h] using hφ₀
    · simp [φ, h]
  have hsource : ∀ i ≤ n, ∀ s ∈ Set.Icc (t i) (t (i + 1)), α s ∈ (φ i).source := by
    intro i hi s hs
    by_cases h : i = 0
    · subst h
      have h1 : t 0 = 0 := Subtype.ext (by simp [ht 0 (by lia)])
      exact hsub (Metric.mem_ball.2 (h1 ▸ (hdist 0 hi s hs).trans_le (min_le_right _ _)))
    · have := hψ i (Metric.mem_ball.2 ((hdist i hi s hs).trans_le (min_le_left _ _)))
      simpa [φ, h] using this
  have hlt : ∀ i ≤ n, t i < t (i + 1) := fun i hi => by
    rw [← Subtype.coe_lt_coe, ht i (by lia), ht (i + 1) (by lia)]
    push_cast
    gcongr
    linarith
  have hex : ∀ i, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, i < n →
      ∀ᶠ z in 𝓝 (α (t (i + 1))), φ i z = g (φ (i + 1) z) := fun i => by
    by_cases hi : i < n
    · obtain ⟨g, hg⟩ := H.compatible _ (hφ (i + 1)) _ (hφ i) (α (t (i + 1)))
        ⟨hsource (i + 1) hi _ ⟨le_rfl, (hlt (i + 1) hi).le⟩,
          hsource i hi.le _ ⟨(hlt i hi.le).le, le_rfl⟩⟩
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose g hg using hex
  exact ⟨n, {
    time := t
    time_zero := Subtype.ext (by simp [ht 0 (by lia)])
    time_last := Subtype.ext (by
      rw [ht (n + 1) le_rfl]
      push_cast
      exact div_self hn0.ne')
    time_lt := hlt
    chart := φ
    chart_mem := fun i _ => hφ i
    mem_source := hsource
    transition := g
    chart_eq := hg }, by simp [φ]⟩

end ChartChain

section Developing

variable {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- If a developing map is a chart followed by an isometry near one point of a connected set over
the domain of the chart, then it is this chart followed by this isometry near every point of it. -/
theorem dev_eventuallyEq_of_preconnectedSpace {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (P : DevelopingPair e) {φ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ P.atlas)
    {a : T → E} (ha : Continuous a) (hs : ∀ s, e.symm (Quotient.mk _ (a s)) ∈ φ.source)
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace} {s₀ : T}
    (h₀ : ∀ᶠ q in 𝓝 (a s₀), P.dev q = k (φ (e.symm (Quotient.mk _ q)))) (s : T) :
    ∀ᶠ q in 𝓝 (a s), P.dev q = k (φ (e.symm (Quotient.mk _ q))) := by
  have huniq : ∀ (g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : E),
      (∀ᶠ q in 𝓝 p, P.dev q = g (φ (e.symm (Quotient.mk _ q)))) →
      (∀ᶠ q in 𝓝 p, P.dev q = g' (φ (e.symm (Quotient.mk _ q)))) → g = g' := by
    intro g g' p h h'
    refine (mul_inv_eq_one.1 (eq_of_eventually_apply_dev_eq (k' := 1) (p := p)
      P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph P.exists_mem_atlas
      P.dev_eventuallyEq ?_)).symm
    filter_upwards [h, h'] with q hq hq'
    rw [IsometryEquiv.mul_apply, hq, IsometryEquiv.inv_apply_self, ← hq', hq]
    rfl
  choose g hg using fun s => P.dev_eventuallyEq φ hφ (a s) (hs s)
  have hconst : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun s => ?_
    filter_upwards [ha.continuousAt.eventually (eventually_eventually_nhds.2 (hg s))] with s' hs'
    exact huniq _ _ _ (hg s') hs'
  have : g s = k := by
    rw [hconst.apply_eq_of_preconnectedSpace s s₀]
    exact huniq _ _ _ (hg s₀) h₀
  exact this ▸ hg s

/-- If a developing map is the first chart at the start of a path of the universal cover, then it
is the analytic continuation of this chart at the end of the path. -/
theorem ChartChain.dev_eventuallyEq (P : DevelopingPair e)
    (C : ChartChain P.toHyperbolicStructure α n) {a : unitInterval → E} (ha : Continuous a)
    (hα : ∀ s, e.symm (Quotient.mk _ (a s)) = α s)
    (h₀ : ∀ᶠ q in 𝓝 (a 0), P.dev q = C.chart 0 (e.symm (Quotient.mk _ q))) :
    ∀ᶠ q in 𝓝 (a 1), P.dev q = C.continuation (e.symm (Quotient.mk _ q)) := by
  -- it suffices to continue each chart from the start of its part of the path
  have hpart : ∀ i ≤ n, ∀ k : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∀ᶠ q in 𝓝 (a (C.time i)), P.dev q = k (C.chart i (e.symm (Quotient.mk _ q)))) →
      ∀ᶠ q in 𝓝 (a (C.time (i + 1))), P.dev q = k (C.chart i (e.symm (Quotient.mk _ q))) := by
    intro i hi k hk
    have : PreconnectedSpace (Set.Icc (C.time i) (C.time (i + 1))) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    exact dev_eventuallyEq_of_preconnectedSpace P (C.chart_mem i hi)
      (T := Set.Icc (C.time i) (C.time (i + 1))) (a := fun s => a s)
      (ha.comp continuous_subtype_val)
      (fun s => by rw [hα]; exact C.mem_source i hi s s.2)
      (s₀ := ⟨C.time i, le_rfl, (C.time_lt i hi).le⟩) hk
      ⟨C.time (i + 1), (C.time_lt i hi).le, le_rfl⟩
  have key : ∀ i ≤ n, ∀ᶠ q in 𝓝 (a (C.time i)),
      P.dev q = C.transitionProd i (C.chart i (e.symm (Quotient.mk _ q))) := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa [C.time_zero, ChartChain.transitionProd] using h₀
    | succ i ih =>
      intro h
      have hπ : Tendsto (fun q => e.symm (Quotient.mk _ q)) (𝓝 (a (C.time (i + 1))))
          (𝓝 (α (C.time (i + 1)))) :=
        hα (C.time (i + 1)) ▸ P.isQuotientCoveringMap_proj.continuous.continuousAt
      filter_upwards [hpart i (by lia) _ (ih (by lia)), hπ.eventually (C.chart_eq i (by lia))]
        with q hq hq'
      rw [hq, hq', C.transitionProd_succ, IsometryEquiv.mul_apply]
  have := hpart n le_rfl _ (key n le_rfl)
  rwa [C.time_last] at this

/-- For every chart `φ₀` and every point `p₀` of the universal cover over its domain there is a
developing map that is `φ₀` near `p₀`. -/
theorem exists_developingPair_eventuallyEq (H : HyperbolicStructure X)
    (hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ) [SimplyConnectedSpace E]
    {p₀ : E} {φ₀ : OpenPartialHomeomorph X UpperHalfSpace} (hφ₀ : φ₀ ∈ H.atlas)
    (hp₀ : e.symm (Quotient.mk _ p₀) ∈ φ₀.source) :
    ∃ P : DevelopingPair e, P.toHyperbolicStructure = H ∧
      ∀ᶠ q in 𝓝 p₀, P.dev q = φ₀ (e.symm (Quotient.mk _ q)) := by
  have hπ := hΓ.homeomorph_comp e.symm
  obtain ⟨dev, hdev⟩ := exists_dev_of_isLocalHomeomorph hπ.isCoveringMap.isLocalHomeomorph
    H.atlas H.exists_mem_atlas H.compatible
  obtain ⟨g, hg⟩ := hdev φ₀ hφ₀ p₀ hp₀
  have hdev' : ∀ φ ∈ H.atlas, ∀ p : E, e.symm (Quotient.mk _ p) ∈ φ.source →
      ∃ k : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ᶠ q in 𝓝 p, g⁻¹ (dev q) = k (φ (e.symm (Quotient.mk _ q))) := fun φ hφ p hp => by
    obtain ⟨k, hk⟩ := hdev φ hφ p hp
    exact ⟨g⁻¹ * k, hk.mono fun q hq => congrArg _ hq⟩
  obtain ⟨hol, hhol⟩ := exists_hol_of_dev hπ H.exists_mem_atlas hdev'
  exact ⟨{ toHyperbolicStructure := H
           isQuotientCoveringMap := hΓ
           simplyConnectedSpace := inferInstance
           dev := fun q => g⁻¹ (dev q)
           hol := hol
           dev_eventuallyEq := hdev'
           dev_apply := hhol }, rfl, hg.mono fun q hq => by
    change g⁻¹ (dev q) = _
    rw [hq, IsometryEquiv.inv_apply_self]
    rfl⟩

/-- **The developing map.** Let the chart `φ₀` of the hyperbolic structure `H` be defined at the
base point, the image of the point `p₀` of the universal cover. A map `D` on the universal cover is
the developing map of a developing pair with structure `H` and equal to `φ₀` near `p₀` exactly when,
for every path from `p₀` to a point `p` and all charts along the image of the path that begin with
`φ₀`, its value at `p` is that of the analytic continuation `γ₀ γ₁ ⋯ γₙ₋₁ ∘ φₙ`. -/
theorem exists_developingPair_dev_eq_iff (H : HyperbolicStructure X)
    (hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ E)) Γ) [SimplyConnectedSpace E]
    {p₀ : E} {φ₀ : OpenPartialHomeomorph X UpperHalfSpace} (hφ₀ : φ₀ ∈ H.atlas)
    (hp₀ : e.symm (Quotient.mk _ p₀) ∈ φ₀.source) (D : E → UpperHalfSpace) :
    (∃ P : DevelopingPair e, P.toHyperbolicStructure = H ∧ P.dev = D ∧
      ∀ᶠ q in 𝓝 p₀, D q = φ₀ (e.symm (Quotient.mk _ q))) ↔
    ∀ (p : E) (a : Path p₀ p) (n : ℕ)
      (C : ChartChain H (a.map (hΓ.homeomorph_comp e.symm).continuous) n), C.chart 0 = φ₀ →
        D p = C.continuation (e.symm (Quotient.mk _ p)) := by
  have hval : ∀ P : DevelopingPair e, P.toHyperbolicStructure = H →
      (∀ᶠ q in 𝓝 p₀, P.dev q = φ₀ (e.symm (Quotient.mk _ q))) → ∀ (p : E) (a : Path p₀ p) (n : ℕ)
      (C : ChartChain H (a.map (hΓ.homeomorph_comp e.symm).continuous) n), C.chart 0 = φ₀ →
        P.dev p = C.continuation (e.symm (Quotient.mk _ p)) := by
    rintro P rfl h p a n C rfl
    have := (C.dev_eventuallyEq P a.continuous (fun s => rfl) (by rwa [a.source])).self_of_nhds
    rwa [a.target] at this
  constructor
  · rintro ⟨P, hP, rfl, h⟩
    exact hval P hP h
  · intro hD
    obtain ⟨P, hP, h⟩ := exists_developingPair_eventuallyEq (e := e) H hΓ hφ₀ hp₀
    have hPD : P.dev = D := funext fun p => by
      obtain ⟨a⟩ := PathConnectedSpace.joined p₀ p
      obtain ⟨n, C, hC⟩ := ChartChain.exists_chart_zero_eq H
        (a.map (hΓ.homeomorph_comp e.symm).continuous) hφ₀ hp₀
      rw [hval P hP h p a n C hC, hD p a n C hC]
    exact ⟨P, hP, hPD, hPD ▸ h⟩

end Developing

section Holonomy

/-- The isometry `g` is the holonomy of the loop `α` for the chart `φ₀` of the hyperbolic structure
`H` at its base point: charts along `α` continue `φ₀` to `g ∘ φ₀`. -/
def IsLoopHolonomy (H : HyperbolicStructure X) (φ₀ : OpenPartialHomeomorph X UpperHalfSpace)
    (α : Path x x) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Prop :=
  ∃ (n : ℕ) (C : ChartChain H α n), C.chart 0 = φ₀ ∧ ∀ᶠ z in 𝓝 x, C.continuation z = g (φ₀ z)

variable {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {p₀ : E}
  {φ₀ : OpenPartialHomeomorph X UpperHalfSpace}

/-- The holonomy of a loop that lifts to a path from `p₀` to `γ • p₀` is the holonomy of the
covering transformation `γ`, for the developing map that is `φ₀` near `p₀`. -/
theorem isLoopHolonomy_iff (P : DevelopingPair e) (hφ₀ : φ₀ ∈ P.atlas)
    (hp₀ : e.symm (Quotient.mk _ p₀) ∈ φ₀.source)
    (h₀ : ∀ᶠ q in 𝓝 p₀, P.dev q = φ₀ (e.symm (Quotient.mk _ q)))
    {α : Path (e.symm (Quotient.mk _ p₀)) (e.symm (Quotient.mk _ p₀))} {γ : Γ}
    (a : Path p₀ (γ • p₀)) (hα : ∀ s, e.symm (Quotient.mk _ (a s)) = α s)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    IsLoopHolonomy P.toHyperbolicStructure φ₀ α g ↔ P.hol γ = g := by
  have hπ := P.isQuotientCoveringMap_proj
  have hcont : ∀ (n : ℕ) (C : ChartChain P.toHyperbolicStructure α n), C.chart 0 = φ₀ →
      ∀ᶠ z in 𝓝 (e.symm (Quotient.mk _ p₀)), C.continuation z = P.hol γ (φ₀ z) := by
    rintro n C rfl
    have h₁ := C.dev_eventuallyEq P a.continuous hα (by rwa [a.source])
    rw [a.target] at h₁
    refine eventually_nhds_of_isOpenMap hπ.isCoveringMap.isLocalHomeomorph.isOpenMap ?_
    filter_upwards [h₀, (hπ.continuous_const_smul γ).continuousAt.eventually h₁] with q hq hq'
    rw [← hq, ← P.dev_apply, hq', hπ.map_smul]
  constructor
  · rintro ⟨n, C, hC, h⟩
    refine eq_of_eventually_apply_dev_eq hπ.isCoveringMap.isLocalHomeomorph P.exists_mem_atlas
      P.dev_eventuallyEq (p := p₀) ?_
    filter_upwards [h₀, hπ.continuous.continuousAt.eventually ((hcont n C hC).and h)] with q hq hq'
    rw [hq, ← hq'.1, hq'.2]
  · rintro rfl
    obtain ⟨n, C, hC⟩ := ChartChain.exists_chart_zero_eq P.toHyperbolicStructure α hφ₀ hp₀
    exact ⟨n, C, hC, hcont n C hC⟩

/-- **The holonomy group.** For the developing map that is the chart `φ₀` near the point `p₀` of the
universal cover, the holonomy group consists of the holonomies of the loops at the image of `p₀`,
the isometries `g` such that `φ₀` continues along a loop to `g ∘ φ₀`. -/
theorem hasHolonomyGroup_iff (P : DevelopingPair e) (hφ₀ : φ₀ ∈ P.atlas)
    (hp₀ : e.symm (Quotient.mk _ p₀) ∈ φ₀.source)
    (h₀ : ∀ᶠ q in 𝓝 p₀, P.dev q = φ₀ (e.symm (Quotient.mk _ q)))
    (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    P.HasHolonomyGroup G ↔ ∀ g, g ∈ G ↔
      ∃ α : Path (e.symm (Quotient.mk _ p₀)) (e.symm (Quotient.mk _ p₀)),
        IsLoopHolonomy P.toHyperbolicStructure φ₀ α g := by
  have hπ := P.isQuotientCoveringMap_proj
  have := P.simplyConnectedSpace
  have hrange : ∀ g, g ∈ P.hol.range ↔
      ∃ α : Path (e.symm (Quotient.mk _ p₀)) (e.symm (Quotient.mk _ p₀)),
        IsLoopHolonomy P.toHyperbolicStructure φ₀ α g := by
    intro g
    constructor
    · rintro ⟨γ, rfl⟩
      obtain ⟨a⟩ := PathConnectedSpace.joined p₀ (γ • p₀)
      exact ⟨(a.map hπ.continuous).cast rfl (hπ.map_smul γ).symm,
        (isLoopHolonomy_iff P hφ₀ hp₀ h₀ a fun s => rfl).2 rfl⟩
    · rintro ⟨α, hα⟩
      let a := hπ.isCoveringMap.liftPath α p₀ α.source
      have ha : ∀ s, e.symm (Quotient.mk _ (a s)) = α s :=
        congrFun (hπ.isCoveringMap.liftPath_lifts α p₀ α.source)
      obtain ⟨γ, hγ⟩ := hπ.apply_eq_iff_mem_orbit.1 ((ha 1).trans α.target)
      exact ⟨γ, (isLoopHolonomy_iff P hφ₀ hp₀ h₀
        ⟨a, hπ.isCoveringMap.liftPath_zero α p₀ α.source, hγ.symm⟩ ha).1 hα⟩
  rw [DevelopingPair.HasHolonomyGroup, SetLike.ext_iff]
  exact forall_congr' fun g => by rw [hrange]; exact iff_comm

end Holonomy

end Checks.AnalyticContinuation
