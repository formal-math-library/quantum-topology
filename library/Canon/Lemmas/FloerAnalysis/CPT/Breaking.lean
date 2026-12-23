/-
Breaking of a sequence of paths of bounded energy into a chain of limit paths.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Breaking into chains

A strip `u : [0, 1] × ℝ → X` is a path `t ↦ u(·, t)` in a metric space of arcs.  Let a sequence of
continuous paths have energy bounded by `A`, and suppose that every sequence of translates of
them has a locally uniformly convergent subsequence whose limit lies in a family `N` of paths,
each of which tends to points of a finite set `G` at both ends, is constant when it stays near
one point of `G`, and has energy at least a quantum when it is not constant.  Then a subsequence
breaks into a chain: there are finitely many translations, further and further apart, whose
limits are non-constant members of `N` joining consecutive points of `G`, and away from the
translations the paths are uniformly near these points.

This is the combinatorial part of Gromov-Floer compactness; it is used for strips, with `G` the
constant arcs at the generators.

## Main results

* `FloerAnalysis.exists_quantum`: compactness gives the energy quantum.
* `FloerAnalysis.exists_separation`: a radius that separates a finite set.
* `FloerAnalysis.LimitFamily.exists_chain`: breaking of a subsequence into a chain.
* `FloerAnalysis.IsChain.le_energy`: the members of a chain share the energy.
* `FloerAnalysis.IsChain.tendstoUniformly_of_one`: a chain of one member is uniform convergence
  of translates.
-/

open Filter Set Topology

namespace FloerAnalysis

variable {P : Type*} [MetricSpace P]

/-- The paths `γ n`, of energy `E n a b` on the interval `[a, b]`, have translates converging to
members of the family `N`, whose energy is `F`, with ends in the finite set `G` whose points are
more than `2 ρ` apart; members of `N` that stay `ρ`-near a point of `G` are constant there. -/
structure LimitFamily (γ : ℕ → ℝ → P) (E : ℕ → ℝ → ℝ → ℝ) (N : Set (ℝ → P))
    (F : (ℝ → P) → ℝ → ℝ → ℝ) (G : Set P) (A ρ : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- The set of possible ends is finite. -/
  finite : G.Finite
  /-- The possible ends are more than twice the radius apart. -/
  separated : ∀ g ∈ G, ∀ g' ∈ G, dist g g' ≤ 2 * ρ → g = g'
  /-- The paths are continuous. -/
  continuous : ∀ n, Continuous (γ n)
  /-- At the negative end the paths tend to possible ends. -/
  tendsto_atBot : ∀ n, ∃ g ∈ G, Tendsto (γ n) atBot (𝓝 g)
  /-- The energy is not negative. -/
  energy_nonneg : ∀ n a b, a ≤ b → 0 ≤ E n a b
  /-- The energy is additive. -/
  energy_add : ∀ n a b c, a ≤ b → b ≤ c → E n a b + E n b c = E n a c
  /-- The energy is bounded. -/
  energy_le : ∀ n a b, a ≤ b → E n a b ≤ A
  /-- Translates subconverge locally uniformly to members of the family, and the energy of the
  limit on an interval is not above the limit of the energies. -/
  compact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (ψ : ℕ → ℕ) (v : ℝ → P),
    StrictMono ψ ∧ v ∈ N ∧
    TendstoLocallyUniformly (fun k t => γ (φ (ψ k)) (τ (ψ k) + t)) v atTop ∧
    ∀ a b c, a ≤ b → c < F v a b →
      ∀ᶠ k in atTop, c < E (φ (ψ k)) (τ (ψ k) + a) (τ (ψ k) + b)
  /-- The members of the family have both ends in `G`. -/
  ends : ∀ v ∈ N, ∃ g ∈ G, ∃ g' ∈ G, Tendsto v atBot (𝓝 g) ∧ Tendsto v atTop (𝓝 g')
  /-- A member that stays near a point of `G` is constant. -/
  trapped : ∀ v ∈ N, ∀ g ∈ G, (∀ t, dist (v t) g ≤ ρ) → ∀ t, v t = g

/-- The sequence `γ` of paths breaks into the chain `v 0, …, v (m - 1)` through the points
`g 0, …, g m` along the translations `τ 0, …, τ (m - 1)`. -/
structure IsChain (γ : ℕ → ℝ → P) (E : ℕ → ℝ → ℝ → ℝ) (N : Set (ℝ → P))
    (F : (ℝ → P) → ℝ → ℝ → ℝ) (m : ℕ) (g : ℕ → P) (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → P) : Prop where
  /-- Consecutive translations move apart. -/
  gap : ∀ i, i + 1 < m → Tendsto (fun n => τ (i + 1) n - τ i n) atTop atTop
  /-- The translates converge. -/
  tendsto : ∀ i < m, TendstoLocallyUniformly (fun n t => γ n (τ i n + t)) (v i) atTop
  /-- The limits belong to the family. -/
  mem : ∀ i < m, v i ∈ N
  /-- A limit starts at its point. -/
  tendsto_atBot : ∀ i < m, Tendsto (v i) atBot (𝓝 (g i))
  /-- A limit ends at the next point. -/
  tendsto_atTop : ∀ i < m, Tendsto (v i) atTop (𝓝 (g (i + 1)))
  /-- The limits are not constant. -/
  ne_const : ∀ i < m, ∃ t, v i t ≠ g i
  /-- Energy is lower semicontinuous along the translates. -/
  energy_lt : ∀ i < m, ∀ a b c, a ≤ b → c < F (v i) a b →
    ∀ᶠ n in atTop, c < E n (τ i n + a) (τ i n + b)
  /-- Away from the translations, and before the last, the paths are near the points. -/
  near : ∀ j < m, ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ t,
    (∀ i < j, τ i n + R ≤ t) → t ≤ τ j n - R → dist (γ n t) (g j) ≤ ε

namespace IsChain

variable {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
  {F : (ℝ → P) → ℝ → ℝ → ℝ} {m : ℕ} {g : ℕ → P} {τ : ℕ → ℕ → ℝ} {v : ℕ → ℝ → P}

/-- Two translations of a chain are eventually in order, with any given distance between them. -/
theorem eventually_add_le (h : IsChain γ E N F m g τ v) {i j : ℕ} (hij : i < j) (hj : j < m)
    (R : ℝ) : ∀ᶠ n in atTop, τ i n + R ≤ τ j n := by
  induction j, hij using Nat.le_induction generalizing R with
  | base => filter_upwards [(h.gap i hj).eventually_ge_atTop R] with n hn; linarith
  | succ j _ ih =>
    filter_upwards [ih (by omega) R, (h.gap j hj).eventually_ge_atTop 0] with n hn hn'
    linarith

/-- A subsequence of a chain is a chain. -/
theorem comp (h : IsChain γ E N F m g τ v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsChain (γ ∘ φ) (E ∘ φ) N F m g (fun i => τ i ∘ φ) v where
  gap i hi := (h.gap i hi).comp hφ.tendsto_atTop
  tendsto i hi := fun U hU x => by
    obtain ⟨s, hs, hev⟩ := h.tendsto i hi U hU x
    exact ⟨s, hs, hφ.tendsto_atTop.eventually hev⟩
  mem := h.mem
  tendsto_atBot := h.tendsto_atBot
  tendsto_atTop := h.tendsto_atTop
  ne_const := h.ne_const
  energy_lt i hi a b c hab hc := hφ.tendsto_atTop.eventually (h.energy_lt i hi a b c hab hc)
  near j hj ε hε := let ⟨R, hR⟩ := h.near j hj ε hε; ⟨R, hφ.tendsto_atTop.eventually hR⟩

/-- On a bounded window around a translation the paths are uniformly near the limit. -/
theorem eventually_dist_le (h : IsChain γ E N F m g τ v) {i : ℕ} (hi : i < m) (a b : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, dist (γ n (τ i n + t)) (v i t) ≤ ε := by
  have := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
    ((h.tendsto i hi).tendstoLocallyUniformlyOn (s := Icc a b))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 this ε hε] with n hn t ht
  rw [dist_comm]; exact (hn t ht).le

/-- After the last translation, in bounded windows far enough from it, the paths are near the
last point. -/
theorem eventually_dist_last_le (h : IsChain γ E N F (m + 1) g τ v) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, ∀ R, ∀ᶠ n in atTop, ∀ t,
      τ m n + R₀ ≤ t → t ≤ τ m n + R → dist (γ n t) (g (m + 1)) ≤ ε := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (h.tendsto_atTop m (Nat.lt_succ_self m))) (ε / 2) (half_pos hε))
  refine ⟨R₀, fun R => ?_⟩
  filter_upwards [h.eventually_dist_le (Nat.lt_succ_self m) R₀ R (half_pos hε)] with n hn t h1 h2
  have h3 := hn (t - τ m n) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at h3
  have h4 := hR₀ (t - τ m n) (by linarith)
  linarith [dist_triangle (γ n t) (v m (t - τ m n)) (g (m + 1))]

end IsChain

namespace LimitFamily

variable {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
  {F : (ℝ → P) → ℝ → ℝ → ℝ} {G : Set P} {A ρ : ℝ}

/-- A subsequence has the same limit family. -/
theorem comp (h : LimitFamily γ E N F G A ρ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LimitFamily (γ ∘ φ) (E ∘ φ) N F G A ρ where
  radius_pos := h.radius_pos
  finite := h.finite
  separated := h.separated
  continuous n := h.continuous (φ n)
  tendsto_atBot n := h.tendsto_atBot (φ n)
  energy_nonneg n := h.energy_nonneg (φ n)
  energy_add n := h.energy_add (φ n)
  energy_le n := h.energy_le (φ n)
  compact χ τ hχ := h.compact (φ ∘ χ) τ (hφ.comp hχ)
  ends := h.ends
  trapped := h.trapped

/-- Paths that are `ρ`-near a point of `G` on given sets are uniformly as near as one wants at the
times that are far inside these sets. -/
theorem exists_radius_near (h : LimitFamily γ E N F G A ρ) {g : P} (hg : g ∈ G)
    (S : ℕ → Set ℝ) (hS : ∀ᶠ n in atTop, ∀ t ∈ S n, dist (γ n t) g ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ n in atTop, ∀ t, Icc (t - R) (t + R) ⊆ S n → dist (γ n t) g ≤ ε := by
  by_contra hne
  push Not at hne
  have hf : ∀ k : ℕ, ∃ᶠ n in atTop,
      ∃ t : ℝ, Icc (t - (k : ℝ)) (t + k) ⊆ S n ∧ ε < dist (γ n t) g := fun k => hne k
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_frequently hf
  choose s hsS hsd using hφ'
  obtain ⟨ψ, v, hψ, hv, hconv, -⟩ := h.compact φ s hφ
  have hball : ∀ t, dist (v t) g ≤ ρ := fun t => by
    refine le_of_tendsto ((hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).dist
      tendsto_const_nhds) ?_
    filter_upwards [hψ.tendsto_atTop.eventually ((tendsto_natCast_atTop_atTop
      (R := ℝ)).eventually_ge_atTop |t|), (hφ.comp hψ).tendsto_atTop.eventually hS] with k hk hk'
    exact hk' _ (hsS _ ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
  have h0 : ε ≤ dist (v 0) g := by
    refine ge_of_tendsto ((hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0 : ℝ))).dist
      tendsto_const_nhds) (Eventually.of_forall fun k => ?_)
    simpa using (hsd (ψ k)).le
  rw [h.trapped v hv g hg hball 0, dist_self] at h0
  linarith

/-- The first time after `a` at which a continuous path reaches distance `ρ` from a point. -/
theorem exists_first_exit {f : ℝ → P} (hf : Continuous f) {g : P} {ρ a b : ℝ} (hab : a ≤ b)
    (ha : dist (f a) g < ρ) (hb : ρ ≤ dist (f b) g) :
    ∃ t, a < t ∧ t ≤ b ∧ dist (f t) g = ρ ∧ ∀ t' ∈ Ico a t, dist (f t') g < ρ := by
  set T := {t | t ∈ Icc a b ∧ ρ ≤ dist (f t) g} with hT
  have hcl : IsClosed T :=
    isClosed_Icc.inter (isClosed_le continuous_const (hf.dist continuous_const))
  have hbd : BddBelow T := ⟨a, fun t ht => ht.1.1⟩
  have hmem : sInf T ∈ T := hcl.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hb⟩ hbd
  have hlt : ∀ t' ∈ Ico a (sInf T), dist (f t') g < ρ := fun t' ht' => lt_of_not_ge fun hle =>
    ht'.2.not_ge (csInf_le hbd ⟨⟨ht'.1, ht'.2.le.trans hmem.1.2⟩, hle⟩)
  have hne : a < sInf T := lt_of_le_of_ne hmem.1.1 fun he => by
    rw [he] at ha; exact absurd hmem.2 (not_le.2 ha)
  refine ⟨sInf T, hne, hmem.1.2, le_antisymm ?_ hmem.2, hlt⟩
  have : sInf T ∈ closure (Ico a (sInf T)) := by
    rw [closure_Ico hne.ne]; exact right_mem_Icc.2 hne.le
  exact le_on_closure (fun t ht => (hlt t ht).le) (hf.dist continuous_const).continuousOn
    continuousOn_const this

/-- One step of the breaking: on upward closed sets of times that start near a point of `G`,
either the paths stay near this point, or a subsequence of translates converges to a
non-constant member of the family that starts there, the paths being near the point until then. -/
theorem exists_next (h : LimitFamily γ E N F G A ρ) {g : P} (hg : g ∈ G) (L : ℕ → Set ℝ)
    (hup : ∀ n, IsUpperSet (L n))
    (hL : ∀ R, ∀ᶠ n in atTop, ∃ a, a - R ∈ L n ∧ ∀ t ∈ L n, t ≤ a → dist (γ n t) g < ρ) :
    (∀ᶠ n in atTop, ∀ t ∈ L n, dist (γ n t) g < ρ) ∨
    ∃ (φ : ℕ → ℕ) (s : ℕ → ℝ) (v : ℝ → P) (g' : P), StrictMono φ ∧ g' ∈ G ∧ v ∈ N ∧
      TendstoLocallyUniformly (fun k t => γ (φ k) (s k + t)) v atTop ∧
      (∀ a b c, a ≤ b → c < F v a b → ∀ᶠ k in atTop, c < E (φ k) (s k + a) (s k + b)) ∧
      Tendsto v atBot (𝓝 g) ∧ Tendsto v atTop (𝓝 g') ∧ (∃ t, v t ≠ g) ∧
      (∀ R, ∀ᶠ k in atTop, s k - R ∈ L (φ k)) ∧
      ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ t,
        t - R ∈ L (φ k) → t ≤ s k - R → dist (γ (φ k) t) g ≤ ε := by
  by_cases hstay : ∀ᶠ n in atTop, ∀ t ∈ L n, dist (γ n t) g < ρ
  · exact Or.inl hstay
  refine Or.inr ?_
  simp only [not_eventually, not_forall, not_lt] at hstay
  have hexit : ∃ᶠ n in atTop, ∃ s, s ∈ L n ∧ dist (γ n s) g = ρ ∧
      ∀ t ∈ L n, t < s → dist (γ n t) g < ρ := by
    refine (hstay.and_eventually (hL 0)).mono ?_
    rintro n ⟨⟨b, hb, hbρ⟩, a, ha, hat⟩
    rw [sub_zero] at ha
    have hab : a ≤ b := le_of_not_ge fun hba => absurd hbρ (not_le.2 (hat b hb hba))
    obtain ⟨s, has, -, hs, hlt⟩ :=
      exists_first_exit (h.continuous n) hab (hat a ha le_rfl) hbρ
    exact ⟨s, hup n has.le ha, hs, fun t ht hts =>
      (le_total t a).elim (hat t ht) fun hat' => hlt t ⟨hat', hts⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hexit
  choose s hsL hsρ hslt using hφ'
  obtain ⟨ψ, v, hψ, hv, hconv, hlsc⟩ := h.compact φ s hφ
  have hgap : ∀ R, ∀ᶠ k in atTop, s (ψ k) - R ∈ L (φ (ψ k)) := fun R => by
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hL R)] with k hk
    obtain ⟨a, ha, hat⟩ := hk
    refine hup _ ?_ ha
    have : a ≤ s (ψ k) := le_of_not_ge fun hle =>
      (hsρ (ψ k)).not_lt (hat _ (hsL (ψ k)) hle)
    linarith
  have hpt := fun t : ℝ => ((hconv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at
    (mem_univ t)).dist (tendsto_const_nhds (x := g))
  have h0 : dist (v 0) g = ρ := tendsto_nhds_unique (hpt 0)
    ((tendsto_const_nhds (x := ρ)).congr fun k => by simp [hsρ (ψ k)])
  have hneg : ∀ t ≤ (0 : ℝ), dist (v t) g ≤ ρ := fun t ht => le_of_tendsto (hpt t) <| by
    filter_upwards [hgap (-t)] with k hk
    rcases ht.lt_or_eq with ht' | rfl
    · exact (hslt _ _ (by simpa using hk) (by linarith)).le
    · simpa using (hsρ (ψ k)).le
  obtain ⟨g₁, hg₁, g', hg', hbot, htop⟩ := h.ends v hv
  have hg₁g : g₁ = g := h.separated g₁ hg₁ g hg <| by
    have : dist g₁ g ≤ ρ := le_of_tendsto (hbot.dist tendsto_const_nhds)
      ((eventually_le_atBot 0).mono fun t ht => hneg t ht)
    linarith [h.radius_pos]
  subst hg₁g
  refine ⟨φ ∘ ψ, s ∘ ψ, v, g', hφ.comp hψ, hg', hv, hconv, hlsc, hbot, htop,
    ⟨0, fun hh => ?_⟩, hgap, fun ε hε => ?_⟩
  · rw [hh, dist_self] at h0; exact h.radius_pos.ne h0
  · obtain ⟨R, hR⟩ := (h.comp (hφ.comp hψ)).exists_radius_near hg₁
      (fun k => L (φ (ψ k)) ∩ Iic (s (ψ k)))
      (Eventually.of_forall fun k t ht => (ht.2.lt_or_eq).elim
        (fun hlt => (hslt _ t ht.1 hlt).le) fun he => by subst he; exact (hsρ (ψ k)).le) hε
    refine ⟨R, hR.mono fun k hk t ht ht' => hk t fun r hr => ⟨hup _ hr.1 ht, ?_⟩⟩
    exact hr.2.trans (show t + R ≤ s (ψ k) by simp only [Function.comp_apply] at ht'; linarith)

end LimitFamily

/-- The windows of a chain share the energy: if every member of a chain of length `m` has energy
above `ħ` on some interval, then `m ħ ≤ A`. -/
theorem IsChain.le_energy {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
    {F : (ℝ → P) → ℝ → ℝ → ℝ} {G : Set P} {A ρ ħ : ℝ} (h : LimitFamily γ E N F G A ρ) {m : ℕ}
    {g : ℕ → P} {τ : ℕ → ℕ → ℝ} {v : ℕ → ℝ → P} (hc : IsChain γ E N F m g τ v)
    (hq : ∀ i < m, ∃ a b, a ≤ b ∧ ħ < F (v i) a b) : (m : ℝ) * ħ ≤ A := by
  choose! a b hab hħ using hq
  obtain rfl | ⟨m, rfl⟩ : m = 0 ∨ ∃ k, m = k + 1 :=
    m.eq_zero_or_pos.imp_right fun hm => ⟨m - 1, by omega⟩
  · simpa using (h.energy_nonneg 0 0 0 le_rfl).trans (h.energy_le 0 0 0 le_rfl)
  -- a common window contains all the given intervals
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ i ≤ m, -R ≤ a i ∧ b i ≤ R := by
    refine ⟨∑ i ∈ Finset.range (m + 1), (|a i| + |b i|),
      Finset.sum_nonneg fun i _ => by positivity, fun i hi => ?_⟩
    have := Finset.single_le_sum (f := fun i => |a i| + |b i|)
      (fun j _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    constructor <;> linarith [abs_nonneg (a i), abs_nonneg (b i), neg_abs_le (a i),
      le_abs_self (b i)]
  have hwin : ∀ᶠ n in atTop, ∀ i ∈ Iic m, ħ < E n (τ i n + a i) (τ i n + b i) :=
    (Set.finite_Iic m).eventually_all.2 fun i hi =>
      hc.energy_lt i (Nat.lt_succ_of_le hi) _ _ _ (hab i (Nat.lt_succ_of_le hi))
        (hħ i (Nat.lt_succ_of_le hi))
  have hord : ∀ᶠ n in atTop, ∀ i ∈ Iio m, τ i n + 2 * R ≤ τ (i + 1) n :=
    (Set.finite_Iio m).eventually_all.2 fun i hi => hc.eventually_add_le (Nat.lt_succ_self i)
      (Nat.succ_lt_succ hi) _
  obtain ⟨n, hn, hn'⟩ := (hwin.and hord).exists
  have key : ∀ i ≤ m, ħ ≤ E n (τ i n - R) (τ i n + R) := fun i hi => by
    obtain ⟨h1, h2⟩ := hR i hi
    have h3 := hab i (Nat.lt_succ_of_le hi)
    have h4 := h.energy_add n (τ i n - R) (τ i n + a i) (τ i n + b i) (by linarith) (by linarith)
    have h5 := h.energy_add n (τ i n - R) (τ i n + b i) (τ i n + R) (by linarith) (by linarith)
    have h6 := h.energy_nonneg n (τ i n - R) (τ i n + a i) (by linarith)
    have h7 := h.energy_nonneg n (τ i n + b i) (τ i n + R) (by linarith)
    have h8 := hn i hi
    linarith
  have hsum : ∀ j ≤ m, τ 0 n - R ≤ τ j n + R ∧
      ((j : ℝ) + 1) * ħ ≤ E n (τ 0 n - R) (τ j n + R) := by
    intro j hj
    induction j with
    | zero => exact ⟨by linarith, by simpa using key 0 hj⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hn' j (show j < m by omega)
      have h4 := h.energy_add n (τ 0 n - R) (τ j n + R) (τ (j + 1) n - R) h1 (by linarith)
      have h5 := h.energy_add n (τ 0 n - R) (τ (j + 1) n - R) (τ (j + 1) n + R) (by linarith)
        (by linarith)
      have h6 := h.energy_nonneg n (τ j n + R) (τ (j + 1) n - R) (by linarith)
      refine ⟨by linarith, ?_⟩
      push_cast
      linarith [key (j + 1) hj]
  obtain ⟨h1, h2⟩ := hsum m le_rfl
  push_cast
  linarith [h.energy_le n _ _ h1]

/-- A chain through `g` whose paths stay near `g m` after the last translation is complete: there
the paths are uniformly as near as one wants, far enough after the last translation. -/
theorem LimitFamily.exists_radius_near_last {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ}
    {N : Set (ℝ → P)} {F : (ℝ → P) → ℝ → ℝ → ℝ} {G : Set P} {A ρ : ℝ}
    (h : LimitFamily γ E N F G A ρ) {m : ℕ} {g : ℕ → P} {τ : ℕ → ℕ → ℝ} (hg : g m ∈ G) {R₀ : ℝ}
    (hlast : ∀ᶠ n in atTop, ∀ t, (∀ i < m, τ i n + R₀ ≤ t) → dist (γ n t) (g m) < ρ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R, ∀ᶠ n in atTop, ∀ t, (∀ i < m, τ i n + R ≤ t) → dist (γ n t) (g m) ≤ ε := by
  obtain ⟨R, hR⟩ := h.exists_radius_near hg (fun n => {t | ∀ i < m, τ i n + R₀ ≤ t})
    (hlast.mono fun n hn t ht => (hn t ht).le) hε
  refine ⟨R₀ + R, hR.mono fun n hn t ht => hn t fun r hr i hi => ?_⟩
  linarith [ht i hi, hr.1]

/-- **Breaking.**  If every non-constant member of the limit family has energy above `ħ > 0` on
some interval, then a subsequence breaks into a chain, and beyond the last translation its paths
are uniformly near the last point. -/
theorem LimitFamily.exists_chain {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
    {F : (ℝ → P) → ℝ → ℝ → ℝ} {G : Set P} {A ρ ħ : ℝ} (h : LimitFamily γ E N F G A ρ)
    (hħ : 0 < ħ) (hq : ∀ v ∈ N, ∀ g : P, (∃ t, v t ≠ g) → Tendsto v atBot (𝓝 g) →
      ∃ a b, a ≤ b ∧ ħ < F v a b) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (g : ℕ → P) (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → P), StrictMono φ ∧
      IsChain (γ ∘ φ) (E ∘ φ) N F m g τ v ∧ (m : ℝ) * ħ ≤ A ∧ (∀ i ≤ m, g i ∈ G) ∧
      (∀ n, Tendsto (γ (φ n)) atBot (𝓝 (g 0))) ∧
      ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ t,
        (∀ i < m, τ i n + R ≤ t) → dist (γ (φ n) t) (g m) ≤ ε := by
  classical
  -- states of the construction: chains that are not known to be complete
  let State : ℕ → Prop := fun m =>
    ∃ (φ : ℕ → ℕ) (g : ℕ → P) (τ : ℕ → ℕ → ℝ) (v : ℕ → ℝ → P), StrictMono φ ∧
      IsChain (γ ∘ φ) (E ∘ φ) N F m g τ v ∧ (∀ i ≤ m, g i ∈ G) ∧
      ∀ n, Tendsto (γ (φ n)) atBot (𝓝 (g 0))
  have hbound : ∀ m, State m → (m : ℝ) * ħ ≤ A := fun m ⟨φ, g, τ, v, hφ, hc, _, _⟩ =>
    hc.le_energy (h.comp hφ) fun i hi => hq _ (hc.mem i hi) _ (hc.ne_const i hi)
      (hc.tendsto_atBot i hi)
  have hzero : State 0 := by
    choose g₀ hg₀ hg₀t using h.tendsto_atBot
    obtain ⟨a, ha, hinf⟩ : ∃ a ∈ G, ∃ᶠ n in atTop, g₀ n = a := by
      by_contra hne
      push Not at hne
      obtain ⟨n, hn⟩ := ((h.finite.eventually_all).2 hne).exists
      exact hn _ (hg₀ n) rfl
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hinf
    exact ⟨φ, fun _ => a, fun _ _ => 0, fun _ _ => a, hφ,
      ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega), fun j hj => absurd hj (by omega)⟩,
      fun _ _ => ha, fun n => hφ' n ▸ hg₀t (φ n)⟩
  -- the greatest state is complete
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m, State m → m ≤ M := ⟨⌈A / ħ⌉₊, fun m hm => by
    have := (le_div_iff₀ hħ).2 (hbound m hm)
    exact_mod_cast this.trans (Nat.le_ceil _)⟩
  have hm := Nat.findGreatest_spec (P := State) (Nat.zero_le M) hzero
  have hmax : ¬ State (Nat.findGreatest State M + 1) := fun hs => by
    have h1 := Nat.le_findGreatest (hM _ hs) hs
    omega
  have hA := hbound _ hm
  set m := Nat.findGreatest State M with hmdef
  obtain ⟨φ, g, τ, v, hφ, hc, hgG, hbot⟩ := hm
  have h' := h.comp hφ
  -- the sets after the last translation
  obtain ⟨R₀, hL⟩ : ∃ R₀, ∀ R, ∀ᶠ n in atTop, ∃ a, (∀ i < m, τ i n + R₀ ≤ a - R) ∧
      ∀ t, (∀ i < m, τ i n + R₀ ≤ t) → t ≤ a → dist (γ (φ n) t) (g m) < ρ := by
    clear_value m
    cases m with
    | zero =>
      refine ⟨0, fun R => Eventually.of_forall fun n => ?_⟩
      obtain ⟨a, ha⟩ := eventually_atBot.1
        ((Metric.tendsto_nhds.1 (hbot n)) ρ h.radius_pos)
      exact ⟨a, fun i hi => absurd hi (by omega), fun t _ ht => ha t ht⟩
    | succ k =>
      obtain ⟨R₀, hR₀⟩ := hc.eventually_dist_last_le (half_pos h.radius_pos)
      refine ⟨R₀, fun R => ?_⟩
      have hord : ∀ᶠ n in atTop, ∀ i ∈ Iio k, τ i n ≤ τ k n :=
        (Set.finite_Iio k).eventually_all.2 fun i hi =>
          (hc.eventually_add_le hi (Nat.lt_succ_self k) 0).mono fun n hn => by linarith
      filter_upwards [hR₀ (R₀ + max R 0), hord] with n hn hn'
      refine ⟨τ k n + R₀ + max R 0, fun i hi => ?_, fun t ht ht' => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
        · linarith [hn' i hik, le_max_left R 0]
        · linarith [le_max_left R 0]
      · have := hn t (ht k (Nat.lt_succ_self k)) (by linarith)
        simp only [Function.comp_apply] at this ⊢
        linarith [h.radius_pos]
  rcases h'.exists_next (hgG m le_rfl) (fun n => {t | ∀ i < m, τ i n + R₀ ≤ t})
      (fun n t t' htt' ht i hi => (ht i hi).trans htt') hL with hstay | hnext
  · exact ⟨φ, m, g, τ, v, hφ, hc, hA, hgG, hbot,
      fun ε hε => h'.exists_radius_near_last (hgG m le_rfl) hstay hε⟩
  -- otherwise the chain extends, against maximality
  obtain ⟨ψ, s, w, g', hψ, hg', hw, hconv, hlsc, hwb, hwt, hwne, hgap, hnear⟩ := hnext
  refine absurd ?_ hmax
  refine ⟨φ ∘ ψ, Function.update g (m + 1) g', Function.update (fun i => τ i ∘ ψ) m s,
    Function.update v m w, hφ.comp hψ, ?_, fun i hi => ?_, fun n => ?_⟩
  · have hc' := hc.comp hψ
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, fun j hj ε hε => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hc'.gap i hi'
      · rw [hi', Function.update_self, Function.update_of_ne (by omega)]
        refine tendsto_atTop.2 fun R => ?_
        filter_upwards [hgap (R - R₀)] with k hk
        have := hk i (by omega)
        simp only [Function.comp_apply] at this ⊢
        linarith
    all_goals try (rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl)
    · simpa [Function.update_of_ne hi'.ne] using hc'.tendsto i hi'
    · simpa using hconv
    · simpa [Function.update_of_ne hi'.ne] using hc'.mem i hi'
    · simpa using hw
    · simpa [Function.update_of_ne hi'.ne, Function.update_of_ne (Nat.lt_succ_of_lt hi').ne]
        using hc'.tendsto_atBot i hi'
    · simpa [Function.update_of_ne (Nat.lt_succ_self m).ne] using hwb
    · simpa [Function.update_of_ne hi'.ne, Function.update_of_ne
        (show i + 1 ≠ m + 1 by omega)] using hc'.tendsto_atTop i hi'
    · simpa using hwt
    · simpa [Function.update_of_ne hi'.ne, Function.update_of_ne (Nat.lt_succ_of_lt hi').ne]
        using hc'.ne_const i hi'
    · simpa [Function.update_of_ne (Nat.lt_succ_self m).ne] using hwne
    · simpa [Function.update_of_ne hi'.ne] using hc'.energy_lt i hi'
    · simpa using hlsc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · obtain ⟨R, hR⟩ := hc'.near j hj' ε hε
      refine ⟨R, hR.mono fun k hk t ht ht' => ?_⟩
      rw [Function.update_of_ne (show j ≠ m + 1 by omega)]
      rw [Function.update_of_ne hj'.ne] at ht'
      refine hk t (fun i hij => ?_) ht'
      have := ht i hij
      rwa [Function.update_of_ne (show i ≠ m by omega)] at this
    · obtain ⟨R, hR⟩ := hnear ε hε
      refine ⟨max R (R₀ + R), hR.mono fun k hk t ht ht' => ?_⟩
      rw [Function.update_of_ne (Nat.lt_succ_self m).ne]
      rw [Function.update_self] at ht'
      refine hk t (fun i hij => ?_) (by linarith [le_max_left R (R₀ + R)])
      have := ht i hij
      rw [Function.update_of_ne hij.ne] at this
      simp only [Function.comp_apply] at this
      linarith [le_max_right R (R₀ + R)]
  · rcases (Nat.le_succ_iff.1 hi) with hi' | rfl
    · rw [Function.update_of_ne (show i ≠ m + 1 by omega)]; exact hgG i hi'
    · rw [Function.update_self]; exact hg'
  · rw [Function.update_of_ne (show 0 ≠ m + 1 by omega)]
    exact hbot (ψ n)

/-- Distinct points of a finite set are more than twice some positive radius apart, and the radius
may be taken below any given one. -/
theorem exists_separation {G : Set P} (hG : G.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∀ g ∈ G, ∀ g' ∈ G, dist g g' ≤ 2 * ρ → g = g' := by
  have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ G ×ˢ G, dist p.1 p.2 ≤ 2 * ρ → p.1 = p.2 :=
    (hG.prod hG).eventually_all.2 fun p _ => by
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ _ => hp
      · have : ∀ᶠ ρ in 𝓝 (0 : ℝ), 2 * ρ < dist p.1 p.2 :=
          (Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa using dist_pos.2 hp)
        filter_upwards [nhdsWithin_le_nhds this] with ρ hρ hle
        exact absurd hle (not_le.2 hρ)
  obtain ⟨ρ, h1, h2, h3⟩ :=
    (h.and ((Ioo_mem_nhdsGT hr : Ioo 0 r ∈ 𝓝[>] (0 : ℝ)))).exists
  exact ⟨ρ, h2, h3.le, fun g hg g' hg' => h1 (g, g') ⟨hg, hg'⟩⟩

/-- A chain with one member is uniform convergence of the translates. -/
theorem IsChain.tendstoUniformly_of_one {γ : ℕ → ℝ → P} {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)}
    {F : (ℝ → P) → ℝ → ℝ → ℝ} {g : ℕ → P} {τ : ℕ → ℕ → ℝ} {v : ℕ → ℝ → P}
    (hc : IsChain γ E N F 1 g τ v)
    (hlast : ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ t,
      (∀ i < 1, τ i n + R ≤ t) → dist (γ n t) (g 1) ≤ ε) :
    TendstoUniformly (fun n t => γ n (τ 0 n + t)) (v 0) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨R₁, hR₁⟩ := hlast (ε / 4) (by positivity)
  obtain ⟨R₂, hR₂⟩ := hc.near 0 one_pos (ε / 4) (by positivity)
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (hc.tendsto_atTop 0 one_pos)) (ε / 4) (by positivity))
  obtain ⟨a, ha⟩ := eventually_atBot.1
    ((Metric.tendsto_nhds.1 (hc.tendsto_atBot 0 one_pos)) (ε / 4) (by positivity))
  filter_upwards [hR₁, hR₂, hc.eventually_dist_le one_pos (min a (-R₂)) (max b R₁)
    (show 0 < ε / 4 by positivity)] with n h1 h2 h3 t
  rcases le_total t (min a (-R₂)) with hlo | hlo
  · have h4 := h2 (τ 0 n + t) (fun i hi => absurd hi (by omega))
      (by linarith [min_le_right a (-R₂)])
    have h5 := ha t (hlo.trans (min_le_left _ _))
    linarith [dist_triangle_right (v 0 t) (γ n (τ 0 n + t)) (g 0)]
  rcases le_total t (max b R₁) with hhi | hhi
  · have := h3 t ⟨hlo, hhi⟩
    rw [dist_comm]; linarith
  · have h4 := h1 (τ 0 n + t) fun i hi => by
      obtain rfl : i = 0 := by omega
      linarith [le_max_right b R₁]
    have h5 := hb t ((le_max_left _ _).trans hhi)
    linarith [dist_triangle_right (v 0 t) (γ n (τ 0 n + t)) (g 1)]

/-- **Energy quantum.**  In a family closed under limits of translates, whose members with zero
energy are constant and whose members staying near a point of `G` are constant, the non-constant
members have energy above one positive number. -/
theorem exists_quantum {N : Set (ℝ → P)} {F : (ℝ → P) → ℝ → ℝ → ℝ} {G : Set P} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hsep : ∀ g ∈ G, ∀ g' ∈ G, dist g g' ≤ 2 * ρ → g = g')
    (hcont : ∀ v ∈ N, Continuous v)
    (hends : ∀ v ∈ N, ∃ g ∈ G, ∃ g' ∈ G, Tendsto v atBot (𝓝 g) ∧ Tendsto v atTop (𝓝 g'))
    (htrap : ∀ v ∈ N, ∀ g ∈ G, (∀ t, dist (v t) g ≤ ρ) → ∀ t, v t = g)
    (hzero : ∀ v ∈ N, (∀ a b, a ≤ b → F v a b ≤ 0) → ∀ t, v t = v 0)
    (hcompact : ∀ (v : ℕ → ℝ → P) (τ : ℕ → ℝ), (∀ n, v n ∈ N) →
      (∀ n a b, a ≤ b → F (v n) a b ≤ 1) → ∃ (ψ : ℕ → ℕ) (w : ℝ → P), StrictMono ψ ∧ w ∈ N ∧
      TendstoLocallyUniformly (fun k t => v (ψ k) (τ (ψ k) + t)) w atTop ∧
      ∀ a b c, a ≤ b → c < F w a b →
        ∀ᶠ k in atTop, c < F (v (ψ k)) (τ (ψ k) + a) (τ (ψ k) + b)) :
    ∃ ħ > 0, ∀ v ∈ N, ∀ g : P, (∃ t, v t ≠ g) → Tendsto v atBot (𝓝 g) →
      ∃ a b, a ≤ b ∧ ħ < F v a b := by
  by_contra hne
  push Not at hne
  choose v hv g hvne hvg hvF using fun n : ℕ =>
    hne ((1 : ℝ) / (n + 1)) (by positivity)
  have hgG : ∀ n, g n ∈ G := fun n => by
    obtain ⟨g₁, hg₁, -, -, hb, -⟩ := hends _ (hv n)
    rwa [tendsto_nhds_unique (hvg n) hb]
  have hs : ∀ n, ∃ s, dist (v n s) (g n) = ρ := fun n => by
    obtain ⟨a, ha⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 (hvg n)) ρ hρ)
    obtain ⟨b, hb⟩ : ∃ b, ρ < dist (v n b) (g n) := by
      by_contra hle
      push Not at hle
      obtain ⟨t, ht⟩ := hvne n
      exact ht (htrap _ (hv n) _ (hgG n) hle t)
    have hab : a ≤ b := le_of_not_ge fun hba => (ha b hba).not_gt hb
    obtain ⟨s, -, -, hs, -⟩ :=
      LimitFamily.exists_first_exit (hcont _ (hv n)) hab (ha a le_rfl) hb.le
    exact ⟨s, hs⟩
  choose s hs using hs
  obtain ⟨ψ, w, hψ, hw, hconv, hlsc⟩ := hcompact v s hv fun n a b hab =>
    (hvF n a b hab).trans (by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw0 : ∀ a b, a ≤ b → F w a b ≤ 0 := fun a b hab => by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk, hk'⟩ := ((hlsc a b _ hab (half_lt_self hlt)).and
      (hψ.tendsto_atTop.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).eventually_lt_const (half_pos hlt)))).exists
    have := hvF (ψ k) (s (ψ k) + a) (s (ψ k) + b) (by linarith)
    linarith
  obtain ⟨g₁, hg₁, -, -, hwb, -⟩ := hends w hw
  have hwg : w 0 = g₁ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hzero w hw hw0 t).symm) hwb
  -- the point `g₁` is at distance `ρ` from one of the ends
  have h0 : Tendsto (fun k => dist (v (ψ k) (s (ψ k))) g₁) atTop (𝓝 0) := by
    have := ((hconv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (0 : ℝ))).dist
      (tendsto_const_nhds (x := g₁))
    simpa [hwg] using this
  obtain ⟨k, hk⟩ := (h0.eventually_lt_const (half_pos hρ)).exists
  have h1 := hs (ψ k)
  have h2 := dist_triangle_left g₁ (g (ψ k)) (v (ψ k) (s (ψ k)))
  have h3 := hsep g₁ hg₁ (g (ψ k)) (hgG _) (by linarith)
  rw [← h3] at h1
  linarith

end FloerAnalysis
