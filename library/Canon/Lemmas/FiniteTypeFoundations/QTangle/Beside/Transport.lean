import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.WindowCount
import Canon.Lemmas.Tangle.MorseLevel
import Canon.Lemmas.Tangle.MorseWordBasic

/-!
# Strands through a band of regular levels

In a band of regular levels a component that has a point at a place on one level has one at the
same place on every other.

## Main results

* `FiniteTypeFoundations.ncard_carrier_left`: two ways to count the points on the left.
* `FiniteTypeFoundations.exists_param_of_regular`: the strand through a place.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set Filter Topology
open TangleB (familyDomain)

variable {a c : ℕ}

/-- The points of a level left of an abscissa are as many as those with their velocities. -/
theorem ncard_carrier_left (T : TangleB a c) (x z : ℝ) :
    {q ∈ T.carrier | q.2.2 = z ∧ q.1 < x}.ncard = (T.levelJets 0 x z).ncard := by
  have he : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < x} = Prod.fst '' T.levelJets 0 x z := by
    ext q
    rw [TangleB.carrier_eq_image_jets]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h1, h2⟩
      exact ⟨j, ⟨hj, h1, (T.fst_mem_Ioo_of_mem_jets hj).1, h2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h1, -, h2⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, h1, h2⟩
  rw [he]
  exact InjOn.ncard_image fun j hj j' hj' e => T.jets_ext hj.1 hj'.1 e

/-- The component `κ` has a point at the place `i` on the level `z`. -/
def HasPlace (T : TangleB a c) (κ : Fin a ⊕ Fin c) (i : ℕ) (z : ℝ) : Prop :=
  ∃ t ∈ familyDomain κ, (T.comp κ t).2.2 = z ∧
    (T.levelJets 0 (T.comp κ t).1 z).ncard = i

/-- Near a regular level every place keeps its component. -/
theorem eventually_hasPlace_iff {T : TangleB a c} {z₀ : ℝ} {l : List Bool}
    (h : T.IsLevelWord 0 T.width z₀ l) (κ : Fin a ⊕ Fin c) (i : ℕ) :
    ∀ᶠ z in 𝓝 z₀, z ∈ Icc 0 T.height → (HasPlace T κ i z ↔ HasPlace T κ i z₀) := by
  classical
  set S := T.levelJets 0 T.width z₀
  have hS : S.Finite := h.2.finite_levelJets
  obtain ⟨js, hjs, hpw, hreg, -⟩ := h.2
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ j ∈ S, ∀ j' ∈ S, j.1.1 < j'.1.1 → j.1.1 + ε < j'.1.1 - ε := by
    have : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j ∈ S, ∀ j' ∈ S, j.1.1 < j'.1.1 → j.1.1 + ε < j'.1.1 - ε := by
      refine hS.eventually_all.2 fun j _ => hS.eventually_all.2 fun j' _ => ?_
      by_cases hlt : j.1.1 < j'.1.1
      · have hc : Tendsto (fun ε : ℝ => j.1.1 + ε - (j'.1.1 - ε)) (𝓝 0)
            (𝓝 (j.1.1 + 0 - (j'.1.1 - 0))) :=
          ((continuous_const.add continuous_id).sub (continuous_const.sub continuous_id)).tendsto 0
        filter_upwards [hc.eventually (eventually_lt_nhds (show j.1.1 + 0 - (j'.1.1 - 0) < 0 by
          linarith))] with ε hε _
        linarith
      · exact Eventually.of_forall fun ε he => absurd he hlt
    obtain ⟨ε, hε, hε0⟩ := ((this.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact ⟨ε, hε0, hε⟩
  have hall : ∀ j ∈ S, ∀ᶠ z in 𝓝 z₀, z ∈ Icc 0 T.height → ∃ μ, ∃ τ ∈ familyDomain μ,
      (∃ t₀ ∈ familyDomain μ, j.1 = T.comp μ t₀) ∧ (T.comp μ τ).2.2 = z ∧
        j.1.1 - ε < (T.comp μ τ).1 ∧ (T.comp μ τ).1 < j.1.1 + ε := by
    intro j hj
    obtain ⟨μ, t₀, ht₀, e⟩ := T.mem_jets_iff_comp.1 hj.1
    have hd : t₀ ∈ familyDomain (a := a) (c := c) μ := by
      rcases μ with m | m
      · exact ht₀
      · exact mem_univ _
    have hne : (deriv (T.comp μ) t₀).2.2 ≠ 0 := by
      have := hreg j ((hjs j).2 hj)
      rwa [e] at this
    have hx : (T.comp μ t₀).1 = j.1.1 := by rw [e]
    have hz : (T.comp μ t₀).2.2 = z₀ := by
      have := hj.2.1
      rwa [e] at this
    obtain ⟨δ, -, hev⟩ := TangleB.exists_levelWindow (TangleB.isSmoothFamily_const T) (e := 0) μ
      ht₀ hne (V := Ioo (j.1.1 - ε) (j.1.1 + ε))
      (by rw [hx]; exact Ioo_mem_nhds (by linarith) (by linarith))
    have hev' : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), z₀), p.2 ∈ Icc 0 T.height →
        ∃ τ ∈ familyDomain μ, (T.comp μ τ).2.2 = p.2 ∧
          (T.comp μ τ).1 ∈ Ioo (j.1.1 - ε) (j.1.1 + ε) := by
      rw [← hz]
      filter_upwards [hev] with p hp hp2
      obtain ⟨τ, hτ, -, h1, -, h2, -⟩ := hp hp2
      exact ⟨τ, hτ, h1, h2⟩
    rw [nhds_prod_eq] at hev'
    filter_upwards [hev'.curry.self_of_nhds] with z hz' hzI
    obtain ⟨τ, hτ, h1, h2⟩ := hz' hzI
    exact ⟨μ, τ, hτ, ⟨t₀, hd, by rw [e]⟩, h1, h2.1, h2.2⟩
  filter_upwards [hS.eventually_all.2 hall, h.eventually_nhds] with z hz hlev hzI
  choose μ τ hτ hμ hheight hlow hhigh using fun j : S => hz j j.2 hzI
  set S' := T.levelJets 0 T.width z
  have hw := hlev hzI
  let Ψ : S → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun j =>
    (T.comp (μ j) (τ j), deriv (T.comp (μ j)) (τ j))
  have hΨ : ∀ j, Ψ j ∈ S' := fun j =>
    have hj := T.comp_mem_jets (μ j) (hτ j)
    ⟨hj, hheight j, (T.fst_mem_Ioo_of_mem_jets hj).1, (T.fst_mem_Ioo_of_mem_jets hj).2⟩
  have hmono : ∀ j j' : S, j.1.1.1 < j'.1.1.1 → (Ψ j).1.1 < (Ψ j').1.1 := fun j j' hlt => by
    have := hsep j.1 j.2 j'.1 j'.2 hlt
    show (T.comp (μ j) (τ j)).1 < (T.comp (μ j') (τ j')).1
    linarith [hhigh j, hlow j']
  have hne : ∀ j j' : S, j ≠ j' → j.1.1.1 ≠ j'.1.1.1 := fun j j' hjj =>
    TangleB.fst_ne_of_pairwise_fst_lt hpw ((hjs _).2 j.2) ((hjs _).2 j'.2)
      fun e => hjj (Subtype.ext e)
  have hinj : Function.Injective Ψ := fun j j' e => by
    by_contra hjj
    rcases lt_or_gt_of_ne (hne j j' hjj) with hlt | hlt
    · exact (hmono _ _ hlt).ne (congrArg (fun q => q.1.1) e)
    · exact (hmono _ _ hlt).ne' (congrArg (fun q => q.1.1) e)
  have hrange : range Ψ = S' := by
    refine eq_of_subset_of_ncard_le (range_subset_iff.2 hΨ) ?_ hw.2.finite_levelJets
    rw [ncard_range_of_injective hinj, Nat.card_coe_set_eq, hw.2.ncard_levelJets,
      h.2.ncard_levelJets]
  have hsurj : ∀ q ∈ S', ∃ j, Ψ j = q := fun q hq => by rwa [← hrange] at hq
  have hcount : ∀ j : S, (T.levelJets 0 (Ψ j).1.1 z).ncard =
      (T.levelJets 0 j.1.1.1 z₀).ncard := by
    intro j
    have e : T.levelJets 0 (Ψ j).1.1 z = Ψ '' {k : S | k.1.1.1 < j.1.1.1} := by
      ext q
      constructor
      · intro hq
        obtain ⟨k, rfl⟩ := hsurj q ⟨hq.1, hq.2.1, hq.2.2.1,
          hq.2.2.2.trans (hΨ j).2.2.2⟩
        refine ⟨k, ?_, rfl⟩
        by_contra hk
        rcases eq_or_ne k j with rfl | hkj
        · exact lt_irrefl _ hq.2.2.2
        · exact lt_asymm hq.2.2.2 (hmono j k (lt_of_le_of_ne (not_lt.1 hk) (hne j k hkj.symm)))
      · rintro ⟨k, hk, rfl⟩
        exact ⟨(hΨ k).1, (hΨ k).2.1, (hΨ k).2.2.1, hmono k j hk⟩
    rw [e, ncard_image_of_injective _ hinj,
      ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext q
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.2.1, k.2.2.1, k.2.2.2.1, hk⟩
    · intro hq
      exact ⟨⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans j.2.2.2.2⟩, hq.2.2.2, rfl⟩
  constructor
  · rintro ⟨t, ht, hzt, hn⟩
    have hj := T.comp_mem_jets κ ht
    obtain ⟨j, hj'⟩ := hsurj (T.comp κ t, deriv (T.comp κ) t)
      ⟨hj, hzt, (T.fst_mem_Ioo_of_mem_jets hj).1, (T.fst_mem_Ioo_of_mem_jets hj).2⟩
    obtain ⟨t₀, ht₀, e⟩ := hμ j
    obtain ⟨rfl, -⟩ := T.exists_period_of_comp_eq (hτ j) ht (congrArg Prod.fst hj')
    refine ⟨t₀, ht₀, ?_, ?_⟩
    · rw [← e]; exact j.2.2.1
    · rw [← e, ← hcount j, hj']
      exact hn
  · rintro ⟨t, ht, hzt, hn⟩
    have hj := T.comp_mem_jets κ ht
    let j : S := ⟨(T.comp κ t, deriv (T.comp κ) t),
      hj, hzt, (T.fst_mem_Ioo_of_mem_jets hj).1, (T.fst_mem_Ioo_of_mem_jets hj).2⟩
    obtain ⟨t₀, ht₀, e⟩ := hμ j
    obtain ⟨hκ, -⟩ := T.exists_period_of_comp_eq ht ht₀ e
    rw [hκ]
    exact ⟨τ j, hτ j, hheight j, (hcount j).trans hn⟩

/-- **A strand runs through a band of regular levels at its place.** -/
theorem exists_param_of_regular {T : TangleB a c} {y₀ y₁ : ℝ} (h0 : 0 ≤ y₀)
    (h1 : y₁ ≤ T.height) {l : List Bool}
    (h : ∀ z ∈ Icc y₀ y₁, T.IsLevelWord 0 T.width z l) {κ : Fin a ⊕ Fin c} {i : ℕ} {z z' : ℝ}
    (hz : z ∈ Icc y₀ y₁) (hz' : z' ∈ Icc y₀ y₁) {t : ℝ} (ht : t ∈ familyDomain κ)
    (he : (T.comp κ t).2.2 = z)
    (hn : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < (T.comp κ t).1}.ncard = i) :
    ∃ t' ∈ familyDomain κ, (T.comp κ t').2.2 = z' ∧
      {q ∈ T.carrier | q.2.2 = z' ∧ q.1 < (T.comp κ t').1}.ncard = i := by
  simp only [ncard_carrier_left] at hn ⊢
  classical
  have key := isPreconnected_Icc.constant (f := fun y => decide (HasPlace T κ i y)) ?_ hz hz'
  · exact (decide_eq_decide.1 key).1 ⟨t, ht, he, hn⟩
  · intro y hy
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun _ => decide (HasPlace T κ i y)) continuousWithinAt_const ?_ rfl
    filter_upwards [(eventually_hasPlace_iff (h y hy) κ i).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with w hw hwI
    exact decide_eq_decide.2 (hw ⟨h0.trans hwI.1, hwI.2.trans h1⟩)

end FiniteTypeFoundations
