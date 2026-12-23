/-
Stretching a region along parallel lines.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology

/-!
# Stretching a region along parallel lines

## Main results

* `EulerVect.exists_crossing`: if every line of a family enters a set once, in a way that does not
  change under small changes, then the time of entrance depends continuously on the line.
* `EulerVect.exists_stretch`: a region over a ball of parallel lines is stretched along these lines
  down to a lower bound; over the boundary of the ball, and at the top, nothing moves.
-/

open Set Filter Topology

namespace EulerVect

/-- A set which every line of a family enters once, at a time depending continuously on the
line. -/
theorem exists_crossing {X : Type*} [TopologicalSpace X] {U : Set X} {a b : ℝ} (hab : a ≤ b)
    {Z : Set (X × ℝ)} (hb : ∀ v ∈ U, (v, b) ∈ Z)
    (hclosed : ∀ v ∈ U, ∀ t ∈ Icc a b, (v, t) ∉ Z → ∀ᶠ z in 𝓝 (v, t), z ∉ Z)
    (hmono : ∀ v ∈ U, ∀ t ∈ Icc a b, (v, t) ∈ Z → ∀ t' ∈ Ioc t b, ∀ᶠ z in 𝓝 (v, t'), z ∈ Z) :
    ∃ κ : X → ℝ, ContinuousOn κ U ∧ ∀ v ∈ U, κ v ∈ Icc a b ∧
      ∀ t ∈ Icc a b, (v, t) ∈ Z ↔ κ v ≤ t := by
  set S : X → Set ℝ := fun v => {t | t ∈ Icc a b ∧ (v, t) ∈ Z} with hS
  have hmem : ∀ v ∈ U, sInf (S v) ∈ S v := fun v hv => by
    have hne : (S v).Nonempty := ⟨b, right_mem_Icc.2 hab, hb v hv⟩
    have hbd : BddBelow (S v) := ⟨a, fun t ht => ht.1.1⟩
    have hI : sInf (S v) ∈ Icc a b :=
      ⟨le_csInf hne fun t ht => ht.1.1, csInf_le hbd ⟨right_mem_Icc.2 hab, hb v hv⟩⟩
    refine ⟨hI, by_contra fun h => ?_⟩
    have h1 : ∀ᶠ t in 𝓝 (sInf (S v)), (v, t) ∉ Z :=
      (Continuous.prodMk_right v).continuousAt.eventually (hclosed v hv _ hI h)
    obtain ⟨t, ht, ht'⟩ := (mem_closure_iff_frequently.1 (csInf_mem_closure hne hbd)).and_eventually
      h1 |>.exists
    exact ht' ht.2
  have hiff : ∀ v ∈ U, ∀ t ∈ Icc a b, (v, t) ∈ Z ↔ sInf (S v) ≤ t := fun v hv t ht => by
    refine ⟨fun h => csInf_le ⟨a, fun t ht => ht.1.1⟩ ⟨ht, h⟩, fun h => ?_⟩
    rcases h.eq_or_lt with h | h
    · exact h ▸ (hmem v hv).2
    · exact (hmono v hv _ (hmem v hv).1 (hmem v hv).2 t ⟨h, ht.2⟩).self_of_nhds
  refine ⟨fun v => sInf (S v), fun v hv => ?_, fun v hv => ⟨(hmem v hv).1, hiff v hv⟩⟩
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases lt_or_ge c a with h | h
    · filter_upwards [self_mem_nhdsWithin] with u hu using h.trans_le (hmem u hu).1.1
    · have hcI : c ∈ Icc a b := ⟨h, hc.le.trans (hmem v hv).1.2⟩
      have h1 := hclosed v hv c hcI fun h' => not_lt.2 ((hiff v hv c hcI).1 h') hc
      have h2 : ∀ᶠ u in 𝓝 v, (u, c) ∉ Z := (Continuous.prodMk_left c).continuousAt.eventually h1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with u hu hu'
      exact not_le.1 fun h' => hu' ((hiff u hu c hcI).2 h')
  · rcases (hmem v hv).1.2.eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ((hmem u hu).1.2.trans_eq h.symm).trans_lt hc
    · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hc h)
      have htI : t ∈ Icc a b := ⟨(hmem v hv).1.1.trans ht.le, (ht'.trans_le (min_le_right _ _)).le⟩
      have h1 := hmono v hv _ (hmem v hv).1 (hmem v hv).2 t ⟨ht, htI.2⟩
      have h2 : ∀ᶠ u in 𝓝 v, (u, t) ∈ Z := (Continuous.prodMk_left t).continuousAt.eventually h1
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with u hu hu'
      exact ((hiff u hu t htI).1 hu').trans_lt (ht'.trans_le (min_le_left _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A region between the graph of `τ` and a level of a linear form, over a ball, is stretched along
parallel lines, over the inner half of the ball down to the graph of `β`. -/
theorem exists_stretch {p w : E} {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ w = 1) {ρ b : ℝ} (hρ : 0 < ρ) {β τ : E → ℝ}
    (hβ : ContinuousOn β {v | ‖v‖ ≤ ρ}) (hτ : ContinuousOn τ {v | ‖v‖ ≤ ρ})
    (hβτ : ∀ v, ‖v‖ ≤ ρ → β v ≤ τ v ∧ τ v < b) {π : E → E}
    (hπ : ∀ x, π x = x - p - ℓ (x - p) • w) {L : Set E}
    (hL : ∀ x, x ∈ L ↔ ‖π x‖ ≤ ρ ∧ τ (π x) ≤ ℓ (x - p) ∧ ℓ (x - p) ≤ b) :
    ∃ Ψ : E → E, ContinuousOn Ψ L ∧ InjOn Ψ L ∧
      (∀ x ∈ L, π (Ψ x) = π x ∧ β (π x) ≤ ℓ (Ψ x - p) ∧ ℓ (Ψ x - p) ≤ b) ∧
      (∀ x ∈ L, ‖π x‖ = ρ ∨ ℓ (x - p) = b → Ψ x = x) ∧ L ⊆ Ψ '' L ∧
      ∀ x, ‖π x‖ ≤ ρ / 2 → β (π x) ≤ ℓ (x - p) → ℓ (x - p) ≤ b → x ∈ Ψ '' L := by
  set χ : E → ℝ := fun v => max 0 (min 1 (2 - 2 * ‖v‖ / ρ)) with hχ
  have hχ0 : ∀ v, 0 ≤ χ v := fun v => le_max_left _ _
  have hχ1 : ∀ v, χ v ≤ 1 := fun v => max_le zero_le_one (min_le_left _ _)
  have hχc : Continuous χ := by fun_prop
  set c : E → ℝ := fun v => χ v * (τ v - β v) / (b - τ v) with hc
  have hc0 : ∀ v, ‖v‖ ≤ ρ → 0 ≤ c v := fun v hv =>
    div_nonneg (mul_nonneg (hχ0 v) (sub_nonneg.2 (hβτ v hv).1)) (sub_pos.2 (hβτ v hv).2).le
  have hcb : ∀ v, ‖v‖ ≤ ρ → c v * (b - τ v) = χ v * (τ v - β v) := fun v hv =>
    div_mul_cancel₀ _ (sub_pos.2 (hβτ v hv).2).ne'
  have hπw : ∀ x (s : ℝ), π (x - s • w) = π x := fun x s => by
    rw [hπ, hπ, show x - s • w - p = x - p - s • w by abel, map_sub, map_smul, hℓ, smul_eq_mul,
      mul_one]
    module
  have htw : ∀ x (s : ℝ), ℓ (x - s • w - p) = ℓ (x - p) - s := fun x s => by
    rw [show x - s • w - p = x - p - s • w by abel, map_sub, map_smul, hℓ, smul_eq_mul, mul_one]
  have hext : ∀ x y, π x = π y → ℓ (x - p) = ℓ (y - p) → x = y := fun x y h1 h2 => by
    rw [hπ, hπ, h2] at h1
    exact sub_left_injective (sub_left_injective h1)
  -- the points on a line are moved by an affine map of the line
  set Ψ : E → E := fun x => x - (c (π x) * (b - ℓ (x - p))) • w with hΨ
  have himage : ∀ x, ‖π x‖ ≤ ρ → τ (π x) - χ (π x) * (τ (π x) - β (π x)) ≤ ℓ (x - p) →
      ℓ (x - p) ≤ b → x ∈ Ψ '' L := fun x hx h1 h2 => by
    have h3 := hc0 _ hx
    have h4 := hcb _ hx
    set t := ℓ (x - p)
    set γ := c (π x)
    have h5 : 0 < 1 + γ := by linarith
    have h6 : γ * (b - t) / (1 + γ) * (1 + γ) = γ * (b - t) := div_mul_cancel₀ _ h5.ne'
    set s := γ * (b - t) / (1 + γ) with hs
    have h7 : ℓ (x - (-s) • w - p) = t + s := by rw [htw, sub_neg_eq_add]
    have h8 : π (x - (-s) • w) = π x := hπw _ _
    refine ⟨x - (-s) • w, (hL _).2 ⟨by rwa [h8], ?_, ?_⟩, ?_⟩
    · rw [h7, h8]
      nlinarith
    · rw [h7]
      nlinarith
    · simp only [hΨ, h7, h8]
      have h9 : γ * (b - (t + s)) = s := by linarith
      show x - -s • w - (γ * (b - (t + s))) • w = x
      rw [h9]
      module
  refine ⟨Ψ, ?_, fun x hx y hy h => ?_, fun x hx => ⟨hπw _ _, ?_, ?_⟩, fun x hx h => ?_,
    fun x hx => ?_, fun x hx h1 h2 => ?_⟩
  · have h1 : Continuous π := by
      rw [show π = fun x => x - p - ℓ (x - p) • w from funext hπ]
      fun_prop
    have h2 : MapsTo π L {v | ‖v‖ ≤ ρ} := fun x hx => ((hL x).1 hx).1
    have h3 : ContinuousOn c {v | ‖v‖ ≤ ρ} :=
      (hχc.continuousOn.mul (hτ.sub hβ)).div (continuousOn_const.sub hτ) fun v hv =>
        (sub_pos.2 (hβτ v hv).2).ne'
    exact continuousOn_id.sub (((h3.comp h1.continuousOn h2).mul (by fun_prop)).smul
      continuousOn_const)
  · have h1 : π x = π y := by rw [← hπw x, ← hπw y]; exact congrArg π h
    have h2 := hc0 _ ((hL x).1 hx).1
    refine hext x y h1 ?_
    have h3 : ℓ (Ψ x - p) = ℓ (Ψ y - p) := by rw [h]
    simp only [hΨ, htw] at h3
    rw [← h1] at h3
    nlinarith
  · have h1 := (hL x).1 hx
    have h2 := hc0 _ h1.1
    have h3 := hcb _ h1.1
    have h4 := hβτ _ h1.1
    simp only [hΨ, htw]
    have h5 : c (π x) * (b - ℓ (x - p)) ≤ c (π x) * (b - τ (π x)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    have h6 : χ (π x) * (τ (π x) - β (π x)) ≤ τ (π x) - β (π x) :=
      mul_le_of_le_one_left (by linarith) (hχ1 _)
    linarith
  · simp only [hΨ, htw]
    have h1 := (hL x).1 hx
    have := mul_nonneg (hc0 _ h1.1) (sub_nonneg.2 h1.2.2)
    linarith
  · have h1 : c (π x) * (b - ℓ (x - p)) = 0 := by
      rcases h with h | h
      · have : χ (π x) = 0 := by
          simp only [hχ, h]
          rw [mul_div_assoc, div_self hρ.ne']
          norm_num
        simp [hc, this]
      · rw [h, sub_self, mul_zero]
    simp only [hΨ, h1, zero_smul, sub_zero]
  · have h1 := (hL x).1 hx
    refine himage x h1.1 ?_ h1.2.2
    have := mul_nonneg (hχ0 (π x)) (sub_nonneg.2 (hβτ _ h1.1).1)
    linarith
  · refine himage x (by linarith) ?_ h2
    have : χ (π x) = 1 := by
      simp only [hχ]
      have h3 : 2 * ‖π x‖ / ρ ≤ 1 := by
        rw [div_le_one hρ]
        linarith
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [this]
    linarith

end EulerVect
