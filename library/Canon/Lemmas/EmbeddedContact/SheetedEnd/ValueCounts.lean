/-
Intersections of discs in a fibred chart with a function with several values and the orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SheetDiscs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.WindingStokes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight

/-!
# Values and discs

Near the cylinder over a closed orbit a curve may consist of the graph of a function with several
values and of copies of the cylinder. A disc in a plane across the cylinder meets it as often as
there are values in the disc.

## Main definition

* `EmbeddedContact.Ends.HasValues μ S r y k`: the curve with multiplicity `μ` consists of the values
  `y` and of `k` copies of the cylinder.

## Main results

* `EmbeddedContact.Ends.HasValues.eventually_count_eq`: intersections with discs.
-/

open Complex Filter Function Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {S : Set ℝ} {r : ℝ} {n k : ℕ}
  {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} {μ : ℝ × ℝ × ℂ → ℕ} {x : ℝ × ℝ}
  {z : ℂ}

/-- At the heights in `S` and within the distance `r` of the orbit the curve with multiplicity `μ`
consists of the values `y`, where these are different, and of `k` copies of the cylinder over the
orbit. -/
def HasValues (μ : ℝ × ℝ × ℂ → ℕ) (S : Set ℝ) (r : ℝ) {n : ℕ} (y : ℝ × ℝ → Fin n → ℂ) (k : ℕ) :
    Prop :=
  ∀ x : ℝ × ℝ, x.1 ∈ S → Injective (y x) → (∀ i, ‖y x i‖ < r) ∧
    ∀ z, ‖z‖ < r → μ (x.1, x.2, z) = {i | y x i = z}.ncard + if z = 0 then k else 0

/-- Different values have multiplicity one off the orbit. -/
theorem HasValues.apply_eq_one (h : HasValues μ S r y k) (hx : x.1 ∈ S) (hi : Injective (y x))
    {i : Fin n} (hk : y x i = 0 → k = 0) : μ (x.1, x.2, y x i) = 1 := by
  have h1 : {j | y x j = y x i} = {i} := by
    ext j
    simp [hi.eq_iff]
  rw [(h x hx hi).2 _ ((h x hx hi).1 i), h1, ncard_singleton]
  split_ifs with h2
  · rw [hk h2]
  · rfl

/-- Each point of the curve over a regular point lies on a smooth sheet. -/
theorem HasValues.exists_isSheetAt (hK : IsTubeStructure K) (hy : IsSheetedOn K S y y')
    (hS : IsOpen S) (h : HasValues μ S r y k) (hx : x.1 ∈ S) (hi : Injective (y x))
    (hk : k ≠ 0 → ∀ i, y x i ≠ 0) (hz : ‖z‖ < r) (h0 : μ (x.1, x.2, z) ≠ 0) :
    ∃ f, f x = z ∧ IsSheetAt K μ x f := by
  obtain ⟨ε, hε, hεx⟩ : ∃ ε > 0, ∀ x' ∈ ball x ε, x'.1 ∈ S ∧ Injective (y x') := by
    refine Metric.eventually_nhds_iff_ball.1 (((hS.preimage continuous_fst).eventually_mem
      hx).and ?_)
    filter_upwards [eventually_nhdsWithin_iff.1 (hy.eventually_injective x hx)] with x' hx'
    obtain rfl | hne := eq_or_ne x' x
    exacts [hi, hx' hne]
  obtain ⟨f, hf, hfy⟩ := hy.exists_sheets_of_convex isOpen_ball (convex_ball x ε) hεx
  have hx0 := mem_ball_self (x := x) hε
  obtain ⟨τ, hτ⟩ := hfy x hx0
  have hc : Tendsto (fun p : ℝ × ℝ × ℂ => (p.1, p.2.1)) (𝓝 (x.1, x.2, z)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hc2 : Tendsto (fun p : ℝ × ℝ × ℂ => p.2.2) (𝓝 (x.1, x.2, z)) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hfc (i : Fin n) : Tendsto (fun p : ℝ × ℝ × ℂ => f i (p.1, p.2.1)) (𝓝 (x.1, x.2, z))
      (𝓝 (f i x)) :=
    ((hf i).continuousOn.continuousAt (isOpen_ball.mem_nhds hx0)).tendsto.comp hc
  by_cases h1 : ∃ i, f i x = z
  · obtain ⟨i, rfl⟩ := h1
    refine ⟨f i, rfl, ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hx0] with x' hx'
      obtain ⟨σ, hσ⟩ := hfy x' hx'
      refine ⟨(hf i).contDiffAt (isOpen_ball.mem_nhds hx'), ?_⟩
      rw [← (hσ i).1, ← (hσ i).2]
      exact hy.isComplexSlope x' _ (hεx x' hx').1 (hεx x' hx').2
    · have hne : ∀ᶠ p in 𝓝 (x.1, x.2, f i x), ∀ j, j ≠ i → f j (p.1, p.2.1) ≠ p.2.2 := by
        refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
        refine ((hfc j).prodMk_nhds hc2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
        intro h2
        exact hj (τ.injective (hi (by rw [(hτ j).1, (hτ i).1]; exact h2)))
      have hk' : ∀ᶠ p in 𝓝 (x.1, x.2, f i x), p.2.2 = 0 → k = 0 := by
        by_cases hk0 : k = 0
        · exact .of_forall fun _ _ => hk0
        · exact (hc2.eventually_ne ((hτ i).1 ▸ hk hk0 _)).mono fun p h2 h3 => absurd h3 h2
      have h2 : ∀ᶠ p in 𝓝 (x.1, x.2, f i x), μ p ≠ 0 → f i (p.1, p.2.1) = p.2.2 ∧ μ p = 1 := by
        filter_upwards [hne, hk', hc.eventually (isOpen_ball.mem_nhds hx0),
          hc2.norm.eventually_lt_const hz] with p hne hk' hpx hpr hp
        obtain ⟨h3, h4⟩ := hεx _ hpx
        obtain ⟨σ, hσ⟩ := hfy _ hpx
        have h5 : ∃ j, y (p.1, p.2.1) j = p.2.2 := by
          by_contra! h5
          refine hp (((h _ h3 h4).2 _ hpr).trans ?_)
          simp only [h5, ofPred_false, ncard_empty, zero_add, ite_eq_right_iff]
          exact hk'
        obtain ⟨j, hj⟩ := h5
        have h6 : σ.symm j = i := by
          by_contra h6
          exact hne _ h6 (by rw [← (hσ _).1, σ.apply_symm_apply, hj])
        refine ⟨by rw [← (hσ i).1, ← h6, σ.apply_symm_apply, hj], ?_⟩
        have h7 := h.apply_eq_one h3 h4 (i := j) (hj ▸ hk')
        rwa [hj] at h7
      filter_upwards [h2] with p hp h3
      exact ⟨(hp h3).1, (hp h3).2.trans (h2.self_of_nhds h0).2.symm⟩
  · have h2 : ∀ᶠ p in 𝓝 (x.1, x.2, z), ∀ i, f i (p.1, p.2.1) ≠ p.2.2 :=
      eventually_all.2 fun i => ((hfc i).prodMk_nhds hc2).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds fun h2 => h1 ⟨i, h2⟩)
    have h3 : ∀ᶠ p in 𝓝 (x.1, x.2, z), μ p ≠ 0 → p.2.2 = 0 ∧ μ p = k := by
      filter_upwards [h2, hc.eventually (isOpen_ball.mem_nhds hx0),
        hc2.norm.eventually_lt_const hz] with p h2 hpx hpr hp
      obtain ⟨σ, hσ⟩ := hfy _ hpx
      have h4 (j : Fin n) : y (p.1, p.2.1) j ≠ p.2.2 := by
        rw [← σ.apply_symm_apply j, (hσ _).1]
        exact h2 _
      have h5 := (h _ (hεx _ hpx).1 (hεx _ hpx).2).2 _ hpr
      simp only [h4, ofPred_false, ncard_empty, zero_add] at h5
      have h6 : p.2.2 = 0 := by
        by_contra h6
        exact hp (h5.trans (if_neg h6))
      exact ⟨h6, h5.trans (if_pos h6)⟩
    obtain ⟨h4, h5⟩ := h3.self_of_nhds h0
    refine ⟨0, h4.symm, .of_forall fun x' => ⟨contDiffAt_const, ?_⟩, ?_⟩
    · rw [fderiv_zero]
      exact hK.isComplexSlope_zero _
    · rw [Pi.zero_apply, show (0 : ℂ) = z from h4.symm]
      filter_upwards [h3] with p hp h6
      exact ⟨(hp h6).1.symm, (hp h6).2.trans h5.symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {m : ℝ × M → ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A curve that is the graph of a function has its values, with multiplicity one. -/
theorem hasValues_of_eq_range {Z : Set (ℝ × M)}
    (h : ∀ x : ℝ × ℝ, x.1 ∈ S → {z | ‖z‖ < r ∧ Φ (x.1, x.2, z) ∈ Z} = range (y x)) :
    HasValues (fun p => currentWeight (.single Z 1) (Φ p)) S r y 0 := by
  refine fun x hx hi => ⟨fun i => ((h x hx).superset (mem_range_self i)).1, fun z hz => ?_⟩
  rw [ite_self, add_zero]
  by_cases hzZ : Φ (x.1, x.2, z) ∈ Z
  · obtain ⟨i, rfl⟩ := (h x hx).subset ⟨hz, hzZ⟩
    have h1 : {j | y x j = y x i} = {i} := by
      ext j
      simp [hi.eq_iff]
    rw [h1, ncard_singleton]
    exact currentWeight_single hzZ
  · have h1 (i : Fin n) : y x i ≠ z := fun h1 =>
      hzZ (h1 ▸ ((h x hx).superset (mem_range_self i)).2)
    have h2 : currentWeight (.single Z 1) (Φ (x.1, x.2, z)) = 0 := by
      by_contra h2
      obtain ⟨S', hS', h3⟩ := currentWeight_ne_zero_iff.1 h2
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hS'
      exact hzZ (hS' ▸ h3)
    simp [h2, h1]

/-- **The intersections with a disc** in a plane of the chart are the values in the disc. -/
theorem HasValues.eventually_count_eq (hΦ : IsFibredChart α X σ C K Φ) (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hZ : TendstoCurve α X univ Z c a m)
    (hy : IsSheetedOn K S y y') (hS : IsOpen S) (h : HasValues (fun p => m (Φ p)) S r y k)
    (hr : r ≤ 1) (hx : x.1 ∈ S) (hi : Injective (y x)) (hk : k ≠ 0 → ∀ i, y x i ≠ 0) {w : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w‖ + ρ < r) (h1 : ∀ i, ‖y x i - w‖ ≠ ρ) (h2 : k ≠ 0 → ‖w‖ ≠ ρ) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (Φ (x.1, x.2, w + ρ * z))) =
      ({i | ‖y x i - w‖ < ρ}.ncard + if ‖w‖ < ρ then k else 0 : ℕ) := by
  classical
  have hz1 {z : ℂ} (hz : ‖z - w‖ ≤ ρ) : ‖z‖ < r := by
    linarith [norm_le_norm_add_norm_sub' z w]
  let F : Finset ℂ := {z ∈ insert 0 (Finset.univ.image (y x)) | m (Φ (x.1, x.2, z)) ≠ 0 ∧
    ‖z - w‖ ≤ ρ}
  have hm {z : ℂ} (hz : ‖z - w‖ ≤ ρ) := (h x hx hi).2 z (hz1 hz)
  have hF (z : ℂ) (hz : ‖z - w‖ ≤ ρ) : m (Φ (x.1, x.2, z)) ≠ 0 ↔ z ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      hz, and_true, iff_and_self]
    intro h3
    by_contra! h4
    refine h3 ((hm hz).trans ?_)
    simp [h4.1, h4.2]
  have hF1 (z : ℂ) (hz : z ∈ F) : ‖z - w‖ < ρ := by
    obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hz
    refine h5.lt_of_ne fun h6 => h4 ((hm h5).trans ?_)
    have h7 (i : Fin n) : y x i ≠ z := fun h7 => h1 i (by rw [h7, h6])
    simp only [h7, ofPred_false, ncard_empty, zero_add, ite_eq_right_iff]
    rintro rfl
    by_contra h8
    exact h2 h8 (by simpa using h6)
  filter_upwards [hΦ.eventually_count_eq_sum hX hc hZ hρ (hw.trans_le hr) hF hF1 fun z hz =>
    h.exists_isSheetAt hΦ.toIsTubeStructure hy hS hx hi hk (hz1 (hF1 z hz).le)
      (Finset.mem_filter.1 hz).2.1] with j hn
  rw [hn, ← Nat.cast_sum]
  congr 1
  rw [Finset.sum_congr rfl fun z hz => hm (hF1 z hz).le, Finset.sum_add_distrib]
  congr 1
  · have h3 (i : Fin n) (hi' : ‖y x i - w‖ < ρ) : y x i ∈ F := by
      refine (hF _ hi'.le).1 fun h5 => ?_
      have h6 := (hm hi'.le).symm.trans h5
      have h7 : 0 < {j | y x j = y x i}.ncard := (ncard_pos (toFinite _)).2 ⟨i, rfl⟩
      omega
    rw [ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := y x) (t := F)
      fun i hi' => h3 i (by simpa using hi')]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [ncard_eq_toFinset_card']
    congr 1
    ext i
    simp only [toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
    rintro rfl
    exact hF1 _ hz
  · rw [Finset.sum_ite_eq' F (0 : ℂ) fun _ => k]
    obtain rfl | hk0 := eq_or_ne k 0
    · simp
    · refine if_congr ⟨fun h3 => by simpa using hF1 0 h3, fun h3 => ?_⟩ rfl rfl
      have h4 : ‖(0 : ℂ) - w‖ ≤ ρ := by simpa using h3.le
      refine (hF 0 h4).1 fun h5 => hk0 ?_
      have h6 := (hm h4).symm.trans h5
      rw [if_pos rfl] at h6
      omega

end EmbeddedContact.Ends
