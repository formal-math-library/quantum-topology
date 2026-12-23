/-
The points near which maps of the strip stay in the gaps between windows.
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic

/-!
# Points of the gaps

Let maps of the strip be given with centres of windows of time drifting apart and in order, such
that at every time in a gap, at distance `R` from the centres, the slice is near some point of a
separated set.  Then one point serves a whole gap, and it is the upper end of the limit in the
window below and the lower end of the limit in the window above.

## Main result

* `FloerAnalysis.exists_gap_points`: the points.
-/

open Set Filter Metric
open scoped Topology

namespace FloerAnalysis

/-- **Points of the gaps.**  In every gap between windows the maps are near one point; these
points run from the lower to the upper end, through the ends of the limits in the windows. -/
theorem exists_gap_points {W : Type*} [PseudoMetricSpace W] {Q : Set W} {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ a ∈ Q, ∀ b ∈ Q, dist a b ≤ 2 * ρ → a = b) {f : ℕ → ℝ × ℝ → W} {k : ℕ} {R : ℝ}
    {c : ℕ → Fin k → ℝ} (hgap : ∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop)
    (hnear : ∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (t : ℝ), (∀ i, i.castSucc < j → c n i + R ≤ t) →
      (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
        ContinuousAt (fun τ => f n (0, τ)) t ∧
          ∃ o ∈ Q, ∀ s ∈ Icc (0 : ℝ) 1, dist (f n (s, t)) o < ρ / 2)
    {x y : W} (hx : x ∈ Q) (hy : y ∈ Q)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f n z) x < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f n z) y < ε)
    {g : Fin k → ℝ → W} {a b : Fin k → W} (ha : ∀ j, a j ∈ Q) (hb : ∀ j, b j ∈ Q)
    (hga : ∀ j, Tendsto (g j) atBot (𝓝 (a j))) (hgb : ∀ j, Tendsto (g j) atTop (𝓝 (b j)))
    (hconv : ∀ j, ∀ᶠ τ in atBot ⊔ atTop,
      Tendsto (fun n => f n (0, τ + c n j)) atTop (𝓝 (g j τ))) :
    ∃ p : Fin (k + 1) → W, (∀ j, p j ∈ Q) ∧ p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ j, a j = p j.castSucc ∧ b j = p j.succ) ∧
      ∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (t : ℝ), (∀ i, i.castSucc < j → c n i + R ≤ t) →
        (∀ i, j ≤ i.castSucc → t ≤ c n i - R) →
          ∀ s ∈ Icc (0 : ℝ) 1, dist (f n (s, t)) (p j) < ρ / 2 := by
  let InGap : ℕ → Fin (k + 1) → ℝ → Prop := fun n j t =>
    (∀ i, i.castSucc < j → c n i + R ≤ t) ∧ ∀ i, j ≤ i.castSucc → t ≤ c n i - R
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have heq : ∀ o ∈ Q, ∀ o' ∈ Q, ∀ w, dist w o < ρ → dist w o' < ρ → o = o' :=
    fun o ho o' ho' w h h' => hsep o ho o' ho' (by linarith [dist_triangle_left o o' w])
  -- one point serves a whole gap
  have hconst : ∀ᶠ n in atTop, ∀ j t t', InGap n j t → InGap n j t' → ∀ o ∈ Q,
      (∀ s ∈ Icc (0 : ℝ) 1, dist (f n (s, t)) o < ρ / 2) →
        ∀ s ∈ Icc (0 : ℝ) 1, dist (f n (s, t')) o < ρ / 2 := by
    filter_upwards [hnear] with n hn j t t' ht ht' o ho hto
    obtain ⟨-, o', ho', ht'o⟩ := hn j t' ht'.1 ht'.2
    suffices h : o' = o by rwa [← h]
    by_contra hne
    have hfar : ∀ (w : W) (o₁ : W), o₁ ∈ Q → o₁ ≠ o → dist w o₁ < ρ / 2 → ρ < dist w o :=
      fun w o₁ ho₁ hne₁ hw => not_le.1 fun hle => hne₁ (hsep o₁ ho₁ o ho
        (by linarith [dist_triangle_left o₁ o w]))
    have hmem : ∀ τ ∈ uIcc t t', InGap n j τ := fun τ hτ =>
      ⟨fun i hi => (le_inf (ht.1 i hi) (ht'.1 i hi)).trans hτ.1,
        fun i hi => hτ.2.trans (sup_le (ht.2 i hi) (ht'.2 i hi))⟩
    have hc : ContinuousOn (fun τ => dist (f n (0, τ)) o) (uIcc t t') := fun τ hτ =>
      ContinuousAt.continuousWithinAt
        ((hn j τ (hmem τ hτ).1 (hmem τ hτ).2).1.dist continuousAt_const)
    obtain ⟨τ, hτ, hτρ⟩ := intermediate_value_uIcc hc (mem_uIcc_of_le
      (by linarith [hto 0 h0]) (hfar _ o' ho' hne (ht'o 0 h0)).le : ρ ∈ _)
    obtain ⟨-, o'', ho'', hτo⟩ := hn j τ (hmem τ hτ).1 (hmem τ hτ).2
    have hd := hτo 0 h0
    by_cases he : o'' = o
    · rw [he] at hd
      linarith
    · linarith [hfar _ o'' ho'' he hd]
  -- next to a window the point is the end of its limit
  obtain ⟨R₁, hR₁, hlo, hhi⟩ : ∃ R₁, R ≤ R₁ ∧
      (∀ j, dist (g j (-R₁)) (a j) < ρ / 4 ∧
        Tendsto (fun n => f n (0, -R₁ + c n j)) atTop (𝓝 (g j (-R₁)))) ∧
      ∀ j, dist (g j R₁) (b j) < ρ / 4 ∧
        Tendsto (fun n => f n (0, R₁ + c n j)) atTop (𝓝 (g j R₁)) := by
    have h1 : ∀ᶠ R₁ in atTop, ∀ j, dist (g j (-R₁)) (a j) < ρ / 4 ∧
        Tendsto (fun n => f n (0, -R₁ + c n j)) atTop (𝓝 (g j (-R₁))) :=
      eventually_all.2 fun j => tendsto_neg_atTop_atBot.eventually
        (((hga j).eventually (ball_mem_nhds _ (by linarith))).and
          (eventually_sup.1 (hconv j)).1)
    have h2 : ∀ᶠ R₁ in atTop, ∀ j, dist (g j R₁) (b j) < ρ / 4 ∧
        Tendsto (fun n => f n (0, R₁ + c n j)) atTop (𝓝 (g j R₁)) :=
      eventually_all.2 fun j => ((hgb j).eventually (ball_mem_nhds _ (by linarith))).and
        (eventually_sup.1 (hconv j)).2
    exact ((eventually_ge_atTop R).and (h1.and h2)).exists
  have hnext : ∀ᶠ n in atTop, ∀ i,
      InGap n i.castSucc (-R₁ + c n i) ∧ InGap n i.succ (R₁ + c n i) ∧
      dist (f n (0, -R₁ + c n i)) (g i (-R₁)) < ρ / 4 ∧
      dist (f n (0, R₁ + c n i)) (g i R₁) < ρ / 4 := by
    have hdrift : ∀ᶠ n in atTop, ∀ i j : Fin k, i < j → c n i + R + |R₁| ≤ c n j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases h : i < j
      · exact ((hgap i j h).eventually_ge_atTop (R + |R₁|)).mono fun n hn _ => by linarith
      · exact Eventually.of_forall fun n h' => absurd h' h
    filter_upwards [hdrift, eventually_all.2 fun i => (hlo i).2 (ball_mem_nhds _ (by linarith :
      0 < ρ / 4)), eventually_all.2 fun i => (hhi i).2 (ball_mem_nhds _ (by linarith :
      0 < ρ / 4))] with n hd hl hh i
    have := le_abs_self R₁
    have := neg_abs_le R₁
    refine ⟨⟨fun l hl' => ?_, fun l hl' => ?_⟩, ⟨fun l hl' => ?_, fun l hl' => ?_⟩, hl i, hh i⟩
    · linarith [hd l i (Fin.castSucc_lt_castSucc_iff.1 hl')]
    · rcases (Fin.castSucc_le_castSucc_iff.1 hl').eq_or_lt with rfl | h
      · linarith
      · linarith [hd i l h]
    · rcases (Fin.castSucc_lt_succ_iff.1 hl').eq_or_lt with rfl | h
      · linarith
      · linarith [hd l i h]
    · linarith [hd i l (Fin.succ_le_castSucc_iff.1 hl')]
  let p : Fin (k + 1) → W := Fin.cases x b
  have hpQ : ∀ j, p j ∈ Q := fun j => Fin.cases hx hb j
  have hgood : ∀ᶠ n in atTop, ∀ j t, InGap n j t →
      ∀ s ∈ Icc (0 : ℝ) 1, dist (f n (s, t)) (p j) < ρ / 2 := by
    filter_upwards [hnear, hconst, hnext] with n hn hc hnx j t ht
    induction j using Fin.cases with
    | zero =>
      obtain ⟨R', hR'⟩ := hbot n (ρ / 2) (half_pos hρ)
      exact hc 0 (min t (-R')) t ⟨fun i hi => absurd hi (Fin.not_lt_zero _),
        fun i hi => (min_le_left _ _).trans (ht.2 i hi)⟩ ht x hx
        fun s hs => hR' (s, min t (-R')) ⟨hs, min_le_right t (-R')⟩
    | succ i =>
      obtain ⟨-, hin, -, hd⟩ := hnx i
      obtain ⟨-, o, ho, ho'⟩ := hn _ _ hin.1 hin.2
      obtain rfl : o = b i := heq o ho _ (hb i) _ ((ho' 0 h0).trans (half_lt_self hρ))
        ((dist_triangle _ _ _).trans_lt (by linarith [(hhi i).1]))
      exact hc _ _ t hin ht _ ho ho'
  refine ⟨p, hpQ, rfl, ?_, fun j => ⟨?_, rfl⟩, hgood.mono fun n hn j t h1 h2 => hn j t ⟨h1, h2⟩⟩
  · obtain ⟨n, hn⟩ := hgood.exists
    obtain ⟨R', hR'⟩ := htop n ρ hρ
    obtain ⟨M, hM⟩ := Finite.exists_le fun i : Fin k => c n i + R
    exact heq _ (hpQ _) _ hy (f n (0, max M R'))
      ((hn (Fin.last k) _ ⟨fun i _ => (hM i).trans (le_max_left _ _),
        fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩ 0 h0).trans (half_lt_self hρ))
      (hR' (0, max M R') ⟨h0, le_max_right M R'⟩)
  · obtain ⟨n, hn, hnx⟩ := (hgood.and hnext).exists
    obtain ⟨hin, -, hd, -⟩ := hnx j
    exact heq _ (ha j) _ (hpQ _) (f n (0, -R₁ + c n j))
      ((dist_triangle _ _ _).trans_lt (by linarith [(hlo j).1]))
      ((hn _ _ hin 0 h0).trans (half_lt_self hρ))

end FloerAnalysis
