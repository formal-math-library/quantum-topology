/-
The value of a crossing cocycle on a curve which crosses the two-sided set finitely many times.
-/
import Canon.Lemmas.Covering.TwistInvariance

/-!
# Counting the crossings of a curve with a two-sided set

Let `Θ` be a crossing cocycle of a closed set `L` inside a set `Y`, with side function `c` on
the neighbourhood `N` of `L` (`Separation.exists_crossing_cocycle_on`): a cocycle with values in
the integers on the paths inside `Y` which is trivial on the paths of `Y` off `L` and whose
value on a path of `Y` inside `N` is the difference at its two ends of the function which is
`0` where `c` is negative and `1` elsewhere.

* `Separation.segOn_eq_one_of_forall_notMem`: the cocycle is trivial on a segment of a curve
  inside `Y` which does not meet `L`.
* `Separation.segOn_eq_ofAdd_of_crossing`: on a segment of a curve inside `Y` which meets `L`
  at one time only, in its interior, passing there from the side where `c` is negative to the
  other side, the cocycle takes the value `1`; in the other direction, the value `-1`.
* `Separation.segOn_eq_ofAdd_sum_of_crossings`: on a segment of a curve inside `Y` which meets
  `L` at finitely many times, in its interior, the cocycle takes the value of the number of
  crossings from the negative side minus the number of crossings in the other direction.
-/

open Set Filter Topology VanKampen

namespace Separation

variable {X : Type*} [TopologicalSpace X] {Y L N : Set X} {c : X → ℝ}
  {Θ : ∀ a b : X, Path a b → Multiplicative ℤ} {F : ℝ → X} {a b : ℝ}

/-- A function on the paths which is trivial on the paths of `Y` off `L` is trivial on every
segment of a curve inside `Y` which does not meet `L`. -/
theorem segOn_eq_one_of_forall_notMem {H : Type*} [Group H] {Θ : ∀ a b : X, Path a b → H}
    (hΘL : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∉ L) → Θ _ _ p = 1)
    (hF : ContinuousOn F (uIcc a b)) (hFY : ∀ t ∈ uIcc a b, F t ∈ Y)
    (hFL : ∀ t ∈ uIcc a b, F t ∉ L) : segOn Θ F a b = 1 := by
  rw [segOn_eq Θ hF]
  exact hΘL _ (fun t => hFY _ (FundamentalGroup.add_mul_sub_mem_uIcc a b t))
    fun t => hFL _ (FundamentalGroup.add_mul_sub_mem_uIcc a b t)

/-- **One crossing.**  Let `Θ` be a crossing cocycle of the set `L` inside `Y`, with side
function `c` on the open neighbourhood `N` of the part of `L` in `Y`.  Let `F` be a curve which
is continuous on the segment from `a` to `b`, lies in `Y` there, and meets `L` there at the time
`τ` only, with `a < τ < b`.  If `c` is negative along `F` just before `τ` and not negative just
after `τ` (the flag `δ` is `true`), then the value of `Θ` on the segment of `F` from `a` to `b`
is `1`; if `c` is not negative just before `τ` and negative just after (the flag is `false`),
then the value is `-1`. -/
theorem segOn_eq_ofAdd_of_crossing (hN : IsOpen N) (hLN : L ∩ Y ⊆ N) (hΘ : IsCocycleOn Y Θ)
    (hΘL : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∉ L) → Θ _ _ p = 1)
    (hΘN : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∈ N) → Θ _ _ p =
      Multiplicative.ofAdd ((if c b < 0 then 0 else 1) - if c a < 0 then 0 else 1 : ℤ))
    {τ : ℝ} (haτ : a < τ) (hτb : τ < b) (hF : ContinuousOn F (Icc a b))
    (hFY : ∀ t ∈ Icc a b, F t ∈ Y) (hτ : F τ ∈ L) (hFL : ∀ t ∈ Icc a b, F t ∈ L → t = τ)
    {δ : Bool} (hleft : ∀ᶠ t in 𝓝[<] τ, (c (F t) < 0 ↔ δ = true))
    (hright : ∀ᶠ t in 𝓝[>] τ, (c (F t) < 0 ↔ δ = false)) :
    segOn Θ F a b = Multiplicative.ofAdd (if δ then 1 else -1 : ℤ) := by
  have hτab : τ ∈ Icc a b := ⟨haτ.le, hτb.le⟩
  -- a short segment around the crossing, inside the neighbourhood
  have hNt : ∀ᶠ t in 𝓝 τ, F t ∈ N :=
    (hF.continuousAt (Icc_mem_nhds haτ hτb)) (hN.mem_nhds (hLN ⟨hτ, hFY τ hτab⟩))
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 hNt
  obtain ⟨l, hl, h2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hleft
  obtain ⟨r, hr, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hright
  have hl' : l < τ := hl
  have hr' : τ < r := hr
  set u : ℝ := (max (max l a) (τ - ε₁) + τ) / 2 with hu
  set v : ℝ := (min (min r b) (τ + ε₁) + τ) / 2 with hv
  have hmax : max (max l a) (τ - ε₁) < τ := max_lt (max_lt hl' haτ) (by linarith)
  have hmin : τ < min (min r b) (τ + ε₁) := lt_min (lt_min hr' hτb) (by linarith)
  have hlu : l < u := by
    have := (le_max_left l a).trans (le_max_left (max l a) (τ - ε₁))
    rw [hu]; linarith
  have hau : a < u := by
    have := (le_max_right l a).trans (le_max_left (max l a) (τ - ε₁))
    rw [hu]; linarith
  have hεu : τ - ε₁ < u := by
    have := le_max_right (max l a) (τ - ε₁)
    rw [hu]; linarith
  have huτ : u < τ := by rw [hu]; linarith
  have hvr : v < r := by
    have := (min_le_left (min r b) (τ + ε₁)).trans (min_le_left r b)
    rw [hv]; linarith
  have hvb : v < b := by
    have := (min_le_left (min r b) (τ + ε₁)).trans (min_le_right r b)
    rw [hv]; linarith
  have hvε : v < τ + ε₁ := by
    have := min_le_right (min r b) (τ + ε₁)
    rw [hv]; linarith
  have hτv : τ < v := by rw [hv]; linarith
  have hmaps : MapsTo F (Icc a b) Y := fun t ht => hFY t ht
  have hua : u ∈ Icc a b := ⟨hau.le, by linarith⟩
  have hva : v ∈ Icc a b := ⟨by linarith, hvb.le⟩
  -- the two outer segments do not meet the set
  have e1 : segOn Θ F a u = 1 := by
    have hsub : uIcc a u ⊆ Icc a b := by
      rw [uIcc_of_le hau.le]
      exact Icc_subset_Icc le_rfl (by linarith)
    refine segOn_eq_one_of_forall_notMem hΘL (hF.mono hsub) (fun t ht => hFY t (hsub ht))
      fun t ht htL => ?_
    have h := hFL t (hsub ht) htL
    rw [uIcc_of_le hau.le] at ht
    linarith [ht.2]
  have e3 : segOn Θ F v b = 1 := by
    have hsub : uIcc v b ⊆ Icc a b := by
      rw [uIcc_of_le hvb.le]
      exact Icc_subset_Icc (by linarith) le_rfl
    refine segOn_eq_one_of_forall_notMem hΘL (hF.mono hsub) (fun t ht => hFY t (hsub ht))
      fun t ht htL => ?_
    have h := hFL t (hsub ht) htL
    rw [uIcc_of_le hvb.le] at ht
    linarith [ht.1]
  -- the middle segment lies in the neighbourhood
  have e2 : segOn Θ F u v = Multiplicative.ofAdd (if δ then 1 else -1 : ℤ) := by
    have huv : u ≤ v := by linarith
    have hsub : uIcc u v ⊆ Icc a b := by
      rw [uIcc_of_le huv]
      exact Icc_subset_Icc hau.le hvb.le
    rw [segOn_eq Θ (hF.mono hsub), hΘN _
      (fun t => hFY _ (hsub (FundamentalGroup.add_mul_sub_mem_uIcc u v t))) fun t => ?_]
    · have hcu : c (F u) < 0 ↔ δ = true := h2 ⟨hlu, huτ⟩
      have hcv : c (F v) < 0 ↔ δ = false := h3 ⟨hτv, hvr⟩
      cases δ
      · rw [if_pos (hcv.2 rfl), if_neg (by simpa using hcu)]
        simp
      · rw [if_neg (by simpa using hcv), if_pos (hcu.2 rfl)]
        simp
    · have ht := FundamentalGroup.add_mul_sub_mem_uIcc u v t
      rw [uIcc_of_le huv] at ht
      refine h1 ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  rw [← hΘ.segOn_mul_segOn ordConnected_Icc hF hmaps (left_mem_Icc.2 (haτ.le.trans hτb.le)) hua
      (right_mem_Icc.2 (haτ.le.trans hτb.le)),
    ← hΘ.segOn_mul_segOn ordConnected_Icc hF hmaps hua hva
      (right_mem_Icc.2 (haτ.le.trans hτb.le)), e1, e2, e3, one_mul, mul_one]

/-- **Counting crossings.**  Let `Θ` be a crossing cocycle of the set `L` inside `Y`, with side
function `c` on the open neighbourhood `N` of the part of `L` in `Y`.  Let `F` be a curve which
is continuous on the segment from `a` to `b`, lies in `Y` there, and meets `L` there exactly at
the times of a finite set `S` of times strictly between `a` and `b`.  At each time `τ` of `S`
let `c` be negative along `F` just before `τ` and not negative just after (the flag `δ τ` is
`true`), or not negative just before and negative just after (the flag is `false`).  Then the
value of `Θ` on the segment of `F` from `a` to `b` is the number of times of the first kind
minus the number of times of the second kind. -/
theorem segOn_eq_ofAdd_sum_of_crossings (hN : IsOpen N) (hLN : L ∩ Y ⊆ N)
    (hΘ : IsCocycleOn Y Θ)
    (hΘL : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∉ L) → Θ _ _ p = 1)
    (hΘN : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y) → (∀ t, p t ∈ N) → Θ _ _ p =
      Multiplicative.ofAdd ((if c b < 0 then 0 else 1) - if c a < 0 then 0 else 1 : ℤ))
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (hFY : ∀ t ∈ Icc a b, F t ∈ Y)
    {S : Finset ℝ} (hS : ∀ τ ∈ S, τ ∈ Ioo a b) (hFL : ∀ t ∈ Icc a b, F t ∈ L ↔ t ∈ S)
    {δ : ℝ → Bool} (hleft : ∀ τ ∈ S, ∀ᶠ t in 𝓝[<] τ, (c (F t) < 0 ↔ δ τ = true))
    (hright : ∀ τ ∈ S, ∀ᶠ t in 𝓝[>] τ, (c (F t) < 0 ↔ δ τ = false)) :
    segOn Θ F a b = Multiplicative.ofAdd (∑ τ ∈ S, if δ τ then 1 else -1 : ℤ) := by
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    rw [Finset.sum_empty, ofAdd_zero]
    refine segOn_eq_one_of_forall_notMem hΘL (by rwa [uIcc_of_le hab])
      (fun t ht => hFY t (by rwa [uIcc_of_le hab] at ht)) fun t ht htL => ?_
    rw [uIcc_of_le hab] at ht
    simpa using (hFL t ht).1 htL
  | insert τ S hmax ih =>
    have hτ : τ ∈ Ioo a b := hS τ (Finset.mem_insert_self τ S)
    have hτS : τ ∉ S := fun h => lt_irrefl τ (hmax τ h)
    -- a time between the earlier crossings and the last one
    obtain ⟨u, hau, huτ, hu⟩ : ∃ u, a < u ∧ u < τ ∧ ∀ x ∈ S, x < u := by
      have hne : (insert a S).Nonempty := Finset.insert_nonempty a S
      have hlt : (insert a S).max' hne < τ := by
        rw [Finset.max'_lt_iff]
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hτ.1
        · exact hmax x hx
      refine ⟨((insert a S).max' hne + τ) / 2, ?_, by linarith, fun x hx => ?_⟩
      · have := Finset.le_max' (insert a S) a (Finset.mem_insert_self a S)
        linarith
      · have := Finset.le_max' (insert a S) x (Finset.mem_insert_of_mem hx)
        linarith
    have hub : u ≤ b := by linarith [hτ.2]
    have hsub₁ : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl hub
    have hsub₂ : Icc u b ⊆ Icc a b := Icc_subset_Icc hau.le le_rfl
    have e1 : segOn Θ F a u = Multiplicative.ofAdd (∑ τ ∈ S, if δ τ then 1 else -1 : ℤ) := by
      refine ih hau.le (hF.mono hsub₁) (fun t ht => hFY t (hsub₁ ht))
        (fun x hx => ⟨(hS x (Finset.mem_insert_of_mem hx)).1, hu x hx⟩) (fun t ht => ?_)
        (fun x hx => hleft x (Finset.mem_insert_of_mem hx))
        fun x hx => hright x (Finset.mem_insert_of_mem hx)
      rw [hFL t (hsub₁ ht), Finset.mem_insert]
      exact ⟨fun h => h.resolve_left fun h' => by linarith [ht.2], Or.inr⟩
    have e2 : segOn Θ F u b = Multiplicative.ofAdd (if δ τ then 1 else -1 : ℤ) := by
      refine segOn_eq_ofAdd_of_crossing hN hLN hΘ hΘL hΘN huτ hτ.2 (hF.mono hsub₂)
        (fun t ht => hFY t (hsub₂ ht))
        ((hFL τ ⟨hτ.1.le, hτ.2.le⟩).2 (Finset.mem_insert_self τ S)) (fun t ht htL => ?_)
        (hleft τ (Finset.mem_insert_self τ S)) (hright τ (Finset.mem_insert_self τ S))
      rcases Finset.mem_insert.1 ((hFL t (hsub₂ ht)).1 htL) with h | h
      · exact h
      · linarith [hu t h, ht.1]
    rw [← hΘ.segOn_mul_segOn ordConnected_Icc hF (fun t ht => hFY t ht) (left_mem_Icc.2 hab)
      (⟨hau.le, hub⟩ : u ∈ Icc a b) (right_mem_Icc.2 hab), e1, e2, Finset.sum_insert hτS,
      ← ofAdd_add, add_comm]

end Separation
