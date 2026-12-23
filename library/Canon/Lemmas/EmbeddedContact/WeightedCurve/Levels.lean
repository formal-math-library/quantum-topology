import Canon.Lemmas.EmbeddedContact.WeightedCurve.Jumps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# The levels of a broken limit

A sequence of objects on a line is given by its limits: `lim φ a w` says that the objects with the
numbers `φ n`, moved by `a n`, tend to `w`. Their energies `e n s` below the height `s` are bounded
and nearly increasing, and `cyl q` are the limits without energy. Then a subsequence has finitely
many sequences of shifts whose distances tend to infinity, such that all limits in the gaps between
these are without energy (`EmbeddedContact.exists_levels`).

The main step is the quantum of energy (`EmbeddedContact.exists_jump`): near a limit with energy
the energies increase by at least a fixed amount. So there is a family of such limits with the
largest number of members.

## Main definitions

* `EmbeddedContact.gap`: the points in a gap between numbers, at a distance from these.
-/

open Filter Set Topology

namespace EmbeddedContact

section Energy

variable {e : ℕ → ℝ → ℝ} {L : ℝ} (hL : ∀ n s, |e n s| ≤ L)
  (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε)

include hL hmono

/-- Bounded energies that nearly increase are nearly constant for a long time. -/
theorem exists_nearly_constant {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) : ∃ D, 0 ≤ D ∧
    ∀ᶠ n in atTop, ∀ s, ∃ a ∈ Icc s (s + D), ∀ t ∈ Icc (-T) T, |e n (a + t) - e n a| ≤ η := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * L / η)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 0)
  have hM0 : (0 : ℝ) < M := (by positivity : 0 ≤ 4 * L / η).trans_lt hM
  refine ⟨2 * T * M, by positivity, (hmono (η / 4) (by positivity)).mono fun n hn s => ?_⟩
  let x (i : ℕ) : ℝ := s + 2 * T * i
  obtain ⟨i, hi, h1⟩ : ∃ i ∈ Finset.range M, e n (x (i + 1)) - e n (x i) ≤ 2 * L / M := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by
      rintro rfl
      simp at hM0)) ?_
    rw [Finset.sum_range_sub (fun i => e n (x i)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ hM0.ne']
    linarith [(abs_le.1 (hL n (x M))).2, (abs_le.1 (hL n (x 0))).1]
  have h2 : 2 * L / M ≤ η / 2 := by
    rw [div_lt_iff₀ hη] at hM
    rw [div_le_iff₀ hM0]
    linarith
  have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hi
  have h3 (t) (ht : t ∈ Icc (-T) T) : e n (x i) - η / 4 ≤ e n (x i + T + t) ∧
      e n (x i + T + t) ≤ e n (x (i + 1)) + η / 4 := by
    constructor
    · linarith [hn (x i) (x i + T + t) (by linarith [ht.1])]
    · refine hn _ _ ?_
      have : x (i + 1) = x i + 2 * T := by simp only [x]; push_cast; ring
      linarith [ht.2]
  refine ⟨x i + T, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · have : 0 ≤ 2 * T * i := by positivity
    simp only [x]
    linarith
  · have : 2 * T * (i + 1) ≤ 2 * T * M := by gcongr
    simp only [x]
    linarith
  · have h4 := h3 0 ⟨by linarith, hT⟩
    rw [add_zero] at h4
    rw [abs_le]
    constructor <;> linarith [(h3 t ht).1, (h3 t ht).2, h4.1, h4.2]

end Energy

section Levels

variable {W Q : Type*} {lim : (ℕ → ℕ) → (ℕ → ℝ) → W → Prop} {cyl : Q → W} {A : Q → ℝ}
  {e : ℕ → ℝ → ℝ} {L : ℝ} (hL : ∀ n s, |e n s| ≤ L)
  (hex : ∀ φ a, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, lim (φ ∘ ψ) (a ∘ ψ) w)
  (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε)
  (hcyl : ∀ φ a w, StrictMono φ → lim φ a w →
    (∀ b, Tendsto (fun n => e (φ n) (a n + b) - e (φ n) (a n)) atTop (𝓝 0)) → ∃ q, w = cyl q)
  (hA : ∀ φ a q, StrictMono φ → lim φ a (cyl q) →
    Tendsto (fun n => e (φ n) (a n)) atTop (𝓝 (A q)))

include hL hex hmono hcyl hA

/-- Within a fixed time the energy comes near to that of a limit without energy. -/
theorem exists_near_level {η : ℝ} (hη : 0 < η) : ∃ R, 0 ≤ R ∧ ∀ᶠ n in atTop, ∀ s,
    ∃ t ∈ Icc s (s + R), ∃ c ∈ range A ∩ Icc (-L) L, |e n t - c| < η := by
  by_contra! h
  have h1 (j : ℕ) : ∃ᶠ n in atTop, ∃ a, (∀ t ∈ Icc (-(j : ℝ)) j, |e n (a + t) - e n a| ≤
      1 / ((j : ℝ) + 1)) ∧ ∀ c ∈ range A ∩ Icc (-L) L, η ≤ |e n a - c| := by
    obtain ⟨D, hD, h2⟩ := exists_nearly_constant hL hmono (T := j) (η := 1 / ((j : ℝ) + 1))
      (by positivity) (by positivity)
    refine ((h D hD).and_eventually h2).mono fun n hn => ?_
    obtain ⟨⟨s, hs⟩, h3⟩ := hn
    obtain ⟨a, ha, h4⟩ := h3 s
    exact ⟨a, h4, hs a ha⟩
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose a ha ha' using h2
  obtain ⟨ψ, hψ, w, hw⟩ := hex φ a hφ
  obtain ⟨q, rfl⟩ := hcyl _ _ _ (hφ.comp hψ) hw fun b => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop))
    obtain ⟨N, hN⟩ := exists_nat_ge |b|
    filter_upwards [eventually_ge_atTop N] with n hn
    have h4 : (N : ℝ) ≤ ψ n := Nat.cast_le.2 (hn.trans hψ.le_apply)
    rw [Real.dist_eq, sub_zero]
    exact ha (ψ n) b (abs_le.1 (by linarith))
  have h3 := hA _ _ _ (hφ.comp hψ) hw
  have h4 : A q ∈ range A ∩ Icc (-L) L := ⟨⟨q, rfl⟩, isClosed_Icc.mem_of_tendsto h3
    (.of_forall fun n => abs_le.1 (hL _ _))⟩
  have h5 := (h3.sub_const (A q)).abs
  rw [sub_self, abs_zero] at h5
  exact (ge_of_tendsto h5 (.of_forall fun n => ha' (ψ n) _ h4)).not_gt hη

/-- **The quantum of energy**: near a limit with energy the energy jumps by a fixed amount. -/
theorem exists_jump {ħ : ℝ} (hħ : 0 < ħ) (hfin : ∀ c ∈ range A ∩ Icc (-L) L,
    ∀ c' ∈ range A ∩ Icc (-L) L, c < c' → c + 2 * ħ ≤ c') {φ : ℕ → ℕ} {a : ℕ → ℝ} {w : W}
    (hφ : StrictMono φ) (hw : lim φ a w) (hw' : ∀ q, w ≠ cyl q) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ R, ∀ n,
      e (φ (χ n)) (a (χ n) - R) + ħ ≤ e (φ (χ n)) (a (χ n) + R) := by
  obtain ⟨b, hb⟩ : ∃ b, ¬ Tendsto (fun n => e (φ n) (a n + b) - e (φ n) (a n)) atTop (𝓝 0) := by
    by_contra! h
    obtain ⟨q, hq⟩ := hcyl φ a w hφ hw h
    exact hw' q hq
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ |e (φ n) (a n + b) - e (φ n) (a n)| := by
    by_contra! h
    refine hb (Metric.tendsto_nhds.2 fun ε hε => ?_)
    refine (h ε hε).mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero]
    exact hn
  let η := min (δ / 8) (ħ / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨R, hR, h2⟩ := exists_near_level hL hex hmono hcyl hA hη
  suffices h3 : ∃ᶠ n in atTop, e (φ n) (a n - (|b| + R)) + ħ ≤ e (φ n) (a n + (|b| + R)) by
    obtain ⟨χ, hχ, h4⟩ := extraction_of_frequently_atTop h3
    exact ⟨χ, hχ, _, h4⟩
  refine (h1.and_eventually ((hφ.tendsto_atTop.eventually h2).and
    (hφ.tendsto_atTop.eventually (hmono η hη)))).mono fun n hn => ?_
  obtain ⟨h3, h4, h5⟩ := hn
  obtain ⟨t, ht, c, hc, hct⟩ := h4 (a n - (|b| + R))
  obtain ⟨t', ht', c', hc', hct'⟩ := h4 (a n + |b|)
  have h6 := neg_abs_le b
  have h7 := le_abs_self b
  have h8 : e (φ n) t + δ ≤ e (φ n) t' + 2 * η := by
    have h9 := h5 t (a n) (by linarith [ht.2, abs_nonneg b])
    have h10 := h5 t (a n + b) (by linarith [ht.2])
    have h11 := h5 (a n) t' (by linarith [ht'.1, abs_nonneg b])
    have h12 := h5 (a n + b) t' (by linarith [ht'.1])
    rcases abs_cases (e (φ n) (a n + b) - e (φ n) (a n)) with h13 | h13 <;> linarith
  have h9 := abs_lt.1 hct
  have h10 := abs_lt.1 hct'
  have h11 : η ≤ δ / 8 := min_le_left _ _
  have h12 : η ≤ ħ / 4 := min_le_right _ _
  have h13 := hfin c hc c' hc' (by linarith [h9.1, h9.2, h10.1, h10.2])
  have h14 := h5 (a n - (|b| + R)) t ht.1
  have h15 := h5 t' (a n + (|b| + R)) (by linarith [ht'.2])
  linarith [h9.1, h9.2, h10.1, h10.2]

end Levels

/-- A function that is constant on short intervals is constant. -/
theorem eq_of_steps {X : Type*} {f : ℝ → X} {G : Set ℝ} (hG : G.OrdConnected)
    (h : ∀ s ∈ G, ∀ t ∈ G, s ≤ t → t ≤ s + 1 → f s = f t) {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) :
    f s = f t := by
  wlog hst : s ≤ t
  · exact (this hG h ht hs (le_of_not_ge hst)).symm
  have h1 (N : ℕ) : ∀ t ∈ G, s ≤ t → t ≤ s + N → f s = f t := by
    induction N with
    | zero =>
      intro t ht h1 h2
      rw [le_antisymm h1 (by simpa using h2)]
    | succ N ih =>
      intro t ht h1 h2
      rcases le_total t (s + 1) with h3 | h3
      · exact h s hs t ht h1 h3
      · have h4 : t - 1 ∈ G := hG.out hs ht ⟨by linarith, by linarith⟩
        push_cast at h2
        exact (ih _ h4 (by linarith) (by linarith)).trans
          (h _ h4 _ ht (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_ge (t - s)
  exact h1 N t ht hst (by linarith)

/-- The values of a finite set have a positive distance. -/
theorem exists_quantum {F : Set ℝ} (hF : F.Finite) :
    ∃ ħ > 0, ∀ c ∈ F, ∀ c' ∈ F, c < c' → c + 2 * ħ ≤ c' := by
  have h : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ c ∈ F, ∀ c' ∈ F, c < c' → c + 2 * ħ ≤ c' := by
    refine (eventually_all_finite hF).2 fun c _ => (eventually_all_finite hF).2 fun c' _ => ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < if c < c' then (c' - c) / 2 else 1 by
      split_ifs with h
      · linarith
      · exact one_pos)] with ħ hħ h
    rw [if_pos h] at hħ
    linarith [hħ.2]
  obtain ⟨ħ, h, hħ⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ħ, hħ, h⟩

section Levels

variable {W Q : Type*} {lim : (ℕ → ℕ) → (ℕ → ℝ) → W → Prop}

/-- A common subsequence along which finitely many sequences have limits. -/
theorem exists_limits
    (hsub : ∀ φ a w, lim φ a w → ∀ ψ : ℕ → ℕ, StrictMono ψ → lim (φ ∘ ψ) (a ∘ ψ) w)
    (hex : ∀ φ a, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, lim (φ ∘ ψ) (a ∘ ψ) w)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {k : ℕ} (c : ℕ → Fin k → ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : Fin k → W, ∀ i, lim (φ ∘ ψ) (fun n => c (ψ n) i) (w i) := by
  induction k with
  | zero => exact ⟨id, strictMono_id, Fin.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨ψ, hψ, w, hw⟩ := ih fun n i => c n i.succ
    obtain ⟨χ, hχ, v, hv⟩ := hex (φ ∘ ψ) (fun n => c (ψ n) 0) (hφ.comp hψ)
    exact ⟨ψ ∘ χ, hψ.comp hχ, Fin.cons v w, Fin.cases hv fun i => hsub _ _ _ (hw i) χ hχ⟩

/-- The points of a gap between numbers that have at least the given distance from these. -/
def gap {k : ℕ} (a : Fin k → ℝ) (j : Fin (k + 1)) (K : ℝ) : Set ℝ :=
  {s | (∀ i : Fin k, i.castSucc < j → a i + K ≤ s) ∧ ∀ i : Fin k, j ≤ i.castSucc → s + K ≤ a i}

theorem ordConnected_gap {k : ℕ} (a : Fin k → ℝ) (j : Fin (k + 1)) (K : ℝ) :
    (gap a j K).OrdConnected :=
  ⟨fun _ hs _ ht _ hu => ⟨fun i hi => (hs.1 i hi).trans hu.1,
    fun i hi => (add_le_add_left hu.2 K).trans (ht.2 i hi)⟩⟩

theorem eventually_mem_gap {k : ℕ} {a : ℕ → Fin k → ℝ} {b : ℕ → ℝ} {j : Fin (k + 1)}
    (h₁ : ∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a n i) atTop atTop)
    (h₂ : ∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a n i - b n) atTop atTop) (K : ℝ) :
    ∀ᶠ n in atTop, b n ∈ gap (a n) j K := by
  refine .and (eventually_all.2 fun i => ?_) (eventually_all.2 fun i => ?_)
  · by_cases hi : i.castSucc < j
    · exact ((h₁ i hi).eventually_ge_atTop K).mono fun n hn _ => by linarith
    · exact .of_forall fun n h => (hi h).elim
  · by_cases hi : j ≤ i.castSucc
    · exact ((h₂ i hi).eventually_ge_atTop K).mono fun n hn _ => by linarith
    · exact .of_forall fun n h => (hi h).elim

/-- In each gap there is one label. -/
theorem exists_label [AddAction ℝ W] {near : Q → ℕ → ℝ → Prop} {cyl : Q → W}
    (hsub : ∀ φ a w, lim φ a w → ∀ ψ : ℕ → ℕ, StrictMono ψ → lim (φ ∘ ψ) (a ∘ ψ) w)
    (hadd : ∀ φ a w, lim φ a w → ∀ (b : ℕ → ℝ) (c : ℝ), Tendsto b atTop (𝓝 c) →
      lim φ (a + b) (c +ᵥ w))
    (hex : ∀ φ a, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, lim (φ ∘ ψ) (a ∘ ψ) w)
    (hinv : ∀ (c : ℝ) q, c +ᵥ cyl q = cyl q)
    (hnear : ∀ φ a q, StrictMono φ → lim φ a (cyl q) →
      ∀ᶠ n in atTop, ∀ q', near q' (φ n) (a n) ↔ q' = q)
    {k : ℕ} {φ : ℕ → ℕ} {a : ℕ → Fin k → ℝ} {j : Fin (k + 1)} (hφ : StrictMono φ)
    (hgap : ∀ (ψ : ℕ → ℕ) (b : ℕ → ℝ) (v : W), StrictMono ψ →
      (∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a (ψ n) i) atTop atTop) →
      (∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a (ψ n) i - b n) atTop atTop) →
      lim (φ ∘ ψ) b v → ∃ q, v = cyl q) :
    ∃ K, ∀ᶠ n in atTop, ∀ s ∈ gap (a n) j K, ∀ t ∈ gap (a n) j K, ∀ q,
      near q (φ n) s ↔ near q (φ n) t := by
  by_contra! h
  have h1 (K : ℕ) : ∃ᶠ n in atTop, ∃ s ∈ gap (a n) j K, ∃ t ∈ gap (a n) j K, s ≤ t ∧ t ≤ s + 1 ∧
      ∃ q, ¬ (near q (φ n) s ↔ near q (φ n) t) := by
    refine (h K).mono fun n hn => ?_
    by_contra! h2
    obtain ⟨s, hs, t, ht, q, hq⟩ := hn
    have h3 := eq_of_steps (f := fun s => near q (φ n) s) (ordConnected_gap (a n) j K)
      (fun s hs t ht h3 h4 => propext (h2 s hs t ht h3 h4 q)) hs ht
    rw [h3] at hq
    tauto
  obtain ⟨χ, hχ, h2⟩ := extraction_forall_of_frequently h1
  choose s hs t ht hst hst' q hq using h2
  obtain ⟨ψ, hψ, w, hw⟩ := hex (φ ∘ χ) s (hφ.comp hχ)
  obtain ⟨c, -, θ, hθ, hc⟩ := isCompact_Icc.tendsto_subseq (x := fun n => t (ψ n) - s (ψ n))
    (s := Icc 0 1) fun n => ⟨sub_nonneg.2 (hst _), by linarith [hst' (ψ n)]⟩
  have hm := (hχ.comp (hψ.comp hθ))
  have h3 := hsub _ _ _ hw θ hθ
  have h4 : Tendsto (fun n => ((ψ (θ n) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hψ.comp hθ).tendsto_atTop
  obtain ⟨q', rfl⟩ := hgap _ _ _ hm (fun i hi => tendsto_atTop_mono (fun n => by
      have := (hs (ψ (θ n))).1 i hi
      simp only [Function.comp_apply]
      linarith) h4) (fun i hi => tendsto_atTop_mono (fun n => by
      have := (hs (ψ (θ n))).2 i hi
      simp only [Function.comp_apply]
      linarith) h4) h3
  have h5 := hadd _ _ _ h3 _ _ hc
  rw [hinv] at h5
  obtain ⟨n, h6, h7⟩ := ((hnear _ _ _ (hφ.comp hm) h3).and (hnear _ _ _ (hφ.comp hm) h5)).exists
  refine hq (ψ (θ n)) ((h6 _).trans ?_)
  have h8 := (h7 (q (ψ (θ n)))).symm
  simpa using h8

end Levels


/-- **The levels of a broken limit**: a subsequence has finitely many sequences of shifts with
limits whose distances tend to infinity, and all limits in between are without energy. -/
theorem exists_levels {W Q : Type*} [AddAction ℝ W] {lim : (ℕ → ℕ) → (ℕ → ℝ) → W → Prop}
    {near : Q → ℕ → ℝ → Prop} {cyl : Q → W} {A : Q → ℝ} {e : ℕ → ℝ → ℝ} {L : ℝ} {p m : Q}
    (hsub : ∀ φ a w, lim φ a w → ∀ ψ : ℕ → ℕ, StrictMono ψ → lim (φ ∘ ψ) (a ∘ ψ) w)
    (hadd : ∀ φ a w, lim φ a w → ∀ (b : ℕ → ℝ) (c : ℝ), Tendsto b atTop (𝓝 c) →
      lim φ (a + b) (c +ᵥ w))
    (hex : ∀ φ a, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, lim (φ ∘ ψ) (a ∘ ψ) w)
    (hinv : ∀ (c : ℝ) q, c +ᵥ cyl q = cyl q) (hL : ∀ n s, |e n s| ≤ L)
    (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε)
    (hcyl : ∀ φ a w, StrictMono φ → lim φ a w →
      (∀ b, Tendsto (fun n => e (φ n) (a n + b) - e (φ n) (a n)) atTop (𝓝 0)) → ∃ q, w = cyl q)
    (hA : ∀ φ a q, StrictMono φ → lim φ a (cyl q) →
      Tendsto (fun n => e (φ n) (a n)) atTop (𝓝 (A q)))
    (hfin : (range A ∩ Icc (-L) L).Finite)
    (hnear : ∀ φ a q, StrictMono φ → lim φ a (cyl q) →
      ∀ᶠ n in atTop, ∀ q', near q' (φ n) (a n) ↔ q' = q)
    (hp : ∀ᶠ n in atTop, ∀ᶠ s in atTop, near p n s)
    (hm : ∀ᶠ n in atTop, ∀ᶠ s in atBot, near m n s) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (w : Fin k → W) (q : Fin (k + 1) → Q),
      StrictMono φ ∧ q 0 = m ∧ q (Fin.last k) = p ∧ StrictMono (A ∘ q) ∧
      (∀ i, lim φ (fun n => a n i) (w i)) ∧
      (∀ i j, i < j → Tendsto (fun n => a n j - a n i) atTop atTop) ∧
      ∀ (ψ : ℕ → ℕ) (b : ℕ → ℝ) (j : Fin (k + 1)) (v : W), StrictMono ψ →
        (∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a (ψ n) i) atTop atTop) →
        (∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a (ψ n) i - b n) atTop atTop) →
          lim (φ ∘ ψ) b v → v = cyl (q j) := by
  obtain ⟨ħ, hħ, hfin'⟩ := exists_quantum hfin
  obtain ⟨k, φ, a, g, w, v, ha, hmax, hg, hg', hw, hv⟩ : ∃ (k : ℕ) (φ : ℕ → ℕ) (a : ℕ → Fin k → ℝ)
      (g : Fin (k + 1) → ℕ → ℝ) (w : Fin k → W) (v : Fin (k + 1) → W), HasJumps e ħ φ a ∧
      (∀ (φ' : ℕ → ℕ) (a' : ℕ → Fin (k + 1) → ℝ), ¬ HasJumps e ħ φ' a') ∧
      (∀ (j) (i : Fin k), i.castSucc < j → Tendsto (fun n => g j n - a n i) atTop atTop) ∧
      (∀ (j) (i : Fin k), j ≤ i.castSucc → Tendsto (fun n => a n i - g j n) atTop atTop) ∧
      (∀ i, lim φ (fun n => a n i) (w i)) ∧ ∀ j, lim φ (g j) (v j) := by
    obtain ⟨k, φ, a, ha, hmax⟩ := exists_hasJumps hL hmono hħ
    choose g hg hg' using fun j => exists_gap ha.tendsto j
    obtain ⟨χ, hχ, w, hw⟩ := exists_limits hsub hex ha.strictMono a
    obtain ⟨θ, hθ, v, hv⟩ := exists_limits hsub hex (ha.strictMono.comp hχ) fun n j => g j (χ n)
    have h1 := hχ.comp hθ
    exact ⟨k, φ ∘ χ ∘ θ, a ∘ χ ∘ θ, fun j => g j ∘ χ ∘ θ, w, v, ha.comp h1, hmax,
      fun j i hi => (hg j i hi).comp h1.tendsto_atTop,
      fun j i hi => (hg' j i hi).comp h1.tendsto_atTop, fun i => hsub _ _ _ (hw i) θ hθ, hv⟩
  have hgap (j : Fin (k + 1)) (ψ : ℕ → ℕ) (b : ℕ → ℝ) (v : W) (hψ : StrictMono ψ)
      (h1 : ∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a (ψ n) i) atTop atTop)
      (h2 : ∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a (ψ n) i - b n) atTop atTop)
      (hv : lim (φ ∘ ψ) b v) : ∃ q, v = cyl q := by
    by_contra! hv'
    obtain ⟨χ, hχ, R, hR⟩ := exists_jump hL hex hmono hcyl hA hħ hfin'
      (ha.strictMono.comp hψ) hv hv'
    exact hmax _ _ (((ha.comp hψ).comp hχ).insertNth (b := b ∘ χ) (j := j)
      (fun i hi => (h1 i hi).comp hχ.tendsto_atTop) (fun i hi => (h2 i hi).comp hχ.tendsto_atTop)
      ⟨R, .of_forall hR⟩)
  choose q hq using fun j => hgap j id (g j) (v j) strictMono_id (hg j) (hg' j) (hv j)
  obtain rfl : v = fun j => cyl (q j) := funext hq
  have hlabel (j) := exists_label hsub hadd hex hinv hnear ha.strictMono (hgap j)
  refine ⟨φ, k, a, w, q, ha.strictMono, ?_, ?_, Fin.strictMono_iff_lt_succ.2 fun i => ?_, hw,
    ha.tendsto, fun ψ b j v hψ h1 h2 h3 => ?_⟩
  · obtain ⟨K, hK⟩ := hlabel 0
    obtain ⟨n, h1, h2, h3, h4⟩ := (hK.and ((eventually_mem_gap (hg 0) (hg' 0) K).and
      ((hnear _ _ _ ha.strictMono (hv 0)).and (ha.strictMono.tendsto_atTop.eventually hm)))).exists
    obtain ⟨s, h5, h6⟩ := (h4.and (eventually_le_atBot (g 0 n))).exists
    refine ((h3 m).1 ((h1 s ⟨fun i hi => (Fin.not_lt_zero _ hi).elim, fun i hi => ?_⟩ _ h2 m).1
      h5)).symm
    linarith [h2.2 i hi]
  · obtain ⟨K, hK⟩ := hlabel (Fin.last k)
    obtain ⟨n, h1, h2, h3, h4⟩ := (hK.and ((eventually_mem_gap (hg _) (hg' _) K).and
      ((hnear _ _ _ ha.strictMono (hv _)).and (ha.strictMono.tendsto_atTop.eventually hp)))).exists
    obtain ⟨s, h5, h6⟩ := (h4.and (eventually_ge_atTop (g (Fin.last k) n))).exists
    refine ((h3 p).1 ((h1 s ⟨fun i hi => ?_,
      fun i hi => (hi.not_gt (Fin.castSucc_lt_last i)).elim⟩ _ h2 p).1 h5)).symm
    linarith [h2.1 i hi]
  · obtain ⟨R, hR⟩ := ha.jump i
    have h1 : A (q i.castSucc) ≤ A (q i.succ) - ħ / 2 := by
      refine le_of_tendsto_of_tendsto (hA _ _ _ ha.strictMono (hv i.castSucc))
        ((hA _ _ _ ha.strictMono (hv i.succ)).sub_const _) ?_
      filter_upwards [hR, ha.strictMono.tendsto_atTop.eventually (hmono (ħ / 4) (by positivity)),
        (hg' i.castSucc i le_rfl).eventually_ge_atTop R,
        (hg i.succ i Fin.castSucc_lt_succ).eventually_ge_atTop R] with n h2 h3 h4 h5
      linarith [h3 (g i.castSucc n) (a n i - R) (by linarith),
        h3 (a n i + R) (g i.succ n) (by linarith)]
    simp only [Function.comp_apply]
    linarith
  · obtain ⟨q', rfl⟩ := hgap j ψ b v hψ h1 h2 h3
    obtain ⟨K, hK⟩ := hlabel j
    obtain ⟨n, h4, h5, h6, h7, h8⟩ := ((hψ.tendsto_atTop.eventually hK).and
      ((eventually_mem_gap h1 h2 K).and ((hψ.tendsto_atTop.eventually (eventually_mem_gap (hg j)
        (hg' j) K)).and ((hnear _ _ _ (ha.strictMono.comp hψ) h3).and
          (hψ.tendsto_atTop.eventually (hnear _ _ _ ha.strictMono (hv j))))))).exists
    rw [(h8 q').1 ((h4 _ h5 _ h6 q').1 ((h7 q').2 rfl))]

end EmbeddedContact
