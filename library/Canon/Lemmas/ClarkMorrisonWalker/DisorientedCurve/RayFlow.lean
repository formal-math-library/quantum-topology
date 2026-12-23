/-
Flows whose fixed points are left and entered along rays.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Flows from sources to sinks

Let a flow on a compact space have fixed points that are left along rays or entered along rays, and
let all other orbits be open.  An orbit that is not closed leaves a fixed point along one ray and
enters a fixed point along one ray, and every ray belongs to one such orbit.  So the rays that leave
correspond to the rays that enter.

## Main definitions

* `ClarkMorrisonWalker.IsRaySystem`: rays along which a flow leaves its fixed points.
* `ClarkMorrisonWalker.IsRayFlow`: the flows described above.

## Main results

* `ClarkMorrisonWalker.IsRayFlow.exists_source`: an orbit that is not closed contains a ray.
* `ClarkMorrisonWalker.IsRayFlow.exists_equiv`: rays that leave correspond to rays that enter.
-/

open Set Filter Function Topology

noncomputable section

namespace ClarkMorrisonWalker

variable {A B M : Type*}

/-- The rays `r i`, for times between `0` and `1`, are disjoint, and the flow `Θ` runs along them
away from their starting points: backwards it shrinks the time exponentially. -/
structure IsRaySystem (Θ : ℝ → M → M) (r : A → ℝ → M) : Prop where
  eq_and_eq : ∀ {i j s t}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → r i s = r j t → i = j ∧ s = t
  flow : ∀ i {s t}, s ∈ Ioo (0 : ℝ) 1 → t ≤ 0 → Θ t (r i s) = r i (s * Real.exp t)

/-- The flow `Θ` has the fixed points `F`; the rays `a i` leave them, the rays `b i` enter them, and
these are all points near the fixed points.  The other orbits are open. -/
structure IsRayFlow [TopologicalSpace M] (F : Set M) (Θ : ℝ → M → M) (a : A → ℝ → M)
    (b : B → ℝ → M) : Prop where
  zero : ∀ x, Θ 0 x = x
  add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  mem_of_mem : ∀ t x, Θ t x ∈ F → x ∈ F
  orbit_mem_nhds : ∀ x ∉ F, ∀ ε > 0, (fun t => Θ t x) '' Ioo (-ε) ε ∈ 𝓝 x
  source : IsRaySystem Θ a
  sink : IsRaySystem (fun t => Θ (-t)) b
  source_notMem : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, a i s ∉ F
  sink_notMem : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, b i s ∉ F
  eventually : ∀ x ∈ F, ∀ᶠ y in 𝓝 x, y ∈ F ∨ (∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, a i s = y) ∨
    ∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, b i s = y

namespace IsRayFlow

variable [TopologicalSpace M] {F : Set M} {Θ : ℝ → M → M} {a : A → ℝ → M} {b : B → ℝ → M}
  {x : M}

/-- The flow run backwards. -/
theorem reverse (h : IsRayFlow F Θ a b) : IsRayFlow F (fun t => Θ (-t)) b a where
  zero x := by rw [neg_zero, h.zero]
  add s t x := by rw [neg_add, h.add]
  mem_of_mem t := h.mem_of_mem (-t)
  orbit_mem_nhds x hx ε hε := by
    refine mem_of_superset (h.orbit_mem_nhds x hx ε hε) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_lt_neg ht.2, by linarith [ht.1]⟩, by simp⟩
  source := h.sink
  sink := by simpa using h.source
  source_notMem := h.sink_notMem
  sink_notMem := h.source_notMem
  eventually x hx := (h.eventually x hx).mono fun _ => Or.imp_right Or.symm

variable (h : IsRayFlow F Θ a b)
include h

/-- An orbit runs along at most one of the rays that leave the fixed points, and only once. -/
theorem eq_and_eq_of_source {i j : A} {s s' t t' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (ht : Θ t x = a i s) (ht' : Θ t' x = a j s') :
    i = j ∧ s * Real.exp (-t) = s' * Real.exp (-t') := by
  have key {i : A} {s t T : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : Θ t x = a i s) (hT : T ≤ t) :
      Θ T x = a i (s * Real.exp (T - t)) ∧ s * Real.exp (T - t) ∈ Ioo (0 : ℝ) 1 := by
    have h1 := Real.exp_le_one_iff.2 (sub_nonpos.2 hT)
    have h0 := Real.exp_pos (T - t)
    refine ⟨?_, mul_pos hs.1 h0, by nlinarith [hs.1, hs.2]⟩
    rw [← h.source.flow i hs (sub_nonpos.2 hT), ← ht, ← h.add, sub_add_cancel]
  obtain ⟨h1, h2⟩ := key hs ht (min_le_left t t')
  obtain ⟨h3, h4⟩ := key hs' ht' (min_le_right t t')
  obtain ⟨rfl, h5⟩ := h.source.eq_and_eq h2 h4 (h1.symm.trans h3)
  refine ⟨rfl, ?_⟩
  rw [Real.exp_sub, Real.exp_sub] at h5
  have h6 := Real.exp_pos (min t t')
  rw [Real.exp_neg, Real.exp_neg]
  have h7 := mul_left_cancel₀ h6.ne' (a := Real.exp (min t t')) (b := s * (Real.exp t)⁻¹)
    (c := s' * (Real.exp t')⁻¹)
  exact h7 (by rw [div_eq_mul_inv, div_eq_mul_inv] at h5; linarith)

/-- An orbit that contains a ray is not closed. -/
theorem injective_of_source {i : A} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : Θ t x = a i s) :
    Injective fun t => Θ t x := fun u v huv => by
  have h1 : Θ (t - u + v) x = a i s := by
    rw [h.add, ← (show Θ u x = Θ v x from huv), ← h.add, sub_add_cancel, ht]
  have h2 := Real.exp_injective (mul_left_cancel₀ hs.1.ne' (h.eq_and_eq_of_source hs hs ht h1).2)
  linarith

/-- The flow runs through the whole ray. -/
theorem flow_source (i : A) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) :
    Θ (Real.log s - Real.log s') (a i s') = a i s := by
  have key {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) (hss : s ≤ s') :
      Θ (Real.log s - Real.log s') (a i s') = a i s := by
    rw [h.source.flow i hs' (sub_nonpos.2 (Real.log_le_log hs.1 hss)), Real.exp_sub,
      Real.exp_log hs.1, Real.exp_log hs'.1, mul_div_cancel₀ _ hs'.1.ne']
  rcases le_total s s' with hss | hss
  · exact key hs hs' hss
  · rw [← key hs' hs hss, ← h.add, sub_add_sub_cancel, sub_self, h.zero]

/-- **An orbit that is not closed enters a fixed point** along a ray. -/
theorem exists_sink [CompactSpace M] (hx : x ∉ F) (hinj : Injective fun t => Θ t x) :
    ∃ i t, ∃ s ∈ Ioo (0 : ℝ) 1, Θ t x = b i s := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => Θ n x) atTop)
  have hfreq : ∀ {P : M → Prop}, (∀ᶠ z in 𝓝 y, P z) → ∀ N : ℕ, ∃ n ≥ N, P (Θ n x) :=
    fun hP N => frequently_atTop.1 (mapClusterPt_iff_frequently.1 hy _ hP) N
  by_cases hyF : y ∈ F
  · by_contra hne
    have hs : ∀ N : ℕ, ∃ n ≥ N, ∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, Θ n x = a i s := fun N => by
      obtain ⟨n, hn, h1 | ⟨i, s, hs, h1⟩ | ⟨i, s, hs, h1⟩⟩ := hfreq (h.eventually y hyF) N
      · exact absurd (h.mem_of_mem _ _ h1) hx
      · exact ⟨n, hn, i, s, hs, h1.symm⟩
      · exact absurd ⟨i, n, s, hs, h1.symm⟩ hne
    obtain ⟨n, -, i, s, hs0, hn⟩ := hs 0
    obtain ⟨N, hN⟩ := exists_nat_gt (n - Real.log s)
    obtain ⟨m, hm, j, s', hs', hm'⟩ := hs N
    have h1 := (h.eq_and_eq_of_source hs0 hs' hn hm').2
    have h2 : (N : ℝ) ≤ m := by exact_mod_cast hm
    have h3 : Real.exp (-m) < Real.exp (Real.log s - n) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_sub, Real.exp_log hs0.1, div_eq_mul_inv, ← Real.exp_neg, h1] at h3
    nlinarith [hs'.2, Real.exp_pos (-(m : ℝ))]
  · have hs := hfreq (h.orbit_mem_nhds y hyF (1 / 2) (by norm_num))
    obtain ⟨n, -, t, ht, hn⟩ := hs 0
    obtain ⟨m, hm, t', ht', hm'⟩ := hs (n + 1)
    have key {k : ℕ} {u : ℝ} (hu : Θ u y = Θ k x) : y = Θ (-u + k) x := by
      rw [h.add, ← hu, ← h.add, neg_add_cancel, h.zero]
    have h1 := hinj ((key hn).symm.trans (key hm'))
    have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hm
    linarith [ht.1, ht'.2]

/-- An orbit that is not closed leaves a fixed point along a ray. -/
theorem exists_source [CompactSpace M] (hx : x ∉ F) (hinj : Injective fun t => Θ t x) :
    ∃ i t, ∃ s ∈ Ioo (0 : ℝ) 1, Θ t x = a i s := by
  obtain ⟨i, t, hi⟩ := h.reverse.exists_sink hx (hinj.comp neg_injective)
  exact ⟨i, -t, hi⟩

/-- **The rays that leave fixed points correspond to the rays that enter them**: the flow leads from
the one to the other. -/
theorem exists_equiv [CompactSpace M] : ∃ e : A ≃ B, ∀ i, ∃ t, ∃ s ∈ Ioo (0 : ℝ) 1,
    Θ t (a i (1 / 2)) = b (e i) s := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  choose e t s hs ht using fun i : A => h.exists_sink (h.source_notMem i _ h2)
    (h.injective_of_source h2 (h.zero _))
  have hneg {u : ℝ} {y z : M} (hu : Θ u y = z) : Θ (-u) z = y := by
    rw [← hu, ← h.add, neg_add_cancel, h.zero]
  refine ⟨Equiv.ofBijective e ⟨fun i j hij => ?_, fun j => ?_⟩, fun i => ⟨t i, s i, hs i, ht i⟩⟩
  · have h3 := h.reverse.flow_source (e i) (hs j) (hs i)
    have h4 : Θ (-t j + -(Real.log (s j) - Real.log (s i)) + t i) (a i (1 / 2)) = a j (1 / 2) := by
      rw [h.add, ht i, h.add, h3, hij]
      exact hneg (ht j)
    exact (h.eq_and_eq_of_source h2 h2 (h.zero _) h4).1
  · obtain ⟨i, u, v, hv, hu⟩ := h.reverse.exists_sink (h.sink_notMem j _ h2)
      (h.reverse.injective_of_source h2 (h.reverse.zero _))
    have h3 : Θ (- -(u + (Real.log v - Real.log (1 / 2)))) (a i (1 / 2)) = b j (1 / 2) := by
      rw [neg_neg, h.add, h.flow_source i hv h2]
      simpa using hneg hu
    exact ⟨i, (h.reverse.eq_and_eq_of_source (t := -t i) (hs i) h2
      ((congrArg (Θ · _) (neg_neg _)).trans (ht i)) h3).1⟩

end IsRayFlow

end ClarkMorrisonWalker
