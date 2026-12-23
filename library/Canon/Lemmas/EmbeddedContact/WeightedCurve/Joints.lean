/-
Heights between the levels of a broken limit of curves.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight

/-!
# Heights between the levels

The levels of a broken limit of curves move apart. Between them the curves are near cylinders over
closed orbits.

## Main results

* `EmbeddedContact.IsBrokenLimit.exists_joints`: heights between the levels.
* `EmbeddedContact.IsBrokenLimit.eventually_forall_notMem`: there the curves are near the orbits.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {L : ℕ} {a : ℕ → Fin L → ℝ}
  {𝒞 : Fin L → Set (ℝ × M) →₀ ℕ} {r : Fin (L + 1) → Set M →₀ ℕ}

/-- There are heights between the levels of a broken limit. -/
theorem IsBrokenLimit.exists_joints (h : IsBrokenLimit α X Z c a 𝒞 r) :
    ∃ t : ℕ → Fin (L + 1) → ℝ, ∀ (i : Fin L) j,
      (i.castSucc < j → Tendsto (fun n => t n j - a n i) atTop atTop) ∧
      (j ≤ i.castSucc → Tendsto (fun n => a n i - t n j) atTop atTop) := by
  suffices H : ∀ j : Fin (L + 1), ∃ b : ℕ → ℝ, ∀ i : Fin L,
      (i.castSucc < j → Tendsto (fun n => b n - a n i) atTop atTop) ∧
      (j ≤ i.castSucc → Tendsto (fun n => a n i - b n) atTop atTop) by
    choose b hb using H
    exact ⟨fun n j => b j n, fun i j => hb j i⟩
  have h1 (n : ℕ) (i : Fin L) : |a n i| ≤ ∑ i, |a n i| :=
    Finset.single_le_sum (f := fun i => |a n i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  intro j
  induction j using Fin.cases with
  | zero =>
    refine ⟨fun n => -∑ i, |a n i| - n, fun i => ⟨fun hi => absurd hi (Fin.not_lt_zero _),
      fun _ => tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop⟩⟩
    linarith [h1 n i, neg_abs_le (a n i)]
  | succ i₁ =>
    obtain ⟨i₀, hi₀⟩ | hi₀ := i₁.succ.eq_castSucc_or_eq_last
    · have h2 : i₁ < i₀ := Fin.castSucc_lt_castSucc_iff.1 (hi₀ ▸ i₁.castSucc_lt_succ)
      have h3 := (h.tendsto_sub i₁ i₀ h2).atTop_div_const two_pos
      refine ⟨fun n => (a n i₁ + a n i₀) / 2, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · obtain rfl | hi := (Fin.castSucc_lt_succ_iff.1 hi).eq_or_lt
        · exact h3.congr fun n => by ring
        · exact ((h.tendsto_sub i i₁ hi).atTop_add_atTop h3).congr fun n => by ring
      · rw [hi₀, Fin.castSucc_le_castSucc_iff] at hi
        obtain rfl | hi := hi.eq_or_lt
        · exact h3.congr fun n => by ring
        · exact ((h.tendsto_sub i₀ i hi).atTop_add_atTop h3).congr fun n => by ring
    · refine ⟨fun n => ∑ i, |a n i| + n, fun i => ⟨fun _ => tendsto_atTop_mono (fun n => ?_)
        tendsto_natCast_atTop_atTop, fun hi => ?_⟩⟩
      · linarith [h1 n i, le_abs_self (a n i)]
      · rw [hi₀] at hi
        exact absurd hi (Fin.castSucc_lt_last i).not_ge

/-- **Between the levels** of a broken limit the sets are near the orbits. -/
theorem IsBrokenLimit.eventually_forall_notMem (h : IsBrokenLimit α X Z c a 𝒞 r) {K : Set M}
    (hK : IsCompact K) {j : Fin (L + 1)} (hr : ∀ C ∈ (r j).support, Disjoint K C)
    {P : ℕ → ℝ → Prop} (hP : ∀ (i : Fin L) (R : ℝ), ∀ᶠ n in atTop, ∀ s, P n s →
      (i.castSucc < j → R ≤ s - a n i) ∧ (j ≤ i.castSucc → R ≤ a n i - s)) :
    ∀ᶠ n in atTop, ∀ s, P n s → ∀ y ∈ K, (s, y) ∉ Z n := by
  by_contra hne
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  push Not at h1
  choose s hs y hy hyZ using h1
  have hP' (i : Fin L) (R : ℝ) := hφ.tendsto_atTop.eventually (hP i R)
  have h2 := h.tendstoCurve_between φ s j hφ
    (fun i hi => tendsto_atTop.2 fun R => (hP' i R).mono fun n hn => (hn _ (hs n)).1 hi)
    fun i hi => tendsto_atTop.2 fun R => (hP' i R).mono fun n hn => (hn _ (hs n)).2 hi
  obtain ⟨n, hn⟩ := (h2.eventually_notMem ({0} ×ˢ K) (isCompact_singleton.prod hK) (subset_univ _)
    fun p hp => by
      by_contra h3
      obtain ⟨C, hC, hpC⟩ := cylinderWeight_ne_zero_iff.1 h3
      exact disjoint_left.1 (hr C hC) hp.2 hpC).exists
  exact hn (0, y n) ⟨rfl, hy n⟩ (by simpa [raise] using hyZ n)

end EmbeddedContact
