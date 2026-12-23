/-
Between the levels of a broken limit the curves are near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Heights away from the levels of a broken limit

## Main results

* `EmbeddedContact.IsBrokenLimit.exists_forall_mem`: between two levels the curves are near the
  closed orbits there.
* `EmbeddedContact.IsBrokenLimit.exists_abs_sub_le`: points off the closed orbits are at bounded
  distance from one of the levels.
-/

open Filter FarFloer.Taubes Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {l : ℕ} {a : ℕ → Fin l → ℝ}
  {𝒞 : Fin l → Set (ℝ × M) →₀ ℕ} {r : Fin (l + 1) → Set M →₀ ℕ} {U : Set M}

/-- **Between two levels** of a broken limit the curves are near the closed orbits there. -/
theorem IsBrokenLimit.exists_forall_mem (h : IsBrokenLimit α X Z c a 𝒞 r) (j : Fin (l + 1))
    (hU : ∀ C ∈ (r j).support, U ∈ 𝓝ˢ C) : ∃ R : ℝ, ∀ᶠ n in atTop, ∀ q ∈ Z n,
      (∀ i : Fin l, i.castSucc < j → R < q.1 - a n i) →
        (∀ i : Fin l, j ≤ i.castSucc → R < a n i - q.1) → q.2 ∈ U := by
  by_contra! hR
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun k : ℕ => hR k
  choose q hq h2 h3 hqU using h1
  have h4 := (h.tendstoCurve_between φ (fun k => (q k).1) j hφ
    (fun i hi => tendsto_atTop_mono (fun k => (h2 k i hi).le) tendsto_natCast_atTop_atTop)
    fun i hi => tendsto_atTop_mono (fun k => (h3 k i hi).le)
      tendsto_natCast_atTop_atTop).eventually_notMem ({0} ×ˢ (interior U)ᶜ)
    (isCompact_singleton.prod isOpen_interior.isClosed_compl.isCompact) (subset_univ _)
    fun p hp => by
      classical
      refine Finset.sum_eq_zero fun C hC => ?_
      rw [Finset.mem_filter] at hC
      exact absurd (subset_interior_iff_mem_nhdsSet.2 (hU C hC.1) hC.2) hp.2
  obtain ⟨k, hk⟩ := h4.exists
  refine hk (0, (q k).2) ⟨rfl, fun h => hqU k (interior_subset h)⟩ ?_
  simpa [raise] using hq k

/-- **Off the closed orbits** the points of the curves are at bounded distance from the levels. -/
theorem IsBrokenLimit.exists_abs_sub_le (h : IsBrokenLimit α X Z c a 𝒞 r)
    (hU : ∀ j, ∀ C ∈ (r j).support, U ∈ 𝓝ˢ C) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ q ∈ Z n, q.2 ∉ U → ∃ i, |q.1 - a n i| ≤ R := by
  choose R hR using fun j => h.exists_forall_mem j (hU j)
  obtain ⟨R', hR'⟩ := Finite.exists_le R
  refine ⟨max R' 0, ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ i j : Fin l, i ≤ j → a n i ≤ a n j := eventually_all.2 fun i =>
    eventually_all.2 fun j => by
      rcases lt_or_ge i j with hij | hij
      · filter_upwards [(h.tendsto_sub i j hij).eventually_ge_atTop 0] with n hn _
        exact sub_nonneg.1 hn
      · exact .of_forall fun n h => (congrArg (a n) (h.antisymm hij)).le
  filter_upwards [eventually_all.2 hR, h1] with n hn ha q hq hqU
  by_contra! h2
  obtain ⟨j, hj, hmax⟩ := exists_max_image {j : Fin (l + 1) | ∀ i : Fin l, i.castSucc < j →
    a n i ≤ q.1} id (toFinite _) ⟨0, fun i hi => absurd hi (by simp)⟩
  refine hqU (hn j q hq (fun i hi => ?_) fun i hi => ?_)
  · have h3 := h2 i
    rw [abs_of_nonneg (sub_nonneg.2 (hj i hi))] at h3
    exact ((hR' j).trans (le_max_left _ _)).trans_lt h3
  · have h3 : q.1 < a n i := by
      by_contra! h3
      exact (i.castSucc_lt_succ.trans_le (hmax i.succ fun i' hi' =>
        (ha i' i (Fin.castSucc_lt_succ_iff.1 hi')).trans h3)).not_ge hi
    have h4 := h2 i
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h3)] at h4
    exact ((hR' j).trans (le_max_left _ _)).trans_lt h4

end EmbeddedContact
