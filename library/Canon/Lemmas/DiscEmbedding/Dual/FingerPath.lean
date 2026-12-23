/-
Finger paths in a convex disc.
-/
import Canon.Lemmas.DiscEmbedding.Dual.Clean
import Mathlib.Analysis.Convex.Topology

/-!
# Segments to the edge of a convex disc

From an interior point of a convex set all but finitely many segments to infinitely many points
of the edge miss a given finite set, as a ray from the point meets the edge once. Continued a
little beyond the edge such a segment leaves the set, so it is a finger path for an immersed disc
when its points have no coincidences and avoid the given closed set.

## Main results

* `DiscEmbedding.exists_segment_disjoint`: the segment.
* `DiscEmbedding.exists_isFingerPath`: the finger path.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {W : Set E₁}

/-- A point of a segment from the interior, short of its end, is interior. -/
theorem mem_interior_of_combo (hW : Convex ℝ W) {z e : E₁} (hz : z ∈ interior W) (he : e ∈ W)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : z + t • (e - z) ∈ interior W := by
  have := hW.combo_interior_self_mem_interior hz he (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [show z + t • (e - z) = (1 - t) • z + t • e by module]

/-- Some point of an infinite set `T` of edge points has a segment from `z` which misses the
finite set `P`. -/
theorem exists_segment_disjoint (hW : Convex ℝ W) {z : E₁} (hz : z ∈ interior W) {P T : Set E₁}
    (hP : P.Finite) (hzP : z ∉ P) (hT : T.Infinite) (hTW : T ⊆ W \ interior W) :
    ∃ e ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, z + t • (e - z) ∉ P := by
  have hone : ∀ p ∈ P, {e | e ∈ T ∧ ∃ t ∈ Icc (0 : ℝ) 1, z + t • (e - z) = p}.Subsingleton := by
    rintro p hp e ⟨he, t, ht, hep⟩ e' ⟨he', t', ht', hep'⟩
    wlog h : t ≤ t' generalizing e e' t t'
    · exact (this he' t' ht' hep' he t ht hep (le_of_not_ge h)).symm
    have ht0 : t ≠ 0 := by rintro rfl; exact hzP (by rw [← hep] at hp; simpa using hp)
    have ht'0 : t' ≠ 0 := by rintro rfl; exact hzP (by rw [← hep'] at hp; simpa using hp)
    have hte : t • (e - z) = t' • (e' - z) := add_left_cancel (hep.trans hep'.symm)
    have he' : e' = z + (t / t') • (e - z) := by
      rw [div_eq_inv_mul, mul_smul, hte, smul_smul, inv_mul_cancel₀ ht'0, one_smul]
      abel
    rcases h.eq_or_lt with heq | hlt
    · rw [he', heq, div_self ht'0, one_smul, add_sub_cancel]
    · refine absurd (mem_interior_of_combo hW hz (hTW he).1 ⟨div_nonneg ht.1 ht'.1, ?_⟩) ?_
      · rw [div_lt_one (ht'.1.lt_of_ne' ht'0)]
        exact hlt
      · rw [← he']
        exact (hTW ‹e' ∈ T›).2
  obtain ⟨e, he, hne⟩ := (hT.sdiff (hP.biUnion fun p hp => (hone p hp).finite)).nonempty
  exact ⟨e, he, fun t ht htP => hne (mem_biUnion htP ⟨he, t, ht, rfl⟩)⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- An interior point of the disc `W × 0` is the start of a finger path to beyond a point of `T`,
when only finitely many points of the disc are double or lie over `G`, and none of them is the
start or lies in `T`. -/
theorem exists_isFingerPath {q : E₁ × E₂ → M} {N : Set (E₁ × E₂)} (hN : IsOpen N)
    (hq : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E₁ × E₂) I ∞ q p) (hW : Convex ℝ W)
    (hWc : IsCompact W) (hWN : W ×ˢ ({0} : Set E₂) ⊆ N) {G : Set M} (hG : IsClosed G) {z : E₁}
    (hz : z ∈ interior W) {P T : Set E₁} (hP : P.Finite) (hzP : z ∉ P) (hT : T.Infinite)
    (hTW : T ⊆ W \ interior W)
    (hgood : ∀ w ∈ interior W ∪ T, w ∉ P → q (w, 0) ∉ G ∧
      ∀ d ∈ W ×ˢ ({0} : Set E₂), q d = q (w, 0) → d = (w, 0)) :
    ∃ v, IsFingerPath q N (W ×ˢ ({0} : Set E₂)) G z v := by
  set Z := W ×ˢ ({0} : Set E₂)
  have hZ : IsCompact Z := hWc.prod isCompact_singleton
  obtain ⟨e, he, hseg⟩ := exists_segment_disjoint hW hz hP hzP hT hTW
  set γ : ℝ → E₁ × E₂ := fun t => (z + t • (e - z), 0) with hγdef
  have hγc : Continuous γ := by fun_prop
  have hγI : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (e - z) ∈ interior W ∪ T := fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    · exact Or.inr (by simpa [h] using he)
    · exact Or.inl (mem_interior_of_combo hW hz (hTW he).1 ⟨ht.1, h⟩)
  have hγW : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (e - z) ∈ W := fun t ht =>
    (hγI t ht).elim (fun h => interior_subset h) fun h => (hTW h).1
  obtain ⟨O, hO, hSO, hON, hcoinc⟩ := exists_open_forall_coincidence hN hq hZ hWN
    (S := γ '' Icc 0 1)
    (by rintro _ ⟨t, ht, rfl⟩; exact hWN ⟨hγW t ht, rfl⟩)
    (by rintro _ ⟨t, ht, rfl⟩; exact (hgood _ (hγI t ht) (hseg t ht)).2)
  have hO' : IsOpen (O ∩ q ⁻¹' Gᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (fun p hp => (hq p (hON hp)).contMDiffAt.continuousAt.continuousWithinAt) hO hG.isOpen_compl
  have hopen : IsOpen (γ ⁻¹' (O ∩ q ⁻¹' Gᶜ)) := hO'.preimage hγc
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hopen 1
    ⟨hSO ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩,
      (hgood _ (hγI 1 (right_mem_Icc.2 zero_le_one)) (hseg 1 (right_mem_Icc.2 zero_le_one))).1⟩
  set c := 1 + δ / 2 with hc
  refine ⟨c • (e - z), ⟨?_, fun h => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩⟩
  · filter_upwards [isOpen_interior.mem_nhds hz] with w hw
    exact ⟨interior_subset hw, rfl⟩
  · have hc1 : (1 : ℝ) < c := by linarith
    have h1 := mem_interior_of_combo hW hz h.1 (t := c⁻¹)
      ⟨inv_nonneg.2 (by linarith), inv_lt_one_of_one_lt₀ hc1⟩
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by linarith : c ≠ 0),
      one_smul, add_sub_cancel] at h1
    exact (hTW he).2 h1
  all_goals
    have hmem : γ (r * c) ∈ O ∩ q ⁻¹' Gᶜ := by
      rcases le_or_gt (r * c) 1 with h | h
      · have ht : r * c ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hr.1 (by linarith), h⟩
        exact ⟨hSO ⟨_, ht, rfl⟩, (hgood _ (hγI _ ht) (hseg _ ht)).1⟩
      · exact hδO (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h)]
          nlinarith [hr.2])
    rw [smul_smul]
  · exact hON hmem.1
  · exact hcoinc _ hmem.1
  · exact hmem.2

end DiscEmbedding
