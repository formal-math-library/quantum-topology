import Canon.CobordismGeneral.Generation.Proofs.Cap.ConvexMember
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Ends

/-!
# The stages from the top of the corner to the collar avoid the ends

The moving triangle and the moving collar have zero times in the directions of the cube, and no
point with time of the cut in an outer interval: the profile, or the square of the time, is then
too large.  So their families, moved to standard positions or not, avoid the ends.

## Main results

* `CobordismGeneral.Values.avoidsEnds_movedTriangle`, `avoidsEnds_movedCollar`,
  `avoidsEnds_collarZero`.
-/

open CategoryTheory Set Function Matrix Canon.Bordism
open CobordismLow (Patches MovingGrid)
open CobordismLow.Slices (triangleProfile secondShare le_triangleProfile_ends shares_mem)
open CobordismGeneral.Generation (FramingSpace timedRows modelForm foldProfile profileTimes)
open CobordismGeneral.Sites (labelled)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The times of the collar avoid the intervals other than the middle one of the cut. -/
theorem notMem_Ioo_collar {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : collarTimes q ∈ (collarGrid n).span q.2) {i : Fin (n + 1)}
    {j : Fin (collarLen n i.castSucc + 1)} (hj : i = Fin.last n → (j : ℕ) ≠ 1) :
    collarTimes q i.castSucc ∉
      Ioo ((collarGrid n).lo i.castSucc j q.2) ((collarGrid n).hi i.castSucc j q.2) := by
  rintro ⟨h₁, h₂⟩
  have hj' : (j : ℕ) < collarLen n i.castSucc + 1 := j.2
  change collarLo (q.2 : ℝ) i.castSucc j < collarTimes q i.castSucc at h₁
  change collarTimes q i.castSucc < collarHi (q.2 : ℝ) i.castSucc j at h₂
  induction i using Fin.lastCases with
  | last =>
    have hj₁ := hj rfl
    rw [collarTimes_cutDir] at h₁ h₂
    obtain ⟨hu₀, hu₁⟩ := q.2.2
    obtain ⟨-, hlo, hhi⟩ := mem_span_collar.1 hq
    have hsq : q.1 (cutDir n) * q.1 (cutDir n) ≤ q.1 ⬝ᵥ q.1 :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (q.1 i)) (Finset.mem_univ (cutDir n))
    have hmul := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 1 - (q.2 : ℝ) / 2)
    simp [collarLo, collarHi, collarLen, cutDir] at h₁ h₂ hj' hmul
    set c := q.1 (Fin.last n).castSucc
    have hc : 4 ≤ c * c := by interval_cases (j : ℕ) <;> norm_num at h₁ h₂ hj₁ <;> nlinarith
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 1 - (q.2 : ℝ) / 2)
    interval_cases (j : ℕ) <;> norm_num at h₁ h₂ hj₁ <;> nlinarith
  | cast i =>
    rw [collarTimes_cube] at h₁ h₂
    simp [collarLo, collarHi, collarLen] at h₁ h₂ hj'
    interval_cases (j : ℕ)
    all_goals first | (norm_num at h₁; done) | norm_num at h₂

variable (γ : C(I, FramingSpace 1 (n + 1 + 1)))

/-- The times of the moving triangle avoid the intervals other than the middle one of the cut. -/
theorem notMem_Ioo_triangle {q : (Fin (n + 1 + 1) → ℝ) × I}
    (hq : profileTimes (timedRows γ) (foldProfile n triangleProfile) (modelForm γ 0) q ∈
      (triangleCubeGrid n).span q.2) {i : Fin (n + 1)}
    {j : Fin (collarLen n i.castSucc + 1)} (hj : i = Fin.last n → (j : ℕ) ≠ 1) :
    profileTimes (timedRows γ) (foldProfile n triangleProfile) (modelForm γ 0) q i.castSucc ∉
      Ioo ((triangleCubeGrid n).lo i.castSucc j q.2)
        ((triangleCubeGrid n).hi i.castSucc j q.2) := by
  rw [Generation.profileTimes_castSucc, Generation.timedRows_apply]
  intro h
  induction i using Fin.lastCases with
  | last =>
    have hlt : (j : ℕ) < 3 := by
      have := j.2
      simpa [collarLen] using this
    simp only [triangleCubeGrid, Fin.lastCases_castSucc, Fin.lastCases_last] at h
    have hle := le_triangleProfile_ends (j := ⟨(j : ℕ), hlt⟩)
      (fun e ↦ hj rfl (congrArg Fin.val e)) (Ioo_subset_Icc_self h)
    have hlast := (hq (Fin.last (n + 1))).2
    rw [Generation.profileTimes_last] at hlast
    simp only [triangleCubeGrid, Fin.lastCases_last] at hlast
    have hnn := Generation.modelBilin_zero_nonneg (γ q.2) q.1
    change triangleProfile _ + Generation.modelBilin 0 (γ q.2).1 q.1 q.1 <
      1 / 8 + 31 / 8 * secondShare q.2 ^ 2 at hlast
    change 1 / 8 + 31 / 8 * secondShare q.2 ^ 2 ≤ _ at hle
    simp only [Generation.timedRows_apply] at hlast
    linarith
  | cast i =>
    rw [Generation.timedRow_apply_untimed _ _ (by simp)] at h
    simp only [triangleCubeGrid, Fin.lastCases_castSucc, ContinuousMap.coe_mk, mem_Ioo] at h
    obtain ⟨hs₀, hs₁⟩ := (shares_mem q.2).2.1
    have hlt : (j : ℕ) < 2 := by
      have := j.2
      simpa [collarLen] using this
    interval_cases (j : ℕ) <;> norm_num at h <;> linarith

variable {a : SimplexCategory}

/-- **The moved triangle avoids the ends.** -/
theorem avoidsEnds_movedTriangle (g : C(Canon.TopologicalSimplex a.len, I × I)) :
    AvoidsEnds (labelled (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ) g) := by
  intro p hp i j hj
  obtain ⟨k, u, hu, he⟩ := ((isPlaced_movedTriangle γ).mem_total_family_iff g p).1 hp
  have ht : p.1.2 = profileTimes (timedRows γ) (foldProfile n triangleProfile) (modelForm γ 0)
      (u, (g p.2).1) := by
    rw [← he]
    rfl
  rw [ht]
  exact notMem_Ioo_triangle γ (q := (u, (g p.2).1)) hu hj

/-- **The moved collar avoids the ends.** -/
theorem avoidsEnds_movedCollar (g : C(Canon.TopologicalSimplex a.len, I × I)) :
    AvoidsEnds (labelled (isPlaced_movedCollar n) (tag := zeroTag _)
      (fun _ ↦ continuousOn_const) g) := by
  intro p hp i j hj
  obtain ⟨k, u, hu, he⟩ := ((isPlaced_movedCollar n).mem_total_family_iff g p).1 hp
  have ht : p.1.2 = collarTimes (u, (g p.2).1) := by
    rw [← he]
    rfl
  rw [ht]
  exact notMem_Ioo_collar (q := (u, (g p.2).1)) hu hj

/-- **The collar avoids the ends.** -/
theorem avoidsEnds_collarZero (g : C(Canon.TopologicalSimplex a.len, I)) :
    AvoidsEnds (collarZero (n := n) g) := by
  intro p hp i j hj
  obtain ⟨k, u, hu, he⟩ := ((isPlaced_collar n).mem_total_family_iff g p).1 hp
  have ht : p.1.2 = collarTimes (u, g p.2) := by
    rw [← he]
    rfl
  rw [ht]
  exact notMem_Ioo_collar (q := (u, g p.2)) hu hj

end CobordismGeneral.Values
