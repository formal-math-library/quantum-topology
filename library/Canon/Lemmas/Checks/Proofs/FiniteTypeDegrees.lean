/-
The degrees of a finite type invariant of integral homology 3-spheres with respect to the
filtrations by algebraically split links, by boundary links and by Y-graphs.
-/
import Canon.Lemmas.Checks.Manifold3.BoundaryFiltration
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.Lemmas.Manifold3.YFiltrationAntitone
import Canon.Manifold3.FiniteType.Filtrations.Proofs.DegreeThree
import Canon.Manifold3.FiniteType.Filtrations.Proofs.DegreeThreeYGraph
import Canon.Manifold3.FiniteType.Filtrations.Proofs.OddFiltration

/-!
# The degrees of a finite type invariant

An invariant of integral homology 3-spheres has a degree for each of the three filtrations: by
algebraically split links, by boundary links and by Y-graphs.  We prove for
`Manifold3.IsFiniteTypeOfDegree` what makes these numbers degrees.  An invariant of degree `d` is
one of every higher degree.  Over the rationals the degrees for the first and for the last
filtration are the same up to the factor `3 / 2`: an invariant has degree `3 n` for the filtration
by algebraically split links exactly when it has degree `2 n` for the filtration by Y-graphs, and
no other degrees are new.

## Main results

* `Checks.FiniteTypeDegrees.isFiniteTypeOfDegree_mono`: an invariant of degree `d` has degree `e`
  for every `e ≥ d`.
* `Checks.FiniteTypeDegrees.isFiniteTypeOfDegree_asFiltration_iff`: degrees `3 n`, `3 n + 1` and
  `3 n + 2` for algebraically split links are degree `2 n` for Y-graphs.
* `Checks.FiniteTypeDegrees.isFiniteTypeOfDegree_yFiltration_iff`: degree `2 n + 1` for Y-graphs is
  degree `2 n`.
-/

open Manifold3

namespace Checks.FiniteTypeDegrees

/-- An invariant of degree `d`, for any of the three filtrations, has every higher degree. -/
theorem isFiniteTypeOfDegree_mono {R : Type*} [CommRing R]
    {F : ℕ → Submodule R (HomologySphereClass →₀ R)} {d e : ℕ} (hde : d ≤ e)
    {v : (HomologySphereClass →₀ R) →ₗ[R] R} (h : IsFiniteTypeOfDegree F d v) :
    IsFiniteTypeOfDegree F e v := by
  have hF : Antitone F := by
    rcases h.1 with rfl | rfl | rfl
    · exact antitone_asFiltration R
    · exact BoundaryFiltration.antitone_boundaryFiltration R
    · exact Manifold3.antitone_yFiltration R
  exact ⟨h.1, (hF (Nat.succ_le_succ hde)).trans h.2⟩

/-- The submodule for at least `k` components is the one for exactly `k` components. -/
theorem asFiltrationFrom_eq (R : Type*) [CommRing R] (k : ℕ) :
    asFiltrationFrom R k = asFiltration R k :=
  le_antisymm (iSup₂_le fun _ hj => antitone_asFiltration R hj)
    (le_iSup₂_of_le k le_rfl le_rfl)

/-- The first submodule after index `3 n` of the filtration by algebraically split links is the
first one after index `2 n` of the filtration by Y-graphs. -/
theorem asFiltration_succ_eq (n : ℕ) :
    asFiltration ℚ (3 * n + 1) = yFiltration ℚ (2 * n + 1) := by
  obtain ⟨h₂, h₁, -⟩ := iSup_asFiltration_blocks_of_three_proved n
  rw [asFiltrationFrom_eq, asFiltrationFrom_eq] at h₁ h₂
  rw [← h₁, ← h₂, yFiltration_two_mul_add_one_eq_add_two n]
  exact asFiltration_three_mul_eq_yFiltration_two_mul_proved (n + 1)

variable (n : ℕ) (v : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ)

/-- Over the rationals an invariant has degree `3 n` for the filtration by algebraically split
links exactly when it has degree `2 n` for the filtration by Y-graphs, and the degrees `3 n + 1` and
`3 n + 2` for the first filtration are no weaker. -/
theorem isFiniteTypeOfDegree_asFiltration_iff {i : ℕ} (hi : i < 3) :
    IsFiniteTypeOfDegree (asFiltration ℚ) (3 * n + i) v ↔
      IsFiniteTypeOfDegree (yFiltration ℚ) (2 * n) v := by
  have h : asFiltration ℚ (3 * n + i + 1) = yFiltration ℚ (2 * n + 1) := by
    refine le_antisymm ((antitone_asFiltration ℚ (by omega)).trans (asFiltration_succ_eq n).le) ?_
    rw [yFiltration_two_mul_add_one_eq_add_two n]
    exact (asFiltration_three_mul_eq_yFiltration_two_mul_proved (n + 1)).ge.trans
      (antitone_asFiltration ℚ (by omega))
  exact ⟨fun hv => ⟨Or.inr (Or.inr rfl), h ▸ hv.2⟩, fun hv => ⟨Or.inl rfl, h ▸ hv.2⟩⟩

/-- Over the rationals an invariant of the odd degree `2 n + 1` for the filtration by Y-graphs has
degree `2 n`. -/
theorem isFiniteTypeOfDegree_yFiltration_iff :
    IsFiniteTypeOfDegree (yFiltration ℚ) (2 * n + 1) v ↔
      IsFiniteTypeOfDegree (yFiltration ℚ) (2 * n) v := by
  have h := yFiltration_two_mul_add_one_eq_add_two n
  exact ⟨fun hv => ⟨hv.1, h.le.trans hv.2⟩, fun hv => ⟨hv.1, h.ge.trans hv.2⟩⟩

end Checks.FiniteTypeDegrees
