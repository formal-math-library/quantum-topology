/-
The unit disc with small round holes along a diameter, as an e-surface of genus zero.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.CircleDomain

/-!
# Spheres with any number of holes

For `1 ≤ k` the unit disc without `k` equal round holes on the real axis, with the point of least
imaginary part marked on each circle, is an e-surface of type `(0, k + 1)`.  For `2 ≤ k` every
bracketing of the holes gives it a standard marking.

## Main results

* `BordismPresentation.HoledSphere.eSurface`, `BordismPresentation.HoledSphere.isOfType`.
* `BordismPresentation.HoledSphere.exists_isTreeMarking`.
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.HoledSphere

variable (k : ℕ) [NeZero k]

/-- The centre of a hole. -/
def holeAt (i : Fin k) : ℂ :=
  (((i : ℝ) - k / 2) / k : ℝ)

/-- The radius of the holes. -/
def holeRadius : ℝ :=
  1 / (4 * k)

theorem holeRadius_pos : 0 < holeRadius k := by
  have : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  unfold holeRadius
  positivity

theorem holeRadius_le : holeRadius k ≤ 1 / 4 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  rw [holeRadius, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem norm_holeAt_le (i : Fin k) : ‖holeAt k i‖ ≤ 1 / 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hi : (i : ℝ) ≤ k := by exact_mod_cast i.2.le
  have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  rw [holeAt, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem holeRadius_add_lt {i j : Fin k} (hij : i ≠ j) :
    holeRadius k + holeRadius k < ‖holeAt k i - holeAt k j‖ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  rw [holeAt, holeAt, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show ((i : ℝ) - k / 2) / k - ((j : ℝ) - k / 2) / k = ((i : ℝ) - j) / k by ring, abs_div,
    abs_of_pos hk, lt_div_iff₀ hk,
    show (holeRadius k + holeRadius k) * (k : ℝ) = 1 / 2 by unfold holeRadius; field_simp; ring]
  linarith

/-- The unit circle and the circles of the holes. -/
def domain : CircleDomain (k + 1) where
  centre := Fin.cons 0 (holeAt k)
  radius := Fin.cons 1 fun _ => holeRadius k
  side := Fin.cons 1 fun _ => -1
  radius_pos i := by
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using holeRadius_pos k
  side_eq i := by cases i using Fin.cases <;> simp
  separated i j hij z hz := by
    have hr := holeRadius_pos k
    have hr' := holeRadius_le k
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Fin.cons_zero, sub_zero] at hz
        simp only [Fin.cons_succ]
        have h1 := norm_sub_norm_le z (holeAt k j)
        have h2 := norm_holeAt_le k j
        nlinarith
    | succ i =>
      simp only [Fin.cons_succ] at hz
      have h2 := norm_holeAt_le k i
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, sub_zero, one_mul]
        have h1 := norm_le_norm_add_norm_sub' z (holeAt k i)
        nlinarith [norm_nonneg z]
      | succ j =>
        simp only [Fin.cons_succ]
        have h3 := holeRadius_add_lt k (fun e => hij (congrArg Fin.succ e))
        have h4 := norm_sub_le_norm_sub_add_norm_sub (holeAt k i) z (holeAt k j)
        rw [norm_sub_rev (holeAt k i) z, hz] at h4
        nlinarith

/-- The disc with `k` holes. -/
abbrev Body : Type := (domain k).carrier

theorem carrier_eq :
    (domain k).carrier = Skein.discWithHoles (holeAt k) fun _ => holeRadius k := by
  have hr := holeRadius_pos k
  ext z
  simp [CircleDomain.carrier, CircleDomain.defining, domain, Skein.discWithHoles,
    Fin.forall_fin_succ, dist_eq_norm, sq_le_sq₀, hr.le, norm_nonneg]

theorem compactSpace_body : CompactSpace (Body k) :=
  (domain k).compactSpace (by simp [domain])

/-- The least point of each circle. -/
def vertexAt (j : Fin (k + 1)) : ℂ :=
  (domain k).centre j - (domain k).radius j * Complex.I

theorem vertexAt_mem_sphere (j : Fin (k + 1)) :
    vertexAt k j ∈ sphere ((domain k).centre j) ((domain k).radius j) := by
  simp [vertexAt, mem_sphere_iff_norm, abs_of_pos ((domain k).radius_pos j)]

/-- The disc with holes as an e-surface. -/
def eSurface : ESurface (𝓡∂ 2) (Body k) where
  orientation := (domain k).orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := compactSpace_body k
  markedPoints := Subtype.val ⁻¹' range (vertexAt k)
  markedPoints_subset p hp := by
    obtain ⟨j, hj⟩ := hp
    exact (domain k).mem_boundary.2 ⟨j, hj ▸ vertexAt_mem_sphere k j⟩
  existsUnique_markedPoint x hx := by
    obtain ⟨j, hj⟩ := (domain k).mem_boundary.1 hx
    rw [(domain k).connectedComponentIn_boundary hj]
    refine ⟨⟨vertexAt k j, (domain k).sphere_subset_carrier j (vertexAt_mem_sphere k j)⟩,
      ⟨mem_range_self j, vertexAt_mem_sphere k j⟩, ?_⟩
    rintro ⟨q, _⟩ ⟨⟨i, rfl⟩, hs⟩
    refine Subtype.ext (congrArg (vertexAt k) ?_)
    by_contra hij
    exact ((domain k).defining_pos_of_ne (Ne.symm hij) (mem_sphere_iff_norm.1 hs)).ne'
      ((domain k).defining_eq_zero_iff.2 (mem_sphere_iff_norm.1 (vertexAt_mem_sphere k i)))

/-- The disc with `k` holes has genus zero and `k + 1` boundary circles. -/
theorem isOfType : IsOfType (Body k) 0 (k + 1) 0 := by
  have hr := holeRadius_pos k
  refine (Skein.isOfType_discWithHoles
    (c := holeAt k) (r := fun _ => holeRadius k) ?_).of_homeomorph
    (Homeomorph.setCongr (carrier_eq k)).symm
  refine ⟨fun i => ⟨hr, closedBall_subset_ball' ?_⟩, fun i j hij =>
    closedBall_disjoint_closedBall ?_⟩
  · rw [dist_zero_right]
    linarith [norm_holeAt_le k i, holeRadius_le k]
  · rw [dist_eq_norm]
    exact holeRadius_add_lt k hij

/-- Every bracketing of the holes gives the disc with holes a standard marking. -/
theorem exists_isTreeMarking (hk : 2 ≤ k) (t : GenusZero.Bracketing Unit)
    (ht : GenusZero.size t = k) :
    ∃ (Φ : ℂ → Body k) (M : Marking (eSurface k)), GenusZero.IsParam (eSurface k) k Φ ∧
      GenusZero.IsTreeMarking (eSurface k) Φ t M := by
  obtain ⟨Φ, hΦ⟩ := GenusZero.exists_isParam (eSurface k) (isOfType k) (by omega)
  rw [Nat.add_sub_cancel] at hΦ
  obtain ⟨M, hM, -⟩ := GenusZero.exists_isTreeMarking hΦ ht hk
  exact ⟨Φ, M, hΦ, hM⟩

end BordismPresentation.HoledSphere
