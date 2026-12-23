/-
The outside of the cube in the three-sphere with a layer of the cube.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.FiniteTypeFoundations.Examples.CappedCube
import Canon.Lemmas.Knot.SphereRegions
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The outer ball

In the sphere, the outside of the cube together with a layer of the cube is an open ball, which
can be kept off any compact set of the interior, and it meets the open cube in a path connected
layer.

## Main results

* `FiniteTypeFoundations.exists_outerBall`.
-/

open Set Metric Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The last coordinate at the radius `r`. -/
private def latitude (r : ℝ) : ℝ :=
  (r ^ 2 - 1) / (r ^ 2 + 1)

private theorem latitude_le_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    latitude r ≤ latitude s ↔ r ≤ s := by
  rw [latitude, latitude, div_le_div_iff₀ (by positivity) (by positivity)]
  refine ⟨fun h => ?_, fun h => by nlinarith⟩
  by_contra hsr
  nlinarith [lt_of_not_ge hsr]

private theorem latitude_inv {r : ℝ} (hr : r ≠ 0) : latitude r⁻¹ = -latitude r := by
  unfold latitude
  field_simp
  ring

/-- A point of the sphere is in a cap about the south pole exactly when its last coordinate is
small. -/
private theorem exists_stereoInv_eq {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : (q : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    ∃ z : Space, Knot.stereoInv z = q ∧
      (q : EuclideanSpace ℝ (Fin 4)) 3 = latitude ‖z‖ := by
  obtain ⟨z, rfl⟩ : q ∈ range Knot.stereoInv := by
    rw [Knot.range_stereoInv]
    exact fun e => by linarith
  exact ⟨z, rfl, Knot.stereoInv_apply_three z⟩

private theorem latitude_lt_one (r : ℝ) : latitude r < 1 := by
  rw [latitude, div_lt_one (by positivity)]
  linarith

/-- **The outer ball.** -/
theorem exists_outerBall {C : Set Space} (hC : IsCompact C) (hCo : C ⊆ openCube) :
    ∃ β : Space → Canon.SphereThree, IsOpenEmbedding β ∧
      Disjoint (range β) (Canon.toSphereThree '' C) ∧
      (Canon.toSphereThree '' openCube)ᶜ ⊆ range β ∧
      IsPathConnected (range β ∩ Canon.toSphereThree '' openCube) := by
  rw [Knot.toSphereThree_eq_stereoInv]
  obtain ⟨h, hint, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_standardCube nonempty_interior_standardCube isBounded_standardCube
  rw [interior_standardCube] at hint
  change h '' openCube = ball 0 1 at hint
  obtain ⟨r, hr, hCr⟩ := exists_lt_subset_ball (hC.image h.continuous).isClosed
    ((image_mono hCo).trans hint.subset)
  set ρ := max r (1 / 2) with hρd
  have hρ0 : 0 < ρ := lt_max_of_lt_right one_half_pos
  have hρ1 : ρ < 1 := max_lt hr one_half_lt_one
  obtain ⟨H, hH, -⟩ := Knot.exists_homeomorph_sphere_stereoInv h.symm
  let σ : Space → Space := fun y => ρ⁻¹ • (OpenPartialHomeomorph.univUnitBall y : Space)
  have hσe : IsOpenEmbedding σ :=
    (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ0.ne')).isOpenEmbedding.comp
      ((OpenPartialHomeomorph.univUnitBall (E := Space)).isOpenEmbedding rfl)
  have hσr : ∀ z, z ∈ range σ ↔ ‖z‖ < ρ⁻¹ := fun z => by
    constructor
    · rintro ⟨y, rfl⟩
      have h1 : ‖(OpenPartialHomeomorph.univUnitBall y : Space)‖ < 1 := mem_ball_zero_iff.1
        (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
      exact mul_lt_of_lt_one_right (inv_pos.2 hρ0) h1
    · intro hz
      have hz' : ρ • z ∈ (OpenPartialHomeomorph.univUnitBall (E := Space)).target := by
        show ρ • z ∈ ball (0 : Space) 1
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
        rwa [← lt_div_iff₀' hρ0, one_div]
      refine ⟨OpenPartialHomeomorph.univUnitBall.symm (ρ • z), ?_⟩
      show ρ⁻¹ • (OpenPartialHomeomorph.univUnitBall _ : Space) = z
      rw [OpenPartialHomeomorph.univUnitBall.right_inv hz', inv_smul_smul₀ hρ0.ne']
  let β : Space → Canon.SphereThree := fun y => H (-Knot.stereoInv (σ y))
  have hstereo : IsOpenEmbedding Knot.stereoInv :=
    Knot.toSphereThree_eq_stereoInv ▸ Canon.isOpenEmbedding_toSphereThree
  have hβe : IsOpenEmbedding β :=
    H.isOpenEmbedding.comp ((Homeomorph.neg _).isOpenEmbedding.comp (hstereo.comp hσe))
  have hmem : ∀ q, H q ∈ range β ↔ latitude ρ < (q : EuclideanSpace ℝ (Fin 4)) 3 := by
    intro q
    constructor
    · rintro ⟨y, hy⟩
      obtain rfl : -Knot.stereoInv (σ y) = q := H.injective hy
      have hz := (hσr _).1 ⟨y, rfl⟩
      have e : ((-Knot.stereoInv (σ y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) 3 = -latitude ‖σ y‖ := by
        simp [Knot.stereoInv_apply_three, latitude]
      rw [e, lt_neg, ← latitude_inv hρ0.ne']
      exact not_le.1 fun hle =>
        hz.not_ge ((latitude_le_iff (inv_pos.2 hρ0).le (norm_nonneg _)).1 hle)
    · intro hq
      have h1 : ((-q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 =
          -(q : EuclideanSpace ℝ (Fin 4)) 3 := by simp
      obtain ⟨z, hz, hzl⟩ := exists_stereoInv_eq (q := -q) (by
        rw [h1]
        linarith [latitude_lt_one ρ⁻¹, latitude_inv hρ0.ne'])
      have hzn : ‖z‖ < ρ⁻¹ := not_le.1 fun hle => by
        have := (latitude_le_iff (inv_pos.2 hρ0).le (norm_nonneg z)).2 hle
        rw [latitude_inv hρ0.ne', ← hzl, h1] at this
        linarith
      obtain ⟨y, rfl⟩ := (hσr z).2 hzn
      exact ⟨y, congrArg H (by rw [hz, neg_neg])⟩
  have hcube : ∀ x : Space, ∃ z, h.symm z = x ∧ (x ∈ openCube ↔ ‖z‖ < 1) := fun x =>
    ⟨h x, h.symm_apply_apply x, by
      rw [← mem_ball_zero_iff, ← hint, h.injective.mem_set_image]⟩
  refine ⟨β, hβe, disjoint_left.2 ?_, fun p hp => ?_, ?_⟩
  · rintro p hp ⟨x, hx, rfl⟩
    obtain ⟨z, rfl, -⟩ := hcube x
    have hz := mem_ball_zero_iff.1 (hCr ⟨_, hx, h.apply_symm_apply z⟩)
    rw [← hH, hmem, Knot.stereoInv_apply_three] at hp
    exact absurd hp (not_lt.2 ((latitude_le_iff (norm_nonneg z) hρ0.le).2
      (hz.le.trans (le_max_left _ _))))
  · obtain ⟨q, rfl⟩ := H.surjective p
    rw [hmem]
    by_contra hle
    obtain ⟨z, rfl, hzl⟩ := exists_stereoInv_eq (q := q)
      (lt_of_le_of_lt (not_lt.1 hle) (latitude_lt_one ρ))
    rw [hzl, not_lt, latitude_le_iff (norm_nonneg z) hρ0.le] at hle
    refine hp ⟨h.symm z, ?_, (hH z).symm⟩
    obtain ⟨z', e, hz'⟩ := hcube (h.symm z)
    rw [hz', h.symm.injective e]
    exact lt_of_le_of_lt hle hρ1
  · let F : sphere (0 : Space) 1 × Ioo ρ 1 → Canon.SphereThree := fun u =>
      H (Knot.stereoInv ((u.2 : ℝ) • (u.1 : Space)))
    have hF : Continuous F := H.continuous.comp (hstereo.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)))
    have hn : ∀ u : sphere (0 : Space) 1 × Ioo ρ 1, ‖(u.2 : ℝ) • (u.1 : Space)‖ = u.2 := fun u => by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 u.1.2, mul_one,
        Real.norm_of_nonneg (hρ0.trans u.2.2.1).le]
    have e : range β ∩ Knot.stereoInv '' openCube = range F := by
      ext p
      constructor
      · rintro ⟨hp, x, hx, rfl⟩
        obtain ⟨z, rfl, hz⟩ := hcube x
        rw [← hH, hmem, Knot.stereoInv_apply_three] at hp
        have hρz : ρ < ‖z‖ := not_le.1 fun hle =>
          hp.not_ge ((latitude_le_iff (norm_nonneg z) hρ0.le).2 hle)
        have h0 : ‖z‖ ≠ 0 := (hρ0.trans hρz).ne'
        refine ⟨(⟨‖z‖⁻¹ • z, by simp [norm_smul, h0]⟩, ⟨‖z‖, hρz, hz.1 hx⟩), ?_⟩
        show H (Knot.stereoInv (‖z‖ • ‖z‖⁻¹ • z)) = _
        rw [smul_inv_smul₀ h0, hH]
      · rintro ⟨u, rfl⟩
        refine ⟨(hmem _).2 ?_, h.symm ((u.2 : ℝ) • (u.1 : Space)), ?_, (hH _).symm⟩
        · rw [Knot.stereoInv_apply_three, hn]
          exact not_le.1 fun hle =>
            u.2.2.1.not_ge ((latitude_le_iff (hρ0.trans u.2.2.1).le hρ0.le).1 hle)
        · obtain ⟨z', e, hz'⟩ := hcube (h.symm ((u.2 : ℝ) • (u.1 : Space)))
          rw [hz', h.symm.injective e, hn]
          exact u.2.2.2
    rw [e]
    have : PathConnectedSpace (sphere (0 : Space) 1) := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    have : PathConnectedSpace (Ioo ρ 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo ρ 1).isPathConnected (nonempty_Ioo.2 hρ1))
    exact isPathConnected_range hF

end FiniteTypeFoundations

end
