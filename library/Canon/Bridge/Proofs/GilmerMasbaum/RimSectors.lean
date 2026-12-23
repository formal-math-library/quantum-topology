/-
Intervals of a surface sent to arcs in thin sectors of the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.RimRadial
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTwist
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Arcs in thin sectors

The sector of the point `i` of `n` is about the middle of the arc `rimArc g n i`.  The angle in it
of the coordinate `u` of the hole number `g + i`, for the factor `k ≤ 1 / (4 (n + 1))`, stays on
that arc, so intervals can be sent, with their parameters, to the arcs `u = lam * s`.

## Main definitions

* `GilmerMasbaum.holeMiddle j`: the centre of the hole number `j`.
* `GilmerMasbaum.sectorAngle g n k i u`: the angle of the coordinate `u` in the sector `i`.

## Main results

* `GilmerMasbaum.abs_sectorAngle_sub_le`, `GilmerMasbaum.eq_of_abs_sub_rimAngle_lt`
* `GilmerMasbaum.exists_diffeomorph_sectorArcs`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace GilmerMasbaum

open Canon Canon.HandlebodyProfile

/-- The angle after the squeeze is smooth in the coordinate. -/
theorem contDiffAt_holeAngle (k : ℝ) {c u : ℝ} (hu : |u| < c) :
    ContDiffAt ℝ ∞ (holeAngle k c) u := by
  have hp : 0 < c ^ 2 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hne : 0 < c + √(c ^ 2 - u ^ 2) := by
    linarith [(abs_nonneg u).trans_lt hu, Real.sqrt_nonneg (c ^ 2 - u ^ 2)]
  exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp u
    (contDiffAt_const.mul (contDiffAt_id.div
      (contDiffAt_const.add ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hp.ne'))
      hne.ne')))).neg

/-- The centre of the hole number `j`. -/
def holeMiddle (j : ℕ) : ℝ := 3 * ((j : ℝ) + 1)

theorem three_le_holeMiddle (j : ℕ) : 3 ≤ holeMiddle j := by
  have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  unfold holeMiddle; linarith

/-- The angle in the sector `i` of the coordinate `u` of the hole number `g + i`. -/
def sectorAngle (g n : ℕ) (k : ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  rimAngle n i 0 + holeAngle k (holeMiddle (g + i)) u

variable {g n : ℕ} {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / (4 * ((n : ℝ) + 1)))

include hk in
/-- The angle stays within `4 k / 3` of the middle for `|u| ≤ 2`. -/
theorem abs_sectorAngle_sub_le (i : Fin n) {u : ℝ} (hu : |u| ≤ 2) :
    |sectorAngle g n k i u - rimAngle n i 0| ≤ 4 * k / 3 := by
  rw [sectorAngle, add_sub_cancel_left]
  have hc := three_le_holeMiddle (g + i)
  refine (abs_holeAngle_le hk.le (by linarith)).trans ?_
  have : |u| / holeMiddle (g + i) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

include hk' in
/-- Angles near the middles of different sectors differ. -/
theorem eq_of_abs_sub_rimAngle_lt {i j : Fin n} {φ : ℝ} (hi : |φ - rimAngle n i 0| ≤ 4 * k / 3)
    (hj : |φ - rimAngle n j 0| ≤ 4 * k / 3) : i = j := by
  by_contra hne
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hij : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
    have h : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hne
      omega
    exact_mod_cast Int.one_le_abs h
  have h1 : π / (2 * n) ≤ |rimAngle n i 0 - rimAngle n j 0| := by
    rw [show rimAngle n i 0 - rimAngle n j 0 = π / (2 * n) * (((i : ℕ) : ℝ) - (j : ℕ)) by
      simp only [rimAngle]; ring, abs_mul, abs_of_pos (show 0 < π / (2 * n) by positivity)]
    exact le_mul_of_one_le_right (by positivity) hij
  have h2 := abs_sub_le (rimAngle n i 0) φ (rimAngle n j 0)
  rw [abs_sub_comm (rimAngle n i 0) φ] at h2
  have h3 : 8 * k / 3 < π / (2 * n) := by
    rw [lt_div_iff₀ (by positivity)]
    have h4 := (le_div_iff₀ (by positivity)).1 hk'
    nlinarith [Real.pi_gt_three]
  linarith

include hk' in
/-- The angles lie strictly within one half turn. -/
theorem sectorAngle_mem (hk : 0 < k) (i : Fin n) {u : ℝ} (hu : |u| ≤ 2) :
    sectorAngle g n k i u ∈ Ioo (-π) π := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_sectorAngle_sub_le (g := g) hk i hu)
  obtain ⟨h3, h4⟩ := rimAngle_mem i (t := 0) ⟨by norm_num, by norm_num⟩
  have : k ≤ 1 / 4 := hk'.trans (by
    gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  constructor <;> linarith [Real.pi_gt_three]

include hk hk' in
/-- **Intervals go to arcs in the sectors.**  An identification of a surface with the standard
surface is corrected so that the intervals go, with their parameters, to the arcs
`u = lam * s`. -/
theorem exists_diffeomorph_sectorArcs (S : Canon.ClosedOrientedManifold 2)
    {γ : Fin n → ℝ → S.carrier} (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) (Icc (-1) 1))
    (hv : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (γ i) (Icc (-1) 1) t ≠ 0)
    (hi : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier)
    (he : IsOrientationPreserving S.orientation (StandardCollar.orientation g) e)
    {lam : ℝ} (hlam : lam ∈ Ioc 0 (3 / 2)) :
    ∃ e' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e' ∧
      ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, e' (γ i s) = rimAt g (sectorAngle g n k i (lam * s)) := by
  let μ : Fin n → ℝ → ℝ := fun i s => 8 * n / π * holeAngle k (holeMiddle (g + i)) (lam * s)
  have hls : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |lam * s| ≤ 3 / 2 := fun {s} hs => by
    rw [abs_mul, abs_of_pos hlam.1]
    nlinarith [hlam.2, abs_le.2 hs, abs_nonneg s, hlam.1]
  have hlc : ∀ (i : Fin n) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |lam * s| < holeMiddle (g + i) :=
    fun i {s} hs => (hls hs).trans_lt (by linarith [three_le_holeMiddle (g + i)])
  have hμI : ∀ (i : Fin n), MapsTo (μ i) (Icc (-1) 1) (Icc (-1 : ℝ) 1) := fun i s hs => by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
    have hc := three_le_holeMiddle (g + i)
    refine abs_le.1 ?_
    simp only [μ, abs_mul, abs_of_pos (show 0 < 8 * (n : ℝ) / π by positivity)]
    have h1 : |lam * s| / holeMiddle (g + i) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith [hls hs]
    have h2 := (le_div_iff₀ (by positivity)).1 hk'
    calc 8 * (n : ℝ) / π * |holeAngle k (holeMiddle (g + i)) (lam * s)|
        ≤ 8 * n / π * (2 * k * (1 / 2)) := by
          gcongr
          exact (abs_holeAngle_le hk.le (by linarith)).trans (by gcongr)
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one Real.pi_pos]
          nlinarith [Real.pi_gt_three]
  have hμd : ∀ (i : Fin n), ∀ s ∈ Icc (-1 : ℝ) 1, ∃ D, HasDerivAt (μ i) D s ∧ D ≠ 0 :=
    fun i s hs => by
      obtain ⟨D, hD, hD0⟩ := exists_hasDerivAt_holeAngle (k := k) hk (hlc i hs)
      refine ⟨_, (hD.comp s ((hasDerivAt_id s).const_mul lam)).const_mul (8 * (n : ℝ) / π), ?_⟩
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      have := hlam.1
      simp [hD0.ne, hn.ne', this.ne']
  have hμc : ∀ i, ContDiffOn ℝ ∞ (μ i) (Icc (-1) 1) := fun i => by
    intro s hs
    exact (contDiffAt_const.mul ((contDiffAt_holeAngle k (hlc i hs)).comp s
      (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt
  have hrim : ∀ i s, rimArc g n i (μ i s) = rimAt g (sectorAngle g n k i (lam * s)) :=
    fun i s => by
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      have e : rimAngle n i (μ i s) = sectorAngle g n k i (lam * s) := by
        simp only [μ, sectorAngle, rimAngle]
        field_simp
        ring
      apply Subtype.ext
      simp only [rimArc, rimAt, e]
  obtain ⟨φA, hφA, hA⟩ := StandardSurface.exists_diffeomorph_surface_rimArcs (g := g)
    (γ := fun i => rimArc g n i ∘ μ i)
    (fun i => (contMDiff_rimArc g i).comp_contMDiffOn (hμc i).contMDiffOn)
    (fun i t ht h => by
      obtain ⟨D, hD, hD0⟩ := hμd i t ht
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
        (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
      have hc := ((((contMDiff_rimArc g i).mdifferentiableAt (x := μ i t)
        (by simp)).mdifferentiableWithinAt (s := Icc (-1 : ℝ) 1)).hasMFDerivWithinAt.comp t
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hD.hasFDerivAt.hasFDerivWithinAt)
        (hμI i)).mfderivWithin hu
      obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), A =
          mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (rimArc g n i) (Icc (-1) 1) (μ i t) := ⟨_, rfl⟩
      have h1 : A ((1 : ℝ) • D) = 0 := by
        subst hA
        exact congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => B 1) (hc.symm.trans h)
      rw [one_smul, ← mul_one D, ← smul_eq_mul, map_smul, smul_eq_zero] at h1
      exact mfderivWithin_rimArc_ne_zero g i (hμI i ht)
        (hA.symm.trans (ContinuousLinearMap.ext_ring (h1.resolve_left hD0))))
    (fun i j t ht s hs h => by
      obtain ⟨rfl, h'⟩ := rimArc_injective g i j (hμI i ht) (hμI j hs) h
      refine ⟨rfl, ?_⟩
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      have h'' := (strictAntiOn_holeAngle hk).injOn (abs_lt.1 (hlc i ht)) (abs_lt.1 (hlc i hs))
        (mul_left_cancel₀ (show 8 * (n : ℝ) / π ≠ 0 by positivity) h')
      exact mul_left_cancel₀ hlam.1.ne' h'')
  obtain ⟨e₁, he₁, h₁⟩ :=
    StandardSurface.exists_diffeomorph_rimArcs_of_diffeomorph S hγ hv hi e he
  refine ⟨e₁.trans φA.symm, ?_, fun i s hs => ?_⟩
  · exact hφA.symm_diffeomorph.comp he₁ (φA.symm.mdifferentiable (by simp))
      (e₁.mdifferentiable (by simp))
  · show φA.symm (e₁ (γ i s)) = _
    rw [h₁ i s hs, ← hA i s hs, φA.symm_apply_apply]
    exact hrim i s

end GilmerMasbaum

end
