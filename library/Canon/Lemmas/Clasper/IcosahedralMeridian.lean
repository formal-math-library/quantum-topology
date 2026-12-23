/-
A meridian circle of a core at a leaf, on which the cocycle of the six cores is not trivial.
-/
import Canon.Lemmas.Clasper.IcosahedralLeafParallel

/-!
# A meridian of a core at a leaf

About the point of the core at a leaf which is farthest from the node, a small circle around the
core meets the wall of that core once and no other wall.  So the value of the cocycle of
`Clasper.exists_isCocycleOn_coreComplement` on it is the inverse of the letter of the slot, which
is not `1`.

## Main result

* `Clasper.exists_leafMeridian`: the circle and the value on it.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

variable {Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5)}

/-- The small circle about the point of the standard core at the leaf which is farthest from the
node. -/
private def leafCircle (s : ℝ) : ℝ × ℂ :=
  stdFlip false (Real.sin (2 * π * s) / 20, ((-(1 + Real.cos (2 * π * s) / 20) : ℝ) : ℂ))

private theorem continuous_leafCircle : Continuous leafCircle :=
  contMDiff_stdFlip_false.continuous.comp (by fun_prop)

/-- The level of the own core is the point of the circle. -/
private theorem wallLevel_leafCircle (s : ℝ) :
    (wallLevel (0, true) (leafCircle s)).re = Real.cos (2 * π * s) / 20 ∧
      (wallLevel (0, true) (leafCircle s)).im = Real.sin (2 * π * s) / 20 := by
  rw [leafCircle, wallLevel_zero_true, stdFlip_stdFlip]
  have hz : ((-(1 + Real.cos (2 * π * s) / 20) : ℝ) : ℂ) - 1 =
      ((-(2 + Real.cos (2 * π * s) / 20) : ℝ) : ℂ) := by
    push_cast
    ring
  constructor
  · show ‖_ - (1 : ℂ)‖ - 2 = _
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos]
    · ring
    · linarith [Real.neg_one_le_cos (2 * π * s)]
  · show _ + ((_ - (1 : ℂ)) ^ 3).im / 32 = _
    rw [hz, ← Complex.ofReal_pow, Complex.ofReal_im, zero_div, add_zero]

private theorem snd_leafCircle (s : ℝ) :
    26 / 5 ≤ (leafCircle s).2.re ∧ (leafCircle s).2.im = 0 := by
  rw [leafCircle, stdFlip_false]
  constructor
  · simp only [Complex.sub_re, Complex.ofReal_re]
    norm_num
    linarith [Real.neg_one_le_cos (2 * π * s)]
  · simp only [Complex.sub_im, Complex.ofReal_im]
    norm_num

private theorem not_onWall_leafCircle {s : ℝ} {n : Fin 3} {b : Bool}
    (h : (n, b) ≠ ((0 : Fin 3), true)) : ¬ OnWall (n, b) (leafCircle s) := by
  have hre := (snd_leafCircle s).1
  refine not_onWall_of_re_ne_zero ?_
  rcases eq_or_ne n 0 with rfl | hn
  · cases b
    · exact (re_nodeLevel_pos hre).ne'
    · exact absurd rfl h
  · cases b
    · exact (re_otherLevels_pos hn (Or.inr hre)).1.ne'
    · exact (re_otherLevels_pos hn (Or.inr hre)).2.ne'

/-- **A meridian.**  Far out on the core at the leaf of the slot `k` there is a closed curve in
the complement of the six cores on which the cocycle is not trivial; for `k ≠ 0` it lies over the
half plane of the points with negative real part. -/
theorem exists_leafMeridian (hΨ : VanKampen.IsCocycleOn {p | ∀ x, wallLevel x p ≠ 0} Ψ)
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b) (k : Fin 3) :
    ∃ m : ℝ → ℝ × ℂ, Continuous m ∧ m 0 = m 1 ∧ (∀ s x, wallLevel x (m s) ≠ 0) ∧
      (k ≠ 0 → ∀ s, (m s).2.re < 0) ∧ VanKampen.segOn Ψ m 0 1 ≠ 1 := by
  set m : ℝ → ℝ × ℂ := fun s => slotRot k (leafCircle s) with hm
  have hslot : ∀ n b, ((k + n, b) = (k, true) ↔ (n, b) = ((0 : Fin 3), true)) := fun n b => by
    simp
  have hsq : ∀ s, Real.cos (2 * π * s) = 0 → Real.sin (2 * π * s) ≠ 0 := fun s hc hs => by
    have := Real.sin_sq_add_cos_sq (2 * π * s)
    rw [hc, hs] at this
    norm_num at this
  have hfree : ∀ s, (Real.cos (2 * π * s) = 0 → 0 ≤ Real.sin (2 * π * s)) →
      m s ∈ patchSet .free := by
    intro s hsin
    refine slotRot_mem_patchSet (fun n b h => by simp [Patch.support] at h) (fun n b _ => ?_)
      trivial
    by_cases hnb : (n, b) = ((0 : Fin 3), true)
    · rw [hnb]
      refine not_onWall_of_im_pos fun h => ?_
      rw [(wallLevel_leafCircle s).1] at h
      rw [(wallLevel_leafCircle s).2]
      have hc : Real.cos (2 * π * s) = 0 := by linarith
      linarith [(hsin hc).lt_of_ne (hsq s hc).symm]
    · exact not_onWall_leafCircle hnb
  have hwall : ∀ s, (Real.cos (2 * π * s) = 0 → Real.sin (2 * π * s) ≤ 0) →
      m s ∈ patchSet (.wall (k, true)) := by
    intro s hsin
    refine slotRot_mem_patchSet (fun n b h => ?_) (fun n b h => ?_) trivial
    · rw [Patch.support, Finset.mem_singleton, hslot] at h
      rw [h]
      refine isUnder_of_im_neg fun h => ?_
      rw [(wallLevel_leafCircle s).1] at h
      rw [(wallLevel_leafCircle s).2]
      have hc : Real.cos (2 * π * s) = 0 := by linarith
      linarith [(hsin hc).lt_of_ne (hsq s hc)]
    · rw [Patch.support, Finset.mem_singleton, hslot] at h
      exact not_onWall_leafCircle h
  have hmE : ∀ s, m s ∈ {p | ∀ x, wallLevel x p ≠ 0} := by
    intro s
    rw [← iUnion_patchSet, mem_iUnion]
    rcases le_total 0 (Real.sin (2 * π * s)) with h | h
    · exact ⟨_, hfree s fun _ => h⟩
    · exact ⟨_, hwall s fun _ => h⟩
  have hmc : Continuous m := (contDiff_slotRot k).continuous.comp continuous_leafCircle
  refine ⟨m, hmc, by simp [hm, leafCircle], hmE, fun hk s => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := snd_leafCircle s
    show (slotDir k * (leafCircle s).2).re < 0
    rw [Complex.mul_re, h2, slotDir_re_of_ne_zero hk, mul_zero, sub_zero]
    linarith
  · rw [← hΨ.segOn_mul_segOn ordConnected_univ hmc.continuousOn (fun s _ => hmE s) (a := 0)
        (b := 1 / 2) (c := 1) trivial trivial trivial,
      segOn_patch hP .free hmc.continuousOn ?_,
      segOn_patch hP (.wall (k, true)) hmc.continuousOn ?_]
    · have h1 : side (k, true) (m (1 / 2)) = true := by
        rw [hm, side_self_slotRot]
        refine side_of_neg ?_
        rw [(wallLevel_leafCircle _).1, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
        norm_num
      have h2 : side (k, true) (m 1) = false := by
        rw [hm, side_self_slotRot]
        refine side_of_nonneg ?_
        rw [(wallLevel_leafCircle _).1, mul_one, Real.cos_two_pi]
        norm_num
      simp only [patchValue, h1, h2, cond_true, cond_false, inv_one, mul_one, one_mul, ne_eq,
        inv_eq_one]
      exact arcLetter_ne_one k
    · intro s hs'
      rw [uIcc_of_le (by norm_num)] at hs'
      refine hwall s fun _ => ?_
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hs'.2, Real.pi_pos])
        (by nlinarith [hs'.1, Real.pi_pos])
    · intro s hs'
      rw [uIcc_of_le (by norm_num)] at hs'
      exact hfree s fun _ => Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [hs'.1, Real.pi_pos]) (by nlinarith [hs'.2, Real.pi_pos])

end Clasper
