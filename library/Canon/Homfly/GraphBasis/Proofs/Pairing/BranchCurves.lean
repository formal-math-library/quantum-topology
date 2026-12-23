/-
The branches of the tilted drawing of the pairing on the curves of the picture.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Order
import Canon.Homfly.GraphBasis.Proofs.Pairing.Ports

/-!
# The branches on the curves of the picture

A branch runs on one ribbon of the picture, at every height at one parameter, and the branches
cover the ribbons.  Inside a branch the tilted height rises or falls strictly with the parameter.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.branchRibbon`, `branchParam`: the ribbon of a branch and its
  parameter at a height.
* `SkeinStructure.GraphBasis.Pairing.upDir`: whether the parameter rises along a branch.

## Main results

* `SkeinStructure.GraphBasis.Pairing.path_eq_pictureCurve`, `exists_branch`: the branches are the
  curves.
* `SkeinStructure.GraphBasis.Pairing.tiltedVelocity_branch`: the direction.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

open PairingBranch (lo hi path)

variable {G n : ℕ} {c : ℝ}

/-- The ribbon of the picture on which a branch runs. -/
def branchRibbon : PairingBranch G n → Fin (n + (G + G))
  | .leg i => pictureLeg n G i
  | .loop j _ => pictureLoop n G j
  | .hook j _ => pictureHook n G j

/-- Whether the parameter of the ribbon rises with the height along a branch. -/
def upDir : PairingBranch G n → Bool
  | .leg _ => true
  | .loop _ e => !e
  | .hook _ e => e

/-- The velocity of the tilted height along a curve. -/
theorem hasDerivAt_tilted {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    HasDerivAt (fun t => (γ t).2.1 + c * (γ t).2.2)
      ((deriv γ s).2.1 + c * (deriv γ s).2.2) s :=
  ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    ).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt :).fun_add
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt :).const_mul c))

/-- A side of a loop rises on the left and falls on the right below its top. -/
theorem tiltedVelocity_loop (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Ico (-(3 / 2)) (loopTop G j)) :
    let v := deriv (loop G n j) (loopParam G j e y)
    bif !e then 0 < v.2.1 + c * v.2.2 else v.2.1 + c * v.2.2 < 0 := by
  have hm := loopParam_mem (Ico_subset_Icc_self hy) e
  have hne : loopParam G j e y ≠ 1 / 2 := fun h => by
    have h' := loopOrdinate_loopParam (Ico_subset_Icc_self hy) e
    rw [h, loopOrdinate, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at h'
    have := hy.2
    simp only [loopTop] at this
    linarith
  have hR := loopRise_pos (G := G) (j : ℕ)
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false, Set.mem_Icc] at hm <;>
    simp only [Bool.not_false, Bool.not_true, cond_true, cond_false, deriv_loop_snd, mul_zero,
      add_zero]
  · refine mul_pos hR (mul_pos pi_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
    · nlinarith [pi_pos, hm.1]
    · nlinarith [pi_pos, lt_of_le_of_ne hm.2 hne]
  · refine mul_neg_of_pos_of_neg hR (mul_neg_of_pos_of_neg pi_pos
      (cos_neg_of_pi_div_two_lt_of_lt ?_ ?_))
    · nlinarith [pi_pos, lt_of_le_of_ne hm.1 (Ne.symm hne)]
    · nlinarith [pi_pos, hm.2]

variable (hc : IsSmallTilt G c)

/-- The parameter of the ribbon of a branch at a height. -/
def branchParam : PairingBranch G n → ℝ → ℝ
  | .leg _ => legParam hc
  | .loop j e => loopParam G j e
  | .hook j e => hookParam hc j e

/-- The parameter of a branch is in the unit interval. -/
theorem branchParam_mem (x : PairingBranch G n) {y : ℝ} (hy : y ∈ Icc (x.lo hc) x.hi) :
    branchParam hc x y ∈ Icc (0 : ℝ) 1 := by
  cases x with
  | leg i => exact legParam_mem hc y
  | loop j e => exact loopParam_mem_Icc hy e
  | hook j e => exact hookParam_mem_Icc hc j e y

/-- **A branch runs on its ribbon.** -/
theorem path_eq_pictureCurve (x : PairingBranch G n) (y : ℝ) :
    x.path hc y = pictureCurve G n (branchRibbon x) (branchParam hc x y) := by
  cases x with
  | leg i => simp [path, branchRibbon, branchParam, pictureCurve_leg]
  | loop j e => simp [path, branchRibbon, branchParam, pictureCurve_loop]
  | hook j e => simp [path, branchRibbon, branchParam, pictureCurve_hook]

include hc in
/-- A hook is not above the upper coupon. -/
theorem hookHeight_le (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hookHeight G c j s ≤ upperLevel G := by
  obtain ⟨h0, h1⟩ := hookBottom_mem hc j
  obtain ⟨e0, e1⟩ := hookHeight_zero (c := c) j
  rcases le_total s (hookBottom hc j) with h | h
  · exact e0 ▸ (strictAntiOn_hookHeight hc j).antitoneOn ⟨le_rfl, h0.le⟩ ⟨hs.1, h⟩ hs.1
  · exact e1 ▸ (strictMonoOn_hookHeight hc j).monotoneOn ⟨h, hs.2⟩ ⟨h1.le, le_rfl⟩ hs.2

/-- **The branches cover the ribbons.** -/
theorem exists_branch (r : Fin (n + (G + G))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (x : PairingBranch G n) (y : ℝ), y ∈ Icc (x.lo hc) x.hi ∧ branchRibbon x = r ∧
      x.path hc y = pictureCurve G n r s := by
  induction r using pictureRibbon_cases with
  | hleg i =>
    refine ⟨.leg i, joinedLegHeight G c s, joinedLegHeight_mem hc hs, rfl, ?_⟩
    simp [path, pictureCurve_leg, legParam_joinedLegHeight hc hs]
  | hloop j =>
    obtain ⟨e, he⟩ := exists_loopParam_eq (G := G) (j : ℕ) hs
    refine ⟨.loop j e, loopOrdinate G j s, loopOrdinate_mem_Icc_top (j : ℕ) hs, rfl, ?_⟩
    simp [path, pictureCurve_loop, he]
  | hhook j =>
    obtain ⟨e, he⟩ := exists_hookParam_eq hc j hs
    refine ⟨.hook j e, hookHeight G c j s,
      ⟨hookBottomHeight_le hc j hs, hookHeight_le hc j hs⟩, rfl, ?_⟩
    simp [path, pictureCurve_hook, he]

/-- A side of a hook falls on the left and rises on the right above its lowest point. -/
theorem tiltedVelocity_hook (j : Fin G) (e : Bool) {y : ℝ}
    (hy : y ∈ Ioc (hookBottomHeight hc j) (upperLevel G)) :
    let v := deriv (hook G n j) (hookParam hc j e y)
    bif e then 0 < v.2.1 + c * v.2.2 else v.2.1 + c * v.2.2 < 0 := by
  have h := hasDerivAt_tilted (c := c) ((contDiff_hook G n j).differentiable (by simp)
    (hookParam hc j e y))
  have hd : deriv (hookHeight G c j) (hookParam hc j e y) =
      (deriv (hook G n j) (hookParam hc j e y)).2.1 +
        c * (deriv (hook G n j) (hookParam hc j e y)).2.2 :=
    h.deriv
  have hm := hookParam_mem hc j e y
  have hI := hookParam_mem_Icc hc j e y
  have hne := hookParam_ne_hookBottom hc j e hy
  have h0 : deriv (hookHeight G c j) (hookBottom hc j) = 0 :=
    (exists_hookBottom hc j).choose_spec.2.2.1
  have hmono := hc.strictMonoOn_deriv_hookHeight j
  have hb := Ioo_subset_Icc_self (hookBottom_mem hc j)
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false, Set.mem_Icc] at hm <;>
    simp only [cond_true, cond_false, ← hd]
  · exact h0 ▸ hmono hI hb (lt_of_le_of_ne hm.2 hne)
  · exact h0 ▸ hmono hb hI (lt_of_le_of_ne hm.1 (Ne.symm hne))

/-- **Inside a branch the tilted height follows the parameter as `upDir` says.** -/
theorem tiltedVelocity_branch (x : PairingBranch G n) {y : ℝ} (hy : y ∈ Ioo (x.lo hc) x.hi) :
    let v := deriv (pictureCurve G n (branchRibbon x)) (branchParam hc x y)
    bif upDir x then 0 < v.2.1 + c * v.2.2 else v.2.1 + c * v.2.2 < 0 := by
  cases x with
  | leg i =>
    simpa [branchRibbon, branchParam, upDir, pictureCurve_leg] using
      deriv_joinedLeg_height_pos hc i (legParam_mem hc y)
  | loop j e =>
    simpa [branchRibbon, branchParam, upDir, pictureCurve_loop] using
      tiltedVelocity_loop (n := n) (c := c) j e (Ioo_subset_Ico_self hy)
  | hook j e =>
    simpa [branchRibbon, branchParam, upDir, pictureCurve_hook] using
      tiltedVelocity_hook (n := n) hc j e (Ioo_subset_Ioc_self hy)

end SkeinStructure.GraphBasis.Pairing

end
