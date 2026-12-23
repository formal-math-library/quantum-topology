/-
Juxtaposition of homotopy classes of Whitney disks.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk

/-!
# Juxtaposition of Whitney disks

A Whitney disk from `x` to `y` and one from `y` to `z` give a Whitney disk from `x` to `z`: the
first is run on the lower half of the disk and the second on the upper half, the real diameter
going to `y`.  The maps used are `z ↦ i - 2 (Im z) z` on the lower half and
`z ↦ -i + 2 (Im z) z` on the upper half.  Each carries the open half disk bijectively onto the
open disk, keeping the sign of the real part, and collapses the diameter to one of `±i`.

## Main definitions

* `FloerAnalysis.juxtapose φ ψ`: the juxtaposition `φ * ψ` of two classes of Whitney disks.
-/

open Complex Metric Set HeegaardFloer

namespace FloerAnalysis

/-- The squared modulus of `i - 2 (Im z) z`. -/
theorem normSq_lowerHalf (z : ℂ) :
    normSq (I - 2 * (z.im : ℂ) * z) = 1 - 4 * z.im ^ 2 * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat]
  ring

/-- The point `i - 2 (Im z) z` of a point `z` of the closed disk lies in the closed disk. -/
theorem norm_lowerHalf_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖I - 2 * (z.im : ℂ) * z‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_lowerHalf]
  have h : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  nlinarith [mul_nonneg (sq_nonneg z.im) (sub_nonneg.2 h)]

/-- The point `-i + 2 (Im z) z` of a point `z` of the closed disk lies in the closed disk. -/
theorem norm_upperHalf_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖-I + 2 * (z.im : ℂ) * z‖ ≤ 1 := by
  rw [neg_add_eq_sub, norm_sub_rev]
  exact norm_lowerHalf_le hz

/-- The map `z ↦ i - 2 (Im z) z` of the closed disk, used on its lower half: it carries the open
lower half disk onto the open disk and the real diameter to `i`, and fixes `-i`. -/
noncomputable def lowerHalf : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨I - 2 * ((z : ℂ).im : ℂ) * z,
    mem_closedBall_zero_iff.2 (norm_lowerHalf_le (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The map `z ↦ -i + 2 (Im z) z` of the closed disk, used on its upper half: it carries the open
upper half disk onto the open disk and the real diameter to `-i`, and fixes `i`. -/
noncomputable def upperHalf : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨-I + 2 * ((z : ℂ).im : ℂ) * z,
    mem_closedBall_zero_iff.2 (norm_upperHalf_le (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The value of `lowerHalf`. -/
theorem coe_lowerHalf (z : closedBall (0 : ℂ) 1) :
    (lowerHalf z : ℂ) = I - 2 * ((z : ℂ).im : ℂ) * z :=
  rfl

/-- The value of `upperHalf`. -/
theorem coe_upperHalf (z : closedBall (0 : ℂ) 1) :
    (upperHalf z : ℂ) = -I + 2 * ((z : ℂ).im : ℂ) * z :=
  rfl

/-- Both maps send the unit circle into itself. -/
theorem norm_lowerHalf_eq {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ‖(lowerHalf z : ℂ)‖ = 1 ∧ ‖(upperHalf z : ℂ)‖ = 1 := by
  have h : normSq (lowerHalf z : ℂ) = 1 := by
    rw [coe_lowerHalf, normSq_lowerHalf, normSq_eq_norm_sq, hz]
    ring
  have h' : ‖(lowerHalf z : ℂ)‖ = 1 := by rw [norm_def, h, Real.sqrt_one]
  exact ⟨h', by rw [coe_upperHalf, neg_add_eq_sub, norm_sub_rev, ← coe_lowerHalf, h']⟩

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z : X}

/-- The disk that is `u` on the lower half, through `lowerHalf`, and `v` on the upper half,
through `upperHalf`, for Whitney disks `u` from `x` to `y` and `v` from `y` to `z`. -/
noncomputable def juxtaposeDisk
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) :
    C(closedBall (0 : ℂ) 1, X) where
  toFun p := if (p : ℂ).im ≤ 0 then u.1 (lowerHalf p) else v.1 (upperHalf p)
  continuous_toFun := by
    refine Continuous.if_le (u.1.continuous.comp lowerHalf.continuous)
      (v.1.continuous.comp upperHalf.continuous) (by fun_prop) continuous_const fun p hp => ?_
    exact (u.2.2.1 _ (by simp [coe_lowerHalf, hp])).trans
      (v.2.1 _ (by simp [coe_upperHalf, hp])).symm

/-- The juxtaposed disk is a Whitney disk from `x` to `z`. -/
theorem isWhitneyDisk_juxtaposeDisk
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) :
    IsWhitneyDisk Tα Tβ x z (juxtaposeDisk u v) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hn hr => ?_, fun p hn hr => ?_⟩
  · refine (if_pos (by simp [hp])).trans (u.2.1 _ ?_)
    rw [coe_lowerHalf, hp]
    simp
    ring
  · refine (if_neg (by simp [hp])).trans (v.2.2.1 _ ?_)
    rw [coe_upperHalf, hp]
    simp
    ring
  all_goals
    change (if (p : ℂ).im ≤ 0 then u.1 (lowerHalf p) else v.1 (upperHalf p)) ∈ _
    split_ifs with h
    · first
        | refine u.2.2.2.1 _ (norm_lowerHalf_eq hn).1 ?_
        | refine u.2.2.2.2 _ (norm_lowerHalf_eq hn).1 ?_
      simp [coe_lowerHalf]
      nlinarith
    · first
        | refine v.2.2.2.1 _ (norm_lowerHalf_eq hn).2 ?_
        | refine v.2.2.2.2 _ (norm_lowerHalf_eq hn).2 ?_
      simp [coe_upperHalf]
      nlinarith

/-- Homotopies of the two disks through Whitney disks give one of the juxtaposed disks. -/
theorem homotopicWith_juxtaposeDisk
    {u u' : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    {v v' : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}}
    (hu : ContinuousMap.HomotopicWith u.1 u'.1 (IsWhitneyDisk Tα Tβ x y))
    (hv : ContinuousMap.HomotopicWith v.1 v'.1 (IsWhitneyDisk Tα Tβ y z)) :
    ContinuousMap.HomotopicWith (juxtaposeDisk u v) (juxtaposeDisk u' v')
      (IsWhitneyDisk Tα Tβ x z) := by
  obtain ⟨F⟩ := hu
  obtain ⟨G⟩ := hv
  exact ⟨{
    toFun := fun p => if (p.2 : ℂ).im ≤ 0 then F (p.1, lowerHalf p.2) else G (p.1, upperHalf p.2)
    continuous_toFun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
        fun p hp => ?_
      exact ((F.prop p.1).2.1 _ (by simp [coe_lowerHalf, hp])).trans
        ((G.prop p.1).1 _ (by simp [coe_upperHalf, hp])).symm
    map_zero_left := fun p => by simp only [F.apply_zero, G.apply_zero]; rfl
    map_one_left := fun p => by simp only [F.apply_one, G.apply_one]; rfl
    prop' := fun r => isWhitneyDisk_juxtaposeDisk
      ⟨_, F.prop r⟩ ⟨_, G.prop r⟩ }⟩

/-- The *juxtaposition* `φ * ψ` of a class `φ` of Whitney disks from `x` to `y` with a class `ψ`
of Whitney disks from `y` to `z`: the class of the disk from `x` to `z` that runs a representative
of `φ` on the lower half of the disk, next to `-i`, and a representative of `ψ` on the upper half,
next to `i`, the real diameter going to `y`.  The halves are identified with the disk by
`p ↦ i - 2 (Im p) p` and `p ↦ -i + 2 (Im p) p`.

See more: ozsvath-szabo-holomorphic-disks p.12
Convention: the first class lies at the end `-i` (`t = -∞` on the strip), so `φ * ψ` goes from `x` to `z`; classes are plain homotopy classes of Whitney disks in any space, for any two subsets. -/
noncomputable def juxtapose (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) :
    WhitneyClass Tα Tβ x z :=
  Quot.lift₂ (fun u v => Quot.mk _ ⟨juxtaposeDisk u v, isWhitneyDisk_juxtaposeDisk u v⟩)
    (fun u _ _ h => Quot.sound
      (homotopicWith_juxtaposeDisk (ContinuousMap.HomotopicWith.refl u.1 u.2) h))
    (fun _ _ v h => Quot.sound
      (homotopicWith_juxtaposeDisk h (ContinuousMap.HomotopicWith.refl v.1 v.2)))
    φ ψ

end FloerAnalysis
