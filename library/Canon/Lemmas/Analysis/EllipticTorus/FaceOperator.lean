/-
An operator between faces of the cube that cut-offs of the open cube do not see.
-/
import Canon.Lemmas.Analysis.EllipticTorus.PseudoLocal

/-!
# What cut-offs of the open cube do not see

The operator `u ↦ u(p) δ₀` relates the points `p` and `0` of the torus.  When `p` lies on a face of
the cube it is pseudo-local inside the cube, though its kernel is singular at `(0, p)`: the test
functions of the open cube vanish near both points.

## Main definitions

* `EllipticTorus.faceOp`: the operator.

## Main results

* `EllipticTorus.isPseudoLocalInCube_faceOp`: it is pseudo-local inside the cube.
-/

open Set

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {θ : (ι → ℝ) → ℝ} {p : ι → ℝ} {i : ι}

/-- The Fourier series of a test function of the open cube vanishes on the faces. -/
theorem IsTest.tsum_character_mul_cutKer (h : IsTest θ) (hi : p i = 0) :
    ∑' n, character n p * cutKer θ n = 0 :=
  (tsum_character_smul_coeff (isPeriodic_periodize _) (contDiff_periodize_ofReal h.2 h.1).continuous
    (summable_norm_of_kerNorm (kerNorm_cutKer_ne_top h.2 h.1 0)) p).trans
      (periodize_eventuallyEq_zero (tsupport_ofReal_comp_subset h.2) (i := i)
        (by simp [hi])).eq_of_nhds

/-- The operator `u ↦ u(p) δ₀` on coefficient families. -/
def faceOp (p : ι → ℝ) (c : (ι → ℤ) → ℂ) : (ι → ℤ) → ℂ := fun _ => ∑' m, character m p * c m

/-- A test function of the open cube vanishes where the values of the operator live. -/
theorem IsTest.cutMul_faceOp [Nonempty ι] (h : IsTest θ) (p : ι → ℝ) (c : (ι → ℤ) → ℂ) :
    cutMul θ (faceOp p c) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 := h.tsum_character_mul_cutKer (p := 0) (i := i) rfl
  funext n
  show ∑' m, cutKer θ (n - m) • (∑' m, character m p * c m) = 0
  rw [← (Equiv.subLeft n).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, smul_eq_mul]
  simp only [show ∀ m : ι → ℤ, character m (0 : ι → ℝ) = 1 by simp [character], one_mul] at h0
  rw [tsum_mul_right, h0, zero_mul]

/-- The operator does not see what a test function of the open cube leaves, when `p` is on a
face. -/
theorem IsTest.faceOp_cutMul (h : IsTest θ) (hi : p i = 0) {c : (ι → ℤ) → ℂ}
    (hc : HasFiniteOrder c) : faceOp p (cutMul θ c) = 0 := by
  funext n
  show ∑' m, character m p * cutMul θ c m = 0
  by_cases hs : Summable fun m => character m p * cutMul θ c m
  swap
  · exact tsum_eq_zero_of_not_summable hs
  obtain ⟨ρ, hρ, -, hρθ⟩ := exists_isTest_between (isClosed_tsupport θ)
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo : IsOpen (openCube ι)) h.2 subset_rfl
  set d := cutMul θ c
  have hd : cutMul ρ d = d := IsOneNear.cutMul_cutMul hρ h hρθ hc
  have ha : Summable fun k => ‖character k p * cutKer ρ k‖ :=
    (summable_norm_of_kerNorm (kerNorm_cutKer_ne_top hρ.2 hρ.1 0)).congr fun k => by
      simp [norm_character]
  -- the value at `p` of the product with `ρ` is the product of the values
  have hm := tsum_mul_tsum_of_summable_norm ha hs.norm
  let e : (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
    ⟨fun z => (z.1 - z.2, z.2), fun z => (z.1 + z.2, z.2), fun z => by simp, fun z => by simp⟩
  rw [hρ.tsum_character_mul_cutKer hi, zero_mul, ← e.tsum_eq] at hm
  refine Eq.trans (tsum_congr fun n => ?_) ((hm.trans
    ((e.summable_iff.2 (summable_mul_of_summable_norm ha hs.norm)).tsum_prod)).symm)
  conv_lhs => rw [← hd]
  show character n p * ∑' m, cutKer ρ (n - m) • d m = _
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  show _ = character (n - m) p * cutKer ρ (n - m) * (character m p * d m)
  rw [show character n p = character (n - m) p * character m p by
    rw [← character_add, sub_add_cancel], smul_eq_mul]
  ring

/-- **Pseudo-locality inside the cube does not see the faces**: the operator `u ↦ u(p) δ₀` has it
for every `p` on a face. -/
theorem isPseudoLocalInCube_faceOp (hi : p i = 0) : IsPseudoLocalInCube (faceOp p) :=
  have : Nonempty ι := ⟨i⟩
  fun _ _ hθ hρ _ => ⟨IsSmoothing.zero.congr fun c _ => by
      rw [hθ.cutMul_faceOp, hθ.cutMul_faceOp, sub_self],
    IsSmoothing.zero.congr fun c hc => by
      rw [hθ.faceOp_cutMul hi hc, hρ.isOfOrder_cutMul.map_zero, sub_self]⟩

end EllipticTorus
