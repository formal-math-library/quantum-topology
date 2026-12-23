/-
A closed sheet moved into general position with another one.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Generic

/-!
# A closed sheet moved into general position

A sheet whose map is minus one on the edge crosses any other sheet transversally after a small turn
that fades out in a collar of the edge; its class relative to the edge and its type stay.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_crossing_turnedMap`
* `Canon.Sutured.Piece.IsSheet.exists_isTransversePair_turn`
-/

noncomputable section

open Set Filter Function Topology Metric MeasureTheory
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ ψ : N → ℂ}

omit [T2Space N] in
/-- Turned by almost every small angle a sheet crosses a given one transversally. -/
theorem IsSheet.exists_crossing_turnedMap (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ) {η₀ : ℝ}
    (hη₀ : 0 < η₀) (hη4 : η₀ ≤ 1 / 4) :
    ∃ η ∈ Ioo 0 η₀, ∀ x ∈ P.sheet φ, turnedMap ψ η x = 1 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (turnedMap ψ η y).im)) x) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  set G : N → ℝ := fun y => turn (ψ y)
  set W : Set N := ψ ⁻¹' Complex.slitPlane
  have hW : IsOpen W := Complex.isOpen_slitPlane.preimage hψ.contMDiff.continuous
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G W := fun y hy =>
    ((contDiffAt_turn hy).contMDiffAt.comp y (hψ.contMDiff y)).contMDiffWithinAt
  set Z : Set ℝ := G '' {x | x ∈ W ∧ (φ x).im = 0 ∧ (∃ z : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z ≠ (0 : ℝ)) ∧
    ∀ z : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z = (0 : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x z = (0 : ℝ)}
  have hZ : volume Z = 0 :=
    volume_image_critical_onLevel_space_eq_zero hW hG hφ.contMDiff_im
  obtain ⟨η, hη, hηZ⟩ : ∃ η ∈ Ioo 0 η₀, η ∉ Z := by
    by_contra! hall
    have := measure_mono_null (fun t ht => hall t ht) hZ
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at this
    exact hη₀.not_ge this
  have hη4' : |η| < 1 / 4 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  refine ⟨η, hη, fun x hx hx1 => ?_⟩
  have hψx := turnedMap_eq_one_iff.1 hx1
  have hGx : G x = η := (congrArg turn hψx).trans (turn_exp (by linarith))
  have hxW : x ∈ W := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun harg => ?_, by
      rw [hψx]; exact Circle.coe_ne_zero _⟩
    rw [show G x = turn (ψ x) from rfl, turn, harg] at hGx
    have : π / (2 * π) = 1 / 2 := by field_simp
    linarith [abs_lt.1 hη4']
  have hreg := hφ.regular x hx.1 hx.2
  obtain ⟨v, hv, hv'⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ) := by
    by_contra! hall
    obtain ⟨z, hz⟩ := surjective_mfderiv_of_ne_zero hreg (1 : ℝ)
    exact hηZ ⟨x, ⟨hxW, by simp [hx.2], ⟨z, fun h => one_ne_zero (α := ℝ) (hz.symm.trans h)⟩,
      hall⟩, hGx⟩
  have hd := hasMFDerivAt_im_turnedMap hψ.contMDiff hη4' hx1
  refine surjective_mfderiv_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
    hd.mdifferentiableAt hreg (v := v) hv ?_
  rw [hd.mfderiv]
  exact mul_ne_zero Real.two_pi_pos.ne' hv'

/-- A small turn, zero on the edge, makes a sheet away from the edge transverse to a given one. -/
theorem IsSheet.exists_isTransversePair_turn (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hψe : EqOn ψ (fun _ => -1) P.edge) :
    ∃ (ψ' : N → ℂ) (d : N → ℝ), P.IsTransversePair φ ψ' ∧ EqOn ψ' (fun _ => -1) P.edge ∧
      Nonempty (P.sheet ψ ≃ₜ P.sheet ψ') ∧ ContinuousOn d P.side ∧ EqOn d 0 P.edge ∧
      ∀ x ∈ P.side, ψ' x = ψ x * (Circle.exp (2 * π * d x) : ℂ) := by
  obtain ⟨c, hc, w, hw, hfar⟩ := hψ.exists_collar hψe
  obtain ⟨η₁, hη₁, hη4, hturn⟩ := hψ.exists_turnedMap
  obtain ⟨η, hη, hcross⟩ := hφ.exists_crossing_turnedMap hψ (lt_min hη₁ hw)
    ((min_le_left _ _).trans hη4)
  obtain ⟨hη0, hηlt⟩ := hη
  obtain ⟨hηη₁, hηw⟩ := lt_min_iff.1 hηlt
  have hη4' : |η| < 1 / 4 := by rw [abs_of_pos hη0]; linarith
  obtain ⟨hT, ⟨eT⟩⟩ := hturn η (by rwa [abs_of_pos hη0])
  set d : N → ℝ := fun x => -(η * Real.smoothTransition (2 * P.height x / c - 1))
  have hds : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const c).sub contDiff_const))).neg.contMDiff.comp
      P.isCompactSide.contMDiff
  have hd0 : ∀ x ∈ P.edge, d x = 0 := fun x hx => by
    simp [d, show P.height x = 0 from hx, Real.smoothTransition.zero_of_nonpos]
  set ψ' : N → ℂ := fun x => ψ x * (Circle.exp (2 * π * d x) : ℂ)
  have hψ's : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ' := by
    have he : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
        p.1 * ((Circle.exp (2 * π * p.2) : Circle) : ℂ) := by
      simp only [Circle.coe_exp]
      exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp
    exact he.contMDiff.comp (hψ.contMDiff.prodMk_space hds)
  -- in the collar neither map is one
  have hno : ∀ x ∈ P.side, P.height x ≤ c → ∀ s : ℝ, |s| ≤ η →
      ψ x * (Circle.exp (2 * π * s) : ℂ) ≠ 1 := by
    intro x hx hle s hs h
    rw [← exp_turn (hψ.norm_eq_one x hx), ← Circle.coe_mul, ← Circle.exp_add, ← mul_add,
      Circle.coe_eq_one, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    have he : turn (ψ x) + s = n :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    obtain ⟨h1, h2⟩ := turn_mem_Ioc (ψ x)
    obtain ⟨h3, h4⟩ := abs_le.1 hs
    obtain ⟨h5, h6⟩ := abs_lt.1 hη4'
    have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 hlo
    have := Int.cast_lt.1 hhi
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero] at he
    have := hfar x hx hle
    rw [show turn (ψ x) = -s by linarith, abs_neg] at this
    linarith
  have hβ : ∀ x, |d x| ≤ η := fun x => by
    rw [abs_neg, abs_mul, abs_of_pos hη0, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right hη0.le (Real.smoothTransition.le_one _)
  have hhigh : ∀ x, c < P.height x → ψ' =ᶠ[𝓝 x] turnedMap ψ η := fun x hx => by
    filter_upwards [P.continuous_height.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    show ψ y * _ = ψ y * _
    rw [show d y = -η by
      show -(η * _) = -η
      rw [Real.smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, le_div_iff₀ hc]
        linarith), mul_one], mul_neg]
  have hsheet : P.sheet ψ' = P.sheet (turnedMap ψ η) := by
    ext x
    refine and_congr_right fun hx => ?_
    rcases le_or_gt (P.height x) c with hle | hgt
    · refine iff_of_false (hno x hx hle _ (hβ x)) ?_
      show ψ x * _ ≠ 1
      rw [← mul_neg]
      exact hno x hx hle _ (by rw [abs_neg, abs_of_pos hη0])
    · rw [(hhigh x hgt).eq_of_nhds]
  have hhi : ∀ x ∈ P.sheet ψ', c < P.height x := fun x hx =>
    lt_of_not_ge fun hle => hno x hx.1 hle _ (hβ x) hx.2
  have hψ'e : ∀ x ∈ P.edge, ψ' x = -1 := fun x hx => by
    show ψ x * _ = _
    rw [hd0 x hx, hψe hx]
    simp
  have hne : ∀ x ∈ P.edge, ψ' x ≠ 1 := fun x hx h => by
    rw [hψ'e x hx] at h
    norm_num at h
  have hev : ∀ x ∈ P.sheet ψ', (fun y => (ψ' y).im) =ᶠ[𝓝 x] fun y => (turnedMap ψ η y).im :=
    fun x hx => (hhigh x (hhi x hx)).fun_comp Complex.im
  have hψ' : P.IsSheet ψ' := ⟨hψ's, fun x hx => by
      show ‖ψ x * _‖ = 1
      rw [norm_mul, hψ.norm_eq_one x hx, Circle.norm_coe, mul_one],
    fun x hx h => by
      rw [(hev x ⟨hx, h⟩).mfderiv_eq]
      exact hT.regular x hx ((hsheet ▸ (show x ∈ P.sheet ψ' from ⟨hx, h⟩)).2),
    fun x hx h => absurd h (hne x hx), fun x hx _ h => absurd h (hne x hx),
    fun x hx => hne x (P.filled_subset hx).1⟩
  refine ⟨ψ', d, ⟨hφ, hψ', fun x hx => ?_, fun x hx => absurd hx.2.2 (hne x hx.2.1)⟩, hψ'e,
    ⟨eT.trans (Homeomorph.setCongr hsheet.symm)⟩, hds.continuous.continuousOn, hd0,
    fun _ _ => rfl⟩
  rw [(show (fun y => ((φ y).im, (ψ' y).im)) =ᶠ[𝓝 x] fun y => ((φ y).im, (turnedMap ψ η y).im) from
    (hev x hx.2).mono fun y hy => congrArg (Prod.mk _) hy).mfderiv_eq]
  exact hcross x hx.1 (hsheet ▸ hx.2).2

end Canon.Sutured.Piece

end
