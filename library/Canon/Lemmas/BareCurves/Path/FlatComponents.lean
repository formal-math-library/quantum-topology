/-
Lemmas only: curves in the flat part have no closed components.
-/
import Canon.Lemmas.BareCurves.Path.FlatConfined

/-!
# Curves in the flat part have no closed components

## Main result

* `BareCurves.mem_reduced_of_isWithin`: the statement, for forms near that of the cotangent bundle.
-/

open KnotContact Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

/-- Structures near one with a slope, for a form near that of the cotangent bundle. -/
private theorem phaseForm_pos {f : ℝ} (hf : 0 < f) {β : Phase [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ v w, |β ![v, w] - phaseForm ![v, w]| ≤ 1 / 10 *
      √(phaseForm ![v, slopeStructure f v]) * √(phaseForm ![w, slopeStructure f w]))
    {A : Phase →L[ℝ] Phase} (hA : ∀ v, β ![(A - slopeStructure f) v,
      slopeStructure f ((A - slopeStructure f) v)] ≤ (1 / 2) ^ 2 * β ![v, slopeStructure f v])
    {v : Phase} (hv : v ≠ 0) : 0 < phaseForm ![v, A v] := by
  have h0 (v : Phase) : 0 ≤ phaseForm ![v, slopeStructure f v] := by
    rw [phaseForm_apply_slopeStructure]
    positivity
  have h1 (v : Phase) : |β ![v, slopeStructure f v] - phaseForm ![v, slopeStructure f v]| ≤
      1 / 10 * phaseForm ![v, slopeStructure f v] := by
    refine (hβ _ _).trans_eq ?_
    rw [phaseForm_slopeStructure hf.ne', mul_assoc, Real.mul_self_sqrt (h0 v)]
  have h3 := phaseForm_slopeStructure_pos hf hv
  have h4 : phaseForm ![(A - slopeStructure f) v, slopeStructure f ((A - slopeStructure f) v)] <
      phaseForm ![v, slopeStructure f v] := by
    linarith [hA v, abs_le.1 (h1 v), abs_le.1 (h1 ((A - slopeStructure f) v))]
  have h5 := abs_apply_two_le_of_invariant (slopeStructure_slopeStructure hf.ne')
    (phaseForm_slopeStructure hf.ne') h0 v ((A - slopeStructure f) v)
  have h6 := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (h0 _) h4) (Real.sqrt_pos.2 h3)
  rw [Real.mul_self_sqrt h3.le] at h6
  have h7 := apply_two_add phaseForm v (slopeStructure f v) ((A - slopeStructure f) v)
  rw [sub_apply, add_sub_cancel, ← sub_apply] at h7
  linarith [(abs_le.1 h5).1]

/-- **Curves in the flat part have no closed components**, also if the symplectic form is only near
that of the cotangent bundle. -/
theorem mem_reduced_of_isWithin {R h κ : ℝ} (hκ : 0 < κ) (hh : 0 < h) {L : Set (flatPart R h)}
    {σ : SymplecticForm 𝓘(ℝ, Phase) (flatPart R h)}
    (hσ : ∀ q (v w : Phase), let J := slopeStructure (κ * ‖q.1.2‖)
      |σ.toFun q ![v, w] - phaseForm ![v, w]| ≤
        1 / 10 * √(phaseForm ![v, J v]) * √(phaseForm ![w, J w]))
    {u : BareMap L} {J' : u.carrier → EndoField Phase (flatPart R h)}
    (hJ' : ∀ p, IsWithin σ (slopeField κ) (1 / 2) (u.toFun p) (J' p (u.toFun p))
      (slopeField κ (u.toFun p))) (hu : u.IsHolomorphic J') : u ∈ BareMap.reduced L := by
  let u' : BareMap (Subtype.val '' L) :=
    { carrier := u.carrier
      toFun := fun p => u.toFun p
      continuous_toFun := continuous_subtype_val.comp u.continuous_toFun
      mapsTo_boundary := fun p hp => mem_image_of_mem _ (u.mapsTo_boundary hp)
      isBare := fun p => (u.isBare p).imp fun q hq => hq.imp_right Subtype.val_injective.ne }
  have hd (p : u.carrier) (v) : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u'.toFun p v : Phase) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun p v := by
    have h1 := mfderiv_comp p ((contMDiff_subtype_val (I := 𝓘(ℝ, Phase)) (n := ∞)).mdifferentiableAt
      (by simp)) (hu.1.mdifferentiableAt (by simp) (x := p))
    rw [mfderiv_opens_subtype_val] at h1
    exact DFunLike.congr_fun h1 v
  exact mem_reduced_of_phaseForm (u := u') (J' := fun p _ => J' p (u.toFun p))
    ⟨contMDiff_subtype_val.comp hu.1, fun p =>
      (hd p _).trans ((hu.2 p).trans (congrArg (J' p (u.toFun p)) (hd p _).symm))⟩
    fun p v hv => phaseForm_pos (mul_pos hκ (hh.trans (u.toFun p).2.2)) (hσ (u.toFun p)) (hJ' p) hv

end BareCurves
