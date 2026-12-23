/-
Weights of doubles of fillings that are surgeries on one filling.
-/
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.WeightShift

/-!
# The weight of the double of two surgeries on one filling

Two fillings `x`, `y` of an extended surface are surgeries on one filling `H` along tubes.  The
weight of `x` glued to the reversed `y` is a number of `x` alone, less the same number of `y`, plus
a difference of signatures of matrices that allow the values on the tubes.  When the block of the
matrix belonging to the tubes of `y` is minus the matrix of `y` up to signs of the basis vectors,
and the presenting block of the latter vanishes, this difference is one signature.

## Main definitions

* `Canon.WeightedBordism.reducedWeight`: the number of a filling.

## Main results

* `Canon.WeightedBordism.weight_comp_reverse_eq_of_le_linkingRelation`
-/

noncomputable section

open Set LinearMap
open scoped Manifold ContDiff

namespace Canon

namespace WeightedBordism

variable {S : ExtendedSurface} {H : Bordism ExtendedSurface.empty.surface S.surface}
  (x y : WeightedBordism ExtendedSurface.empty S)
  {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
  {τ : ι → Circle × ℂ → H.carrier} {σ : ι → Circle × ℂ → x.bordism.carrier}
  {ψ : H.carrier → x.bordism.carrier}
  {τ' : ι' → Circle × ℂ → H.carrier} {σ' : ι' → Circle × ℂ → y.bordism.carrier}
  {ψ' : H.carrier → y.bordism.carrier}

/-- The weight of a surgery on a filling, less the index of the values on the tubes of the classes
of their exterior that restrict into the Lagrangian of the surface. -/
def reducedWeight (h : H.IsSurgeryAlong x.bordism τ σ ψ) : ℤ :=
  x.weight - maslovIndex (tubesForm ι) (ker (fst ℝ (ι → ℝ) (ι → ℝ)))
    (ker (snd ℝ (ι → ℝ) (ι → ℝ)))
    (relationPreimage (H.exteriorRelation h.gluing.link.isEmbeddedTubeFamily h.range_subset)
      S.lagrangian)

/-- If matrices allow the values on the tubes in the two doubles, the weight of one filling glued
to the reverse of the other is the difference of the reduced weights plus one signature. -/
theorem weight_comp_reverse_eq_of_le_linkingRelation [DecidableEq ι] [DecidableEq ι']
    [DecidableEq κ] (h : H.IsSurgeryAlong x.bordism τ σ ψ)
    (h' : H.IsSurgeryAlong y.bordism τ' σ' ψ')
    {A : Matrix ((κ ⊕ ι') ⊕ ι) ((κ ⊕ ι') ⊕ ι) ℤ} (hA : A.IsSymm)
    {B : Matrix (κ ⊕ ι') (κ ⊕ ι') ℤ} (hB : B.IsSymm) (hB₀ : B.toBlocks₁₁ = 0)
    (s : κ ⊕ ι' → ℤˣ) (hAB : ∀ i j, A.toBlocks₁₁ i j = -(s i * s j : ℤ) * B i j)
    (hle : relationPreimage
        (H.exteriorRelation h.gluing.link.isEmbeddedTubeFamily h.range_subset)
        (y.bordism.pushLagrangian ExtendedSurface.empty.lagrangian) ≤ linkingRelation A)
    (hle' : relationPreimage
        (H.exteriorRelation h'.gluing.link.isEmbeddedTubeFamily h'.range_subset)
        (H.pushLagrangian ExtendedSurface.empty.lagrangian) ≤ linkingRelation B) :
    (x.comp y.reverse).weight =
      x.reducedWeight h - y.reducedWeight h' + IntegralForm.signature A := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  set N := H.exteriorRelation h.gluing.link.isEmbeddedTubeFamily h.range_subset
  set N' := H.exteriorRelation h'.gluing.link.isEmbeddedTubeFamily h'.range_subset
  set L₀ := ExtendedSurface.empty.lagrangian
  have hω := S.surface.cupForm_isAlt
  have hn := S.surface.cupForm_nondegenerate
  have hN := H.isLagrangian_exteriorRelation h.gluing.link h.range_subset
  have hN' := H.isLagrangian_exteriorRelation h'.gluing.link h'.range_subset
  have hy : IsLagrangian S.surface.cupForm (y.bordism.pushLagrangian L₀) :=
    y.bordism.isLagrangian_pushLagrangian ExtendedSurface.empty.isLagrangian
  have hH : IsLagrangian S.surface.cupForm (H.pushLagrangian L₀) :=
    H.isLagrangian_pushLagrangian ExtendedSurface.empty.isLagrangian
  have k₁ := maslovIndex_relation_assoc (a := ker (fst ℝ (ι → ℝ) (ι → ℝ)))
    (b := ker (snd ℝ (ι → ℝ) (ι → ℝ))) tubesForm_isAlt hω tubesForm_nondegenerate hn hN
    isLagrangian_ker_fst isLagrangian_ker_snd S.isLagrangian hy
  rw [H.relationImage_exteriorRelation_ker_fst h.gluing.link h.range_subset L₀,
    h.relationImage_exteriorRelation_ker_snd L₀,
    eq_linkingRelation_of_le hA (IsLagrangian.relationPreimage tubesForm_isAlt hω
      tubesForm_nondegenerate hn hN hy) hle, maslovIndex_linkingRelation hA,
    IntegralForm.signature_eq_neg_of_signs s hAB] at k₁
  have hs₀ : IntegralForm.signature B.toBlocks₁₁ = 0 :=
    self_eq_neg.1 (IntegralForm.signature_eq_neg_of_signs 1 fun i j => by simp [hB₀])
  have k₂ := maslovIndex_relation_assoc (a := ker (fst ℝ (ι' → ℝ) (ι' → ℝ)))
    (b := ker (snd ℝ (ι' → ℝ) (ι' → ℝ))) tubesForm_isAlt hω tubesForm_nondegenerate hn hN'
    isLagrangian_ker_fst isLagrangian_ker_snd S.isLagrangian hH
  rw [H.relationImage_exteriorRelation_ker_fst h'.gluing.link h'.range_subset L₀,
    h'.relationImage_exteriorRelation_ker_snd L₀,
    eq_linkingRelation_of_le hB (IsLagrangian.relationPreimage tubesForm_isAlt hω
      tubesForm_nondegenerate hn hN' hH) hle', maslovIndex_linkingRelation hB,
    hs₀, ← maslovIndex_rotate hω (H.pushLagrangian L₀)
      S.lagrangian (H.pushLagrangian L₀), ← maslovIndex_rotate hω S.lagrangian
      (H.pushLagrangian L₀) (H.pushLagrangian L₀), maslovIndex_self hω] at k₂
  have k₃ : maslovIndex S.surface.cupForm (H.pushLagrangian L₀) S.lagrangian
      (y.bordism.pushLagrangian L₀) = -maslovIndex S.surface.cupForm
        (y.bordism.pushLagrangian L₀) S.lagrangian (H.pushLagrangian L₀) := by
    rw [maslovIndex_swap hω S.lagrangian, maslovIndex_rotate hω (y.bordism.pushLagrangian L₀)]
  have key : (x.comp y.reverse).weight = x.weight + -y.weight - maslovIndex S.surface.cupForm
      (x.bordism.pushLagrangian L₀) S.lagrangian (y.bordism.pushLagrangian L₀) := rfl
  simp only [key, reducedWeight]
  linarith

end WeightedBordism

end Canon

end
