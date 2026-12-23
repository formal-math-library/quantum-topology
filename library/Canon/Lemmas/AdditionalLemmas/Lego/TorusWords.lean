/-
Words in the twists of the torus with one hole.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.TorusArcs
import Canon.Lemmas.AdditionalLemmas.Lego.TorusBraid

/-!
# Words in the twists of the torus with one hole

The twists about the curve and the seam act on the free group of the surface as the two standard
automorphisms, whose relations follow from the braid relation.

## Main results

* `AdditionalLemmas.Lego.mem_normalClosure_of_modular`: the relations between a twist and the S-move.
* `AdditionalLemmas.Lego.exists_torusAction`: the action on the free group.
-/

open scoped Manifold ContDiff
open BordismPresentation.OneHoledTorus Published3 Surface
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

/-- A word in the twist about the curve and the inverse of the product of three twists which acts
trivially is a consequence of one relator. -/
theorem mem_normalClosure_of_modular {w : FreeGroup (Fin 2)}
    (hw : FreeGroup.lift ![torusTwistA, (torusTwistA * torusTwistB * torusTwistA)⁻¹] w = 1) :
    w ∈ Subgroup.normalClosure {of 0 * of 1 * of 0 * of 1 * of 0 * (of 1)⁻¹} := by
  set R : Set (FreeGroup (Fin 2)) := {of 0 * of 1 * of 0 * of 1 * of 0 * (of 1)⁻¹} with hR
  -- the two systems of generators
  let ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![of 0, (of 0)⁻¹ * (of 1)⁻¹ * (of 0)⁻¹]
  let ψ' : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![of 0, (of 0 * of 1 * of 0)⁻¹]
  have h1 : ψ.comp ψ' = .id _ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [ψ, ψ', mul_assoc]
  have h2 : (FreeGroup.lift ![torusTwistA, torusTwistB]).comp ψ' =
      FreeGroup.lift ![torusTwistA, (torusTwistA * torusTwistB * torusTwistA)⁻¹] :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [ψ']
  have h3 := mem_normalClosure_of_torusTwists (w := ψ' w) ((DFunLike.congr_fun h2 w).trans hw)
  have h4 : Subgroup.normalClosure {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹} ≤
      (Subgroup.normalClosure R).comap ψ := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    have h := Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure
      (show of 0 * of 1 * of 0 * of 1 * of 0 * (of 1)⁻¹ ∈ R from rfl)) (of 1)⁻¹
    show ψ _ ∈ Subgroup.normalClosure R
    convert h using 1
    simp only [ψ, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    group
  have h5 := h4 h3
  rwa [Subgroup.mem_comap, ← MonoidHom.comp_apply, h1] at h5

/-- The action on the free group. -/
theorem exists_torusAction : ∃ Λ : homeoGroup eSurface.orientation (∅ : Set Body) →*
      MulAut (FreeGroup (Fin 2)), (∀ h k, Λ h = Λ k ↔ loopAction h = loopAction k) ∧
    (∀ t, IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk t) → Λ t = torusTwistA) ∧
      ∀ t, IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk t) → Λ t = torusTwistB := by
  obtain ⟨e, h0, h1⟩ := exists_mulEquiv_freeGroup
  refine ⟨(MulAut.congr e.symm).toMonoidHom.comp loopAction, fun h k =>
    (MulAut.congr e.symm).injective.eq_iff, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hx, hy⟩ := loopAction_curve ht
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun i => ?_)
    fin_cases i
    · show e.symm (loopAction t (e (of 0))) = torusTwistA (of 0)
      rw [h0, hx, ← h0, MulEquiv.symm_apply_apply]
      simp [torusTwistA]
    · show e.symm (loopAction t (e (of 1))) = torusTwistA (of 1)
      rw [h1, hy, ← h1, ← h0, map_mul, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
      simp [torusTwistA]
  · obtain ⟨hy, hx⟩ := loopAction_seam ht
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun i => ?_)
    fin_cases i
    · show e.symm (loopAction t (e (of 0))) = torusTwistB (of 0)
      rw [h0, hx, ← h0, ← h1, map_mul, map_inv, MulEquiv.symm_apply_apply,
        MulEquiv.symm_apply_apply]
      simp [torusTwistB]
    · show e.symm (loopAction t (e (of 1))) = torusTwistB (of 1)
      rw [h1, hy, ← h1, MulEquiv.symm_apply_apply]
      simp [torusTwistB]

end AdditionalLemmas.Lego
