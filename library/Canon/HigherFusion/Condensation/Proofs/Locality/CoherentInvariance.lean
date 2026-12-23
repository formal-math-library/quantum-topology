import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.Condensation.Proofs.HoHom
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Coherent transformations into complete Segal spaces

Into an injectively fibrant diagram the strict mapping space computes the coherent
transformations, naturally in the source. Into a complete n-fold Segal space the coherent
transformations do not see Dwyer–Kan equivalences of n-fold Segal spaces in the source.

## Main definitions

* `HigherFusion.Condensation.ofMapSpace F G`: the comparison of the two spaces of maps.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_ofMapSpace`
* `HigherFusion.Condensation.isWeakEquivalence_coherentNat_precomp_iff`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_of_isDwyerKanEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ} {F F' G : NUpleSimplicialSpace.{u} n}

/-- Maps into a diagram as coherent transformations into it. -/
noncomputable def ofMapSpace (F G : NUpleSimplicialSpace.{u} n) :
    Canon.mapSpace F G ⟶ coherentNat F G :=
  Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.unit G) ≫ (Bridge.coherentNatIso F G).inv

/-- The comparison is natural in the source. -/
theorem ofMapSpace_precomp (α : F' ⟶ F) (G : NUpleSimplicialSpace.{u} n) :
    ofMapSpace F G ≫ coherentNat.precomp α G =
      Canon.mapSpace.precomp α G ≫ ofMapSpace F' G := by
  have h : Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.unit G) ≫
      Canon.mapSpace.precomp α (Canon.InjectiveReplacement.obj G) =
      Canon.mapSpace.precomp α G ≫
        Canon.mapSpace.postcomp F' (Canon.InjectiveReplacement.unit G) :=
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => by
      refine NatTrans.ext (funext fun j => ?_)
      exact (Category.assoc _ _ _).symm
  rw [Bridge.precomp_eq, ofMapSpace, ofMapSpace, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Category.assoc, h]

/-- A strict map goes to its coherent transformation. -/
theorem ofMapSpace_ofHom (α : F ⟶ G) :
    (ofMapSpace F G).app (op ⦋0⦌) (Canon.mapSpace.ofHom α) = coherentNat.ofNatTrans α := by
  have h : (Bridge.coherentNatIso F G).inv.app (op ⦋0⦌)
      ((Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) (coherentNat.ofNatTrans α)) =
        coherentNat.ofNatTrans α := by
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id]
    rfl
  rw [ofMapSpace, NatTrans.comp_app_apply, Canon.mapSpace.postcomp_ofHom]
  rwa [coherentNatIso_ofNatTrans] at h

/-- **Fibrant targets.** Into an injectively fibrant diagram the comparison is a weak
equivalence. -/
theorem isWeakEquivalence_ofMapSpace (F : NUpleSimplicialSpace.{u} n)
    (hG : Canon.IsInjectivelyFibrant G) : IsWeakEquivalence (ofMapSpace F G) :=
  ((Bridge.isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G) hG
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG.kanComplex_obj) F)).comp
    (isWeakEquivalence_of_isIso _)

/-- Into an injectively fibrant diagram restriction is a weak equivalence of coherent
transformations exactly when it is one of strict mapping spaces. -/
theorem isWeakEquivalence_coherentNat_precomp_iff (α : F' ⟶ F)
    (hG : Canon.IsInjectivelyFibrant G) :
    IsWeakEquivalence (coherentNat.precomp α G) ↔
      IsWeakEquivalence (Canon.mapSpace.precomp α G) := by
  have e := ofMapSpace_precomp α G
  exact ⟨fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_ofMapSpace F' hG)
      (e ▸ (isWeakEquivalence_ofMapSpace F hG).comp h),
    fun h => IsWeakEquivalence.of_comp_left (isWeakEquivalence_ofMapSpace F hG)
      (e.symm ▸ h.comp (isWeakEquivalence_ofMapSpace F' hG))⟩

/-- **Dwyer–Kan invariance.** Restriction along a Dwyer–Kan equivalence of n-fold Segal spaces is
a weak equivalence of coherent transformations into every complete one. -/
theorem isWeakEquivalence_precomp_of_isDwyerKanEquivalence
    {X Y D : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f)
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (hD : IsCompleteNFoldSegal D) :
    IsWeakEquivalence (coherentNat.precomp f D) := by
  obtain ⟨Z, c, hc⟩ := exists_isCompletion hY
  have hfc : IsCompletion (f ≫ c) :=
    ⟨hX, hc.2.1, hf.comp_of_isNFoldSegal hc.2.2 hc.2.1.1⟩
  have h := isWeakEquivalence_precomp_of_isCompletion hfc hD
  rw [coherentNat.precomp_comp] at h
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_precomp_of_isCompletion hc hD) h

end HigherFusion.Condensation
