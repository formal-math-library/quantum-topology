/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation

/-!
# The automorphism of an invariant module over the slice

When `s` is a section of both `a` and `p`, the two inverse images of an invariant module restrict
to the module itself, so their identification gives an automorphism of it.

## Main definitions

* `ClassicalLanglands.sliceIso`: the automorphism.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Conjugation by the identity changes nothing. -/
theorem transportOperators_refl {U : X.left.Opens}
    (h : (Iso.refl X).inv.left ⁻¹ᵁ U ≤ U) (P : differentialOperatorsOn X U) :
    transportOperators (Iso.refl X).inv h P = P := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  refine (sectionsPullback (Iso.refl X).inv V.1).injective ?_
  rw [transportOperators_apply]
  rfl

end DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] {a p : Z ⟶ X} {s : X ⟶ Z} [IsClosedImmersion s.left]
  (hs : s ≫ p = 𝟙 X) (he : s ≫ a = 𝟙 X)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  [((forgetAction X).obj M).IsQuasicoherent]
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModuleMap a M N)
  {ψ : DModuleMap p M N} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal)

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] [IsClosedImmersion s.left] in
include he in
/-- The slice brings the preimage of an open back into it. -/
theorem preimage_preimage_le (U : X.left.Opens) : s.left ⁻¹ᵁ (a.left ⁻¹ᵁ U) ≤ U := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, he]
  exact le_rfl

/-- The automorphism of an invariant module over the slice. -/
def sliceIso : M ≅ M :=
  let T (U : X.left.Opens) : DSections M U ≃+ DSections M U :=
    AddEquiv.ofBijective (translationApp (Iso.refl X) φ hψ hs he U)
      (bijective_translationApp (Iso.refl X) φ hψ hs he hφ U)
  have hP : ∀ (U : X.left.Opens) (P : differentialOperatorsOn X U) (m : DSections M U),
      T U (operatorSMul M P m) = operatorSMul M P (T U m) := fun U P m =>
    (translationApp_operatorSMul (Iso.refl X) φ hψ hs he P m).trans
      (congrArg (fun Q : differentialOperatorsOn X U => operatorSMul M Q (T U m))
        (transportOperators_refl _ P))
  have hr : ∀ {U V : X.left.Opens} (h : V ≤ U) (m : DSections M U),
      T V (restrictDSection M h m) = restrictDSection M h (T U m) := fun h m =>
    translationApp_restrict (Iso.refl X) φ hψ hs he h m
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (T U.unop).toAddMonoidHom
          naturality := fun U V i => by ext m; exact hr i.unop.le m }
        fun U P m => hP U.unop P m
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (T U.unop).symm.toAddMonoidHom
          naturality := fun U V i => by
            ext m
            refine (T V.unop).injective ?_
            refine ((T V.unop).apply_symm_apply _).trans ?_
            exact ((hr i.unop.le _).trans
              (congrArg (restrictDSection M _) ((T U.unop).apply_symm_apply m))).symm }
        fun U P m => by
          refine (T U.unop).injective ?_
          refine ((T U.unop).apply_symm_apply _).trans ?_
          exact ((hP U.unop P _).trans
            (congrArg (operatorSMul M P) ((T U.unop).apply_symm_apply m))).symm
      hom_inv_id := by ext U m; exact (T U.unop).symm_apply_apply m
      inv_hom_id := by ext U m; exact (T U.unop).apply_symm_apply m }

/-- The automorphism near a point, computed in any open over the given one. -/
theorem restrictDSection_sliceIso {U : X.left.Opens} {V : Z.left.Opens}
    (hV : V ≤ a.left ⁻¹ᵁ U) (h : s.left ⁻¹ᵁ V ≤ U) (m : DSections M U) :
    restrictDSection M h ((sliceIso hs he φ hφ hψ).hom.val.app (op U) m) =
      (hψ.sliceHom hs).app V (restrictDSection N hV (φ.app U m)) :=
  restrictDSection_translationApp (Iso.refl X) φ hψ hs he hV h m

end ClassicalLanglands

end
