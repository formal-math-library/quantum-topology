import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkColimits

/-!
# Colimits of quasi-coherent modules and D-modules

On an affine scheme the quasi-coherent modules are the sheaves `M^~`, and these are closed under
colimits. Restriction to an affine open preserves colimits, so the same holds on every scheme, and
for D-modules, whose colimits are those of the underlying modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Colimits of quasi-coherent modules on a scheme are quasi-coherent. -/
theorem isClosedUnderColimitsOfShape_isQuasicoherent (X : Scheme.{u}) (J : Type u)
    [SmallCategory J] :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro (M : X.Modules) ⟨p⟩
    have h (U : X.Opens) (hU : IsAffineOpen U) : (M.restrict hU.fromSpec).IsQuasicoherent := by
      let F := Scheme.Modules.restrictFunctor hU.fromSpec
      have : PreservesColimitsOfSize.{u, u} F :=
        (Scheme.Modules.restrictAdjunction hU.fromSpec).leftAdjoint_preservesColimits
      have : PreservesColimitsOfSize.{u, u} (tilde.functor Γ(X, U)) :=
        tilde.adjunction.leftAdjoint_preservesColimits
      have : (tilde.functor Γ(X, U)).essImage.IsClosedUnderColimitsOfShape J := inferInstance
      have hF : (tilde.functor Γ(X, U)).essImage (F.obj M) :=
        ObjectProperty.prop_of_isColimit _ (isColimitOfPreserves F p.isColimit) fun j => by
          rw [essImage_tilde]
          have : (p.diag.obj j).IsQuasicoherent := p.prop_diag_obj j
          exact Scheme.Modules.isQuasicoherent_restrictFunctor _ _
      rwa [essImage_tilde] at hF
    have (U : X.affineOpens) := h U.1 U.2
    exact Scheme.Modules.isQuasicoherent_of_affineOpens M (fun U : X.affineOpens => U.1)
      (fun U => U.2) (iSup_affineOpens_eq_top X)

/-- Colimits of quasi-coherent D-modules are quasi-coherent. -/
theorem isClosedUnderColimitsOfShape_isQuasicoherentDModule {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) (J : Type u) [SmallCategory J] :
    (isQuasicoherentDModule X).IsClosedUnderColimitsOfShape J := by
  let S := SheafOfModules.toTopSheaf X.left.ringCatSheaf
  have : PreservesColimitsOfSize.{u, u} (forgetAction X ⋙ S) :=
    SheafOfModules.preservesColimitsOfSize_toTopSheaf (R := differentialOperatorSheaf X)
  have : PreservesColimitsOfSize.{u, u} S := SheafOfModules.preservesColimitsOfSize_toTopSheaf
  have : S.ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf X.left.ringCatSheaf).ReflectsIsomorphisms
  have : ReflectsColimitsOfSize.{u, u} S := reflectsColimits_of_reflectsIsomorphisms
  have := preservesColimits_of_reflects_of_preserves (forgetAction X) S
  have := isClosedUnderColimitsOfShape_isQuasicoherent X.left J
  exact inferInstanceAs (((SheafOfModules.isQuasicoherent X.left.ringCatSheaf).inverseImage
    (forgetAction X)).IsClosedUnderColimitsOfShape J)

end DerivedGeometry
