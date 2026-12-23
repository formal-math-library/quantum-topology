import Canon.ClassicalLanglands.SquareRootDet.Proofs.BunInduced
import Canon.ClassicalLanglands.SquareRootDet.Statements
import Canon.Lemmas.FurtherNotions.BorelBundle.InducedFamilies
import Canon.FurtherNotions.BorelBundle

/-!
# The square root of the determinant on `Bun_T` and `Bun_N`: proof

The claims are identities between classes of line bundles on the stacks, computed from the
multiplicativity, the duality and the twist formula of the determinant of cohomology.

## Main statements

* `ClassicalLanglands.squareRoot_determinant_bun_proved`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DetCohomology HopfAlgebra FurtherNotions.BorelBundle TensorProduct

namespace ClassicalLanglands

/-- The inverse image along the identity is the module. -/
private def _root_.AlgebraicGeometry.StackModule.pullbackAlongIdIso {B : Scheme.{u}} {Y : Type*}
    [Category* Y] {π : Y ⥤ Over B} (L : StackModule π) :
    L.pullbackAlong (𝟭 Y) (π' := π) rfl ≅ L :=
  StackModule.isoMk (fun _ => Iso.refl _) fun _ =>
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- `det_G` and `R` are line bundles, `det_G` on `Bun_B` comes from `Bun_T`, where it is `R ⊗ R`,
and on the fibre at `F` it is the square of the constant line `R_F`.

Route: of the results used in the source's proof, the duality (1.7) and the formula for twists
(1.8), with multiplicativity, are `detCohomology_weilPairing_proved`, read as identities of classes
of line bundles on stacks. In place of the Killing form (1.6), `g|T ≅ t ⊕ n ⊕ n^∨` is by weight
spaces (`BorelTorus.exists_adjointComodule_iso`), and (1.8) is applied once to `n ⊕ n^∨`, whose
determinant is trivial by the volume form, so that no Weil pairing is left to cancel as in (1.9);
`BorelTorus.adjoint_div_eq_sq` is the resulting identity. The claims on `Bun_B` and on its fibres,
which the source does not spell out, use induction along `N`-invariant subobjects
(`BorelTorus.eq_map_restrict`) and the map of a fibre to its point of `Bun_T`
(`BorelTorus.pullback_class_fibre_eq_constClass`). They are shown for families that carry their
induced torsors (`squareRoot_determinant_bunInduced`), and these exist
(`FurtherNotions.BorelBundle.withInduced`, `torusWithInduced` and `fixedWithInduced`). That `det_G` and
`R` are line bundles, which the source takes for granted, is `Bun.isLineBundle_normalisedDet`. -/
theorem squareRoot_determinant_bun_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hG : HopfAlgebra.IsReductive k H) (P : BorelTorus k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    (Bun.detAdjoint H C).IsLineBundle ∧ (P.radicalDet C θ).IsLineBundle ∧
      Nonempty ((Bun.detAdjoint H C).pullbackAlong (borelToGroup P C) rfl ≅
        ((Bun.detAdjoint H C).pullbackAlong (torusToGroup P C) rfl).pullbackAlong
          (borelToTorus P C hG) rfl) ∧
      Nonempty ((Bun.detAdjoint H C).pullbackAlong (torusToGroup P C) rfl ≅
        (P.radicalDet C θ).tensor (P.radicalDet C θ)) ∧
      ∀ F : SchemeTorsor
          ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C,
        Nonempty ((Bun.detAdjoint H C).pullback (fixedTorusToGroup P C F) ≅
          (StackModule.const _ ((P.radicalDet C θ).obj (Bun.ofTorsor F))).tensor
            (StackModule.const _ ((P.radicalDet C θ).obj (Bun.ofTorsor F)))) := by
  obtain ⟨h₁, h₂, h₃, ⟨e₄⟩, h₅⟩ := squareRoot_determinant_bunInduced hG P C θ hθ hθω
  replace h₃ : Nonempty ((Bun.detAdjoint H C).pullbackAlong
        (BorelTorus.BunInduced.toBunGroupOverTorus (P := P) (C := C)) rfl ≅
      (P.detRestriction C).pullbackAlong
        (BorelTorus.BunInduced.toBunTorus (P := P) (C := C)) rfl) := h₃
  obtain ⟨eT'⟩ : Nonempty ((Bun.detAdjoint H C).pullbackAlong (torusToGroup P C) rfl ≅
      (P.detRestriction C).pullbackAlong (𝟭 _) rfl) :=
    nonempty_pullbackAlong_iso h₃ (torusWithInduced hG P) rfl rfl rfl rfl rfl
  have eT := eT' ≪≫ StackModule.pullbackAlongIdIso (P.detRestriction C)
  obtain ⟨eB⟩ : Nonempty ((Bun.detAdjoint H C).pullbackAlong (borelToGroup P C) rfl ≅
      (P.detRestriction C).pullbackAlong (borelToTorus P C hG) rfl) :=
    nonempty_pullbackAlong_iso h₃ (withInduced hG P) rfl rfl rfl rfl rfl
  refine ⟨h₁, h₂, ⟨eB ≪≫ pullbackAlongIso eT.symm _ rfl⟩, ⟨eT ≪≫ e₄⟩, fun F => ?_⟩
  obtain ⟨e⟩ := h₅ F
  exact nonempty_pullback_iso_const _ (fixedWithInduced_comp_toBunGroup hG P F) e

end ClassicalLanglands
