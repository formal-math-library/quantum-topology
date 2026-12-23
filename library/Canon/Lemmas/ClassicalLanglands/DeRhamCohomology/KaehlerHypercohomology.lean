import Canon.Lemmas.ClassicalLanglands.DeRham.KaehlerComplex
import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.Hypercohomology

/-!
# De Rham cohomology is the hypercohomology of the complex of Kähler differentials

For a smooth scheme `X` over a field of characteristic zero the groups `Extᵐ(O_X, M)` of left
`D_X`-modules are the hypercohomology of the complex `Ω_{X/k} ⊗ M`, naturally in `M` and compatibly
with the connecting maps.

## Main results

* `ClassicalLanglands.existsUnique_deRhamCohomology_iso_kaehler`: the comparison.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian DerivedGeometry Opposite

noncomputable section

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [CharZero k] [Smooth X.hom]

attribute [local instance] sheafLinear hasExt_differentialOperatorSheaf

instance : (kaehlerDeRham X).Additive :=
  Functor.additive_of_iso (kaehlerDeRhamIso X).symm

instance : (kaehlerDeRham X).Linear k :=
  Functor.linear_of_iso k (kaehlerDeRhamIso X).symm

variable {X} in
/-- The complexes of a short exact sequence of modules form a short exact sequence. -/
theorem shortExact_map_kaehlerDeRham
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact) :
    ((S.map (kaehlerDeRham X)).map (CochainComplex.Plus.ι _)).ShortExact :=
  ShortComplex.shortExact_of_iso ((CochainComplex.Plus.ι _).mapShortComplex.mapIso
    (S.mapNatIso (kaehlerDeRhamIso X).symm)) (shortExact_map_deRhamSheaf hS)

/-- The class of the function `1` in the hypercohomology of `Ω_{X/k}`. -/
def kaehlerOne :
    (hypercohomology k X.left.toTopCat 0).obj ((kaehlerDeRham X).obj (structureModule X)) :=
  ((hypercohomology k X.left.toTopCat 0).map
    ((kaehlerDeRhamIso X).inv.app (structureModule X))).hom (hypercohomologyOne X)

variable {X} in
/-- On injective modules this class represents the maps out of `O_X`. -/
theorem bijective_map_kaehlerOne (I : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Injective I] : Function.Bijective fun f : structureModule X ⟶ I =>
      ((hypercohomology k X.left.toTopCat 0).map ((kaehlerDeRham X).map f)).hom (kaehlerOne X) := by
  let H := hypercohomology k X.left.toTopCat 0
  have := isIso_homToHypercohomology_app I
  have h := ConcreteCategory.bijective_of_isIso
    ((homToHypercohomology X).app I ≫ H.map ((kaehlerDeRhamIso X).inv.app I))
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp h
  refine (congrArg (H.map ((kaehlerDeRhamIso X).inv.app I)).hom
    (map_hypercohomologyOne f)).symm.trans ?_
  have e := congrArg H.map ((kaehlerDeRhamIso X).inv.naturality f)
  rw [H.map_comp, H.map_comp] at e
  exact congrArg (fun φ => φ.hom (hypercohomologyOne X)) e

/-- **De Rham cohomology is the hypercohomology of `Ω_{X/k} ⊗ M`.** Exactly one family of natural
isomorphisms carries the identity of `O_X` to the class of the function `1` and commutes with the
connecting maps. -/
theorem existsUnique_deRhamCohomology_iso_kaehler :
    ∃! e : ∀ m : ℕ, deRhamCohomology X m ≅ kaehlerDeRham X ⋙ hypercohomology k X.left.toTopCat m,
      ((e 0).hom.app (structureModule X)).hom (Ext.mk₀ (𝟙 (structureModule X))) =
        kaehlerOne X ∧
      ∀ {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
        (m : ℕ) (x : Ext (structureModule X) S.X₃ m),
        ((e (m + 1)).hom.app S.X₁).hom (x.comp hS.extClass rfl) =
          (hypercohomologyδ k X.left.toTopCat (shortExact_map_kaehlerDeRham hS) m (m + 1 : ℕ)
            rfl).hom (((e m).hom.app S.X₃).hom x) := by
  have := SheafOfModules.isGrothendieckAbelian (R := differentialOperatorSheaf X)
  have : EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    IsGrothendieckAbelian.enoughInjectives
  exact existsUnique_ext_iso_hypercohomology (T := kaehlerDeRham X)
    (fun hS => shortExact_map_kaehlerDeRham hS)
    (fun M => inferInstanceAs (CochainComplex.IsStrictlyGE
      (((kaehlerDeRhamNat X).obj M).extend ComplexShape.embeddingUpNat) 0))
    (fun I _ => bijective_map_kaehlerOne I) fun n I _ =>
      (isZero_hypercohomology_deRhamSheaf_of_injective n I).of_iso
        ((hypercohomology k X.left.toTopCat _).mapIso ((kaehlerDeRhamIso X).app I))

end ClassicalLanglands

end
