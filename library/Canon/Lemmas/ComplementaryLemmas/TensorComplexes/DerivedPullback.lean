import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ComplexFunctor
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.LocalizedBraided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# The derived inverse image along a map of rings

Extension of scalars along a map `φ : R → S` of commutative rings preserves K-flat complexes and the
quasi-isomorphisms between them. It induces a symmetric monoidal functor from the derived category
of `R` to that of `S`.
-/

universe w w' u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

section Lift

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) (hF : ∀ X, P (F.obj X))

open Functor.LaxMonoidal Functor.Monoidal

/-- A monoidal functor with values in a full monoidal subcategory is monoidal as a functor to the
subcategory. -/
@[implicit_reducible]
def liftMonoidal [F.Monoidal] : (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (εIso F)
      μIso X Y := P.isoMk (μIso F X Y)
      μIso_hom_natural_left f Z := P.ι.map_injective (μ_natural_left F f Z)
      μIso_hom_natural_right Z f := P.ι.map_injective (μ_natural_right F Z f)
      associativity X Y Z := P.ι.map_injective (associativity F X Y Z)
      left_unitality X := P.ι.map_injective (left_unitality F X)
      right_unitality X := P.ι.map_injective (right_unitality F X) }

/-- A braided functor with values in a full monoidal subcategory is braided as a functor to the
subcategory. -/
@[implicit_reducible]
def liftBraided [BraidedCategory C] [BraidedCategory D] [F.Braided] : (P.lift F hF).Braided where
  toMonoidal := liftMonoidal P F hF
  braided X Y := P.ι.map_injective (Functor.LaxBraided.braided (F := F) X Y)

end Lift

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Extension of scalars is a braided functor. -/
@[implicit_reducible]
def extendScalarsBraided : (ModuleCat.extendScalars φ).Braided where
  braided M N := by
    have h : (ModuleCat.extendScalars φ).map (β_ M N).hom ≫
        Functor.OplaxMonoidal.δ (ModuleCat.extendScalars φ) N M =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars φ) M N ≫ (β_ _ _).hom :=
      ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).injective
        (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
    rw [← cancel_epi (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars φ) M N),
      Functor.Monoidal.δ_μ_assoc, ← Category.assoc, ← h, Category.assoc,
      Functor.Monoidal.δ_μ, Category.comp_id]

/-- Extension of scalars as a functor on K-flat complexes. -/
def kFlatExtend : (kFlat R).FullSubcategory ⥤ (kFlat S).FullSubcategory :=
  (kFlat S).lift ((kFlat R).ι ⋙ (ModuleCat.extendScalars φ).mapHomologicalComplex _)
    fun K => K.property.extendScalars φ

attribute [local instance] complexSymmetric extendScalarsBraided

/-- Extension of scalars is a braided functor on complexes. -/
@[implicit_reducible]
def complexExtendBraided :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).Braided :=
  haveI : PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars φ) :=
    (ModuleCat.extendRestrictScalarsAdj φ).leftAdjoint_preservesColimits
  complexBraidedFunctor (ModuleCat.extendScalars φ)

attribute [local instance] complexExtendBraided

/-- Extension of scalars is a braided functor on K-flat complexes. -/
@[implicit_reducible]
def kFlatExtendBraided : (kFlatExtend φ).Braided :=
  liftBraided (kFlat S) ((kFlat R).ι ⋙
    (ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)) _

variable [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- Extension of scalars takes quasi-isomorphisms of K-flat complexes to isomorphisms of the derived
category. -/
lemma kFlatExtend_inverts : (kFlatQuasiIso R).IsInvertedBy (kFlatExtend φ ⋙ kFlatQ S) := by
  intro K L f hf
  have : QuasiIso f.hom := hf
  have := CochainComplex.IsKFlat.quasiIso_extendScalars φ K.property L.property f.hom
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) _ this

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived inverse image along a map of rings. -/
def derivedPull : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  Localization.lift (kFlatExtend φ ⋙ kFlatQ S) (kFlatExtend_inverts φ) (kFlatQ R)

instance : Localization.Lifting (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S)
    (derivedPull φ) :=
  inferInstanceAs (Localization.Lifting _ _ _ (Localization.lift _ _ _))

attribute [local instance] derivedMonoidal derivedSymmetric kFlatQBraided kFlatExtendBraided

/-- The derived inverse image is a braided monoidal functor. -/
@[implicit_reducible]
def derivedPullBraided : (derivedPull φ).Braided :=
  functorBraidedOfComp (kFlatQ R) (kFlatQuasiIso R) (derivedPull φ) (kFlatExtend φ ⋙ kFlatQ S)

end ComplementaryLemmas.TensorComplexes
