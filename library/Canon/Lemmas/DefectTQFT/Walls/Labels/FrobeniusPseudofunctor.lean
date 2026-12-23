/-
The bicategory of walls as a bicategory of Frobenius algebras of bimodules over the pair.
-/
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.Lemmas.DefectTQFT.Walls.Labels.Correspondence
import Canon.Lemmas.DefectTQFT.Walls.Labels.Morita
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Lift

/-!
# Walls and Frobenius algebras of bimodules, as bicategories

The labels of walls, the lines between them and the maps of bimodules form a bicategory that is
equivalent to that of the Δ-separable symmetric Frobenius algebras of bimodules over the pair.

* `RefinedNotions.toInduced F`: a pseudofunctor `F`, read as one into the objects `F.obj x`.
* `RefinedNotions.frobeniusLabels`: the pseudofunctor from walls to Frobenius algebras.
* `RefinedNotions.frobeniusLabels_obj`: the algebra under its value at a label is the label.
* `RefinedNotions.isBicategoryEquivalence_frobeniusLabels`: it is an equivalence of bicategories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory MonoidalCategory MonObj ComonObj
open DefectTQFT DefectTQFT.Walls DefectTQFT.BimodulesOverPair

namespace RefinedNotions

section Induced

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)

/-- A pseudofunctor as one to the bicategory of its values, indexed by the objects of its source. -/
def toInduced : B ⥤ᵖ InducedBicategory C F.obj where
  obj x := x
  map p := InducedBicategory.mkHom (F.map p)
  map₂ f := InducedBicategory.mkHom₂ (F.map₂ f)
  map₂_id _ := InducedBicategory.hom₂_ext (F.map₂_id _)
  map₂_comp _ _ := InducedBicategory.hom₂_ext (F.map₂_comp _ _)
  mapId x := InducedBicategory.isoMk (F.mapId x)
  mapComp p q := InducedBicategory.isoMk (F.mapComp p q)
  map₂_whisker_left p _ _ f := InducedBicategory.hom₂_ext (F.map₂_whisker_left p f)
  map₂_whisker_right f p := InducedBicategory.hom₂_ext (F.map₂_whisker_right f p)
  map₂_associator p q r := InducedBicategory.hom₂_ext (F.map₂_associator p q r)
  map₂_left_unitor p := InducedBicategory.hom₂_ext (F.map₂_left_unitor p)
  map₂_right_unitor p := InducedBicategory.hom₂_ext (F.map₂_right_unitor p)

/-- It is an equivalence on 1-morphisms where the given pseudofunctor is one. -/
theorem toInduced_mapFunctor_isEquivalence {x y : B} (h : (F.mapFunctor x y).IsEquivalence) :
    ((toInduced F).mapFunctor x y).IsEquivalence where
  faithful := ⟨fun e => (F.mapFunctor x y).map_injective
    (congrArg (fun t => InducedBicategory.Hom₂.hom t) e :)⟩
  full := ⟨fun e => ⟨(F.mapFunctor x y).preimage e.hom,
    InducedBicategory.hom₂_ext ((F.mapFunctor x y).map_preimage e.hom)⟩⟩
  essSurj := ⟨fun p => ⟨(F.mapFunctor x y).objPreimage p.hom,
    ⟨InducedBicategory.isoMk ((F.mapFunctor x y).objObjPreimageIso p.hom)⟩⟩⟩

end Induced

variable {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  (sA : TensorCat.IsDeltaSeparableSymmetric A) (sB : TensorCat.IsDeltaSeparableSymmetric B)

/-- The Frobenius algebra of bimodules of a label. -/
noncomputable def frobeniusLabel (Φ : WallLabel A B) :
    letI := pivotalCategory hA hB sA sB
    SymmetricFrobeniusAlgebra (BimodulesOverPair hA hB) :=
  letI := pivotalCategory hA hB sA sB
  letI := labelFrobeniusObj hA hB Φ.algebra
  ⟨labelObj hA hB Φ.algebra,
    isDeltaSeparableSymmetric_labelObj hA hB sA sB Φ.algebra Φ.isDeltaSeparableSymmetric⟩

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Walls as Frobenius algebras** of bimodules over the pair, lines being bimodules. -/
noncomputable def frobeniusLabels :
    letI := pivotalCategory hA hB sA sB
    Pseudofunctor (WallLabel A B) (FrobeniusAlgebraBicat (BimodulesOverPair hA hB)) :=
  letI := pivotalCategory hA hB sA sB
  (toInduced (labelAlgebras hA hB)).comp
    (reindex (g := fun F : SymmetricFrobeniusAlgebra (BimodulesOverPair hA hB) =>
      AlgebraBicat.mk { X := F.obj, mon := F.frobenius.toMonObj })
      (frobeniusLabel sA sB)).toPseudofunctor

/-- The algebra of a label is the one under its Frobenius algebra of bimodules. -/
theorem frobeniusLabels_obj (Φ : WallLabel A B) :
    letI := pivotalCategory hA hB sA sB
    letI Ψ : SymmetricFrobeniusAlgebra (BimodulesOverPair hA hB) :=
      (frobeniusLabels (hA := hA) (hB := hB) sA sB).obj Φ
    letI := Ψ.frobenius
    Φ.algebra = underlyingAlgebra hA hB Ψ.obj :=
  (underlyingAlgebra_labelObj hA hB Φ.algebra).symm

/-- **The bicategory of walls** is equivalent to that of the Frobenius algebras of bimodules over
the pair. -/
theorem isBicategoryEquivalence_frobeniusLabels :
    letI := pivotalCategory hA hB sA sB
    IsBicategoryEquivalence (frobeniusLabels (hA := hA) (hB := hB) sA sB) := by
  let := pivotalCategory hA hB sA sB
  refine ⟨fun Ψ => ?_, fun Φ Φ' => ?_⟩
  · let F : SymmetricFrobeniusAlgebra (BimodulesOverPair hA hB) := Ψ
    let := F.frobenius
    obtain ⟨Φ, hΦ⟩ := exists_wallLabel_eq_underlyingAlgebra hA hB sA sB F
    obtain ⟨i⟩ := nonempty_monIso_of_eq_underlyingAlgebra hΦ
    exact ⟨Φ, nonempty_equivalence_induced_iff.2 (nonempty_equivalence_of_monIso i)⟩
  · exact comp_mapFunctor_isEquivalence _ _
      (toInduced_mapFunctor_isEquivalence _ (labelAlgebras_mapFunctor_isEquivalence hA hB _ _))
      (reindex_mapFunctor_isEquivalence _ _ _)

end RefinedNotions
