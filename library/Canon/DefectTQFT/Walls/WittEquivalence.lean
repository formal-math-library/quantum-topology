/-
Witt equivalence of modular fusion categories and categories of local modules.
-/
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.Modular
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist
import Canon.TensorCat.RibbonEquivalence
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.SurfaceDefects.PhaseAlgebra
import Canon.TensorCat.TwistPivotal

/-!
# Witt equivalence of modular fusion categories

* `DefectTQFT.IsRibbonWittTrivialisation k θ θ' S`: `Z(S)` is `C ⊠ D^rev` as a ribbon category.
* `DefectTQFT.IsRibbonWittEquivalent k θ θ'`: two modular fusion categories have a ribbon Witt
  trivialisation.
* `DefectTQFT.AreLocalModulePair k θ θ'`: two ribbon categories are the local modules of two
  algebras of one modular fusion category.
-/

universe w v u u' u''

open CategoryTheory MonoidalCategory Limits

namespace DefectTQFT

open TensorCat

/-- A **ribbon Witt trivialisation** of `C ⊠ D^rev` by the spherical fusion category `S`: a
monoidal functor of pairs exhibits the Drinfeld centre of `S` as the Deligne product, is braided
for the reversed braiding of `D`, and carries the twists `θ` and `θ'⁻¹` to the twist of the
centre.

See more: kmrs-domain-walls-between p.25
Convention: the equivalence is given on pairs in place of the Deligne product. -/
def IsRibbonWittTrivialisation (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] (θ' : 𝟭 D ≅ 𝟭 D)
    (S : Type u'') [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
    [RigidCategory S] [PivotalCategoryB S] : Prop :=
  IsSphericalFusion k S ∧
    ∃ (_ : Preadditive (DrinfeldCenter S)) (_ : Linear k (DrinfeldCenter S))
      (G : C × D ⥤ DrinfeldCenter S) (_ : G.Monoidal),
      DrinfeldCenter.IsInherited k S ∧ IsDeligneProduct k G ∧
        (letI := reverseBraiding D; IsProdBraided G) ∧
        IsProdTwist G θ θ'.symm (pivotalTwist (DrinfeldCenter S) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality)

/-- Two modular fusion categories are **Witt equivalent**, with their ribbon structures: a
spherical fusion category gives a ribbon Witt trivialisation of `C ⊠ D^rev`.

See more: kmrs-domain-walls-between p.25
Convention: `θ`, `θ'` are the twists, and modularity is part of the relation, which is false otherwise; the trivialising category is taken in the universes of `C` and `D`. -/
def IsRibbonWittEquivalent (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θ' : 𝟭 D ≅ 𝟭 D) : Prop :=
  IsModular k θ ∧ IsModular k θ' ∧
    ∃ (S : Type max u u') (_ : Category.{v} S) (_ : Preadditive S) (_ : Linear k S)
      (_ : MonoidalCategory S) (_ : RigidCategory S) (_ : PivotalCategoryB S),
      IsRibbonWittTrivialisation k θ θ' S

/-- Two ribbon categories **arise as local modules in one modular category**: up to ribbon
equivalence they are the local modules of two phase algebras, commutative haploid Δ-separable
symmetric Frobenius algebras, of a modular fusion category, with its twist.

See more: kmrs-domain-walls-between p.25
Convention: the ambient category is taken in the larger universe of `C`, `D` and the sets of morphisms' successor; coequalisers preserved by the product, which a fusion category has, are asked of it so that local modules are monoidal. -/
def AreLocalModulePair (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θC : 𝟭 C ≅ 𝟭 C)
    {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D) : Prop :=
  ∃ (E : Type max u u' (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
    (_ : MonoidalCategory E) (_ : MonoidalPreadditive E) (_ : MonoidalLinear k E)
    (_ : BraidedCategory E) (_ : RightRigidCategory E)
    (_ : HasCoequalizers E) (_ : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X))
    (θ : 𝟭 E ≅ 𝟭 E) (hθ : IsModular k θ)
    (A B : E) (_ : FrobeniusObj A) (_ : FrobeniusObj B) (_ : IsCommMonObj A)
    (_ : IsCommMonObj B) (_ : RightRigidCategory (LocalMod A))
    (_ : RightRigidCategory (LocalMod B))
    (θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)) (θB : 𝟭 (LocalMod B) ≅ 𝟭 (LocalMod B)),
      IsPhaseAlgebra k θ hθ.1.2.1 A ∧ IsPhaseAlgebra k θ hθ.1.2.1 B ∧
      (∀ N : LocalMod A, (θA.hom.app N).1 = θ.hom.app N.X) ∧
      (∀ N : LocalMod B, (θB.hom.app N).1 = θ.hom.app N.X) ∧
      IsRibbonEquivalent k θC θA ∧ IsRibbonEquivalent k θD θB

end DefectTQFT
