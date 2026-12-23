import Canon.BraidedDualizability.Base.Proofs.AlgebraProduct
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.BraidedDualizability.CentralAdjunction.Proofs.RegularIso
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.BraidedDualizability.VectFunctorUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductComparisons

/-!
# Products of points, copoints and identities

The product of two identity algebras is the identity of the product. Restricted along braided
functors that commute with the products, it gives the products of a point or a copoint with an
identity: the identity of the product restricted along an inclusion.

## Main results

* `BraidedDualizability.Objects.exists_product_source`, `exists_product_target`
* `BraidedDualizability.Objects.exists_square`: squares from comparisons on the two factors.
* `BraidedDualizability.Objects.exists_inFst_iso`, `exists_inSnd_iso`, `exists_vect_iso`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells PrTensor

namespace BraidedDualizability

universe u

variable {k : Type u} [Field k]

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  Objects.preservesColimits_tensorRight

namespace CentralStructureIso

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t r : Canon.CentralStructure k A.carrier B.carrier T.carrier}

variable (s) in
/-- The identity isomorphism of a central structure. -/
noncomputable def refl : CentralStructureIso s s where
  leftIso := Iso.refl _
  leftIso_isMonoidal := by dsimp; infer_instance
  rightIso := Iso.refl _
  rightIso_isMonoidal := by dsimp; infer_instance

/-- Isomorphisms of central structures compose. -/
noncomputable def trans (e : CentralStructureIso s t) (e' : CentralStructureIso t r) :
    CentralStructureIso s r where
  leftIso := e.leftIso ≪≫ e'.leftIso
  leftIso_isMonoidal := by dsimp; infer_instance
  rightIso := e.rightIso ≪≫ e'.rightIso
  rightIso_isMonoidal := by dsimp; infer_instance

end CentralStructureIso

namespace Objects

/-- The identity algebras of two factors have the identity of the product as their product. -/
noncomputable def identitiesProduct {A A' PA : Canon.BraidedTensorCat.{u, u, u + 1} k}
    (π : Canon.BraidedTensorCatProduct A A' PA) :
    Canon.CentralAlgebraProduct π π (Canon.CentralAlgebra.id A) (Canon.CentralAlgebra.id A')
      (Canon.CentralAlgebra.id PA) where
  toTensorCatProduct := π.identitiesTensor
  leftIso := π.identitiesLeftIso
  leftIso_isMonoidal := π.isMonoidal_identitiesLeftIso
  leftIso_crossing := π.identitiesLeftIso_crossing
  rightIso := π.identitiesRightIso
  rightIso_isMonoidal := π.isMonoidal_identitiesRightIso
  rightIso_crossing := π.identitiesRightIso_crossing

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} (C : Canon.CentralAlgebra A B)

/-- Restricting the first side along the identity changes nothing. -/
noncomputable def restrictSourceIdIso (h : Canon.IsCocontinuousLinear k (𝟭 A.carrier)) :
    CentralStructureIso (restrictSource C (𝟭 A.carrier) h).central C.central where
  leftIso := C.central.left.leftUnitor
  leftIso_isMonoidal := inferInstance
  rightIso := Iso.refl _
  rightIso_isMonoidal := by dsimp; infer_instance

/-- Restricting the second side along the identity changes nothing. -/
noncomputable def restrictTargetIdIso (h : Canon.IsCocontinuousLinear k (𝟭 B.carrier)) :
    CentralStructureIso (restrictTarget C (𝟭 B.carrier) h).central C.central where
  leftIso := Iso.refl _
  leftIso_isMonoidal := by dsimp; infer_instance
  rightIso := C.central.right.leftUnitor
  rightIso_isMonoidal := inferInstance

section Square

variable {A A' PA A₁ A₁' PA₁ : Canon.BraidedTensorCat.{u, u, u + 1} k}

/-- A braided functor between products commutes with the pairs of functors on the factors as soon
as it does on the two inclusions. -/
theorem exists_square (π : Canon.BraidedTensorCatProduct A A' PA)
    (π₁ : Canon.BraidedTensorCatProduct A₁ A₁' PA₁)
    (F : A.carrier ⥤ A₁.carrier) [F.Braided] (F' : A'.carrier ⥤ A₁'.carrier) [F'.Braided]
    (H : PA.carrier ⥤ PA₁.carrier) [H.Braided]
    (a : (Prod.sectL A.carrier (𝟙_ A'.carrier) ⋙ π.box) ⋙ H ≅
      F ⋙ Prod.sectL A₁.carrier (𝟙_ A₁'.carrier) ⋙ π₁.box)
    (ha : NatTrans.IsMonoidal a.hom)
    (b : (Prod.sectR (𝟙_ A.carrier) A'.carrier ⋙ π.box) ⋙ H ≅
      F' ⋙ Prod.sectR (𝟙_ A₁.carrier) A₁'.carrier ⋙ π₁.box)
    (hb : NatTrans.IsMonoidal b.hom) :
    ∃ ψ : π.box ⋙ H ≅ F.prod F' ⋙ π₁.box, NatTrans.IsMonoidal ψ.hom := by
  have := ha
  have := hb
  let a' : Prod.sectL A.carrier (𝟙_ A'.carrier) ⋙ π.box ⋙ H ≅
      Prod.sectL A.carrier (𝟙_ A'.carrier) ⋙ F.prod F' ⋙ π₁.box :=
    (Functor.associator _ _ _).symm ≪≫ a ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (sectLProdIso F F').symm π₁.box ≪≫ Functor.associator _ _ _
  let b' : Prod.sectR (𝟙_ A.carrier) A'.carrier ⋙ π.box ⋙ H ≅
      Prod.sectR (𝟙_ A.carrier) A'.carrier ⋙ F.prod F' ⋙ π₁.box :=
    (Functor.associator _ _ _).symm ≪≫ b ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (sectRProdIso F F').symm π₁.box ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal a'.hom := by dsimp [a']; infer_instance
  have : NatTrans.IsMonoidal b'.hom := by dsimp [b']; infer_instance
  exact exists_monoidal_natIso_of_sections
    (isProdBraided_comp (fun x x' y y' => π.map_braiding (x, y) (x', y')) H)
    (isProdBraided_prod_comp (fun x x' y y' => π₁.map_braiding (x, y) (x', y')) F F') a' b'

end Square

variable {X Y P X₁ Y₁ P₁ : BrTensCat k}

/-- Two monoidal functors out of vector spaces that are cocontinuous and linear are monoidally
isomorphic. -/
theorem exists_vect_iso (G G' : (br (BrTensCat.vect k)).carrier ⥤ (br X).carrier) [G.Monoidal]
    [G'.Monoidal] (hG : Canon.IsCocontinuousLinear k G) (hG' : Canon.IsCocontinuousLinear k G') :
    ∃ e : G ≅ G', NatTrans.IsMonoidal e.hom := by
  let G₁ : ModuleCat.{u} k ⥤ (br X).carrier := G
  let G₂ : ModuleCat.{u} k ⥤ (br X).carrier := G'
  have : G₁.Additive := hG.additive
  have : G₁.Linear k := hG.linear
  have : PreservesColimitsOfSize.{u, u} G₁ := hG.preservesColimits
  have : G₂.Additive := hG'.additive
  have : G₂.Linear k := hG'.linear
  have : PreservesColimitsOfSize.{u, u} G₂ := hG'.preservesColimits
  let _ : G₁.Monoidal := ‹G.Monoidal›
  let _ : G₂.Monoidal := ‹G'.Monoidal›
  have (x : (br X).carrier) : PreservesColimitsOfSize.{u, u} (tensorRight x) :=
    preservesColimits_tensorRight X x
  exact exists_monoidal_natIso_of_moduleCat G₁ G₂

/-- The inclusion into a right unit product is the identity. -/
theorem exists_inFst_iso {U : BrTensCat.Product X (BrTensCat.vect k) X}
    (hU : IsRightUnitProduct U.functor) :
    ∃ e : inFst U ≅ 𝟭 (br X).carrier, NatTrans.IsMonoidal e.hom := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := hU
  refine ⟨NatIso.ofComponents ψ fun f => h₁ f, ⟨?_, fun c c' => ?_⟩⟩
  · show (ε U.functor ≫ U.functor.map (𝟙 _)) ≫ (ψ _).hom = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact h₃
  · show (μ U.functor _ _ ≫ U.functor.map (Prod.mkHom (𝟙 _) (λ_ _).hom)) ≫ (ψ _).hom =
      ((ψ c).hom ⊗ₘ (ψ c').hom) ≫ 𝟙 _
    rw [Category.assoc, Category.comp_id]
    exact h₂ c c'

/-- The inclusion into a left unit product is the identity. -/
theorem exists_inSnd_iso {U : BrTensCat.Product (BrTensCat.vect k) X X}
    (hU : IsLeftUnitProduct U.functor) :
    ∃ e : inSnd U ≅ 𝟭 (br X).carrier, NatTrans.IsMonoidal e.hom := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := hU
  refine ⟨NatIso.ofComponents ψ fun f => h₁ f, ⟨?_, fun c c' => ?_⟩⟩
  · show (ε U.functor ≫ U.functor.map (𝟙 _)) ≫ (ψ _).hom = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact h₃
  · show (μ U.functor _ _ ≫ U.functor.map (Prod.mkHom (λ_ _).hom (𝟙 _))) ≫ (ψ _).hom =
      ((ψ c).hom ⊗ₘ (ψ c').hom) ≫ 𝟙 _
    rw [Category.assoc, Category.comp_id]
    exact h₂ c c'

variable (π : BrTensCat.Product X Y P) (π₁ : BrTensCat.Product X₁ Y₁ P₁)
  {F : (br X).carrier ⥤ (br X₁).carrier} [F.Braided]
  {F' : (br Y).carrier ⥤ (br Y₁).carrier} [F'.Braided]
  {H : (br P).carrier ⥤ (br P₁).carrier} [H.Braided]
  (hF : Canon.IsCocontinuousLinear k F) (hF' : Canon.IsCocontinuousLinear k F')
  (hH : Canon.IsCocontinuousLinear k H)
  (a : inFst π ⋙ H ≅ F ⋙ inFst π₁) (b : inSnd π ⋙ H ≅ F' ⋙ inSnd π₁)

/-- A product of two identities restricted on the first sides is the identity of the product
restricted, over functors that commute with the inclusions. -/
theorem exists_product_source (ha : NatTrans.IsMonoidal a.hom) (hb : NatTrans.IsMonoidal b.hom)
    {s : Canon.CentralStructure k (br X).carrier (br X₁).carrier
      (Canon.CentralAlgebra.id (br X₁)).toTensorCat.carrier}
    (e : CentralStructureIso (restrictSource (Canon.CentralAlgebra.id (br X₁)) F hF).central s)
    {s' : Canon.CentralStructure k (br Y).carrier (br Y₁).carrier
      (Canon.CentralAlgebra.id (br Y₁)).toTensorCat.carrier}
    (e' : CentralStructureIso (restrictSource (Canon.CentralAlgebra.id (br Y₁)) F' hF').central
      s') :
    Nonempty (CentralAlg.Product (algBack (Canon.CentralAlgebra.mk _ s))
      (algBack (Canon.CentralAlgebra.mk _ s')) π π₁
      (algBack (restrictSource (Canon.CentralAlgebra.id (br P₁)) H hH))) := by
  obtain ⟨ψ, hψ⟩ := exists_square (brProduct π) (brProduct π₁) F F' H a ha b hb
  have := hψ
  exact ⟨algProductBack (CentralStructureIso.productFactors
    (e.trans (algBackIso (Canon.CentralAlgebra.mk _ s)).symm)
    (e'.trans (algBackIso (Canon.CentralAlgebra.mk _ s')).symm)
    (productRestrictSource F (identitiesProduct (brProduct π₁)) ψ hF hF' hH))⟩

/-- A product of two identities restricted on the second sides is the identity of the product
restricted, over functors that commute with the inclusions. -/
theorem exists_product_target (ha : NatTrans.IsMonoidal a.hom) (hb : NatTrans.IsMonoidal b.hom)
    {s : Canon.CentralStructure k (br X₁).carrier (br X).carrier
      (Canon.CentralAlgebra.id (br X₁)).toTensorCat.carrier}
    (e : CentralStructureIso (restrictTarget (Canon.CentralAlgebra.id (br X₁)) F hF).central s)
    {s' : Canon.CentralStructure k (br Y₁).carrier (br Y).carrier
      (Canon.CentralAlgebra.id (br Y₁)).toTensorCat.carrier}
    (e' : CentralStructureIso (restrictTarget (Canon.CentralAlgebra.id (br Y₁)) F' hF').central
      s') :
    Nonempty (CentralAlg.Product (algBack (Canon.CentralAlgebra.mk _ s))
      (algBack (Canon.CentralAlgebra.mk _ s')) π₁ π
      (algBack (restrictTarget (Canon.CentralAlgebra.id (br P₁)) H hH))) := by
  obtain ⟨ψ, hψ⟩ := exists_square (brProduct π) (brProduct π₁) F F' H a ha b hb
  have := hψ
  exact ⟨algProductBack (CentralStructureIso.productFactors
    (e.trans (algBackIso (Canon.CentralAlgebra.mk _ s)).symm)
    (e'.trans (algBackIso (Canon.CentralAlgebra.mk _ s')).symm)
    (productRestrictTarget F (identitiesProduct (brProduct π₁)) ψ hF hF' hH))⟩

end Objects

end BraidedDualizability
