import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Algebra.LinearMapCompletion
import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint
import Canon.CategoryTheory.Bicategory.Morita
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic


universe w v u₁

open CategoryTheory Bicategory Limits

namespace CategoryTheory

variable (K : Type w) [Field K]

structure LinearAbelianCategory where
  carrier : Type (v + 1)
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear K carrier]

attribute [instance] LinearAbelianCategory.category LinearAbelianCategory.abelian
  LinearAbelianCategory.linear

def LinearAbelianCategory.linearFunctors : OneCellPredicate
    (InducedBicategory Cat.{v, v + 1}
      fun C : LinearAbelianCategory.{w, v} K => Cat.of C.carrier) where
  mem := fun {C D : LinearAbelianCategory K} F =>
    (fun F' : C.carrier ⥤ D.carrier => ∃ _ : F'.Additive, F'.Linear K) F.hom.toFunctor
  id_mem := fun (C : LinearAbelianCategory K) =>
    ⟨inferInstanceAs (𝟭 C.carrier).Additive, inferInstanceAs ((𝟭 C.carrier).Linear K)⟩
  comp_mem := by
    rintro (C : LinearAbelianCategory K) (D : LinearAbelianCategory K) (E : LinearAbelianCategory K)
      F G ⟨hF, hF'⟩ ⟨hG, hG'⟩
    exact ⟨⟨(congrArg G.hom.toFunctor.map hF.map_add).trans hG.map_add⟩,
      ⟨fun f r => (congrArg G.hom.toFunctor.map (hF'.map_smul f r)).trans (hG'.map_smul _ r)⟩⟩

abbrev LinAbCat : Type _ := PredicateSubbicategory (LinearAbelianCategory.linearFunctors.{w, v} K)

abbrev TwoRep (G : Type u₁) [Group G] : Type _ :=
  Pseudofunctor (LocallyDiscrete (SingleObj G)) (LinAbCat.{w, v} K)

open scoped Pseudofunctor.StrongTrans in
instance TwoRep.bicategory (G : Type u₁) [Group G] : Bicategory (TwoRep.{w, v} K G) :=
  inferInstance

structure CalabiYauCategory where
  carrier : Type (v + 1)
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear K carrier]
  finiteDimensional_hom (X Y : carrier) : FiniteDimensional K (X ⟶ Y)
  semisimple (X : carrier) : ∃ (n : ℕ) (S : Fin n → carrier) (b : Bicone S),
    (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X)
  finite_simple : ∃ (n : ℕ) (S : Fin n → carrier), ∀ X : carrier, Simple X → ∃ i, Nonempty (X ≅ S i)
  trace (X : carrier) : (X ⟶ X) →ₗ[K] K
  trace_comp_comm {X Y : carrier} (f : X ⟶ Y) (g : Y ⟶ X) : trace X (f ≫ g) = trace Y (g ≫ f)
  trace_biprod {X Y : carrier} (f : X ⟶ X) (g : Y ⟶ Y) :
    trace (X ⊞ Y) (biprod.map f g) = trace X f + trace Y g
  nondegenerate (X Y : carrier) : ((Linear.comp X Y X).compr₂ (trace X)).Nondegenerate

attribute [instance] CalabiYauCategory.category CalabiYauCategory.abelian CalabiYauCategory.linear

namespace CalabiYauCategory

variable {K}

def IsCalabiYauFunctor (C D : CalabiYauCategory.{w, v} K) (F : C.carrier ⥤ D.carrier) : Prop :=
  ∃ _ : F.Additive, F.Linear K ∧ ∀ (X : C.carrier) (f : X ⟶ X), D.trace _ (F.map f) = C.trace X f

variable (K) in
def calabiYauFunctors : OneCellPredicate
    (InducedBicategory Cat.{v, v + 1} fun C : CalabiYauCategory.{w, v} K => Cat.of C.carrier) where
  mem := fun {C D : CalabiYauCategory K} F => IsCalabiYauFunctor C D F.hom.toFunctor
  id_mem := fun (C : CalabiYauCategory K) => ⟨inferInstanceAs (𝟭 C.carrier).Additive,
    inferInstanceAs ((𝟭 C.carrier).Linear K), fun _ _ => rfl⟩
  comp_mem := by
    rintro (C : CalabiYauCategory K) (D : CalabiYauCategory K) (E : CalabiYauCategory K) F G
      ⟨hF, hF', hF''⟩ ⟨hG, hG', hG''⟩
    exact ⟨⟨(congrArg G.hom.toFunctor.map hF.map_add).trans hG.map_add⟩,
      ⟨fun f r => (congrArg G.hom.toFunctor.map (hF'.map_smul f r)).trans (hG'.map_smul _ r)⟩,
      fun X f => (hG'' _ _).trans (hF'' X f)⟩

end CalabiYauCategory

abbrev CalabiYauCat : Type _ := PredicateSubbicategory (CalabiYauCategory.calabiYauFunctors.{w, v} K)

namespace CalabiYauCat

variable {K}

abbrev cat (C : CalabiYauCat.{w, v} K) : CalabiYauCategory.{w, v} K := C.as

abbrev Hom.functor {C D : CalabiYauCat.{w, v} K} (F : C ⟶ D) :
    C.cat.carrier ⥤ D.cat.carrier :=
  F.1.hom.toFunctor

variable (K) in
/-- A symmetric monoidal structure on the bicategory of Calabi–Yau categories over `K` whose tensor
product is Deligne's, with the product of the traces. -/
structure DeligneSymmetricMonoidal [IsAlgClosed K] extends
    MonoidalBicategory (CalabiYauCat.{w, v} K) where
  symmetric : SymmetricMonoidalBicategory toTensorAssociator pentagonator associahedron tensorUnit
    twoUnitors
  deligne (C D : CalabiYauCat.{w, v} K) : DeligneTensorProduct K C.cat.carrier D.cat.carrier
    (toTensorAssociator.tensorObj C D).cat.carrier
  trace_tensor (C D : CalabiYauCat.{w, v} K) {X : C.cat.carrier} {Y : D.cat.carrier} (f : X ⟶ X)
    (g : Y ⟶ Y) :
    (toTensorAssociator.tensorObj C D).cat.trace _
        (((deligne C D).tensor.map f).app Y ≫ ((deligne C D).tensor.obj X).map g) =
      C.cat.trace X f * D.cat.trace Y g
  tensorHom_deligne {C C' D D' : CalabiYauCat.{w, v} K} (F : C ⟶ C') (G : D ⟶ D') :
    (deligne C D).tensor ⋙
        (Functor.whiskeringRight _ _ _).obj (Hom.functor (toTensorAssociator.tensorHom F G)) ≅
      Hom.functor F ⋙ (deligne C' D').tensor ⋙ (Functor.whiskeringLeft _ _ _).obj (Hom.functor G)
  tensorHom_deligne_naturality {C C' D D' : CalabiYauCat.{w, v} K} {F F' : C ⟶ C'}
      {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G') :
    Functor.whiskerLeft (deligne C D).tensor
        ((Functor.whiskeringRight _ _ _).map (tensor.map₂ (Prod.mkHom η θ)).hom.toNatTrans) ≫
      (tensorHom_deligne F' G').hom =
    (tensorHom_deligne F G).hom ≫
      Functor.whiskerRight η.hom.toNatTrans
        ((deligne C' D').tensor ⋙ (Functor.whiskeringLeft _ _ _).obj (Hom.functor G)) ≫
      Functor.whiskerLeft (Hom.functor F' ⋙ (deligne C' D').tensor)
        ((Functor.whiskeringLeft _ _ _).map θ.hom.toNatTrans)
  braiding_deligne (C D : CalabiYauCat.{w, v} K) :
    (deligne C D).tensor ⋙
        (Functor.whiskeringRight _ _ _).obj (Hom.functor (symmetric.braiding.bApp C D)) ≅
      (deligne D C).tensor.flip
  associator_deligne (C D E : CalabiYauCat.{w, v} K) :
    (deligne C D).tensor ⋙ (Functor.whiskeringRight _ _ _).obj ((deligne _ E).tensor ⋙
        (Functor.whiskeringRight _ _ _).obj (Hom.functor (toTensorAssociator.assocApp C D E))) ≅
      (deligne C (toTensorAssociator.tensorObj D E)).tensor ⋙ Functor.whiskeringRight _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (deligne D E).tensor

end CalabiYauCat

end CategoryTheory
