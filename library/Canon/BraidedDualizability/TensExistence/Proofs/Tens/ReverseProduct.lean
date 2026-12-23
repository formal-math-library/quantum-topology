/-
Products of tensor categories and of bimodule categories read over the multiplication opposites.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Reverse
import Canon.PrTensor.ExternalProduct

/-!
# Reversed products

* `BraidedDualizability.TensBridge.reverseProduct`: a product of tensor categories presents the
  product of their multiplication opposites.
* `BraidedDualizability.TensBridge.nonempty_externalProduct_reverse`: an external product of
  bimodule categories reverses to one of the reversed bimodule categories.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k}

/-- The functor of pairs of a product, read over the multiplication opposites. -/
abbrev reverseProductFunctor (P : TensCat.Product A₁ A₂ A) :
    A₁.mulOpposite.carrier × A₂.mulOpposite.carrier ⥤ A.mulOpposite.carrier :=
  P.functor

/-- The reversed functor of pairs is monoidal. -/
instance reverseProductMonoidal (P : TensCat.Product A₁ A₂ A) :
    (reverseProductFunctor P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso P.functor
      μIso := fun (x y : A₁.carrier × A₂.carrier) => Functor.Monoidal.μIso P.functor y x
      μIso_hom_natural_left := fun {x y : A₁.carrier × A₂.carrier} (f : x ⟶ y)
          (z : A₁.carrier × A₂.carrier) => μ_natural_right P.functor z f
      μIso_hom_natural_right := fun {x y : A₁.carrier × A₂.carrier}
          (z : A₁.carrier × A₂.carrier) (f : x ⟶ y) => μ_natural_left P.functor f z
      associativity := fun (x y z : A₁.carrier × A₂.carrier) => by
        let F := P.functor
        change F.obj z ◁ μ F y x ≫ μ F z (y ⊗ x) ≫ F.map (α_ z y x).inv =
          (α_ (F.obj z) (F.obj y) (F.obj x)).inv ≫ μ F z y ▷ F.obj x ≫ μ F (z ⊗ y) x
        rw [← cancel_mono (F.map (α_ z y x).hom)]
        simp only [Category.assoc]
        rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
          Functor.LaxMonoidal.associativity, Iso.inv_hom_id_assoc]
      left_unitality := fun (x : A₁.carrier × A₂.carrier) =>
        Functor.LaxMonoidal.right_unitality P.functor x
      right_unitality := fun (x : A₁.carrier × A₂.carrier) =>
        Functor.LaxMonoidal.left_unitality P.functor x }

/-- A product of tensor categories presents the product of the multiplication opposites. -/
@[reducible]
def reverseProduct (P : TensCat.Product A₁ A₂ A) :
    TensCat.Product A₁.mulOpposite A₂.mulOpposite A.mulOpposite where
  functor := reverseProductFunctor P
  isDeligneKellyProduct := P.isDeligneKellyProduct

/-- An external product of bimodule categories, read over the multiplication opposites. -/
theorem nonempty_externalProduct_reverse {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂}
    {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}
    (e : BimodCatB.ExternalProduct M N TA TB P) :
    Nonempty (BimodCatB.ExternalProduct (reverse M) (reverse N) (reverseProduct TB)
      (reverseProduct TA) (reverse P)) :=
  letI := reverseLeftAction B₁ M.carrier
  letI := reverseRightAction A₁ M.carrier
  letI := reverseLeftAction B₂ N.carrier
  letI := reverseRightAction A₂ N.carrier
  letI := reverseLeftAction B P.carrier
  letI := reverseRightAction A P.carrier
  ⟨{ functor := e.functor
     isDeligneKellyProduct := e.isDeligneKellyProduct
     leftIso := fun (b₁ : B₁.carrier) (b₂ : B₂.carrier) m n => e.rightIso m n b₁ b₂
     rightIso := fun m n (a₁ : A₁.carrier) (a₂ : A₂.carrier) => e.leftIso a₁ a₂ m n
     leftIso_naturality := fun f₁ f₂ g h => e.rightIso_naturality g h f₁ f₂
     rightIso_naturality := fun g h f₁ f₂ => e.leftIso_naturality f₁ f₂ g h
     leftIso_associativity := fun (b₁ b₁' : B₁.carrier) (b₂ b₂' : B₂.carrier) m n =>
       e.rightIso_associativity m n b₁' b₁ b₂' b₂
     leftIso_unitality := fun m n => e.rightIso_unitality m n
     rightIso_associativity := fun m n (a₁ a₁' : A₁.carrier) (a₂ a₂' : A₂.carrier) =>
       e.leftIso_associativity a₁' a₁ a₂' a₂ m n
     rightIso_unitality := fun m n => e.leftIso_unitality m n
     middle := fun (b₁ : B₁.carrier) (b₂ : B₂.carrier) m n (a₁ : A₁.carrier)
         (a₂ : A₂.carrier) => by
       have h := e.middle a₁ a₂ m n b₁ b₂
       change (e.functor.map (TensorCat.BimoduleCategory.middleAssocIso a₁ m b₁).inv).app _ ≫
           (e.functor.obj _).map (TensorCat.BimoduleCategory.middleAssocIso a₂ n b₂).inv ≫
             (e.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) b₁ b₂).hom ≫
               (e.leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂) =
         (e.leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
           TA.functor.obj (a₁, a₂) ⊴ₗ (e.rightIso m n b₁ b₂).hom ≫
             (TensorCat.BimoduleCategory.middleAssocIso _ _ _).inv
       rw [← cancel_mono (TensorCat.BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂))
         ((e.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))).hom]
       simp only [Category.assoc]
       rw [← h, Iso.inv_hom_id, Category.comp_id]
       rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← e.functor.map_comp,
         Iso.inv_hom_id, e.functor.map_id, NatTrans.id_app, Category.id_comp,
         ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
         Category.id_comp] }⟩

end BraidedDualizability.TensBridge
