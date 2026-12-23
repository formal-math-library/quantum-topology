import Canon.CategoryTheory.Bicategory.Morita
import Mathlib.Algebra.Category.ModuleCat.EpiMono

universe u

open CategoryTheory MonoidalCategory Limits MonObj
open scoped TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

attribute [local instance] Bimod.monBicategory

namespace CategoryTheory.MoritaContext

variable {K : Type u} [CommRing K]

noncomputable def tπ {X Y Z : Mon (ModuleCat.{u} K)} (P : Bimod X Y) (Q : Bimod Y Z) :
    P.X ⊗[K] Q.X →ₗ[K] (P.tensorBimod Q).X :=
  (coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X Y.X Q.X).hom ≫ P.X ◁ Q.actLeft)).hom

theorem tπ_surjective {X Y Z : Mon (ModuleCat.{u} K)} (P : Bimod X Y) (Q : Bimod Y Z) :
    Function.Surjective (tπ P Q) :=
  _root_.LinearMap.range_eq_top.mp (ModuleCat.range_eq_top_of_epi
    (coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X Y.X Q.X).hom ≫ P.X ◁ Q.actLeft)))

theorem tπ_tmul_actLeft {X Y Z : Mon (ModuleCat.{u} K)} (P : Bimod X Y)
    (Q : Bimod Y Z) (p : P.X) (y : Y.X) (q : Q.X) :
    tπ P Q (p ⊗ₜ Q.actLeft.hom (y ⊗ₜ q)) = tπ P Q (P.actRight.hom (p ⊗ₜ y) ⊗ₜ q) :=
  (congrArg (fun f => f.hom ((p ⊗ₜ y) ⊗ₜ q))
    (coequalizer.condition (P.actRight ▷ Q.X) ((α_ P.X Y.X Q.X).hom ≫ P.X ◁ Q.actLeft))).symm

theorem actRight_tπ_tmul {X Y Z : Mon (ModuleCat.{u} K)} (P : Bimod X Y)
    (Q : Bimod Y Z) (p : P.X) (q : Q.X) (z : Z.X) :
    (P.tensorBimod Q).actRight.hom (tπ P Q (p ⊗ₜ q) ⊗ₜ z) =
      tπ P Q (p ⊗ₜ Q.actRight.hom (q ⊗ₜ z)) :=
  congrArg (fun f => f.hom ((p ⊗ₜ q) ⊗ₜ z)) (Bimod.TensorBimod.π_tensor_id_actRight P Q)

theorem actLeft_tπ_tmul {X Y Z : Mon (ModuleCat.{u} K)} (P : Bimod X Y)
    (Q : Bimod Y Z) (x : X.X) (p : P.X) (q : Q.X) :
    (P.tensorBimod Q).actLeft.hom (x ⊗ₜ tπ P Q (p ⊗ₜ q)) =
      tπ P Q (P.actLeft.hom (x ⊗ₜ p) ⊗ₜ q) :=
  congrArg (fun f => f.hom (x ⊗ₜ (p ⊗ₜ q))) (Bimod.TensorBimod.whiskerLeft_π_actLeft P Q)

end CategoryTheory.MoritaContext
