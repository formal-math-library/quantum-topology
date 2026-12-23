/-
Half-braidings on a tensor category that are prescribed on the image of a dense monoidal functor.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.PrTensor.ImageHalfBraiding
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.Cells

/-!
# Drinfeld centres along dense monoidal functors

Let `T` be a tensor category in the presentable setting and `U : W ⥤ T` a monoidal functor
that is dense for cocontinuous functors.

* `ProductExtension.halfBraiding_comm_of_dense`: a morphism commutes with two half-braidings
  once it does on the image of `U`.
* `ProductExtension.exists_halfBraiding_of_dense`: the image of a half-braiding extends.
* `ProductExtension.centerImage`: the resulting monoidal functor `Center W ⥤ Center T`, which
  carries the braiding to the braiding.
* `ProductExtension.pairCenter`: pairs of central objects as central objects of a product of
  monoidal categories.
-/

universe u v₁ u₁ v₂ u₂

namespace BraidedDualizability.ProductExtension

open CategoryTheory MonoidalCategory PrTensor TensDual
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k] {T : TensCat k} {W : Type u₁} [Category.{v₁} W]
  {U : W ⥤ T.carrier}

/-- Tensoring with an object on the left, after another, is cocontinuous linear. -/
theorem isCocontinuousLinear_tensorLeft (z : T.carrier) :
    IsCocontinuousLinear k (tensorLeft z) :=
  T.isPrTensor.isCocontinuousBilinear_curriedTensor.1 z

/-- Tensoring with an object on the right is cocontinuous linear. -/
theorem isCocontinuousLinear_tensorRight (z : T.carrier) :
    IsCocontinuousLinear k (tensorRight z) :=
  T.isPrTensor.isCocontinuousBilinear_curriedTensor.2 z

/-- A morphism between objects with half-braidings commutes with them when it does on the
image of a dense functor. -/
theorem halfBraiding_comm_of_dense (hU : IsCocontDense k U) {Z Z' : T.carrier}
    (b : HalfBraiding Z) (b' : HalfBraiding Z') (g : Z ⟶ Z')
    (h : ∀ x, g ▷ U.obj x ≫ (b'.β (U.obj x)).hom = (b.β (U.obj x)).hom ≫ U.obj x ◁ g)
    (e : T.carrier) : g ▷ e ≫ (b'.β e).hom = (b.β e).hom ≫ e ◁ g := by
  have := T.isPrTensor.locallyPresentable
  let l : tensorLeft Z ⟶ tensorRight Z' :=
    { app := fun q => g ▷ q ≫ (b'.β q).hom
      naturality := fun q q' f => by
        change Z ◁ f ≫ g ▷ q' ≫ (b'.β q').hom = (g ▷ q ≫ (b'.β q).hom) ≫ f ▷ Z'
        rw [whisker_exchange_assoc, b'.naturality, Category.assoc] }
  let r : tensorLeft Z ⟶ tensorRight Z' :=
    { app := fun q => (b.β q).hom ≫ q ◁ g
      naturality := fun q q' f => by
        change Z ◁ f ≫ (b.β q').hom ≫ q' ◁ g = ((b.β q).hom ≫ q ◁ g) ≫ f ▷ Z'
        rw [b.naturality_assoc, Category.assoc, whisker_exchange] }
  have hlr : l = r := hU.natTrans_ext (isCocontinuousLinear_tensorLeft Z)
    (isCocontinuousLinear_tensorRight Z') h
  exact congrArg (fun t => t.app e) hlr

variable [MonoidalCategory W] [U.Monoidal]

/-- The image of a half-braiding under a dense monoidal functor extends to a half-braiding. -/
theorem exists_halfBraiding_of_dense (hU : IsCocontDense k U) (Z : Center W) :
    ∃ b : HalfBraiding (U.obj Z.1),
      ∀ x, (b.β (U.obj x)).hom = (TensorCat.imageHalfBraiding U Z.2 x).hom := by
  have := T.isPrTensor.locallyPresentable
  obtain ⟨φ, hφ⟩ := hU.exists_natIso (isCocontinuousLinear_tensorLeft (U.obj Z.1))
    (isCocontinuousLinear_tensorRight (U.obj Z.1)) (TensorCat.imageHalfBraiding U Z.2)
    (fun f => TensorCat.imageHalfBraiding_naturality U Z.2 f)
  let z := U.obj Z.1
  let ψ : ∀ q : T.carrier, z ⊗ q ⟶ q ⊗ z := fun q => φ.hom.app q
  have hn : ∀ {q q' : T.carrier} (f : q ⟶ q'), z ◁ f ≫ ψ q' = ψ q ≫ f ▷ z :=
    fun f => φ.hom.naturality f
  have hψ : ∀ x, ψ (U.obj x) = (TensorCat.imageHalfBraiding U Z.2 x).hom := hφ
  let F : T.carrier ⥤ T.carrier ⥤ T.carrier :=
    curriedTensor T.carrier ⋙ (Functor.whiskeringRight _ _ _).obj (tensorLeft z)
  let G : T.carrier ⥤ T.carrier ⥤ T.carrier :=
    curriedTensor T.carrier ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight z)
  have hF : IsCocontinuousBilinear k F :=
    isCocontinuousBilinear_comp T.isPrTensor.isCocontinuousBilinear_curriedTensor
      (isCocontinuousLinear_tensorLeft z)
  have hG : IsCocontinuousBilinear k G :=
    isCocontinuousBilinear_comp T.isPrTensor.isCocontinuousBilinear_curriedTensor
      (isCocontinuousLinear_tensorRight z)
  let whole : F ⟶ G :=
    { app := fun q => { app := fun q' => ψ (q ⊗ q'), naturality := fun _ _ f => hn _ }
      naturality := fun _ _ f => NatTrans.ext (funext fun _ => hn _) }
  let split : F ⟶ G :=
    { app := fun q =>
        { app := fun q' => (α_ z q q').inv ≫ ψ q ▷ q' ≫ (α_ q z q').hom ≫
            q ◁ ψ q' ≫ (α_ q q' z).inv
          naturality := fun q' q'' f => by
            change z ◁ (q ◁ f) ≫ (α_ z q q'').inv ≫ ψ q ▷ q'' ≫ (α_ q z q'').hom ≫
              q ◁ ψ q'' ≫ (α_ q q'' z).inv =
                ((α_ z q q').inv ≫ ψ q ▷ q' ≫ (α_ q z q').hom ≫ q ◁ ψ q' ≫ (α_ q q' z).inv) ≫
                  (q ◁ f) ▷ z
            simp only [Category.assoc]
            rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
              associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hn]
            simp }
      naturality := fun q₁ q₂ f => by
        ext q'
        change z ◁ (f ▷ q') ≫ (α_ z q₂ q').inv ≫ ψ q₂ ▷ q' ≫ (α_ q₂ z q').hom ≫
          q₂ ◁ ψ q' ≫ (α_ q₂ q' z).inv =
            ((α_ z q₁ q').inv ≫ ψ q₁ ▷ q' ≫ (α_ q₁ z q').hom ≫ q₁ ◁ ψ q' ≫ (α_ q₁ q' z).inv) ≫
              (f ▷ q') ▷ z
        simp only [Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hn,
          comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left] }
  have hws : whole = split := hU.natTrans_ext₂ hU hF hG fun x y => by
    change ψ (U.obj x ⊗ U.obj y) = (α_ z _ _).inv ≫ ψ (U.obj x) ▷ U.obj y ≫
      (α_ _ z _).hom ≫ U.obj x ◁ ψ (U.obj y) ≫ (α_ _ _ z).inv
    rw [hψ, hψ, ← TensorCat.imageHalfBraiding_tensor, ← hψ, reassoc_of% (hn (μ U x y)),
      ← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight, Category.comp_id]
  exact ⟨{ β := fun q => φ.app q
           monoidal := fun q q' => congrArg (fun t => (t.app q).app q') hws
           naturality := fun f => hn f }, hφ⟩

variable (hU : IsCocontDense k U)

/-- The half-braiding of the image of a central object. -/
noncomputable def centerImageBraiding (Z : Center W) : HalfBraiding (U.obj Z.1) :=
  (exists_halfBraiding_of_dense hU Z).choose

/-- On the image of the dense functor it is the image of the half-braiding. -/
theorem centerImageBraiding_β (Z : Center W) (x : W) :
    ((centerImageBraiding hU Z).β (U.obj x)).hom = (TensorCat.imageHalfBraiding U Z.2 x).hom :=
  (exists_halfBraiding_of_dense hU Z).choose_spec x

/-- The image of a morphism of central objects commutes with the half-braidings. -/
theorem centerImage_comm {Z Z' : Center W} (f : Z ⟶ Z') (q : T.carrier) :
    (Center.forget W ⋙ U).map f ▷ q ≫ ((centerImageBraiding hU Z').β q).hom =
      ((centerImageBraiding hU Z).β q).hom ≫ q ◁ (Center.forget W ⋙ U).map f :=
  halfBraiding_comm_of_dense hU (centerImageBraiding hU Z) (centerImageBraiding hU Z') _
    (fun x => by
      rw [centerImageBraiding_β, centerImageBraiding_β]
      exact TensorCat.imageHalfBraiding_comm U Z.2 Z'.2 f.f f.comm x) q

/-- The functor on centres over a dense monoidal functor. -/
noncomputable def centerImage : Center W ⥤ Center T.carrier :=
  Center.liftFunctor (Center.forget W ⋙ U) (centerImageBraiding hU) (centerImage_comm hU)

/-- The functor on centres is monoidal, with the unit map and the tensorators of the functor. -/
@[instance_reducible]
noncomputable def centerImageMonoidal : (centerImage hU).Monoidal :=
  Center.liftFunctorMonoidal (Center.forget W ⋙ U) (centerImageBraiding hU) (centerImage_comm hU)
    (fun q => halfBraiding_comm_of_dense hU (𝟙_ (Center T.carrier)).2 _ _ (fun x => by
      have h : ε (Center.forget W ⋙ U) = ε U :=
        (congrArg (ε U ≫ ·) (U.map_id (𝟙_ W))).trans (Category.comp_id _)
      rw [h, centerImageBraiding_β, Center.tensorUnit_β]
      exact TensorCat.imageHalfBraiding_unit U x) q)
    (fun Z Z' q => halfBraiding_comm_of_dense hU
      (Center.tensorObj ⟨_, centerImageBraiding hU Z⟩ ⟨_, centerImageBraiding hU Z'⟩).2 _ _
      (fun x => by
        have h : μ (Center.forget W ⋙ U) Z Z' = μ U Z.1 Z'.1 :=
          (congrArg (μ U Z.1 Z'.1 ≫ ·) (U.map_id (Z.1 ⊗ Z'.1))).trans (Category.comp_id _)
        change μ (Center.forget W ⋙ U) Z Z' ▷ U.obj x ≫
            ((centerImageBraiding hU (Z ⊗ Z')).β (U.obj x)).hom =
          ((α_ (U.obj Z.1) (U.obj Z'.1) (U.obj x)).hom ≫
            U.obj Z.1 ◁ ((centerImageBraiding hU Z').β (U.obj x)).hom ≫
              (α_ (U.obj Z.1) (U.obj x) (U.obj Z'.1)).inv ≫
                ((centerImageBraiding hU Z).β (U.obj x)).hom ▷ U.obj Z'.1 ≫
                  (α_ (U.obj x) (U.obj Z.1) (U.obj Z'.1)).hom) ≫
            U.obj x ◁ μ (Center.forget W ⋙ U) Z Z'
        rw [h, centerImageBraiding_β, centerImageBraiding_β, centerImageBraiding_β]
        exact TensorCat.imageHalfBraiding_tensor' U Z Z' x) q)

/-- The functor on centres carries the braiding to the braiding. -/
@[instance_reducible]
noncomputable def centerImageBraided : (centerImage hU).Braided :=
  letI := centerImageMonoidal hU
  { braided := fun Z Z' => by
      apply Center.ext
      change μ (Center.forget W ⋙ U) Z Z' ≫ U.map (Z.2.β Z'.1).hom =
        ((centerImageBraiding hU Z).β (U.obj Z'.1)).hom ≫ μ (Center.forget W ⋙ U) Z' Z
      have h : ∀ Z Z', μ (Center.forget W ⋙ U) Z Z' = μ U Z.1 Z'.1 := fun Z Z' =>
        (congrArg (μ U Z.1 Z'.1 ≫ ·) (U.map_id (Z.1 ⊗ Z'.1))).trans (Category.comp_id _)
      rw [h, h, centerImageBraiding_β, TensorCat.imageHalfBraiding_hom]
      exact ((Category.assoc _ _ _).trans (congrArg (μ U Z.1 Z'.1 ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Functor.Monoidal.δ_μ U Z'.1 Z.1)).trans (Category.comp_id _))))).symm }

end BraidedDualizability.ProductExtension

namespace BraidedDualizability.ProductExtension

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The identity commutes with two half-braidings that agree. -/
theorem id_comm_of_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {X U : C}
    (b b' : X ⊗ U ≅ U ⊗ X) (h : b'.hom = b.hom) : 𝟙 X ▷ U ≫ b'.hom = b.hom ≫ U ◁ 𝟙 X := by
  rw [h, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

section Pairs

variable (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory C₁]
  (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory C₂]

/-- A pair of central objects as a central object of the product. -/
def pairCenter : Center C₁ × Center C₂ ⥤ Center (C₁ × C₂) where
  obj Z := ⟨(Z.1.1, Z.2.1), TensorCat.prodHalfBraiding Z.1.2 Z.2.2⟩
  map f := ⟨Prod.mkHom f.1.f f.2.f, fun X => Prod.ext (f.1.comm X.1) (f.2.comm X.2)⟩
  map_id _ := Center.ext _ _ rfl
  map_comp _ _ := Center.ext _ _ rfl

/-- Forming pairs of central objects is strictly monoidal. -/
@[instance_reducible]
noncomputable def pairCenterMonoidal : (pairCenter C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := ⟨𝟙 _, fun _ => id_comm_of_eq _ _ rfl⟩
          inv := ⟨𝟙 _, fun _ => id_comm_of_eq _ _ rfl⟩
          hom_inv_id := Center.ext _ _ (Category.id_comp _)
          inv_hom_id := Center.ext _ _ (Category.id_comp _) }
      μIso := fun _ _ =>
        { hom := ⟨𝟙 _, fun _ => id_comm_of_eq _ _ rfl⟩
          inv := ⟨𝟙 _, fun _ => id_comm_of_eq _ _ rfl⟩
          hom_inv_id := Center.ext _ _ (Category.id_comp _)
          inv_hom_id := Center.ext _ _ (Category.id_comp _) }
      μIso_hom_natural_left := fun _ _ => Center.ext _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ _ => Center.ext _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => Center.ext _ _ (by
        change 𝟙 ((X.1.1, X.2.1) ⊗ (Y.1.1, Y.2.1)) ▷ (Z.1.1, Z.2.1) ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
          (α_ _ _ _).hom ≫ (X.1.1, X.2.1) ◁ 𝟙 ((Y.1.1, Y.2.1) ⊗ (Z.1.1, Z.2.1)) ≫ 𝟙 _
        rw [id_whiskerRight, whiskerLeft_id]
        erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id])
      left_unitality := fun X => Center.ext _ _ (by
        change (λ_ (X.1.1, X.2.1)).hom =
          𝟙 (𝟙_ (C₁ × C₂)) ▷ (X.1.1, X.2.1) ≫ 𝟙 _ ≫ (λ_ (X.1.1, X.2.1)).hom
        rw [id_whiskerRight]
        erw [Category.id_comp, Category.id_comp])
      right_unitality := fun X => Center.ext _ _ (by
        change (ρ_ (X.1.1, X.2.1)).hom =
          (X.1.1, X.2.1) ◁ 𝟙 (𝟙_ (C₁ × C₂)) ≫ 𝟙 _ ≫ (ρ_ (X.1.1, X.2.1)).hom
        rw [whiskerLeft_id]
        erw [Category.id_comp, Category.id_comp]) }

attribute [local instance] pairCenterMonoidal

/-- Pairs of braidings of central objects go to the braiding. -/
theorem isProdBraided_pairCenter : TensorCat.IsProdBraided (pairCenter C₁ C₂) :=
  fun X X' Y Y' => Center.ext _ _ (by
    change 𝟙 ((X.1, Y.1) ⊗ (X'.1, Y'.1)) ≫ Prod.mkHom (X.2.β X'.1).hom (Y.2.β Y'.1).hom =
      Prod.mkHom (X.2.β X'.1).hom (Y.2.β Y'.1).hom ≫ 𝟙 ((X'.1, Y'.1) ⊗ (X.1, Y.1))
    erw [Category.id_comp, Category.comp_id])

end Pairs

end BraidedDualizability.ProductExtension
