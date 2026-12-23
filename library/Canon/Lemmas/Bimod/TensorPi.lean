/-
The tensor product of bimodules over the middle algebra, through its quotient morphism.
-/
import Canon.Lemmas.Bimod.Basic

/-!
# The quotient morphism onto a tensor product of bimodules

Mathlib's tensor product `M ⊗_S N` of an `R`-`S`-bimodule and an `S`-`T`-bimodule of a monoidal
category is a coequalizer of two morphisms `(M ⊗ S) ⊗ N ⟶ M ⊗ N`.  This file names its quotient
morphism and says what the structure morphisms of the bicategory of bimodules do on it.

* `Bimod.tensorπ M N : M.X ⊗ N.X ⟶ (M.tensorBimod N).X`, an epimorphism that stays one under
  tensoring with an object on either side; `Bimod.tensorDesc` is the factorisation through it.
* `Bimod.whiskerLeft_tensorπ_actLeft`, `Bimod.tensorπ_whiskerRight_actRight`: the two actions.
* `Bimod.tensorπ_whiskerLeft_hom`, `Bimod.tensorπ_whiskerRight_hom`: the whiskerings.
* `Bimod.tensorπ_tensorπ_associator_hom`, `Bimod.tensorπ_leftUnitor_hom`,
  `Bimod.tensorπ_rightUnitor_hom`: the associator and the unitors.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The quotient morphism from the tensor product of the underlying objects of two bimodules
onto the underlying object of their tensor product over the middle algebra. -/
noncomputable def tensorπ {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) :
    M.X ⊗ N.X ⟶ (M.tensorBimod N).X :=
  coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)

/-- The quotient morphism onto the tensor product over the middle algebra coequalizes the two
actions of the middle algebra. -/
theorem tensorπ_condition {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) :
    M.actRight ▷ N.X ≫ tensorπ M N = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ tensorπ M N :=
  (coequalizer.condition _ _).trans (Category.assoc _ _ _)

/-- The quotient morphism onto the tensor product over the middle algebra is an epimorphism. -/
instance epi_tensorπ {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) : Epi (tensorπ M N) :=
  inferInstanceAs (Epi (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)))

/-- A morphism out of the tensor product over the middle algebra, from a morphism out of the
tensor product of the underlying objects that coequalizes the two actions. -/
noncomputable def tensorDesc {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) {W : C}
    (h : M.X ⊗ N.X ⟶ W)
    (wh : M.actRight ▷ N.X ≫ h = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ h) :
    (M.tensorBimod N).X ⟶ W :=
  coequalizer.desc h (wh.trans (Category.assoc _ _ _).symm)

/-- The factorisation through the quotient morphism. -/
@[reassoc (attr := simp)]
theorem tensorπ_tensorDesc {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) {W : C}
    (h : M.X ⊗ N.X ⟶ W)
    (wh : M.actRight ▷ N.X ≫ h = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ h) :
    tensorπ M N ≫ tensorDesc M N h wh = h :=
  coequalizer.π_desc _ _

/-- The quotient morphism stays an epimorphism under tensoring with an object on the left. -/
instance epi_whiskerLeft_tensorπ {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) (Z : C) :
    Epi (Z ◁ tensorπ M N) :=
  inferInstanceAs (Epi ((tensorLeft Z).map
    (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))))

/-- The quotient morphism stays an epimorphism under tensoring with an object on the right. -/
instance epi_tensorπ_whiskerRight {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) (Z : C) :
    Epi (tensorπ M N ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map
    (coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))))

/-- The left action on a tensor product of bimodules, on the quotient morphism. -/
@[reassoc]
theorem whiskerLeft_tensorπ_actLeft {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) :
    R.X ◁ tensorπ M N ≫ (M.tensorBimod N).actLeft =
      (α_ _ _ _).inv ≫ M.actLeft ▷ N.X ≫ tensorπ M N :=
  TensorBimod.whiskerLeft_π_actLeft M N

/-- The right action on a tensor product of bimodules, on the quotient morphism. -/
@[reassoc]
theorem tensorπ_whiskerRight_actRight {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) :
    tensorπ M N ▷ T.X ≫ (M.tensorBimod N).actRight =
      (α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫ tensorπ M N :=
  TensorBimod.π_tensor_id_actRight M N

/-- Left whiskering of a bimodule map, on the quotient morphism. -/
@[reassoc]
theorem tensorπ_whiskerLeft_hom {R S T : Mon C} (M : Bimod R S) {N N' : Bimod S T}
    (f : N ⟶ N') : tensorπ M N ≫ (whiskerLeft M f).hom = M.X ◁ f.hom ≫ tensorπ M N' :=
  (ι_colimMap _ WalkingParallelPair.one).trans rfl

/-- Right whiskering of a bimodule map, on the quotient morphism. -/
@[reassoc]
theorem tensorπ_whiskerRight_hom {R S T : Mon C} {M M' : Bimod R S} (f : M ⟶ M')
    (N : Bimod S T) : tensorπ M N ≫ (whiskerRight f N).hom = f.hom ▷ N.X ≫ tensorπ M' N :=
  (ι_colimMap _ WalkingParallelPair.one).trans rfl

/-- The associator of bimodules, on the quotient morphisms. -/
@[reassoc]
theorem tensorπ_tensorπ_associator_hom {R S T U : Mon C} (M : Bimod R S) (N : Bimod S T)
    (L : Bimod T U) :
    tensorπ M N ▷ L.X ≫ tensorπ (M.tensorBimod N) L ≫ (associatorBimod M N L).hom.hom =
      (α_ _ _ _).hom ≫ M.X ◁ tensorπ N L ≫ tensorπ M (N.tensorBimod L) := by
  have h1 : tensorπ (M.tensorBimod N) L ≫ (associatorBimod M N L).hom.hom =
      AssociatorBimod.homAux M N L := coequalizer.π_desc _ _
  exact (congrArg (tensorπ M N ▷ L.X ≫ ·) h1).trans
    (π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _)

/-- The left unitor of bimodules, on the quotient morphism. -/
theorem tensorπ_leftUnitor_hom {R S : Mon C} (M : Bimod R S) :
    tensorπ (regular R) M ≫ (leftUnitorBimod M).hom.hom = M.actLeft :=
  coequalizer.π_desc _ _

/-- The right unitor of bimodules, on the quotient morphism. -/
theorem tensorπ_rightUnitor_hom {R S : Mon C} (M : Bimod R S) :
    tensorπ M (regular S) ≫ (rightUnitorBimod M).hom.hom = M.actRight :=
  coequalizer.π_desc _ _

end Bimod
