import Canon.AlgebraicGeometry.FarguesFontaine.SpectralAction.ParameterBundle
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The fibres of the bundles on the stack of L-parameters

An L-parameter `x` with values in an algebra `A` is a point of the stack of L-parameters.  The
fibres at `x` of the bundles `O ⊗ V` are the modules `A ⊗ V`.

* `ComplementaryLemmas.LParameter.ParameterBundle.fibre`: the functor of the fibres at an L-parameter.
* `ComplementaryLemmas.LParameter.ParameterBundle.monoidalFibre`: this functor is monoidal.
-/

universe u

open CategoryTheory MonoidalCategory Published2.GroupFunctor TensorProduct

noncomputable section

namespace ComplementaryLemmas.LParameter.ParameterBundle

variable {Λ : Type u} [CommRing Λ] {Ĝ LG : CommAlgCat.{u} Λ ⥤ GrpCat.{u}} {Q : Type u} [Group Q]
  {W : Type*} [Group W] {κ : Type*} {ι : Ĝ ⟶ LG} {q : LG ⟶ (Functor.const _).obj (GrpCat.of Q)}
  {π : W →* Q} {P : κ → Subgroup W}

/-- The fibre functor at an L-parameter. -/
def fibre (x : ParameterPoint q π P) : ParameterBundle ι q π P ⥤ ModuleCat.{u} x.A where
  obj E := ModuleCat.of x.A (x.A ⊗[Λ] E.rep.obj)
  map f := ModuleCat.ofHom (Hom.app f x)

variable (x : ParameterPoint q π P)

/-- The fibre of the unit. -/
def fibreUnit : 𝟙_ (ModuleCat x.A) ≅ (fibre x).obj (𝟙_ (ParameterBundle ι q π P)) :=
  (AlgebraTensorModule.rid Λ x.A x.A).symm.toModuleIso

/-- The fibre of a tensor product. -/
def fibreTensor (E F : ParameterBundle ι q π P) :
    (fibre x).obj E ⊗ (fibre x).obj F ≅ (fibre x).obj (E ⊗ F) :=
  (AlgebraTensorModule.distribBaseChange Λ x.A E.rep.obj F.rep.obj).symm.toModuleIso

theorem fibre_whiskerRight {E E' : ParameterBundle ι q π P} (f : E ⟶ E')
    (F : ParameterBundle ι q π P) :
    (fibre x).map f ▷ (fibre x).obj F ≫ (fibreTensor x E' F).hom =
      (fibreTensor x E F).hom ≫ (fibre x).map (f ▷ F) :=
  ModuleCat.hom_ext (TensorProduct.ext' fun v w =>
    (homMul_baseMul (Hom.app f x) LinearMap.id v w).symm)

theorem fibre_whiskerLeft (F : ParameterBundle ι q π P) {E E' : ParameterBundle ι q π P}
    (f : E ⟶ E') :
    (fibre x).obj F ◁ (fibre x).map f ≫ (fibreTensor x F E').hom =
      (fibreTensor x F E).hom ≫ (fibre x).map (F ◁ f) :=
  ModuleCat.hom_ext (TensorProduct.ext' fun v w =>
    (homMul_baseMul LinearMap.id (Hom.app f x) v w).symm)

theorem fibre_associativity (E F G : ParameterBundle ι q π P) :
    (fibreTensor x E F).hom ▷ (fibre x).obj G ≫ (fibreTensor x (E ⊗ F) G).hom ≫
        (fibre x).map (α_ E F G).hom =
      (α_ _ _ _).hom ≫ (fibre x).obj E ◁ (fibreTensor x F G).hom ≫ (fibreTensor x E (F ⊗ G)).hom :=
  ModuleCat.hom_ext (TensorProduct.ext_threefold fun u v w => baseChange_assoc_baseMul u v w)

theorem fibre_leftUnitality (E : ParameterBundle ι q π P) : (λ_ ((fibre x).obj E)).hom =
    (fibreUnit x).hom ▷ (fibre x).obj E ≫ (fibreTensor x _ E).hom ≫ (fibre x).map (λ_ E).hom :=
  ModuleCat.hom_ext (TensorProduct.ext' fun (a : x.A) v => by
    have h := baseChange_lid_baseMul (a ⊗ₜ[Λ] (1 : Λ)) v
    rw [AlgebraTensorModule.rid_tmul, one_smul] at h
    exact h.symm)

theorem fibre_rightUnitality (E : ParameterBundle ι q π P) : (ρ_ ((fibre x).obj E)).hom =
    (fibre x).obj E ◁ (fibreUnit x).hom ≫ (fibreTensor x E _).hom ≫ (fibre x).map (ρ_ E).hom :=
  ModuleCat.hom_ext (TensorProduct.ext' fun v (a : x.A) => by
    have h := baseChange_rid_baseMul v (a ⊗ₜ[Λ] (1 : Λ))
    rw [AlgebraTensorModule.rid_tmul, one_smul] at h
    exact h.symm)

/-- The fibre functor is monoidal. -/
instance monoidalFibre : (fibre (ι := ι) x).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := fibreUnit x
      μIso := fibreTensor x
      μIso_hom_natural_left := fibre_whiskerRight x
      μIso_hom_natural_right := fun F f => fibre_whiskerLeft x F f
      associativity := fibre_associativity x
      left_unitality := fibre_leftUnitality x
      right_unitality := fibre_rightUnitality x }

end ComplementaryLemmas.LParameter.ParameterBundle
