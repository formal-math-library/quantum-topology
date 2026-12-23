import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.Bicategory.Examples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The scalar action of the one-object bicategory of a commutative ring

For a commutative ring `R`, `CategoryTheory.Bicategory.RingBicat.scalarAction R` is the strict
2-functor to categories from the one-object bicategory of `R`, which is `R`-linear, that sends
the object to the category of `R`-modules, the 1-morphism to the identity functor and the
2-morphism `r` to the multiplication by `r` (`scalarNatTrans R r`). It is linear over `R` on 2-morphisms and not constant on them.
`RingBicat.twistedScalarAction σ`, for a ring endomorphism `σ` of `R`, sends the 2-morphism `r`
to the multiplication by `σ r` instead: it is additive on 2-morphisms, and linear over `R` only
when `σ` fixes the scalars.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory.RingBicat

variable (R : Type u) [CommRing R]

/-- The categories of 1-morphisms of the one-object bicategory of `R` are `R`-linear: a scalar
multiplies a 2-morphism as in `R`. -/
instance homLinear (a b : RingBicat R) : Linear R (a ⟶ b) where
  homModule _ _ := (inferInstance : Module R R)
  smul_comp _ _ _ r x y := smul_mul_assoc r (x : R) y
  comp_smul _ _ _ x r y := mul_smul_comm r (x : R) y

/-- Multiplication by a scalar `r`, as a natural transformation of the identity functor of the
category of `R`-modules. -/
def scalarNatTrans (r : R) : 𝟭 (ModuleCat.{u} R) ⟶ 𝟭 (ModuleCat.{u} R) where
  app M := ModuleCat.ofHom (r • LinearMap.id)
  naturality M N f := by
    ext x
    simp

variable {R} in
/-- The transformation of the scalar `r` multiplies the elements of every module by `r`. -/
theorem scalarNatTrans_app_apply (r : R) (M : ModuleCat.{u} R) (x : M) :
    ((scalarNatTrans R r).app M).hom x = r • x :=
  rfl

/-- The transformation of the scalar `1` is the identity. -/
theorem scalarNatTrans_one : scalarNatTrans R 1 = 𝟙 (𝟭 (ModuleCat.{u} R)) :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => one_smul R x))

variable {R} in
/-- The transformation of a product of scalars is the composite of their transformations. -/
theorem scalarNatTrans_mul (r s : R) :
    scalarNatTrans R (r * s) = scalarNatTrans R r ≫ scalarNatTrans R s :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    show (r * s) • x = s • r • x by rw [mul_comm, mul_smul]))

variable {R} in
/-- The transformation of a sum of scalars is the sum of their transformations. -/
theorem scalarNatTrans_add (r s : R) :
    scalarNatTrans R (r + s) = scalarNatTrans R r + scalarNatTrans R s :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => add_smul r s x))

variable {R} in
/-- The transformation of a product of scalars is the multiple by the first scalar of the
transformation of the second. -/
theorem scalarNatTrans_smul (r s : R) : scalarNatTrans R (r * s) = r • scalarNatTrans R s :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => mul_smul r s x))

/-- Whiskering in the one-object bicategory of `R` does nothing, so it is `R`-linear. -/
instance bicategoryLinear : BicategoryLinear R (RingBicat R) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable {R} in
attribute [local simp] Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso
  Strict.associator_eqToIso in
/-- The scalar action, twisted by a ring endomorphism `σ`, of the one-object bicategory of a
commutative ring `R` on the category of `R`-modules: the object goes to the category of
`R`-modules, the 1-morphism to the identity functor and the 2-morphism `r` to the
multiplication by `σ r`. -/
noncomputable def twistedScalarAction (σ : R →+* R) :
    StrictPseudofunctor (RingBicat R) Cat.{u, u + 1} :=
  StrictPseudofunctor.mk'
    { obj := fun _ => Cat.of (ModuleCat.{u} R)
      map := fun _ => 𝟙 (Cat.of (ModuleCat.{u} R))
      map₂ := fun x => NatTrans.toCatHom₂ (scalarNatTrans R (σ (x : R)))
      map₂_id := fun _ => congrArg NatTrans.toCatHom₂
        ((congrArg (scalarNatTrans R) (map_one σ)).trans (scalarNatTrans_one R))
      map₂_comp := fun x y => congrArg NatTrans.toCatHom₂
        ((congrArg (scalarNatTrans R) (map_mul σ (x : R) y)).trans (scalarNatTrans_mul _ _))
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id (𝟙 (Cat.of (ModuleCat.{u} R)))).symm
      map₂_left_unitor := fun _ =>
        (congrArg NatTrans.toCatHom₂
          ((congrArg (scalarNatTrans R) (map_one σ)).trans (scalarNatTrans_one R))).trans
            (by simp; rfl)
      map₂_right_unitor := fun _ =>
        (congrArg NatTrans.toCatHom₂
          ((congrArg (scalarNatTrans R) (map_one σ)).trans (scalarNatTrans_one R))).trans
            (by simp; rfl)
      map₂_associator := fun _ _ _ =>
        (congrArg NatTrans.toCatHom₂
          ((congrArg (scalarNatTrans R) (map_one σ)).trans (scalarNatTrans_one R))).trans
            (by simp; rfl) }

variable {R} in
/-- The twisted scalar action sends the 2-morphism `x` to the multiplication by the image under
`σ` of the underlying element of `R`. -/
theorem twistedScalarAction_map₂ (σ : R →+* R) {a b : RingBicat R} {f g : a ⟶ b}
    (x : f ⟶ g) :
    ((twistedScalarAction σ).map₂ x).toNatTrans = scalarNatTrans R (σ (x : R)) :=
  rfl

variable {R} in
/-- The twisted scalar action is additive on 2-morphisms: the multiplication by `σ (r + s)` is
the sum of the multiplications by `σ r` and by `σ s`. -/
theorem twistedScalarAction_map₂_add (σ : R →+* R) {a b : RingBicat R}
    {f g : a ⟶ b} (x y : f ⟶ g) :
    ((twistedScalarAction σ).map₂ (x + y)).toNatTrans =
      scalarNatTrans R (σ (x : R)) + scalarNatTrans R (σ (y : R)) :=
  (congrArg (scalarNatTrans R) (map_add σ (x : R) y)).trans (scalarNatTrans_add _ _)

/-- The scalar action of the one-object bicategory of a commutative ring `R` on the
category of `R`-modules: the object goes to the category of `R`-modules, the
1-morphism to the identity functor and the 2-morphism `r` to the multiplication by `r`. -/
noncomputable def scalarAction : StrictPseudofunctor (RingBicat R) Cat.{u, u + 1} :=
  twistedScalarAction (RingHom.id R)

/-- The scalar action sends the 2-morphism `x` to the multiplication by the underlying element
of `R`. -/
theorem scalarAction_map₂ {a b : RingBicat R} {f g : a ⟶ b} (x : f ⟶ g) :
    ((scalarAction R).map₂ x).toNatTrans = scalarNatTrans R (x : R) :=
  rfl

end CategoryTheory.Bicategory.RingBicat
