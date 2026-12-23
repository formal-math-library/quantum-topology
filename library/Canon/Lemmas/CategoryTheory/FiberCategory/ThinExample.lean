import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization

/-!
# A thin tensor category over the representations of the trivial group

The chain `0 < 1 < 2` is a monoidal category under the maximum, with unit `0`, and the functor
from the finite-dimensional representations of the trivial group over `ℚ` that is constant at
the unit of its centre is a central functor. The image of every monoid object is the unit `0`,
every element of the chain is a module over it, and the tensor product over it is again the
maximum. The second product `star`, for which the product of two elements other than `0` is `2`,
also makes the modules a monoidal category with the regular module as unit, and the inequalities
`x ⊔ y ≤ star x y` make the forgetful functor lax monoidal; but `1 ⊔ 1 ≤ star 1 1` is not an
isomorphism, so this is not the tensor product over the algebra.

## Main definitions

* `ThinExample.thinCentral`: the central functor to the chain.
* `ThinExample.supMonoidal`, `ThinExample.supLax`: the maximum as product on the modules.
* `ThinExample.starMonoidal`, `ThinExample.starLax`: the second product on the modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits

namespace CategoryTheory.ThinExample

/-- A second product on the chain `0 < 1 < 2` with unit `0`: the product of two elements other
than `0` is `2`. -/
def star (x y : Fin 3) : Fin 3 :=
  if x = 0 then y else if y = 0 then x else 2

theorem star_mono : ∀ {x x' y y' : Fin 3}, x ≤ x' → y ≤ y' → star x y ≤ star x' y' := by
  decide

theorem star_assoc : ∀ x y z : Fin 3, star (star x y) z = star x (star y z) := by
  decide

theorem zero_star : ∀ x : Fin 3, star 0 x = x := by
  decide

theorem star_zero : ∀ x : Fin 3, star x 0 = x := by
  decide

theorem sup_le_star : ∀ x y : Fin 3, x ⊔ y ≤ star x y := by
  decide

/-- The chain `0 < 1 < 2`, with the category structure of its order. -/
def Chain : Type := Fin 3

instance : LinearOrder Chain := inferInstanceAs (LinearOrder (Fin 3))

instance : OrderBot Chain := inferInstanceAs (OrderBot (Fin 3))

/-- The chain is a monoidal category under the maximum, with unit `0`. -/
instance : MonoidalCategory Chain where
  tensorObj x y := x ⊔ y
  whiskerLeft x _ _ f := homOfLE (sup_le_sup_left (leOfHom f) x)
  whiskerRight f y := homOfLE (sup_le_sup_right (leOfHom f) y)
  tensorUnit := ⊥
  associator x y z := eqToIso (sup_assoc x y z)
  leftUnitor x := eqToIso (bot_sup_eq x)
  rightUnitor x := eqToIso (sup_bot_eq x)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance (X Y : Center Chain) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => Center.ext _ _ (Subsingleton.elim _ _)⟩

/-- Every idempotent of the chain is an identity, so the chain is idempotent complete. -/
instance : IsIdempotentComplete Chain :=
  ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The functor from the finite-dimensional representations of the trivial group over `ℚ` to
the centre of the chain that is constant at the unit object, with its monoidal structure. -/
def constCore : ((Functor.const (Rep.FinDim ℚ PUnit.{1})).obj (𝟙_ (Center Chain))).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := λ_ _
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

/-- The constant functor at the unit object of the centre of the chain, as a central functor
from the finite-dimensional representations of the trivial group over `ℚ`. -/
def thinCentral : CentralFunctor (Rep.FinDim ℚ PUnit.{1}) Chain :=
  letI : BraidedCategory (Center Chain) := reverseBraiding (Center Chain)
  ⟨(Functor.const _).obj (𝟙_ (Center Chain)),
    { toMonoidal := constCore.toMonoidal
      braided := fun _ _ => Subsingleton.elim _ _ }⟩

variable (R : Mon (Rep.FinDim ℚ PUnit.{1}))

/-- The image in the chain of a monoid object `R` of representations: the unit object `0`. -/
abbrev thinAlgebra : Mon Chain :=
  (thinCentral.toFunctor ⋙ Center.forget Chain).mapMon.obj R

/-- Each element of the chain is a module over the image of `R`. -/
@[instance_reducible]
def thinModObj (x : Chain) : ModObj (thinAlgebra R).X x where
  smul := homOfLE (le_of_eq (bot_sup_eq x))
  one_smul := Subsingleton.elim _ _
  mul_smul := Subsingleton.elim _ _

/-- The module over the image of `R` on the element `x` of the chain. -/
def thinMod (x : Chain) : Mod Chain (thinAlgebra R).X :=
  letI := thinModObj R x
  ⟨x⟩

instance (M N : Mod Chain (thinAlgebra R).X) : Subsingleton (M ⟶ N) :=
  ⟨fun _ _ => Mod.hom_ext _ _ (Subsingleton.elim _ _)⟩

variable {R} in
/-- The morphism of modules over an inequality of the underlying elements. -/
def thinHom {M N : Mod Chain (thinAlgebra R).X} (h : M.X ≤ N.X) : M ⟶ N :=
  Mod.Hom.mk' (homOfLE h) (Subsingleton.elim _ _)

/-- The modules over the image of `R` with the second product of the chain: a monoidal
structure, with unit the module on `0`, that is not the tensor product over the image of `R`. -/
@[instance_reducible]
def starMonoidal : MonoidalCategory (Mod Chain (thinAlgebra R).X) where
  tensorObj M N := thinMod R (star M.X N.X)
  whiskerLeft M _ _ f := thinHom (star_mono (le_refl M.X) (leOfHom f.hom))
  whiskerRight f N := thinHom (star_mono (leOfHom f.hom) (le_refl N.X))
  tensorUnit := thinMod R ⊥
  associator M N P := ⟨thinHom (star_assoc M.X N.X P.X).le, thinHom (star_assoc M.X N.X P.X).ge,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor M := ⟨thinHom (zero_star M.X).le, thinHom (zero_star M.X).ge,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor M := ⟨thinHom (star_zero M.X).le, thinHom (star_zero M.X).ge,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The inequalities `x ⊔ y ≤ star x y` make the forgetful functor from the modules with the
second product to the chain lax monoidal. -/
@[instance_reducible]
def starLax :
    @Functor.LaxMonoidal _ _ (starMonoidal R) _ _ _ (Mod.forget (D := Chain) (thinAlgebra R).X) :=
  letI := starMonoidal R
  { ε := 𝟙 _
    μ := fun M N => homOfLE (sup_le_star M.X N.X)
    μ_natural_left := fun _ _ => Subsingleton.elim _ _
    μ_natural_right := fun _ _ => Subsingleton.elim _ _
    associativity := fun _ _ _ => Subsingleton.elim _ _
    left_unitality := fun _ => Subsingleton.elim _ _
    right_unitality := fun _ => Subsingleton.elim _ _ }

/-- The unit object of the second product is the regular module. -/
def starUnitIso : Mod.regular (thinAlgebra R).X ≅ thinMod R ⊥ :=
  ⟨thinHom (le_refl (⊥ : Chain)), thinHom (le_refl (⊥ : Chain)), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- The modules over the image of `R` with the maximum as product: the tensor product over the
image of `R`. -/
@[instance_reducible]
def supMonoidal : MonoidalCategory (Mod Chain (thinAlgebra R).X) where
  tensorObj M N := thinMod R (M.X ⊔ N.X)
  whiskerLeft M _ _ f := thinHom (sup_le_sup_left (leOfHom f.hom) M.X)
  whiskerRight f N := thinHom (sup_le_sup_right (leOfHom f.hom) N.X)
  tensorUnit := thinMod R ⊥
  associator M N P := ⟨thinHom (sup_assoc M.X N.X P.X).le, thinHom (sup_assoc M.X N.X P.X).ge,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor M := ⟨thinHom (bot_sup_eq M.X).le, thinHom (bot_sup_eq M.X).ge,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor M := ⟨thinHom (sup_bot_eq M.X).le, thinHom (sup_bot_eq M.X).ge,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The identities of the maxima make the forgetful functor from the modules with the maximum
as product to the chain lax monoidal. -/
@[instance_reducible]
def supLax :
    @Functor.LaxMonoidal _ _ (supMonoidal R) _ _ _ (Mod.forget (D := Chain) (thinAlgebra R).X) :=
  letI := supMonoidal R
  { ε := 𝟙 _
    μ := fun _ _ => 𝟙 _
    μ_natural_left := fun _ _ => Subsingleton.elim _ _
    μ_natural_right := fun _ _ => Subsingleton.elim _ _
    associativity := fun _ _ _ => Subsingleton.elim _ _
    left_unitality := fun _ => Subsingleton.elim _ _
    right_unitality := fun _ => Subsingleton.elim _ _ }

/-- There is no isomorphism of modules between the second product and the maximum of the middle
element of the chain with itself: `2` is not below `1`. -/
theorem not_nonempty_star_iso_sup :
    ¬ Nonempty (thinMod R (star (1 : Fin 3) 1) ≅ thinMod R (1 ⊔ 1 : Fin 3)) := fun ⟨e⟩ =>
  absurd (leOfHom e.hom.hom) (by decide : ¬ star 1 1 ≤ (1 : Fin 3) ⊔ 1)

/-- The projection of the second product at the middle element of the chain, the inequality
`1 ⊔ 1 ≤ 2`, is not an isomorphism. -/
theorem not_isIso_starLax_μ :
    ¬ IsIso (@Functor.LaxMonoidal.μ _ _ (starMonoidal R) _ _ _
      (Mod.forget (D := Chain) (thinAlgebra R).X) (starLax R) (thinMod R (1 : Fin 3))
      (thinMod R (1 : Fin 3))) := fun h =>
  absurd (leOfHom (@inv _ _ _ _ _ h)) (by decide : ¬ star 1 1 ≤ (1 : Fin 3) ⊔ 1)

end CategoryTheory.ThinExample
