/-
Tests for bimonads, Hopf monads, antipodes and R-matrices.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Lemmas.CategoryTheory.BimonadAutonomy
import Canon.Lemmas.CategoryTheory.BimonadModules
import Canon.Lemmas.CategoryTheory.BimonadStrictLift
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Coaction
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Degree
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Flipped
import Canon.Lemmas.CategoryTheory.HopfMonadModels.GroupDual
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Identity
import Canon.Lemmas.CategoryTheory.HopfMonadModels.LeftZero
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Relations
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Writer
import Canon.Lemmas.CategoryTheory.RMatrixBraiding
import Canon.Lemmas.Pivotal.RigidDuals
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Tests for Hopf monads

* The monad `M × -` on types of a monoid `M` is a bimonad; its modules are the `M`-sets with the
  diagonal action on products; its fusion operators are `(a, (x, (b, y))) ↦ ((a, x), (a b, y))`
  and `(a, ((b, x), y)) ↦ ((a b, x), (a, y))`. It is a Hopf monad for a group and fails to be one
  for the natural numbers under multiplication.
* The identity monad is a Hopf monad, its antipodes are identities and are unique, and its
  R-matrices are braidings.
* On the opposite of types a map of the monad `- × S` is a morphism of bimonads when it is a
  morphism of monoids.
* A closure operator shows that one kind of invertible fusion operator does not suffice. Integer
  scalars on the degrees `ℤ` give the R-matrix of signs and show that naturality and the values at
  tensor products and units are needed. On sets and relations the functions on a group have the
  exchange with all units for an R-matrix exactly when the group is commutative, which shows that
  compatibility with the comultiplication is needed, and the evaluation law of an antipode is
  needed there.
* The forgetful functor of the modules of a bimonad is strict monoidal, and the bimonad structures
  on a monad correspond bijectively to the monoidal structures on its modules with this property.
* On a category with duals on both sides a bimonad is a Hopf monad exactly when it has both
  antipodes, each of which is unique. The action of an R-matrix on two modules is invertible, though
  the definition asks equations alone, and braids the modules; flipped
  coordinates on the pair groupoid show that the coevaluation law of an antipode is needed.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

universe v u

open MonoidalCategory

section Writer

variable (M : Type) [Monoid M]

/-- The monad `M × -` of a monoid is a bimonad. -/
instance writer_isBimonad : (writer M).IsBimonad where
  unit_δ _ _ := rfl
  unit_counit := rfl
  mul_δ _ _ := rfl
  mul_counit := rfl

/-- The left fusion operator is `(a, (x, (b, y))) ↦ ((a, x), (a b, y))`. -/
theorem leftFusion_writer (X Y : Type) (a b : M) (x : X) (y : Y) :
    (writer M).leftFusion X Y (a, (x, (b, y))) = ((a, x), (a * b, y)) :=
  rfl

/-- The right fusion operator is `(a, ((b, x), y)) ↦ ((a b, x), (a, y))`. -/
theorem rightFusion_writer (X Y : Type) (a b : M) (x : X) (y : Y) :
    (writer M).rightFusion X Y (a, ((b, x), y)) = ((a * b, x), (a, y)) :=
  rfl

/-- On modules of `M × -`, that is `M`-sets, the tensor product is the diagonal action. -/
theorem tensor_writer (A B : (writer M).Algebra) (a : M) (x : A.A) (y : B.A) :
    letI := Monad.Algebra.monoidalCategory (T := writer M)
    (A ⊗ B).a (a, (x, y)) = (A.a (a, x), B.a (a, y)) :=
  rfl

/-- The unit module is a point with the trivial action. -/
theorem unit_writer :
    letI := Monad.Algebra.monoidalCategory (T := writer M)
    (𝟙_ (writer M).Algebra).A = PUnit :=
  rfl

/-- The tensor product of linear maps acts componentwise. -/
theorem tensorHom_writer {A A' B B' : (writer M).Algebra} (f : A ⟶ A') (g : B ⟶ B')
    (x : A.A) (y : B.A) :
    letI := Monad.Algebra.monoidalCategory (T := writer M)
    (f ⊗ₘ g).f (x, y) = (f.f x, g.f y) :=
  rfl

end Writer

/-- For a group, `M × -` is a Hopf monad. -/
theorem writer_isHopfMonad (G : Type) [Group G] : (writer G).IsHopfMonad where
  isIso_leftFusion X Y := ⟨↾fun p : (G × X) × (G × Y) =>
      (p.1.1, (p.1.2, (p.1.1⁻¹ * p.2.1, p.2.2))),
    ConcreteCategory.hom_ext _ _ fun p => by obtain ⟨a, x, b, y⟩ := p; exact Prod.ext rfl (Prod.ext rfl (Prod.ext (inv_mul_cancel_left a b) rfl)),
    ConcreteCategory.hom_ext _ _ fun p => by obtain ⟨⟨a, x⟩, b, y⟩ := p; exact Prod.ext rfl (Prod.ext (mul_inv_cancel_left a b) rfl)⟩
  isIso_rightFusion X Y := ⟨↾fun p : (G × X) × (G × Y) =>
      (p.2.1, ((p.2.1⁻¹ * p.1.1, p.1.2), p.2.2)),
    ConcreteCategory.hom_ext _ _ fun p => by obtain ⟨a, ⟨b, x⟩, y⟩ := p; exact Prod.ext rfl (Prod.ext (Prod.ext (inv_mul_cancel_left a b) rfl) rfl),
    ConcreteCategory.hom_ext _ _ fun p => by obtain ⟨⟨a, x⟩, b, y⟩ := p; exact Prod.ext (Prod.ext (mul_inv_cancel_left b a) rfl) rfl⟩

/-- For the natural numbers under multiplication the left fusion operator is not injective. -/
theorem not_isIso_leftFusion_nat : ¬ IsIso ((writer ℕ).leftFusion PUnit PUnit) := by
  intro h
  have e : (writer ℕ).leftFusion PUnit PUnit (0, (PUnit.unit, (0, PUnit.unit))) =
      (writer ℕ).leftFusion PUnit PUnit (0, (PUnit.unit, (1, PUnit.unit))) := rfl
  have := ((isIso_iff_bijective _).1 h).1 e
  exact absurd (congrArg (fun p : ℕ × PUnit × ℕ × PUnit => p.2.2.1) this) Nat.zero_ne_one

/-- For the natural numbers under multiplication the right fusion operator is not injective. -/
theorem not_isIso_rightFusion_nat : ¬ IsIso ((writer ℕ).rightFusion PUnit PUnit) := by
  intro h
  have e : (writer ℕ).rightFusion PUnit PUnit (0, ((0, PUnit.unit), PUnit.unit)) =
      (writer ℕ).rightFusion PUnit PUnit (0, ((1, PUnit.unit), PUnit.unit)) := rfl
  have := ((isIso_iff_bijective _).1 h).1 e
  exact absurd (congrArg (fun p : ℕ × (ℕ × PUnit) × PUnit => p.2.1.1) this) Nat.zero_ne_one

/-- A bimonad need not be a Hopf monad. -/
theorem not_isHopfMonad_nat : ¬ (writer ℕ).IsHopfMonad := fun h =>
  not_isIso_leftFusion_nat (h.isIso_leftFusion PUnit PUnit)

section Coaction

open Opposite

variable (S : Type) [Monoid S]

/-- The monad of `- × S` is a bimonad. -/
instance coaction_isBimonad : (coactionMonad S).IsBimonad where
  unit_δ _ _ := rfl
  unit_counit := rfl
  mul_δ _ _ := rfl
  mul_counit := rfl

/-- The endomorphism given by `φ` preserves the comultiplication exactly when `φ` is
multiplicative, and the counit exactly when `φ 1 = 1`. -/
theorem coactionHom_isBimonadHom_iff (φ : S → S) :
    IsBimonadHom (coactionHom S φ) ↔ (∀ a b, φ (a * b) = φ a * φ b) ∧ φ 1 = 1 := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, ?_⟩
    · exact congrArg (fun q : (PUnit × PUnit) × S => q.2)
        (ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop (h.app_δ (op PUnit) (op PUnit)))
          ((((PUnit.unit, a), (PUnit.unit, b)) : (PUnit × S) × (PUnit × S))))
    · exact congrArg (fun q : PUnit × S => q.2) (ConcreteCategory.congr_hom
        (congrArg Quiver.Hom.unop h.app_counit) (PUnit.unit : PUnit))
  · rintro ⟨h, h1⟩
    exact ⟨fun X Y => op_ext (fun p => Prod.ext rfl (h _ _)),
      op_ext (fun p => Prod.ext rfl h1)⟩

/-- Preserving the counit alone does not make a morphism of bimonads. -/
theorem not_isBimonadHom_counit_only :
    ¬ IsBimonadHom (coactionHom ℕ (fun n => if n = 0 then 5 else n)) := by
  rw [coactionHom_isBimonadHom_iff]
  exact fun h => absurd (h.1 0 0) (by simp)

/-- Preserving the comultiplication alone does not make a morphism of bimonads. -/
theorem not_isBimonadHom_comul_only : ¬ IsBimonadHom (coactionHom ℕ (fun _ => 0)) := by
  rw [coactionHom_isBimonadHom_iff]
  exact fun h => absurd h.2 Nat.zero_ne_one

/-- Modules of `- × S` are graded sets, and the degree of a pair in a tensor product is the product
of the degrees, that of the first factor first. The monoid need not be commutative, so the action
of a tensor product depends on the order of the two actions. -/
theorem tensor_gradedModule_degree :
    ∀ (f g : Bool → Equiv.Perm (Fin 3)) (x y : Bool),
      letI := Monad.Algebra.monoidalCategory (T := coactionMonad (Equiv.Perm (Fin 3)))
      ((gradedModule _ f ⊗ gradedModule _ g).a.unop (x, y)).2 = f x * g y :=
  fun _ _ _ _ => rfl

/-- The unit module is the point of degree one. -/
theorem unit_gradedModule_degree :
    letI := Monad.Algebra.monoidalCategory (T := coactionMonad S)
    ((𝟙_ (coactionMonad S).Algebra).a.unop PUnit.unit).2 = 1 :=
  rfl

/-- The associator of modules only moves the brackets of a triple. -/
theorem associator_gradedModule (f g h : Bool → S) (x y z : Bool) :
    letI := Monad.Algebra.monoidalCategory (T := coactionMonad S)
    (α_ (gradedModule S f) (gradedModule S g) (gradedModule S h)).hom.f.unop (x, (y, z)) =
      ((x, y), z) :=
  rfl

/-- For a group `G` the monad of `- × G` is a Hopf monad. -/
instance coaction_isHopfMonad (G : Type) [Group G] : (coactionMonad G).IsHopfMonad where
  isIso_leftFusion X Y := ⟨(↾fun p : (X.unop × (Y.unop × G)) × G =>
      ((p.1.1, p.2 * p.1.2.2⁻¹), p.1.2)).op,
    op_ext (fun p => by
      obtain ⟨⟨x, y, t⟩, a⟩ := p; exact Prod.ext rfl (inv_mul_cancel_right a t)),
    op_ext (fun p => by
      obtain ⟨⟨x, s⟩, y, t⟩ := p; exact Prod.ext (Prod.ext rfl (mul_inv_cancel_right s t)) rfl)⟩
  isIso_rightFusion X Y := ⟨(↾fun p : ((X.unop × G) × Y.unop) × G =>
      (p.1.1, (p.1.2, p.1.1.2⁻¹ * p.2))).op,
    op_ext (fun p => by
      obtain ⟨⟨⟨x, s⟩, y⟩, a⟩ := p; exact Prod.ext rfl (mul_inv_cancel_left s a)),
    op_ext (fun p => by
      obtain ⟨⟨x, s⟩, y, t⟩ := p; exact Prod.ext rfl (Prod.ext rfl (inv_mul_cancel_left s t)))⟩

end Coaction

section OneSided

namespace LeftZero

/-- The closure operator is a bimonad. -/
instance closure_isBimonad : closure.IsBimonad where
  unit_δ _ _ := Subsingleton.elim _ _
  unit_counit := Subsingleton.elim _ _
  mul_δ _ _ := Subsingleton.elim _ _
  mul_counit := Subsingleton.elim _ _

/-- Its right fusion operators are invertible. -/
theorem isIso_rightFusion (x y : LeftZero) : IsIso (closure.rightFusion x y) := by
  have h : ∀ x y : LeftZero, (prod ⟨max x.val 1⟩ ⟨max y.val 1⟩).val ≤
      max (prod ⟨max x.val 1⟩ y).val 1 := by
    rintro ⟨a⟩ ⟨b⟩; revert a b; decide
  exact ⟨homOfLE (h x y), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Its left fusion operator at `(0, 2)` is not invertible. -/
theorem not_isIso_leftFusion : ¬ IsIso (closure.leftFusion ⟨0⟩ ⟨2⟩) := fun h => by
  obtain ⟨g, -⟩ := h.out
  have h' : (prod ⟨max 0 1⟩ ⟨max 2 1⟩).val ≤ max (prod ⟨0⟩ ⟨max 2 1⟩).val (1 : Fin 3) :=
    leOfHom g
  exact absurd h' (by decide)

/-- Invertible right fusion operators alone do not make a bimonad a Hopf monad. -/
theorem not_isHopfMonad : ¬ closure.IsHopfMonad := fun h =>
  not_isIso_leftFusion (h.isIso_leftFusion ⟨0⟩ ⟨2⟩)

/-- The opposite bimonad of the closure operator: its left fusion operators are invertible. -/
theorem isIso_leftFusion_mop (x y : LeftZeroᴹᵒᵖ) : IsIso (closure.mop.leftFusion x y) := by
  have := isIso_rightFusion y.unmop x.unmop
  exact ⟨(inv (closure.rightFusion y.unmop x.unmop)).mop,
    Quiver.Hom.unmop_inj (IsIso.hom_inv_id (closure.rightFusion y.unmop x.unmop)),
    Quiver.Hom.unmop_inj (IsIso.inv_hom_id (closure.rightFusion y.unmop x.unmop))⟩

/-- Invertible left fusion operators alone do not make a bimonad a Hopf monad. -/
theorem not_isHopfMonad_mop : ¬ closure.mop.IsHopfMonad := fun h => by
  have := h.isIso_rightFusion (MonoidalOpposite.mop ⟨2⟩) (MonoidalOpposite.mop ⟨0⟩)
  exact not_isIso_leftFusion ⟨(inv (closure.mop.rightFusion (MonoidalOpposite.mop ⟨2⟩)
      (MonoidalOpposite.mop ⟨0⟩))).unmop, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end LeftZero

end OneSided

section Identity

variable (C : Type u) [Category.{v} C]

variable [MonoidalCategory C]

/-- The identity monad is a Hopf monad. -/
instance identity_isHopfMonad : (identity C).IsHopfMonad where
  unit_δ X Y := by simp
  unit_counit := by simp
  mul_δ X Y := by simp
  mul_counit := by simp
  isIso_leftFusion X Y := by
    simp only [leftFusion, identity_δ]; dsimp; infer_instance
  isIso_rightFusion X Y := by
    simp only [rightFusion, identity_δ]; dsimp; infer_instance

/-- Over the identity monad the tensor product of modules keeps the order of the factors, also
where the tensor product of the category is not commutative. -/
theorem tensor_leftZero (A B : (identity LeftZero).Algebra) :
    letI := Monad.Algebra.monoidalCategory (T := identity LeftZero)
    (A ⊗ B).A = A.A ⊗ B.A :=
  rfl

/-- On a category with duals a braiding is an R-matrix of the identity monad. -/
theorem braiding_isRMatrix [BraidedCategory C] [RightRigidCategory C] :
    (identity C).IsRMatrix (fun X Y => (β_ X Y).hom) where
  natural f g := (tensorHom_def f g).symm ▸ BraidedCategory.braiding_naturality f g
  comm_δ X Y := by simp
  tensor_left X Y Z := by
    simp
  tensor_right X Y Z := by
    simp
  unit_left X := by simp
  unit_right X := by simp

/-- An R-matrix of the identity monad satisfies the two hexagons. -/
theorem hexagons_of_isRMatrix [RightRigidCategory C] (R : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X)
    (h : (identity C).IsRMatrix R) (X Y Z : C) :
    (R (X ⊗ Y) Z = (α_ X Y Z).hom ≫ X ◁ R Y Z ≫ (α_ X Z Y).inv ≫
        R X Z ▷ Y ≫ (α_ Z X Y).hom) ∧
    R X (Y ⊗ Z) = (α_ X Y Z).inv ≫ R X Y ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ R X Z ≫ (α_ Y Z X).inv := by
  constructor
  · simpa using h.tensor_left X Y Z
  · simpa using h.tensor_right X Y Z

/-- The identity is a left antipode of the identity monad. -/
def identityLeftAntipode [RightRigidCategory C] : (identity C).LeftAntipode where
  app X := 𝟙 (Xᘁ : C)
  naturality f := (Category.comp_id (fᘁ)).trans (Category.id_comp _).symm
  evaluation X := by
    change (((𝟙 X)ᘁ ▷ X) ≫ ε_ X Xᘁ) ≫ 𝟙 _ = 𝟙 _ ≫ ((𝟙 X)ᘁ ≫ 𝟙 (Xᘁ : C)) ▷ X ≫ ε_ X Xᘁ
    simp
  coevaluation X := by
    change 𝟙 _ ≫ η_ X Xᘁ ≫ 𝟙 X ▷ Xᘁ = η_ X Xᘁ ≫ 𝟙 _ ≫ (𝟙 X ⊗ₘ 𝟙 (Xᘁ : C))
    simp

/-- The identity is a right antipode of the identity monad. -/
def identityRightAntipode [LeftRigidCategory C] : (identity C).RightAntipode where
  app X := 𝟙 (ᘁX : C)
  naturality f := (Category.comp_id (ᘁf)).trans (Category.id_comp _).symm
  evaluation X := by
    change (X ◁ (ᘁ(𝟙 X)) ≫ ε_ (ᘁX : C) X) ≫ 𝟙 _ =
      𝟙 _ ≫ X ◁ ((ᘁ(𝟙 X)) ≫ 𝟙 (ᘁX : C)) ≫ ε_ (ᘁX : C) X
    simp
  coevaluation X := by
    change 𝟙 _ ≫ η_ (ᘁX : C) X ≫ (ᘁX : C) ◁ 𝟙 X = η_ (ᘁX : C) X ≫ 𝟙 _ ≫ (𝟙 (ᘁX : C) ⊗ₘ 𝟙 X)
    simp

/-- The left antipode of the identity monad is the identity: antipodes are unique there. -/
theorem leftAntipode_identity [RightRigidCategory C] (s : (identity C).LeftAntipode) (X : C) :
    s.app X = 𝟙 (Xᘁ : C) := by
  have h : (((𝟙 X)ᘁ ▷ X) ≫ ε_ X Xᘁ) ≫ 𝟙 _ = 𝟙 _ ≫ ((𝟙 X)ᘁ ≫ s.app X) ▷ X ≫ ε_ X Xᘁ :=
    s.evaluation X
  let t : (Xᘁ : C) ⟶ Xᘁ := s.app X
  change t = 𝟙 _
  have h' : (((𝟙 X)ᘁ ▷ X) ≫ ε_ X Xᘁ) ≫ 𝟙 _ = 𝟙 _ ≫ ((𝟙 X)ᘁ ≫ t) ▷ X ≫ ε_ X Xᘁ := h
  simp at h'
  exact Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (by simpa using h'.symm)

/-- The identity is a morphism of bimonads. -/
theorem id_isBimonadHom (T : Monad C) [T.toFunctor.OplaxMonoidal] : IsBimonadHom (𝟙 T) where
  app_δ X Y := by simp
  app_counit := by simp

end Identity

section Modules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Monad C)

/-- The forgetful functor of the modules of a bimonad is strict monoidal: it is monoidal with
identities for structure morphisms. -/
theorem forget_strictMonoidal [T.toFunctor.OplaxMonoidal] [T.IsBimonad] :
    letI := Monad.Algebra.monoidalCategory (T := T)
    ∃ _ : T.forget.Monoidal, Functor.LaxMonoidal.ε T.forget = 𝟙 (𝟙_ C) ∧
      ∀ M N : T.Algebra, Functor.LaxMonoidal.μ T.forget M N = 𝟙 (M.A ⊗ N.A) :=
  letI := Monad.Algebra.monoidalCategory (T := T)
  ⟨Monad.forgetMonoidal T, rfl, fun _ _ => rfl⟩

/-- Monoidal structures on the modules over which the forgetful functor is strict monoidal
correspond bijectively to bimonad structures: given such actions on `M ⊗ N` and on `𝟙`, exactly
one bimonad structure on `T` gives them as the actions of the tensor product and of the unit. -/
theorem existsUnique_bimonad {ten : ∀ M N : T.Algebra, T.obj (M.A ⊗ N.A) ⟶ M.A ⊗ N.A}
    {u : T.obj (𝟙_ C) ⟶ 𝟙_ C} (h : T.IsModuleTensor ten u) :
    ∃! S : T.toFunctor.OplaxMonoidal, letI := S
      ∃ _ : T.IsBimonad, ((Monad.Algebra.monoidalCategory (T := T)).tensorUnit).a = u ∧
        ∀ M N : T.Algebra, (Monad.Algebra.monoidalCategory.tensorObj M N).a = ten M N := by
  obtain ⟨S, hS, hu, ht⟩ := h.exists_bimonad
  refine ⟨S, ⟨hS, hu, ht⟩, fun S' ⟨hS', hu', ht'⟩ => ?_⟩
  have hη : S'.η = S.η := hu'.trans hu.symm
  have hδ : S'.δ = S.δ := funext fun X => funext fun Y =>
    (@bimonad_comul_eq _ _ _ T S' X Y).trans <|
      ((T.map _) ≫= (ht' (T.free.obj X) (T.free.obj Y)).trans (ht _ _).symm).trans
        (@bimonad_comul_eq _ _ _ T S X Y).symm
  cases S; cases S'
  cases hη; cases hδ
  rfl

/-- The monoidal category of modules gives the bimonad back: the comultiplication is the action
on the tensor product of two free modules, at the units, and the counit is the unit module. -/
theorem bimonad_of_monoidalCategory [T.toFunctor.OplaxMonoidal] [T.IsBimonad] (X Y : C) :
    letI := Monad.Algebra.monoidalCategory (T := T)
    T.map (T.η.app X ⊗ₘ T.η.app Y) ≫ (T.free.obj X ⊗ T.free.obj Y).a =
        Functor.OplaxMonoidal.δ T.toFunctor X Y ∧
      (𝟙_ T.Algebra).a = Functor.OplaxMonoidal.η T.toFunctor :=
  ⟨(bimonad_comul_eq (T := T) X Y).symm, rfl⟩

/-- Conversely the modules of every bimonad are such a structure. -/
theorem isModuleTensor_tensor [T.toFunctor.OplaxMonoidal] [T.IsBimonad] :
    T.IsModuleTensor (fun M N => (Monad.Algebra.monoidalCategory.tensorObj M N).a) ((Monad.Algebra.monoidalCategory (T := T)).tensorUnit).a :=
  T.isModuleTensor_of_bimonad

/-- The bijection of bimonad structures with monoidal structures on the modules over which the
forgetful functor is strict monoidal: this category is such a structure, and each such structure
is this category for exactly one bimonad structure. -/
theorem monoidalCategory_bijective :
    (∀ (S : T.toFunctor.OplaxMonoidal), letI := S
      ∀ _ : T.IsBimonad, T.LiesStrictlyOver (Monad.Algebra.monoidalCategory (T := T))) ∧
    ∀ m : MonoidalCategory T.Algebra, T.LiesStrictlyOver m →
      ∃! S : T.toFunctor.OplaxMonoidal, letI := S
        ∃ _ : T.IsBimonad, Monad.Algebra.monoidalCategory (T := T) = m :=
  ⟨fun S hS => @liesStrictlyOver_monoidalCategory _ _ _ T S hS,
    fun m hm => T.existsUnique_monoidalCategory_eq m hm⟩

end Modules

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Monad C)
  [T.toFunctor.OplaxMonoidal]

/-- On a category with duals on both sides a bimonad is a Hopf monad exactly when it has a left
and a right antipode, which is the definition by antipodes. -/
theorem isHopfMonad_iff [RightRigidCategory C] [LeftRigidCategory C] [T.IsBimonad] :
    T.IsHopfMonad ↔ Nonempty T.LeftAntipode ∧ Nonempty T.RightAntipode :=
  T.isHopfMonad_iff_antipodes

/-- A left antipode inverts the left fusion operators. -/
theorem isIso_leftFusion_of_leftAntipode [RightRigidCategory C] (s : T.LeftAntipode) (X Y : C) :
    IsIso (T.leftFusion X Y) :=
  s.isIso_leftFusion X Y

/-- A right antipode inverts the right fusion operators. -/
theorem isIso_rightFusion_of_rightAntipode [LeftRigidCategory C] (s : T.RightAntipode) (X Y : C) :
    IsIso (T.rightFusion X Y) :=
  s.isIso_rightFusion X Y

/-- A left antipode is unique. -/
theorem leftAntipode_unique [RightRigidCategory C] (s t : T.LeftAntipode) (X : C) :
    s.app X = t.app X :=
  s.app_unique t X

/-- A right antipode is unique. -/
theorem rightAntipode_unique [LeftRigidCategory C] (s t : T.RightAntipode) (X : C) :
    s.app X = t.app X :=
  s.app_unique t X

variable {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}

/-- For a Hopf monad on a category with duals the action of a family on two modules is invertible
as soon as it satisfies three of the equations of an R-matrix. -/
theorem isIso_action_automatic [RightRigidCategory C] [T.IsHopfMonad]
    (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ R X' Y' = R X Y ≫ (T.map g ⊗ₘ T.map f))
    (tensor_left : ∀ X Y Z : C, R (X ⊗ Y) Z ≫ T.obj Z ◁ Functor.OplaxMonoidal.δ T.toFunctor X Y =
      (α_ X Y Z).hom ≫ X ◁ R Y Z ≫ (α_ X (T.obj Z) (T.obj Y)).inv ≫
        R X (T.obj Z) ▷ T.obj Y ≫ (T.μ.app Z ▷ T.obj X) ▷ T.obj Y ≫
          (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom)
    (unit_left : ∀ X : C, R (𝟙_ C) X ≫ T.obj X ◁ Functor.OplaxMonoidal.η T.toFunctor ≫
      (ρ_ (T.obj X)).hom = (λ_ X).hom ≫ T.η.app X)
    (M N : T.Algebra) : IsIso (R M.A N.A ≫ (N.a ⊗ₘ M.a)) :=
  isIso_rMatrixAction_of_rightRigid natural tensor_left unit_left M N

/-- An R-matrix acts invertibly on all pairs of modules, though the definition does not ask it. -/
theorem isIso_action_of_isRMatrix [RightRigidCategory C] [T.IsHopfMonad] (hR : T.IsRMatrix R)
    (M N : T.Algebra) : IsIso (R M.A N.A ≫ (N.a ⊗ₘ M.a)) :=
  isIso_rMatrixAction_of_rightRigid hR.natural hR.tensor_left hR.unit_left M N

omit [T.toFunctor.OplaxMonoidal] in
/-- Invertibility on modules is invertibility for the convolution product: a natural family `R`
acts invertibly on all pairs of modules exactly when it has a natural two-sided convolution
inverse `R'_{X,Y} : Y ⊗ X ⟶ TX ⊗ TY`. -/
theorem isIso_action_iff_convolution
    (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ R X' Y' = R X Y ≫ (T.map g ⊗ₘ T.map f)) :
    (∀ M N : T.Algebra, IsIso (R M.A N.A ≫ (N.a ⊗ₘ M.a))) ↔
      ∃ R' : ∀ X Y : C, Y ⊗ X ⟶ T.obj X ⊗ T.obj Y,
        (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
          (g ⊗ₘ f) ≫ R' X' Y' = R' X Y ≫ (T.map f ⊗ₘ T.map g)) ∧
        (∀ X Y : C, R X Y ≫ R' (T.obj X) (T.obj Y) ≫ (T.μ.app X ⊗ₘ T.μ.app Y) =
          T.η.app X ⊗ₘ T.η.app Y) ∧
        (∀ X Y : C, R' X Y ≫ R (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
          T.η.app Y ⊗ₘ T.η.app X) := by
  constructor
  · intro h
    let τ (X Y : C) : T.obj X ⊗ T.obj Y ≅ T.obj Y ⊗ T.obj X :=
      haveI : IsIso (R (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X)) :=
        h (T.free.obj X) (T.free.obj Y)
      asIso (R (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X))
    have push {A B X Y : C} (f : T.obj A ⟶ T.obj X) (g : T.obj B ⟶ T.obj Y)
        (hf : T.map f ≫ T.μ.app X = T.μ.app A ≫ f) (hg : T.map g ≫ T.μ.app Y = T.μ.app B ≫ g) :
        (g ⊗ₘ f) ≫ (τ X Y).inv = (τ A B).inv ≫ (f ⊗ₘ g) :=
      (Iso.comp_inv_eq _).2 (by
        rw [Category.assoc]
        exact (((τ A B).inv_comp_eq).2 (rMatrixAction_natural natural hf hg)).symm)
    have unitMap (X Y : C) : (T.map (T.η.app Y) ⊗ₘ T.map (T.η.app X)) ≫
        (T.μ.app Y ⊗ₘ T.μ.app X) = 𝟙 (T.obj Y ⊗ T.obj X) := by
      rw [tensorHom_comp_tensorHom, Monad.right_unit, Monad.right_unit]
      exact id_tensorHom_id _ _
    have unitFree (X Y : C) : (T.η.app (T.obj Y) ⊗ₘ T.η.app (T.obj X)) ≫
        (T.μ.app Y ⊗ₘ T.μ.app X) = 𝟙 (T.obj Y ⊗ T.obj X) := by
      rw [tensorHom_comp_tensorHom, Monad.left_unit, Monad.left_unit]
      exact id_tensorHom_id _ _
    have free (X Y : C) : R X Y = (T.η.app X ⊗ₘ T.η.app Y) ≫ (τ X Y).hom :=
      ((reassoc_of% (natural (T.η.app X) (T.η.app Y))) _).trans
        ((R X Y ≫= unitMap X Y).trans (Category.comp_id _)) |>.symm
    refine ⟨fun X Y => (T.η.app Y ⊗ₘ T.η.app X) ≫ (τ X Y).inv, fun {X X' Y Y'} f g => ?_,
      fun X Y => ?_, fun X Y => ?_⟩
    · rw [tensorHom_comp_tensorHom_assoc, Category.assoc, ← push (T.map f) (T.map g)
        (T.μ.naturality f) (T.μ.naturality g), tensorHom_comp_tensorHom_assoc]
      exact congrArg₂ (fun a b => (a ⊗ₘ b) ≫ _) (T.η.naturality g) (T.η.naturality f)
    · rw [Category.assoc, ← push (T.μ.app X) (T.μ.app Y) (T.assoc X) (T.assoc Y),
        reassoc_of% (unitFree X Y), free X Y, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact (Category.assoc _ _ _).trans ((τ X Y).inv_hom_id ▸ Category.comp_id _)
  · rintro ⟨R', natural', hl, hr⟩ M N
    refine ⟨R' M.A N.A ≫ (M.a ⊗ₘ N.a), ?_, ?_⟩
    · rw [Category.assoc, reassoc_of% (natural' M.a N.a), tensorHom_comp_tensorHom, ← M.assoc,
        ← N.assoc, ← tensorHom_comp_tensorHom, reassoc_of% (hl M.A N.A), tensorHom_comp_tensorHom,
        M.unit, N.unit, id_tensorHom_id]
    · rw [Category.assoc, reassoc_of% (natural M.a N.a), tensorHom_comp_tensorHom, ← M.assoc,
        ← N.assoc, ← tensorHom_comp_tensorHom, reassoc_of% (hr M.A N.A), tensorHom_comp_tensorHom,
        M.unit, N.unit, id_tensorHom_id]

/-- An R-matrix gives a braiding of the monoidal category of modules,
`(s ⊗ r) R_{M,N}`, as for a quasitriangular Hopf monad. -/
theorem exists_braidedCategory_of_isRMatrix [RightRigidCategory C] [T.IsHopfMonad]
    (hR : T.IsRMatrix R) :
    ∃ b : @BraidedCategory T.Algebra _ (Monad.Algebra.monoidalCategory (T := T)),
      ∀ M N : T.Algebra, (@BraidedCategory.braiding T.Algebra _
        (Monad.Algebra.monoidalCategory (T := T)) b M N).hom.f =
          R M.A N.A ≫ (N.a ⊗ₘ M.a) :=
  hR.exists_braidedCategory

end Rigid

section Degree

namespace Degree

/-- When morphisms join only equal degrees, `χ` is an R-matrix exactly when it is multiplicative
in each argument and is `1` when an argument is `0`. -/
theorem scalarR_isRMatrix_iff (χ : ℤ → ℤ → ℤ) :
    (identity (Degree true)).IsRMatrix (scalarR χ) ↔
      (∀ g h l, χ (g + h) l = χ h l * χ g l) ∧ (∀ g h l, χ g (h + l) = χ g h * χ g l) ∧
        (∀ g, χ 0 g = 1) ∧ ∀ g, χ g 0 = 1 := by
  constructor
  · intro H
    refine ⟨fun g h l => ?_, fun g h l => ?_, fun g => ?_, fun g => ?_⟩
    · have := congrArg Mor.scalar (H.tensor_left ⟨g⟩ ⟨h⟩ ⟨l⟩)
      change χ (g + h) l * (1 * 1) = 1 * (1 * χ h l * (1 * (χ g l * 1 * (1 * 1 * 1 * 1)))) at this
      simpa using this
    · have := congrArg Mor.scalar (H.tensor_right ⟨g⟩ ⟨h⟩ ⟨l⟩)
      change χ g (h + l) * (1 * 1) = 1 * (χ g h * 1 * (1 * (1 * χ g l * (1 * (1 * 1) * 1)))) at this
      simpa using this
    · have := congrArg Mor.scalar (H.unit_left ⟨g⟩)
      change χ 0 g * (1 * 1 * 1) = 1 * 1 at this
      simpa using this
    · have := congrArg Mor.scalar (H.unit_right ⟨g⟩)
      change χ g 0 * (1 * 1 * 1) = 1 * 1 at this
      simpa using this
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ f g
      obtain rfl : a = a' := f.deg_eq rfl
      obtain rfl : b = b' := g.deg_eq rfl
      refine hom_ext ?_
      change f.scalar * g.scalar * χ a b = χ a b * (g.scalar * f.scalar)
      ring
    · intro X Y
      refine hom_ext ?_
      change χ X.deg Y.deg * (1 * (1 * 1)) = 1 * (χ X.deg Y.deg * (1 * 1))
      ring
    · intro X Y Z
      refine hom_ext ?_
      change χ (X.deg + Y.deg) Z.deg * (1 * 1) =
        1 * (1 * χ Y.deg Z.deg * (1 * (χ X.deg Z.deg * 1 * (1 * 1 * 1 * 1))))
      simp [h₁]
    · intro X Y Z
      refine hom_ext ?_
      change χ X.deg (Y.deg + Z.deg) * (1 * 1) =
        1 * (χ X.deg Y.deg * 1 * (1 * (1 * χ X.deg Z.deg * (1 * (1 * 1) * 1))))
      simp [h₂]
    · intro X
      refine hom_ext ?_
      change χ 0 X.deg * (1 * 1 * 1) = 1 * 1
      simp [h₃]
    · intro X
      refine hom_ext ?_
      change χ X.deg 0 * (1 * 1 * 1) = 1 * 1
      simp [h₄]

/-- The values of an R-matrix of scalars are invertible, the opposite degree giving the inverse. -/
theorem isUnit_of_isRMatrix (χ : ℤ → ℤ → ℤ) (H : (identity (Degree true)).IsRMatrix (scalarR χ))
    (g h : ℤ) : IsUnit (χ g h) := by
  obtain ⟨h₁, -, h₃, -⟩ := (scalarR_isRMatrix_iff χ).1 H
  exact IsUnit.of_mul_eq_one (χ (-g) h) (by rw [← h₁, neg_add_cancel, h₃])

/-- The sign `(-1) ^ (g h)` is an R-matrix: that of super degrees. -/
theorem sign_isRMatrix : (identity (Degree true)).IsRMatrix (scalarR sign) := by
  rw [scalarR_isRMatrix_iff]
  refine ⟨fun g h l => ?_, fun g h l => ?_, fun g => ?_, fun g => ?_⟩
  · rw [sign, sign, sign, add_mul, Int.negOnePow_add, Units.val_mul, mul_comm]
  · simp [sign, mul_add, Int.negOnePow_add]
  · simp [sign]
  · simp [sign]

/-- An invertible family multiplicative only in the second argument is not an R-matrix. -/
theorem not_isRMatrix_left :
    ¬ (identity (Degree true)).IsRMatrix (scalarR signLeft) := by
  rw [scalarR_isRMatrix_iff]
  exact fun h => absurd (h.1 1 1 1) (by simp [signLeft])

/-- An invertible family multiplicative only in the first argument is not an R-matrix. -/
theorem not_isRMatrix_right :
    ¬ (identity (Degree true)).IsRMatrix (scalarR fun g h => signLeft h g) := by
  rw [scalarR_isRMatrix_iff]
  exact fun h => absurd (h.2.1 1 1 1) (by simp [signLeft])

/-- The family `1` at `h = 0` and `0` elsewhere violates the unit law on the left. -/
theorem not_isRMatrix_unit_left :
    ¬ (identity (Degree true)).IsRMatrix (scalarR fun _ h => if h = 0 then 1 else 0) := by
  rw [scalarR_isRMatrix_iff]
  exact fun h => absurd (h.2.2.1 1) (by decide)

/-- The family `1` at `g = 0` and `0` elsewhere violates the unit law on the right. -/
theorem not_isRMatrix_unit_right :
    ¬ (identity (Degree true)).IsRMatrix (scalarR fun g _ => if g = 0 then 1 else 0) := by
  rw [scalarR_isRMatrix_iff]
  exact fun h => absurd (h.2.2.2 1) (by decide)

/-- When all degrees are joined by morphisms the sign is no longer natural, so it is not an
R-matrix. -/
theorem not_isRMatrix_natural :
    ¬ (identity (Degree false)).IsRMatrix (scalarR sign) := fun H => by
  have := congrArg Mor.scalar (H.natural (X := ⟨0⟩) (X' := ⟨1⟩) (Y := ⟨1⟩) (Y' := ⟨1⟩)
    ⟨1, nofun⟩ ⟨1, nofun⟩)
  change (1 : ℤ) * 1 * sign 1 1 = sign 0 1 * (1 * 1) at this
  simp [sign] at this

end Degree

end Degree

section GroupDual

namespace RelMonoid

variable (G : Type) [Group G]

open Functor.OplaxMonoidal (δ)

/-- The functions on a group form a Hopf monad on sets and relations. -/
instance groupDual_isHopfMonad : (groupDual G).monad.IsHopfMonad where
  unit_δ := (groupDual G).unit_δ_of fun a b =>
    ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨a * b, trivial, rfl⟩⟩
  unit_counit := (groupDual G).unit_counit_of ⟨1, trivial, rfl⟩
  mul_δ := (groupDual G).mul_δ_of fun m n a b =>
    ⟨fun ⟨e, ⟨h₁, h₂⟩, h₃⟩ => ⟨a, b, a, b, h₃.trans h₂, (h₃.trans h₂).trans h₁,
        ⟨rfl, rfl⟩, rfl, rfl⟩,
      fun ⟨a₁, b₁, a₂, b₂, hm, hn, ⟨ha, ha'⟩, hb, hb'⟩ => by
        subst ha ha' hb hb'; exact ⟨m, ⟨hm.symm.trans hn, rfl⟩, hm⟩⟩
  mul_counit := (groupDual G).mul_counit_of fun m n => by simp; aesop
  isIso_leftFusion := groupDual_isIso_split_join G
  isIso_rightFusion := groupDual_isIso_join_split G

/-- The exchange with all units is an R-matrix exactly when the group is commutative: only the
compatibility with the comultiplication sees the order of the product. -/
theorem swapUnits_isRMatrix_iff :
    (groupDual G).monad.IsRMatrix (swapUnits G) ↔ ∀ a b : G, a * b = b * a :=
  ⟨fun h => (swapUnits_comm_δ_iff G).1 h.comm_δ, fun h =>
    ⟨fun f g => swapUnits_natural G f g, (swapUnits_comm_δ_iff G).2 h, swapUnits_tensor_left G,
      swapUnits_tensor_right G, swapUnits_unit_left G, swapUnits_unit_right G⟩⟩

/-- For the permutations of three letters the exchange is not an R-matrix. -/
theorem not_isRMatrix_perm : ¬ (groupDual (Equiv.Perm (Fin 3))).monad.IsRMatrix
    (swapUnits (Equiv.Perm (Fin 3))) := by
  rw [swapUnits_isRMatrix_iff]
  exact fun h => absurd (h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

end RelMonoid

end GroupDual

section Relations

namespace RelObj

/-- `ℤˣ × -` on sets and relations is a bimonad. -/
instance units_isBimonad : unitsMonad.IsBimonad where
  unit_δ X Y := by
    change unitsUnit (X ⊗ Y) ≫ copyUnits X Y = unitsUnit X ⊗ₘ unitsUnit Y
    refine hom_ext (forall_tensor.2 fun x y => forall_tensor.2 <| forall_units.2 fun m x' =>
      forall_units.2 fun n y' => ?_)
    simp [comp_rel, exists_tensor, unitsUnit_rel, copyUnits_rel, tensorHom_rel]
    <;> erw [Prod.mk.injEq] <;> grind
  unit_counit := by
    change unitsUnit (𝟙_ RelObj) ≫ forgetUnits = 𝟙 _
    refine hom_ext fun u v => ?_
    simp [comp_rel, unitsUnit_rel, forgetUnits_rel, id_rel]
    exact PUnit.ext _ _
  mul_δ X Y := by
    change unitsMul (X ⊗ Y) ≫ copyUnits X Y = unitsMap (copyUnits X Y) ≫
      copyUnits (units X) (units Y) ≫ (unitsMul X ⊗ₘ unitsMul Y)
    refine hom_ext (forall_units.2 fun m => forall_units.2 fun a => forall_tensor.2 fun x y =>
      forall_tensor.2 <| forall_units.2 fun n x' => forall_units.2 fun n' y' => ?_)
    simp [comp_rel, exists_tensor, unitsMul_rel, unitsMap_rel, copyUnits_rel,
      tensorHom_rel]
    <;> grind
  mul_counit := by
    change unitsMul (𝟙_ RelObj) ≫ forgetUnits = unitsMap forgetUnits ≫ forgetUnits
    refine hom_ext (forall_units.2 fun m => forall_units.2 fun a u v => ?_)
    simp [comp_rel, exists_unit, unitsMul_rel, unitsMap_rel, forgetUnits_rel]

/-- The inverse of a group gives a left antipode of the monad `ℤˣ × -`. -/
theorem exists_leftAntipode_inverse :
    ∃ s : unitsMonad.LeftAntipode, ∀ X, s.app X = inverseFamily X := by
  refine ⟨⟨inverseFamily, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro X
    change unitsMap ((rightAdjointMate (unitsUnit X) : units X ⟶ X) ▷ X ≫ ε_ X X) ≫ forgetUnits =
      copyUnits (units X) X ≫ (unitsMap (rightAdjointMate (unitsMul X) :
        units X ⟶ units (units X)) ≫ inverseFamily (units X)) ▷ units X ≫ ε_ (units X) (units X)
    refine hom_ext (forall_units.2 fun m => forall_tensor.2 <| forall_units.2 fun b x x' u => ?_)
    simp [comp_rel, exists_tensor, exists_unit, unitsUnit_rel, unitsMul_rel,
      unitsMap_rel, copyUnits_rel, forgetUnits_rel, inverseFamily_rel, whiskerRight_rel,
      rightAdjointMate_rel, evaluation_rel]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨(m⁻¹, (m, x')), ⟨inv_mul_cancel m, rfl⟩, rfl, mul_inv_cancel m⟩
    · rintro ⟨⟨k, k', z⟩, ⟨rfl, h⟩, h', h''⟩
      obtain ⟨rfl, rfl⟩ : k' = m ∧ z = x' := Prod.ext_iff.1 h'
      exact ⟨by rw [mul_comm]; exact h'', h⟩
  · intro X
    change forgetUnits ≫ η_ X X ≫ unitsUnit X ▷ X =
      unitsMap (η_ (units X) (units X)) ≫ copyUnits (units X) (units X) ≫
        (unitsMul X ⊗ₘ inverseFamily X)
    refine hom_ext (forall_units.2 fun m u => forall_tensor.2 <| forall_units.2 fun c y x => ?_)
    simp [comp_rel, exists_tensor, exists_unit, unitsUnit_rel, unitsMul_rel,
      unitsMap_rel, copyUnits_rel, forgetUnits_rel, inverseFamily_rel, whiskerRight_rel,
      tensorHom_rel, coevaluation_rel]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, m⁻¹, by simp, by simp⟩
    · rintro ⟨rfl, k, h, h'⟩
      simp_all
  · intro X Y f
    change unitsMap (rightAdjointMate (unitsMap f) : units Y ⟶ units X) ≫ inverseFamily X =
      inverseFamily Y ≫ rightAdjointMate f
    refine hom_ext (forall_units.2 fun m => forall_units.2 fun a y x => ?_)
    simp [comp_rel, unitsMap_rel, rightAdjointMate_rel, inverseFamily_rel]
    constructor
    · rintro ⟨b, ⟨rfl, h⟩, rfl, h'⟩
      exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨(a, x), ⟨rfl, h⟩, rfl, h'⟩

/-- The inverse of a group gives a right antipode of the monad `ℤˣ × -`. -/
theorem exists_rightAntipode_inverse :
    ∃ s : unitsMonad.RightAntipode, ∀ X, s.app X = inverseFamily X := by
  refine ⟨⟨inverseFamily, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro X
    change unitsMap (X ◁ (leftAdjointMate (unitsUnit X) : units X ⟶ X) ≫ ε_ X X) ≫ forgetUnits =
      copyUnits X (units X) ≫ units X ◁ (unitsMap (leftAdjointMate (unitsMul X) :
        units X ⟶ units (units X)) ≫ inverseFamily (units X)) ≫ ε_ (units X) (units X)
    refine hom_ext (forall_units.2 fun m => forall_tensor.2 fun x' => forall_units.2 fun b x u => ?_)
    simp [comp_rel, exists_tensor, exists_unit, unitsUnit_rel, unitsMul_rel,
      unitsMap_rel, copyUnits_rel, forgetUnits_rel, inverseFamily_rel, whiskerLeft_rel,
      leftAdjointMate_rel, evaluation_rel]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨(m⁻¹, (m, x')), ⟨inv_mul_cancel m, rfl⟩, rfl, mul_inv_cancel m⟩
    · rintro ⟨⟨k, k', z⟩, ⟨rfl, h⟩, h', h''⟩
      obtain ⟨rfl, rfl⟩ : k' = m ∧ z = x' := Prod.ext_iff.1 h'
      exact ⟨by rw [mul_comm]; exact h'', h⟩
  · intro X
    change forgetUnits ≫ η_ X X ≫ X ◁ unitsUnit X =
      unitsMap (η_ (units X) (units X)) ≫ copyUnits (units X) (units X) ≫
        (inverseFamily X ⊗ₘ unitsMul X)
    refine hom_ext (forall_units.2 fun m u => forall_tensor.2 fun x => forall_units.2 fun c y => ?_)
    simp [comp_rel, exists_tensor, exists_unit, unitsUnit_rel, unitsMul_rel,
      unitsMap_rel, copyUnits_rel, forgetUnits_rel, inverseFamily_rel, whiskerLeft_rel,
      tensorHom_rel, coevaluation_rel]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, m⁻¹, by simp, by simp⟩
    · rintro ⟨rfl, k, h, h'⟩
      simp_all
  · intro X Y f
    change unitsMap (leftAdjointMate (unitsMap f) : units Y ⟶ units X) ≫ inverseFamily X =
      inverseFamily Y ≫ leftAdjointMate f
    refine hom_ext (forall_units.2 fun m => forall_units.2 fun a y x => ?_)
    simp [comp_rel, unitsMap_rel, leftAdjointMate_rel, inverseFamily_rel]
    constructor
    · rintro ⟨b, ⟨rfl, h⟩, rfl, h'⟩
      exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨(a, x), ⟨rfl, h⟩, rfl, h'⟩

/-- At the unit set and the pairs `(0, 0)`, `(1, 1)` the natural family `halfFamily` fails the
evaluation law, so it is not a left antipode; it satisfies the other two laws. -/
theorem not_exists_leftAntipode_half :
    ¬ ∃ s : pairMonad.LeftAntipode, ∀ X, s.app X = halfFamily X := by
  rintro ⟨s, hs⟩
  have h₀ := s.evaluation (𝟙_ RelObj)
  rw [hs] at h₀
  have h : pairsMap ((rightAdjointMate (pairsUnit (𝟙_ RelObj)) : pairs (𝟙_ RelObj) ⟶ 𝟙_ RelObj) ▷
        𝟙_ RelObj ≫ ε_ (𝟙_ RelObj) (𝟙_ RelObj)) ≫ pairsForget =
      pairsCopy (pairs (𝟙_ RelObj)) (𝟙_ RelObj) ≫
        (pairsMap (rightAdjointMate (pairsMul (𝟙_ RelObj)) :
            pairs (𝟙_ RelObj) ⟶ pairs (pairs (𝟙_ RelObj))) ≫ halfFamily (pairs (𝟙_ RelObj))) ▷
          pairs (𝟙_ RelObj) ≫ ε_ (pairs (𝟙_ RelObj)) (pairs (𝟙_ RelObj)) := h₀
  have := (congrArg (fun r => r.rel ((0, 0), (((1, 1), PUnit.unit), PUnit.unit)) PUnit.unit) h).mp
  clear h h₀
  simp [comp_rel, exists_tensor, exists_unit, pairsMap_rel,
    pairsMul_rel, pairsCopy_rel, pairsForget_rel, halfFamily_rel,
    whiskerRight_rel, rightAdjointMate_rel, evaluation_rel] at this
  obtain ⟨a, b, a', b', hc, y, hy, hy', hy''⟩ := this ((1, 1), PUnit.unit) rfl PUnit.unit
    ((rightAdjointMate_rel (pairsUnit (𝟙_ RelObj)) _ _).2 ⟨rfl, rfl⟩) PUnit.unit rfl
  have h₁ := congrArg (fun p => p.1.1) hy'
  have h₂ := congrArg (fun p => p.1.2) hy'
  have h₃ := congrArg (fun p : ℤ × ℤ => p.1) hy''
  have h₄ := congrArg (fun p : ℤ × ℤ => p.2) hy''
  simp only [src, tgt] at hc h₁ h₂ h₃ h₄
  omega

/-- The same for the right antipode and the exchanged comultiplication. -/
theorem not_exists_rightAntipode_half :
    ¬ ∃ s : pairMonadRev.RightAntipode, ∀ X, s.app X = halfFamily X := by
  rintro ⟨s, hs⟩
  have h₀ := s.evaluation (𝟙_ RelObj)
  rw [hs] at h₀
  have h : pairsMap (𝟙_ RelObj ◁
        (leftAdjointMate (pairsUnit (𝟙_ RelObj)) : pairs (𝟙_ RelObj) ⟶ 𝟙_ RelObj) ≫
          ε_ (𝟙_ RelObj) (𝟙_ RelObj)) ≫ pairsForget =
      pairsCopyRev (𝟙_ RelObj) (pairs (𝟙_ RelObj)) ≫
        pairs (𝟙_ RelObj) ◁ (pairsMap (leftAdjointMate (pairsMul (𝟙_ RelObj)) :
            pairs (𝟙_ RelObj) ⟶ pairs (pairs (𝟙_ RelObj))) ≫ halfFamily (pairs (𝟙_ RelObj))) ≫
          ε_ (pairs (𝟙_ RelObj)) (pairs (𝟙_ RelObj)) := h₀
  have := (congrArg (fun r => r.rel ((0, 0), (PUnit.unit, ((1, 1), PUnit.unit))) PUnit.unit) h).mp
  clear h h₀
  simp [comp_rel, exists_tensor,
    exists_unit, pairsMap_rel, pairsMul_rel, pairsCopyRev_rel, pairsForget_rel,
    halfFamily_rel, whiskerLeft_rel, leftAdjointMate_rel, evaluation_rel] at this
  obtain ⟨a, b, a', b', hc, y, hy, hy', hy''⟩ := this ((1, 1), PUnit.unit) rfl PUnit.unit
    ((leftAdjointMate_rel (pairsUnit (𝟙_ RelObj)) _ _).2 ⟨rfl, rfl⟩) rfl
  have h₁ := congrArg (fun p => p.1.1) hy'
  have h₂ := congrArg (fun p => p.1.2) hy'
  have h₃ := congrArg (fun p : ℤ × ℤ => p.1) hy''
  have h₄ := congrArg (fun p : ℤ × ℤ => p.2) hy''
  simp only [src, tgt] at hc h₁ h₂ h₃ h₄
  omega

/-- With the flipped comultiplication the evaluation law alone holds of `flipFamily`, and the
coevaluation law fails at the unit set, so it is not a left antipode. -/
theorem not_exists_leftAntipode_flip :
    ¬ ∃ s : pairMonadFlip.LeftAntipode, ∀ X, s.app X = flipFamily X := by
  rintro ⟨s, hs⟩
  have h₀ := s.coevaluation (𝟙_ RelObj)
  rw [hs] at h₀
  have h : pairsForget ≫ η_ (𝟙_ RelObj) (𝟙_ RelObj) ≫ pairsUnit (𝟙_ RelObj) ▷ (𝟙_ RelObj) =
      pairsMap (η_ (pairs (𝟙_ RelObj)) (pairs (𝟙_ RelObj))) ≫
        pairsCopyFlip (pairs (𝟙_ RelObj)) (pairs (𝟙_ RelObj)) ≫
          (pairsMul (𝟙_ RelObj) ⊗ₘ flipFamily (𝟙_ RelObj)) := h₀
  have := (congrArg (fun r => r.rel ((0, 0), PUnit.unit) (((1, 1), PUnit.unit), PUnit.unit)) h).mp
  clear h h₀
  simp [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsMul_rel,
    pairsMap_rel, pairsCopyFlip_rel, pairsForget_rel, flipFamily_rel,
    tensorHom_rel, coevaluation_rel, rightUnitor_hom_rel, rightUnitor_inv_rel] at this
  obtain ⟨p, q, h₁, h₂, h₃, h₄⟩ := this
  simp only [srcFlip, tgtFlip] at h₁ h₂ h₃
  omega

/-- The same for the right antipode and the exchanged comultiplication. -/
theorem not_exists_rightAntipode_flip :
    ¬ ∃ s : pairMonadFlipRev.RightAntipode, ∀ X, s.app X = flipFamily X := by
  rintro ⟨s, hs⟩
  have h₀ := s.coevaluation (𝟙_ RelObj)
  rw [hs] at h₀
  have h : pairsForget ≫ η_ (𝟙_ RelObj) (𝟙_ RelObj) ≫ (𝟙_ RelObj) ◁ pairsUnit (𝟙_ RelObj) =
      pairsMap (η_ (pairs (𝟙_ RelObj)) (pairs (𝟙_ RelObj))) ≫
        pairsCopyFlipRev (pairs (𝟙_ RelObj)) (pairs (𝟙_ RelObj)) ≫
          (flipFamily (𝟙_ RelObj) ⊗ₘ pairsMul (𝟙_ RelObj)) := h₀
  have := (congrArg (fun r => r.rel ((0, 0), PUnit.unit) (PUnit.unit, ((1, 1), PUnit.unit))) h).mp
  clear h h₀
  simp [comp_rel, exists_tensor, exists_unit, pairsUnit_rel, pairsMul_rel,
    pairsMap_rel, pairsCopyFlipRev_rel, pairsForget_rel, flipFamily_rel,
    tensorHom_rel, coevaluation_rel, leftUnitor_hom_rel, leftUnitor_inv_rel] at this
  obtain ⟨p, q, h₁, h₂, h₃, h₄⟩ := this
  simp only [srcFlip, tgtFlip] at h₁ h₂ h₃
  omega

end RelObj

end Relations

end CategoryTheory.Monad.HopfMonadSanity
