import Canon.CategoryTheory.Monoidal.RigCategory
import Canon.Lemmas.CategoryTheory.RigCategory.VectDistrib
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Module categories over `Vect`

Let `R` be a commutative rig and let `Vect` be the category of the `R`-modules isomorphic to
some `Rᵏ`, with the direct sum `⊕` and the tensor product `⊗`; it is a symmetric rig category.
A module category over `Vect` is the categorical counterpart of a module over a rig.  It is a
category `V` with a symmetric monoidal structure `(⊕, 0)` on which `Vect` acts: there is a
functor `X, v ↦ X ⊗ v`, and the laws of a module over a rig hold up to natural isomorphisms

* `a : (X ⊗ Y) ⊗ v ≅ X ⊗ (Y ⊗ v)` and `u : R ⊗ v ≅ v`,
* `d_l : (X ⊕ Y) ⊗ v ≅ (X ⊗ v) ⊕ (Y ⊗ v)` and `n_l : 0 ⊗ v ≅ 0`,
* `d_r : X ⊗ (v ⊕ w) ≅ (X ⊗ v) ⊕ (X ⊗ w)` and `n_r : X ⊗ 0 ≅ 0`,

which are coherent: `X ↦ X ⊗ -` is a rig functor from `Vect` to the rig category of the strong
symmetric monoidal endofunctors of `(V, ⊕, 0)`, in which the sum is taken pointwise and the
product is the composition.
-/

universe v' u' u

open CategoryTheory MonoidalCategory

/-- `Vect` over a commutative rig `R` as a symmetric rig category: the product is the tensor
product, the sum is the direct sum (the coproduct), the zero object is the zero module, the
distributors are the inverses of the canonical maps `(X ⊗ Y) ⊕ (X ⊗ Z) ⟶ X ⊗ (Y ⊕ Z)` and
`(X ⊗ Z) ⊕ (Y ⊗ Z) ⟶ (X ⊕ Y) ⊗ Z`, and the annihilators are the isomorphisms of `0 ⊗ X` and
`X ⊗ 0` with the zero module. -/
noncomputable def FinFreeSemimoduleCat.symmetricRig (R : Type u) [CommSemiring R] :
    SymmetricRigCategory (FinFreeSemimoduleCat R) :=
  SymmetricRigCategory.ofIsMonoidalDistrib (FinFreeSemimoduleCat R)

namespace CategoryTheory

section

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]

/-- The constant endofunctor of a monoidal category at its unit object. -/
def Functor.constUnit : V ⥤ V := (Functor.const V).obj (𝟙_ V)

/-- The constant endofunctor at the unit object is lax monoidal: its unit constraint is the
identity of the unit object, its product constraint is the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
instance Functor.constUnit.laxMonoidal : (Functor.constUnit V).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := (λ_ (𝟙_ V)).hom
  μ_natural_left := by intros; simp [Functor.constUnit]
  μ_natural_right := by intros; simp [Functor.constUnit]
  associativity := by intros; simp [Functor.constUnit, unitors_equal]
  left_unitality := by intros; simp [Functor.constUnit]
  right_unitality := by intros; simp [Functor.constUnit, unitors_equal]

end

open Functor.LaxMonoidal Functor.OplaxMonoidal FinFreeSemimoduleCat

/-- A *module category over `Vect`* for a commutative rig `R`: a module category structure over
the symmetric rig category `Vect` of the `R`-modules isomorphic to some `Rᵏ` on a symmetric
monoidal category `V`, whose product is written `⊕` and whose unit `0`.  It consists of

* the action, a functor `act` sending `X` in `Vect` to the endofunctor `X ⊗ -` of `V`;
* for each `X` a strong symmetric monoidal structure on `X ⊗ -`, that is coherent isomorphisms
  `d_r : X ⊗ (v ⊕ w) ≅ (X ⊗ v) ⊕ (X ⊗ w)` and `n_r : X ⊗ 0 ≅ 0`, for which every `f ⊗ -` is a
  monoidal transformation;
* isomorphisms `assoc` (the `a : (X ⊗ Y) ⊗ v ≅ X ⊗ (Y ⊗ v)`), `unit` (the `u : R ⊗ v ≅ v`),
  `distrib` (the `d_l : (X ⊕ Y) ⊗ v ≅ (X ⊗ v) ⊕ (Y ⊗ v)`) and `annih` (the `n_l : 0 ⊗ v ≅ 0`),
  natural in `v`, `X`, `Y` and monoidal in `v`;

such that `X ↦ X ⊗ -` is a rig functor to the endofunctors of `V`: `assoc` and `unit` satisfy
the pentagon and the two unit conditions of a monoidal functor from `(Vect, ⊗)` to the
composition of endofunctors, `distrib` and `annih` satisfy the associativity, the two unit
conditions and the symmetry condition of a symmetric monoidal functor from `(Vect, ⊕)` to the
pointwise sum, and the two structures are compatible with the two distributors and the two
annihilators of `Vect` and of the endofunctors.

See more: baez-dolan-higher-dimensional-algebra-tqft p.29
See more: baez-dolan-higher-dimensional-algebra-tqft p.29
Convention: `Vect` is `FinFreeSemimoduleCat R` with the rig structure `symmetricRig R` (sum = direct sum); the action is curried, `act.obj X` is `X ⊗ -`; `d_r`, `n_r` are the monoidal structure `actBraided` of `act.obj X`; the laws of a rig functor to the endofunctors are written out on components. -/
structure RigModuleCategory (R : Type u) [CommSemiring R] (V : Type u') [Category.{v'} V]
    [MonoidalCategory V] [SymmetricCategory V] where
  /-- The action: `act.obj X` is the endofunctor `X ⊗ -` of `V`. -/
  act : FinFreeSemimoduleCat R ⥤ V ⥤ V
  /-- Each `X ⊗ -` is a strong symmetric monoidal functor of `(V, ⊕, 0)`; its structure
  isomorphisms are `d_r` and `n_r`. -/
  [actBraided : ∀ X : FinFreeSemimoduleCat R, (act.obj X).Braided]
  /-- Each `f ⊗ -` is a monoidal transformation: `d_r` and `n_r` are natural in `X`. -/
  [map_isMonoidal : ∀ {X Y : FinFreeSemimoduleCat R} (f : X ⟶ Y),
    NatTrans.IsMonoidal (act.map f)]
  /-- The associator `a : (X ⊗ Y) ⊗ v ≅ X ⊗ (Y ⊗ v)` of the action. -/
  assoc : ∀ X Y : FinFreeSemimoduleCat R, act.obj (X ⊗ Y) ≅ act.obj Y ⋙ act.obj X
  /-- The unitor `u : R ⊗ v ≅ v` of the action. -/
  unit : act.obj (𝟙_ (FinFreeSemimoduleCat R)) ≅ 𝟭 V
  /-- The distributor `d_l : (X ⊕ Y) ⊗ v ≅ (X ⊗ v) ⊕ (Y ⊗ v)` of the action. -/
  distrib : ∀ X Y : FinFreeSemimoduleCat R,
    act.obj ((symmetricRig R).add.tensorObj X Y) ≅ (act.obj X).prod' (act.obj Y) ⋙ tensor V
  /-- The annihilator `n_l : 0 ⊗ v ≅ 0` of the action. -/
  annih : act.obj (symmetricRig R).add.tensorUnit ≅ Functor.constUnit V
  /-- The associator is a monoidal transformation. -/
  [assoc_isMonoidal : ∀ X Y : FinFreeSemimoduleCat R, NatTrans.IsMonoidal (assoc X Y).hom]
  /-- The unitor is a monoidal transformation. -/
  [unit_isMonoidal : NatTrans.IsMonoidal unit.hom]
  /-- The distributor is a monoidal transformation to the pointwise sum of `X ⊗ -` and
  `Y ⊗ -`. -/
  [distrib_isMonoidal : ∀ X Y : FinFreeSemimoduleCat R, NatTrans.IsMonoidal (distrib X Y).hom]
  /-- The annihilator is a monoidal transformation to the constant functor at `0`. -/
  [annih_isMonoidal : NatTrans.IsMonoidal annih.hom]
  /-- The associator is natural in `X` and `Y`. -/
  assoc_naturality {X X' Y Y' : FinFreeSemimoduleCat R} (f : X ⟶ X') (g : Y ⟶ Y') (x : V) :
    (act.map (f ⊗ₘ g)).app x ≫ (assoc X' Y').hom.app x =
      (assoc X Y).hom.app x ≫ (act.obj X).map ((act.map g).app x) ≫
        (act.map f).app ((act.obj Y').obj x)
  /-- The distributor is natural in `X` and `Y`. -/
  distrib_naturality {X X' Y Y' : FinFreeSemimoduleCat R} (f : X ⟶ X') (g : Y ⟶ Y') (x : V) :
    (act.map ((symmetricRig R).add.tensorHom f g)).app x ≫ (distrib X' Y').hom.app x =
      (distrib X Y).hom.app x ≫ ((act.map f).app x ⊗ₘ (act.map g).app x)
  /-- The pentagon: the two ways from `((X ⊗ Y) ⊗ Z) ⊗ x` to `X ⊗ (Y ⊗ (Z ⊗ x))` agree. -/
  assoc_associator (X Y Z : FinFreeSemimoduleCat R) (x : V) :
    (assoc (X ⊗ Y) Z).hom.app x ≫ (assoc X Y).hom.app ((act.obj Z).obj x) =
      (act.map (α_ X Y Z).hom).app x ≫ (assoc X (Y ⊗ Z)).hom.app x ≫
        (act.obj X).map ((assoc Y Z).hom.app x)
  /-- The associator on `(R ⊗ X) ⊗ x` is the unitor of `X ⊗ x`. -/
  assoc_leftUnitor (X : FinFreeSemimoduleCat R) (x : V) :
    (assoc (𝟙_ (FinFreeSemimoduleCat R)) X).hom.app x ≫ unit.hom.app ((act.obj X).obj x) =
      (act.map (λ_ X).hom).app x
  /-- The associator on `(X ⊗ R) ⊗ x` is `X ⊗ -` applied to the unitor of `x`. -/
  assoc_rightUnitor (X : FinFreeSemimoduleCat R) (x : V) :
    (assoc X (𝟙_ (FinFreeSemimoduleCat R))).hom.app x ≫ (act.obj X).map (unit.hom.app x) =
      (act.map (ρ_ X).hom).app x
  /-- The distributor and the additive associators: the two ways from `((X ⊕ Y) ⊕ Z) ⊗ x` to
  `(X ⊗ x) ⊕ ((Y ⊗ x) ⊕ (Z ⊗ x))` agree. -/
  distrib_addAssociator (X Y Z : FinFreeSemimoduleCat R) (x : V) :
    (distrib ((symmetricRig R).add.tensorObj X Y) Z).hom.app x ≫
        (distrib X Y).hom.app x ▷ (act.obj Z).obj x ≫
          (α_ ((act.obj X).obj x) ((act.obj Y).obj x) ((act.obj Z).obj x)).hom =
      (act.map ((symmetricRig R).add.associator X Y Z).hom).app x ≫
        (distrib X ((symmetricRig R).add.tensorObj Y Z)).hom.app x ≫
          (act.obj X).obj x ◁ (distrib Y Z).hom.app x
  /-- The distributor on `(0 ⊕ X) ⊗ x`, the annihilator and the additive left unitors. -/
  distrib_addLeftUnitor (X : FinFreeSemimoduleCat R) (x : V) :
    (distrib (symmetricRig R).add.tensorUnit X).hom.app x ≫
        annih.hom.app x ▷ (act.obj X).obj x ≫ (λ_ ((act.obj X).obj x)).hom =
      (act.map ((symmetricRig R).add.leftUnitor X).hom).app x
  /-- The distributor on `(X ⊕ 0) ⊗ x`, the annihilator and the additive right unitors. -/
  distrib_addRightUnitor (X : FinFreeSemimoduleCat R) (x : V) :
    (distrib X (symmetricRig R).add.tensorUnit).hom.app x ≫
        (act.obj X).obj x ◁ annih.hom.app x ≫ (ρ_ ((act.obj X).obj x)).hom =
      (act.map ((symmetricRig R).add.rightUnitor X).hom).app x
  /-- The distributor and the additive symmetries. -/
  distrib_addBraiding (X Y : FinFreeSemimoduleCat R) (x : V) :
    (distrib X Y).hom.app x ≫ (β_ ((act.obj X).obj x) ((act.obj Y).obj x)).hom =
      (act.map ((symmetricRig R).addSymm.braiding X Y).hom).app x ≫ (distrib Y X).hom.app x
  /-- Compatibility with the left distributors: the two ways from `(X ⊗ (Y ⊕ Z)) ⊗ x` to
  `(X ⊗ (Y ⊗ x)) ⊕ (X ⊗ (Z ⊗ x))` agree. -/
  assoc_distribLeft (X Y Z : FinFreeSemimoduleCat R) (x : V) :
    (act.map ((symmetricRig R).distribLeft X Y Z).hom).app x ≫
        (distrib (X ⊗ Y) (X ⊗ Z)).hom.app x ≫
          ((assoc X Y).hom.app x ⊗ₘ (assoc X Z).hom.app x) =
      (assoc X ((symmetricRig R).add.tensorObj Y Z)).hom.app x ≫
        (act.obj X).map ((distrib Y Z).hom.app x) ≫
          δ (act.obj X) ((act.obj Y).obj x) ((act.obj Z).obj x)
  /-- Compatibility with the right distributors: the two ways from `((X ⊕ Y) ⊗ Z) ⊗ x` to
  `(X ⊗ (Z ⊗ x)) ⊕ (Y ⊗ (Z ⊗ x))` agree. -/
  assoc_distribRight (X Y Z : FinFreeSemimoduleCat R) (x : V) :
    (act.map ((symmetricRig R).distribRight X Y Z).hom).app x ≫
        (distrib (X ⊗ Z) (Y ⊗ Z)).hom.app x ≫
          ((assoc X Z).hom.app x ⊗ₘ (assoc Y Z).hom.app x) =
      (assoc ((symmetricRig R).add.tensorObj X Y) Z).hom.app x ≫
        (distrib X Y).hom.app ((act.obj Z).obj x)
  /-- Compatibility with the left annihilators: the two ways from `(0 ⊗ X) ⊗ x` to `0`
  agree. -/
  assoc_annihLeft (X : FinFreeSemimoduleCat R) (x : V) :
    (act.map ((symmetricRig R).annihLeft X).hom).app x ≫ annih.hom.app x =
      (assoc (symmetricRig R).add.tensorUnit X).hom.app x ≫
        annih.hom.app ((act.obj X).obj x)
  /-- Compatibility with the right annihilators: the two ways from `(X ⊗ 0) ⊗ x` to `0`
  agree. -/
  assoc_annihRight (X : FinFreeSemimoduleCat R) (x : V) :
    (act.map ((symmetricRig R).annihRight X).hom).app x ≫ annih.hom.app x =
      (assoc X (symmetricRig R).add.tensorUnit).hom.app x ≫
        (act.obj X).map (annih.hom.app x) ≫ η (act.obj X)

namespace RigModuleCategory

variable {R : Type u} [CommSemiring R] {V : Type u'} [Category.{v'} V] [MonoidalCategory V]
  [SymmetricCategory V] (m : RigModuleCategory R V)

/-- In a module category over `Vect` each `X ⊗ -` is a strong symmetric monoidal functor. -/
instance instBraidedAct (X : FinFreeSemimoduleCat R) : (m.act.obj X).Braided := m.actBraided X

/-- In a module category over `Vect` each `f ⊗ -` is a monoidal transformation. -/
instance instIsMonoidalActMap {X Y : FinFreeSemimoduleCat R} (f : X ⟶ Y) :
    NatTrans.IsMonoidal (m.act.map f) :=
  m.map_isMonoidal f

/-- The associator of a module category over `Vect` is a monoidal transformation. -/
instance instIsMonoidalAssoc (X Y : FinFreeSemimoduleCat R) :
    NatTrans.IsMonoidal (m.assoc X Y).hom :=
  m.assoc_isMonoidal X Y

/-- The unitor of a module category over `Vect` is a monoidal transformation. -/
instance instIsMonoidalUnit : NatTrans.IsMonoidal m.unit.hom := m.unit_isMonoidal

/-- The distributor of a module category over `Vect` is a monoidal transformation. -/
instance instIsMonoidalDistrib (X Y : FinFreeSemimoduleCat R) :
    NatTrans.IsMonoidal (m.distrib X Y).hom :=
  m.distrib_isMonoidal X Y

/-- The annihilator of a module category over `Vect` is a monoidal transformation. -/
instance instIsMonoidalAnnih : NatTrans.IsMonoidal m.annih.hom := m.annih_isMonoidal

end RigModuleCategory

end CategoryTheory
