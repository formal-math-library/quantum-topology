/-
Tests for pseudomonoids and balanced pseudomonoids: in the cartesian symmetric monoidal
bicategory of categories, where the pseudomonoids are the monoidal categories and the balanced
pseudomonoids are the braided monoidal categories with a twist, and in the double delooping of
`ℤ/2` with its two symmetric monoidal structures.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.SanityDeloopTwo
import Canon.Lemmas.Bicategory.CatBalanced
import Canon.Lemmas.Bicategory.GradedBalanced
import Canon.Lemmas.TensorCat.PointedBalance
import Canon.Lemmas.Bicategory.Semion
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.SingleObj

namespace CategoryTheory.Bicategory.PseudomonoidSanity

open CategoryTheory Bicategory BraidedHomomorphismAxiomsSanity SymmetricHomomorphismSanity

/-- The only 1-cell of `Deloop`, as a multiplication on its object. -/
abbrev mulDeloop : tensorAssociatorDeloop.tensorObj pt pt ⟶ pt := SingleObj.star _

/-- The only 1-cell of `Deloop`, as a unit of its object. -/
abbrev oneDeloop : tensorUnitDeloop.unit ⟶ pt := SingleObj.star _

/-- Over the pentagonator `π = swap` the pentagon equation holds exactly for the associator
`α = swap`: one side of the equation has three copies of `α` and the pentagonator, the other
has two copies of `α`. -/
theorem pentagonLaw_swap_iff (a : Equiv.Perm Bool) :
    Pseudomonoid.PentagonLaw pentagonatorSwap mulDeloop (isoOf a) ↔ a = sw := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
    clear h
    revert h'
    revert a
    decide +kernel
  · rintro rfl
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel

/-- Over the pentagonator `π = 1` the pentagon equation holds exactly for the associator
`α = 1`. -/
theorem pentagonLaw_one_iff (a : Equiv.Perm Bool) :
    Pseudomonoid.PentagonLaw pentagonatorOne mulDeloop (isoOf a) ↔ a = 1 := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
    clear h
    revert h'
    revert a
    decide +kernel
  · rintro rfl
    refine Equiv.ext fun b => ?_
    revert b
    decide +kernel

/-- The triangle equation over the middle 2-unitor `μ = 1` says that the right unitor is the
product of the associator and the left unitor: each of `α`, `λ`, `ρ` occurs once. -/
theorem triangleLaw_iff (a x y : Equiv.Perm Bool) :
    Pseudomonoid.TriangleLaw twoUnitorsSwap mulDeloop oneDeloop (isoOf a) (isoOf x) (isoOf y) ↔
      y = a * x := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
    clear h
    revert h'
    revert a x y
    decide +kernel
  · rintro rfl
    refine Equiv.ext fun b => ?_
    revert a x b
    decide +kernel

/-- A pseudomonoid in `Deloop` with `π = swap`: the object with `α = swap`, `λ = 1`,
`ρ = swap`. Its associator is not an identity cell. -/
def pseudomonoidSwap : Pseudomonoid monoidalSwap where
  carrier := pt
  mul := mulDeloop
  one := oneDeloop
  assoc := isoOf sw
  leftUnit := isoOf 1
  rightUnit := isoOf sw
  pentagon := (pentagonLaw_swap_iff sw).2 rfl
  triangle := (triangleLaw_iff sw 1 sw).2 (by decide)

/-- A second pseudomonoid on the same object and multiplication, with the other pair of
unitors: `λ = swap`, `ρ = 1`. The unitors are data, not determined by the associator. -/
def pseudomonoidSwap' : Pseudomonoid monoidalSwap where
  carrier := pt
  mul := mulDeloop
  one := oneDeloop
  assoc := isoOf sw
  leftUnit := isoOf sw
  rightUnit := isoOf 1
  pentagon := (pentagonLaw_swap_iff sw).2 rfl
  triangle := (triangleLaw_iff sw sw 1).2 (by decide)

/-- The two pseudomonoids differ in their left unitors. -/
theorem pseudomonoidSwap_leftUnit_ne :
    (show Equiv.Perm Bool from pseudomonoidSwap.leftUnit.hom) ≠
      (show Equiv.Perm Bool from pseudomonoidSwap'.leftUnit.hom) := by
  decide

/-- An invertible 2-cell of `Deloop` is determined by its value. -/
theorem iso_eq_isoOf {a b : Deloop} {x y : a ⟶ b} (e : x ≅ y) :
    e = isoOf (show Equiv.Perm Bool from e.hom) :=
  Iso.ext rfl

/-- Every pseudomonoid of `Deloop` with `π = swap` has associator `swap`: the pentagon equation
is imposed and sees the pentagonator. -/
theorem assoc_eq_swap (P : Pseudomonoid monoidalSwap) :
    (show Equiv.Perm Bool from P.assoc.hom) = sw := by
  have h : Pseudomonoid.PentagonLaw pentagonatorSwap mulDeloop P.assoc := P.pentagon
  rw [iso_eq_isoOf P.assoc] at h
  exact (pentagonLaw_swap_iff _).1 h

/-- No pseudomonoid of `Deloop` with `π = swap` has an identity associator, although the
identity cells satisfy the triangle equation. -/
theorem not_assoc_eq_one (P : Pseudomonoid monoidalSwap) :
    (show Equiv.Perm Bool from P.assoc.hom) ≠ 1 := by
  rw [assoc_eq_swap P]
  decide

/-- In every pseudomonoid of `Deloop` with `π = swap` the right unitor is the left unitor
times `swap`: the triangle equation is imposed and ties the unitors by the associator. -/
theorem rightUnit_eq (P : Pseudomonoid monoidalSwap) :
    (show Equiv.Perm Bool from P.rightUnit.hom) =
      sw * (show Equiv.Perm Bool from P.leftUnit.hom) := by
  have h : Pseudomonoid.TriangleLaw twoUnitorsSwap mulDeloop oneDeloop P.assoc P.leftUnit
      P.rightUnit := P.triangle
  rw [iso_eq_isoOf P.assoc, iso_eq_isoOf P.leftUnit, iso_eq_isoOf P.rightUnit] at h
  have h' := (triangleLaw_iff _ _ _).1 h
  rw [assoc_eq_swap P] at h'
  exact h'

/-- Over the identity hexagonators the hexagon equation for one factor past two says that the
braiding cell is the associator cell: one side has two copies of `α` and one of the braiding,
the other one copy of `α` and two of the braiding. -/
theorem hexagonLaw_iff (a c : Equiv.Perm Bool) :
    BalancedPseudomonoid.HexagonLaw hexagonatorsDeloop mulDeloop (isoOf a) (isoOf c) ↔ c = a := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
    clear h
    revert h'
    revert a c
    decide +kernel
  · rintro rfl
    refine Equiv.ext fun b => ?_
    revert c b
    decide +kernel

/-- Over the identity hexagonators the hexagon equation for two factors past one says the
same. -/
theorem hexagonLaw'_iff (a c : Equiv.Perm Bool) :
    BalancedPseudomonoid.HexagonLaw' hexagonatorsDeloop mulDeloop (isoOf a) (isoOf c) ↔ c = a := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
    clear h
    revert h'
    revert a c
    decide +kernel
  · rintro rfl
    refine Equiv.ext fun b => ?_
    revert c b
    decide +kernel

/-- In `Deloop` the double braiding of a braiding cell `c` is `c² = 1`. -/
theorem doubleBraid_eq_one (c : Equiv.Perm Bool) :
    (show Equiv.Perm Bool from
      (BalancedPseudomonoid.doubleBraid syllepsisDeloop mulDeloop (isoOf c)).hom) = 1 := by
  refine Equiv.ext fun b => ?_
  revert c b
  decide +kernel

/-- In `Deloop` the balance equation says that the twist is the identity: the twist occurs
once on one side and twice, as `θ ⊗ θ`, on the other, next to the double braiding `c² = 1`. -/
theorem balanceLaw_iff (c t : Equiv.Perm Bool) :
    BalancedPseudomonoid.BalanceLaw syllepsisDeloop mulDeloop (isoOf c) (isoOf t) ↔ t = 1 := by
  constructor
  · intro h
    have h' := congrArg (fun x => (show Equiv.Perm Bool from x) false) h
    clear h
    revert h'
    revert c t
    decide +kernel
  · rintro rfl
    refine Equiv.ext fun b => ?_
    revert c b
    decide +kernel

/-- A balanced pseudomonoid in `Deloop` with `π = swap`: the pseudomonoid `pseudomonoidSwap`
with braiding cell `swap` and identity twist. Its braiding is not an identity cell. -/
def balancedSwap : BalancedPseudomonoid deloopSwap where
  toPseudomonoid := pseudomonoidSwap
  braid := isoOf sw
  twist := isoOf 1
  hexagon := (hexagonLaw_iff sw sw).2 rfl
  hexagon' := (hexagonLaw'_iff sw sw).2 rfl
  balance := (balanceLaw_iff sw 1).2 rfl
  twist_one := rfl

/-- In a balanced pseudomonoid of `Deloop` with `π = swap` the braiding cell is `swap`: the
hexagon equation is imposed and ties the braiding to the associator. -/
theorem braid_eq_swap (P : BalancedPseudomonoid deloopSwap) :
    (show Equiv.Perm Bool from P.braid.hom) = sw := by
  have h : BalancedPseudomonoid.HexagonLaw hexagonatorsDeloop mulDeloop P.assoc P.braid :=
    P.hexagon
  rw [iso_eq_isoOf P.assoc, iso_eq_isoOf P.braid] at h
  exact ((hexagonLaw_iff _ _).1 h).trans (assoc_eq_swap P.toPseudomonoid)

/-- In a balanced pseudomonoid of `Deloop` the twist is the identity cell. -/
theorem twist_eq_one (P : BalancedPseudomonoid deloopSwap) :
    (show Equiv.Perm Bool from P.twist.hom) = 1 := by
  have h : BalancedPseudomonoid.BalanceLaw syllepsisDeloop mulDeloop P.braid P.twist :=
    P.balance
  rw [iso_eq_isoOf P.braid, iso_eq_isoOf P.twist] at h
  exact (balanceLaw_iff _ _).1 h

/-! ### Pseudomonoids in the bicategory of categories -/

section Cat

universe v u

open CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

variable {V : Type u} [Category.{v} V]

/-- In the cartesian monoidal bicategory of categories the pentagon equation of pseudomonoids,
for a functor `T : V × V ⥤ V` and a natural isomorphism `a` with components
`T (T (x, y), z) ≅ T (x, T (y, z))`, is Mac Lane's pentagon for the components: the composite of
`T (a, 1)`, `a` and `T (1, a)` is the composite of two components of `a`, in this order. -/
theorem pentagonLaw_cat_iff (T : V × V ⥤ V)
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T) :
    Pseudomonoid.PentagonLaw (A := Cat.of V) CatCartesian.pentagonator T.toCatHom
        (assocCell T a) ↔
      ∀ w x y z : V,
        T.map (a.hom.app ((w, x), y) ×ₘ 𝟙 z) ≫ a.hom.app ((w, T.obj (x, y)), z) ≫
            T.map (𝟙 w ×ₘ a.hom.app ((x, y), z)) =
          a.hom.app ((T.obj (w, x), y), z) ≫ a.hom.app ((w, x), T.obj (y, z)) :=
  CatCartesian.pentagonLaw_iff T a

/-- In the cartesian monoidal bicategory of categories the triangle equation of pseudomonoids,
for a functor `T : V × V ⥤ V`, a unit functor `u` from the terminal category and natural
isomorphisms `a`, `l`, `r`, is the triangle of a monoidal category for the components: `a` at
`(x, u, y)` followed by `T (1, l)` is `T (r, 1)`. -/
theorem triangleLaw_cat_iff (T : V × V ⥤ V) (u : Cat.chosenTerminal.{v, u} ⥤ V)
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T)
    (l : u.prod (𝟭 V) ⋙ T ≅ CategoryTheory.Prod.snd _ V)
    (r : (𝟭 V).prod u ⋙ T ≅ CategoryTheory.Prod.fst V _) :
    Pseudomonoid.TriangleLaw (A := Cat.of V) CatCartesian.twoUnitors T.toCatHom u.toCatHom
        (assocCell T a) (leftUnitCell T u l) (rightUnitCell T u r) ↔
      ∀ x y : V,
        a.hom.app ((x, u.obj unitPoint), y) ≫ T.map (𝟙 x ×ₘ l.hom.app (unitPoint, y)) =
          T.map (r.hom.app (x, unitPoint) ×ₘ 𝟙 y) :=
  CatCartesian.triangleLaw_iff T u a l r

/-- Every pseudomonoid in the bicategory of categories satisfies Mac Lane's pentagon: its
multiplication functor and the components of its associator are those of a monoidal
category. -/
theorem pentagon_of_pseudomonoid (P : Pseudomonoid monoidalBicategory.{v, u})
    (w x y z : P.carrier) :
    P.mul.toFunctor.map (P.assoc.hom.toNatTrans.app ((w, x), y) ×ₘ 𝟙 z) ≫
        P.assoc.hom.toNatTrans.app ((w, P.mul.toFunctor.obj (x, y)), z) ≫
        P.mul.toFunctor.map (𝟙 w ×ₘ P.assoc.hom.toNatTrans.app ((x, y), z)) =
      P.assoc.hom.toNatTrans.app ((P.mul.toFunctor.obj (w, x), y), z) ≫
        P.assoc.hom.toNatTrans.app ((w, x), P.mul.toFunctor.obj (y, z)) :=
  (CatCartesian.pentagonLaw_iff P.mul.toFunctor (Cat.Hom.toNatIso P.assoc)).1 P.pentagon w x y z

/-- Every pseudomonoid in the bicategory of categories satisfies the triangle equation of a
monoidal category, for its unit object, the value of its unit functor. -/
theorem triangle_of_pseudomonoid (P : Pseudomonoid monoidalBicategory.{v, u})
    (x y : P.carrier) :
    P.assoc.hom.toNatTrans.app ((x, P.one.toFunctor.obj unitPoint), y) ≫
        P.mul.toFunctor.map (𝟙 x ×ₘ P.leftUnit.hom.toNatTrans.app (unitPoint, y)) =
      P.mul.toFunctor.map (P.rightUnit.hom.toNatTrans.app (x, unitPoint) ×ₘ 𝟙 y) :=
  (CatCartesian.triangleLaw_iff P.mul.toFunctor P.one.toFunctor (Cat.Hom.toNatIso P.assoc)
    (Cat.Hom.toNatIso P.leftUnit) (Cat.Hom.toNatIso P.rightUnit)).1 P.triangle x y

section Monoidal

variable (V) [MonoidalCategory V]

/-- The pseudomonoid of a monoidal category `V` has the category `V` as its object. -/
theorem ofMonoidalCategory_carrier : (ofMonoidalCategory V).carrier = Cat.of V :=
  rfl

/-- The multiplication of the pseudomonoid of a monoidal category is the tensor product. -/
theorem ofMonoidalCategory_mul_obj (x y : V) :
    (ofMonoidalCategory V).mul.toFunctor.obj (x, y) = x ⊗ y :=
  rfl

/-- The multiplication of the pseudomonoid of a monoidal category is the tensor product of
morphisms. -/
theorem ofMonoidalCategory_mul_map {x x' y y' : V} (f : x ⟶ x') (g : y ⟶ y') :
    (ofMonoidalCategory V).mul.toFunctor.map (f ×ₘ g) = f ⊗ₘ g :=
  rfl

/-- The unit of the pseudomonoid of a monoidal category is the unit object. -/
theorem ofMonoidalCategory_one_obj :
    (ofMonoidalCategory V).one.toFunctor.obj unitPoint = 𝟙_ V :=
  rfl

/-- The associator of the pseudomonoid of a monoidal category has the associators as
components. -/
theorem ofMonoidalCategory_assoc_app (x y z : V) :
    (ofMonoidalCategory V).assoc.hom.toNatTrans.app ((x, y), z) = (α_ x y z).hom :=
  rfl

/-- The left unitor of the pseudomonoid of a monoidal category has the left unitors as
components. -/
theorem ofMonoidalCategory_leftUnit_app (x : V) :
    (ofMonoidalCategory V).leftUnit.hom.toNatTrans.app (unitPoint, x) = (λ_ x).hom :=
  rfl

/-- The right unitor of the pseudomonoid of a monoidal category has the right unitors as
components. -/
theorem ofMonoidalCategory_rightUnit_app (x : V) :
    (ofMonoidalCategory V).rightUnit.hom.toNatTrans.app (x, unitPoint) = (ρ_ x).hom :=
  rfl

end Monoidal

/-- The cartesian monoidal bicategory of categories has the product of categories of Mathlib's
cartesian monoidal structure on the category `Cat` as tensor product. -/
theorem monoidalBicategory_tensorObj (C D : Cat.{v, u}) :
    monoidalBicategory.tensorObj C D = C ⊗ D :=
  rfl

/-- The unit of the cartesian monoidal bicategory of categories is the unit of Mathlib's
cartesian monoidal structure on the category `Cat`, the terminal category. -/
theorem monoidalBicategory_unit : monoidalBicategory.{v, u}.tensorUnit.unit = 𝟙_ Cat.{v, u} :=
  rfl

/-- The tensor product of functors in the cartesian monoidal bicategory of categories is their
product. -/
theorem monoidalBicategory_tensorHom {C C' D D' : Cat.{v, u}} (F : C ⟶ C') (G : D ⟶ D') :
    monoidalBicategory.tensorHom F G = F ⊗ₘ G :=
  rfl

/-- The associativity equivalence of the cartesian monoidal bicategory of categories
reassociates triples. -/
theorem monoidalBicategory_assocApp_obj (C D E : Cat.{v, u}) (x : C) (y : D) (z : E) :
    (monoidalBicategory.assocApp C D E).toFunctor.obj ((x, y), z) = (x, (y, z)) :=
  rfl

/-- The left unit equivalence of the cartesian monoidal bicategory of categories is the
projection. -/
theorem monoidalBicategory_lApp_obj (C : Cat.{v, u}) (x : C) :
    (monoidalBicategory.tensorUnit.lApp C).toFunctor.obj (unitPoint, x) = x :=
  rfl

/-- The right unit equivalence of the cartesian monoidal bicategory of categories is the
projection. -/
theorem monoidalBicategory_rApp_obj (C : Cat.{v, u}) (x : C) :
    (monoidalBicategory.tensorUnit.rApp C).toFunctor.obj (x, unitPoint) = x :=
  rfl

end Cat

/-! ### Composition of endofunctors: a pseudomonoid whose multiplication does not commute -/

section Endofunctor

open CatCartesian MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

/-- The category of endofunctors of a category, with composition as tensor product, as a
pseudomonoid in the bicategory of categories. -/
def endofunctorPseudomonoid (C : Type) [Category.{0} C] :
    Pseudomonoid monoidalBicategory.{0, 0} :=
  ofMonoidalCategory (C ⥤ C)

/-- The multiplication of the pseudomonoid of endofunctors is composition. -/
theorem endofunctorPseudomonoid_mul_obj (C : Type) [Category.{0} C] (F G : C ⥤ C) :
    (endofunctorPseudomonoid C).mul.toFunctor.obj (F, G) = F ⋙ G :=
  rfl

/-- The multiplication of the pseudomonoid of endofunctors of the discrete category on `Bool`
is not commutative: the two constant endofunctors compose to different functors. -/
theorem endofunctorPseudomonoid_mul_ne :
    (endofunctorPseudomonoid (Discrete Bool)).mul.toFunctor.obj
        ((Functor.const _).obj ⟨true⟩, (Functor.const _).obj ⟨false⟩) ≠
      (endofunctorPseudomonoid (Discrete Bool)).mul.toFunctor.obj
        ((Functor.const _).obj ⟨false⟩, (Functor.const _).obj ⟨true⟩) := by
  intro h
  have h' := congrArg (fun F : Discrete Bool ⥤ Discrete Bool => (F.obj ⟨true⟩).as) h
  exact Bool.noConfusion h'

end Endofunctor

/-! ### A multiplication whose candidate associator fails the pentagon equation -/

section Sign

open CatCartesian
open scoped CategoryTheory.Prod

/-- The multiplication of integers as a functor on the category with one object whose
morphisms are the integers under multiplication. -/
def mulInt : SingleObj ℤ × SingleObj ℤ ⥤ SingleObj ℤ where
  obj _ := SingleObj.star ℤ
  map f := show ℤ from (show ℤ from f.1) * (show ℤ from f.2)
  map_id _ := mul_one (1 : ℤ)
  map_comp f g :=
    mul_mul_mul_comm (show ℤ from g.1) (show ℤ from f.1) (show ℤ from g.2) (show ℤ from f.2)

/-- The sign `-1` as a candidate associator of the multiplication of integers: it is a natural
isomorphism between the two threefold multiplications. -/
def signAssoc :
    mulInt.prod (𝟭 (SingleObj ℤ)) ⋙ mulInt ≅
      prod.associator (SingleObj ℤ) (SingleObj ℤ) (SingleObj ℤ) ⋙
        (𝟭 (SingleObj ℤ)).prod mulInt ⋙ mulInt :=
  NatIso.ofComponents
    (fun _ =>
      { hom := show ℤ from -1
        inv := show ℤ from -1
        hom_inv_id := show ((-1 : ℤ) * (-1 : ℤ)) = 1 from rfl
        inv_hom_id := show ((-1 : ℤ) * (-1 : ℤ)) = 1 from rfl })
    (by
      intro p q f
      change (-1 : ℤ) * (((show ℤ from f.1.1) * (show ℤ from f.1.2)) * (show ℤ from f.2)) =
        ((show ℤ from f.1.1) * ((show ℤ from f.1.2) * (show ℤ from f.2))) * (-1 : ℤ)
      ring)

/-- The sign `-1` is not an associator of a pseudomonoid: it is a natural isomorphism between
the two threefold multiplications of integers, and the pentagon equation fails for it, since
three signs on one side meet two signs on the other. -/
theorem not_pentagonLaw_signAssoc :
    ¬ Pseudomonoid.PentagonLaw (A := Cat.of (SingleObj ℤ)) CatCartesian.pentagonator
      mulInt.toCatHom (assocCell mulInt signAssoc) := by
  rw [pentagonLaw_cat_iff]
  intro h
  have h' : (((1 : ℤ) * (-1)) * (-1)) * ((-1) * 1) = (-1 : ℤ) * (-1) :=
    h (SingleObj.star ℤ) (SingleObj.star ℤ) (SingleObj.star ℤ) (SingleObj.star ℤ)
  revert h'
  decide

end Sign

/-! ### Balanced pseudomonoids in the bicategory of categories -/

section BalancedCat

universe v u

open CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

/-- Every balanced pseudomonoid in the bicategory of categories satisfies the first hexagon
identity of a braided monoidal category, for its multiplication functor and the components of
its associator and of its braiding. -/
theorem hexagon_forward_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u})
    (x y z : P.carrier) :
    P.assoc.hom.toNatTrans.app ((x, y), z) ≫
        P.braid.hom.toNatTrans.app (x, P.mul.toFunctor.obj (y, z)) ≫
        P.assoc.hom.toNatTrans.app ((y, z), x) =
      P.mul.toFunctor.map (P.braid.hom.toNatTrans.app (x, y) ×ₘ 𝟙 z) ≫
        P.assoc.hom.toNatTrans.app ((y, x), z) ≫
        P.mul.toFunctor.map (𝟙 y ×ₘ P.braid.hom.toNatTrans.app (x, z)) :=
  (CatCartesian.hexagonLaw_iff P.mul.toFunctor (Cat.Hom.toNatIso P.assoc)
    (Cat.Hom.toNatIso P.braid)).1 P.hexagon x y z

/-- Every balanced pseudomonoid in the bicategory of categories satisfies the second hexagon
identity of a braided monoidal category, with the inverse of its associator. -/
theorem hexagon_reverse_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u})
    (x y z : P.carrier) :
    P.assoc.inv.toNatTrans.app ((x, y), z) ≫
        P.braid.hom.toNatTrans.app (P.mul.toFunctor.obj (x, y), z) ≫
        P.assoc.inv.toNatTrans.app ((z, x), y) =
      P.mul.toFunctor.map (𝟙 x ×ₘ P.braid.hom.toNatTrans.app (y, z)) ≫
        P.assoc.inv.toNatTrans.app ((x, z), y) ≫
        P.mul.toFunctor.map (P.braid.hom.toNatTrans.app (x, z) ×ₘ 𝟙 y) :=
  (CatCartesian.hexagonLaw'_iff P.mul.toFunctor (Cat.Hom.toNatIso P.assoc)
    (Cat.Hom.toNatIso P.braid)).1 P.hexagon' x y z

/-- In every balanced pseudomonoid in the bicategory of categories the twist of a product is the
product of the twists followed by the double braiding. -/
theorem balance_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u}) (x y : P.carrier) :
    P.twist.hom.toNatTrans.app (P.mul.toFunctor.obj (x, y)) =
      P.mul.toFunctor.map (P.twist.hom.toNatTrans.app x ×ₘ P.twist.hom.toNatTrans.app y) ≫
        P.braid.hom.toNatTrans.app (x, y) ≫ P.braid.hom.toNatTrans.app (y, x) :=
  (CatCartesian.balanceLaw_iff P.mul.toFunctor (Cat.Hom.toNatIso P.braid)
    (Cat.Hom.toNatIso P.twist)).1 P.balance x y

/-- In every balanced pseudomonoid in the bicategory of categories the twist of the unit object
is the identity. -/
theorem twist_unit_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u}) :
    P.twist.hom.toNatTrans.app (P.one.toFunctor.obj unitPoint) =
      𝟙 (P.one.toFunctor.obj unitPoint) :=
  (CatCartesian.twistUnitLaw_iff P.one.toFunctor (Cat.Hom.toNatIso P.twist)).1 P.twist_one

end BalancedCat

/-! ### Balanced monoidal categories -/

section BalancedMonoidal

universe v u

open CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]

/-- The balanced pseudomonoid of a braided monoidal category with a twist has the pseudomonoid
of the monoidal category beneath it. -/
theorem ofBraidedCategory_toPseudomonoid (θ : 𝟭 V ≅ 𝟭 V)
    (balance : ∀ x y : V,
      θ.hom.app (x ⊗ y) = (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom)
    (twist_unit : θ.hom.app (𝟙_ V) = 𝟙 (𝟙_ V)) :
    (ofBraidedCategory V θ balance twist_unit).toPseudomonoid = ofMonoidalCategory V :=
  rfl

/-- The braiding cell of the balanced pseudomonoid of a braided monoidal category with a twist
has the braidings as components. -/
theorem ofBraidedCategory_braid_app (θ : 𝟭 V ≅ 𝟭 V)
    (balance : ∀ x y : V,
      θ.hom.app (x ⊗ y) = (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom)
    (twist_unit : θ.hom.app (𝟙_ V) = 𝟙 (𝟙_ V)) (x y : V) :
    (ofBraidedCategory V θ balance twist_unit).braid.hom.toNatTrans.app (x, y) = (β_ x y).hom :=
  rfl

/-- The twist cell of the balanced pseudomonoid of a braided monoidal category with a twist has
the components of the twist. -/
theorem ofBraidedCategory_twist_app (θ : 𝟭 V ≅ 𝟭 V)
    (balance : ∀ x y : V,
      θ.hom.app (x ⊗ y) = (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom)
    (twist_unit : θ.hom.app (𝟙_ V) = 𝟙 (𝟙_ V)) (x : V) :
    (ofBraidedCategory V θ balance twist_unit).twist.hom.toNatTrans.app x = θ.hom.app x :=
  rfl

/-- In the bicategory of categories the double braiding of a braiding cell, the braiding
followed by the braiding whiskered by the exchange of the factors, has the composite of the
braidings of `(x, y)` and of `(y, x)` as its component at `(x, y)`. -/
theorem doubleBraid_cat_app {W : Type u} [Category.{v} W] (T : W × W ⥤ W)
    (c : T ≅ CategoryTheory.Prod.swap W W ⋙ T) (x y : W) :
    (BalancedPseudomonoid.doubleBraid (A := Cat.of W) CatCartesian.syllepsis T.toCatHom
        (braidCell T c)).hom.toNatTrans.app (x, y) =
      c.hom.app (x, y) ≫ c.hom.app (y, x) :=
  doubleBraid_app T c x y

/-- For a braided monoidal category the balance equation of balanced pseudomonoids in the
bicategory of categories is the balancing axiom of a twist: the double braiding may be written
before or after the tensor product of the twists, since it is natural. -/
theorem balanceLaw_iff_isTwist (θ : 𝟭 V ≅ 𝟭 V) :
    BalancedPseudomonoid.BalanceLaw (A := Cat.of V) CatCartesian.syllepsis
        (MonoidalCategory.tensor V).toCatHom
        (braidCell (MonoidalCategory.tensor V) (braidingNatIso V)) (twistCell θ) ↔
      TensorCat.IsTwist θ := by
  refine (balanceLaw_monoidal_iff V (braidingNatIso V) θ).trans (forall₂_congr fun x y => ?_)
  have h₁ : (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ (β_ x y).hom =
      (β_ x y).hom ≫ (θ.hom.app y ⊗ₘ θ.hom.app x) :=
    BraidedCategory.braiding_naturality (θ.hom.app x) (θ.hom.app y)
  have h₂ : (θ.hom.app y ⊗ₘ θ.hom.app x) ≫ (β_ y x).hom =
      (β_ y x).hom ≫ (θ.hom.app x ⊗ₘ θ.hom.app y) :=
    BraidedCategory.braiding_naturality (θ.hom.app y) (θ.hom.app x)
  have h : (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom =
      (β_ x y).hom ≫ (β_ y x).hom ≫ (θ.hom.app x ⊗ₘ θ.hom.app y) := by
    rw [← Category.assoc, h₁, Category.assoc, h₂]
  exact Eq.congr_right h

/-- With the identity twist the balance equation says that the double braiding is the identity:
the braiding is a symmetry.  A balance equation without the double braiding would hold for the
identity twist of every braided monoidal category. -/
theorem balanceLaw_refl_iff :
    BalancedPseudomonoid.BalanceLaw (A := Cat.of V) CatCartesian.syllepsis
        (MonoidalCategory.tensor V).toCatHom
        (braidCell (MonoidalCategory.tensor V) (braidingNatIso V)) (twistCell (Iso.refl _)) ↔
      ∀ x y : V, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  refine (balanceLaw_monoidal_iff V (braidingNatIso V) (Iso.refl _)).trans
    (forall₂_congr fun x y => ?_)
  change 𝟙 (x ⊗ y) = (𝟙 x ⊗ₘ 𝟙 y) ≫ (β_ x y).hom ≫ (β_ y x).hom ↔ _
  rw [id_tensorHom_id, Category.id_comp]
  exact eq_comm

end BalancedMonoidal

/-! ### Graded scalars: the equations of balanced pseudomonoids are independent -/

section Graded

universe v u

open CatCartesian MonoidalCategory

variable {G : Type u} [AddCommMonoid G] {A : Type v} [AddCommGroup A]

/-- For graded scalars with the candidate braiding of a function `c` the first hexagon equation
says that `c` is additive in its second variable. -/
theorem hexagonLaw_graded_iff (c : G → G → A) :
    BalancedPseudomonoid.HexagonLaw (A := Cat.of (GradedScalar G A)) CatCartesian.hexagonators
        (MonoidalCategory.tensor (GradedScalar G A)).toCatHom
        (assocCell (MonoidalCategory.tensor (GradedScalar G A)) (associatorNatIso _))
        (braidCell (MonoidalCategory.tensor (GradedScalar G A)) (GradedScalar.braidIso c)) ↔
      ∀ x y z : G, c x (y + z) = c x y + c x z :=
  (hexagonLaw_monoidal_iff _ _).trans (GradedScalar.hexagon_forward_iff c)

/-- For graded scalars with the candidate braiding of a function `c` the second hexagon
equation says that `c` is additive in its first variable. -/
theorem hexagonLaw'_graded_iff (c : G → G → A) :
    BalancedPseudomonoid.HexagonLaw' (A := Cat.of (GradedScalar G A)) CatCartesian.hexagonators
        (MonoidalCategory.tensor (GradedScalar G A)).toCatHom
        (assocCell (MonoidalCategory.tensor (GradedScalar G A)) (associatorNatIso _))
        (braidCell (MonoidalCategory.tensor (GradedScalar G A)) (GradedScalar.braidIso c)) ↔
      ∀ x y z : G, c (x + y) z = c y z + c x z :=
  (hexagonLaw'_monoidal_iff _ _).trans (GradedScalar.hexagon_reverse_iff c)

/-- For graded scalars the balance equation says that the twist of a sum is the sum of the
twists and of the two braidings. -/
theorem balanceLaw_graded_iff (c : G → G → A) (θ : G → A) :
    BalancedPseudomonoid.BalanceLaw (A := Cat.of (GradedScalar G A)) CatCartesian.syllepsis
        (MonoidalCategory.tensor (GradedScalar G A)).toCatHom
        (braidCell (MonoidalCategory.tensor (GradedScalar G A)) (GradedScalar.braidIso c))
        (twistCell (GradedScalar.twistIso θ)) ↔
      ∀ x y : G, θ (x + y) = θ x + θ y + (c x y + c y x) :=
  (balanceLaw_monoidal_iff _ _ _).trans (GradedScalar.balance_iff c θ)

/-- For graded scalars the unit equation of the twist says that the twist of degree `0` is
`0`. -/
theorem twistUnitLaw_graded_iff (θ : G → A) :
    BalancedPseudomonoid.TwistUnitLaw (A := Cat.of (GradedScalar G A))
        (unitFunctor (GradedScalar G A)).toCatHom (twistCell (GradedScalar.twistIso θ)) ↔
      θ 0 = 0 :=
  (twistUnitLaw_monoidal_iff _ _).trans (GradedScalar.twist_unit_iff θ)

/-- The integers graded by the integers, with the braiding `m * n` and the twist `n ^ 2`, are a
balanced pseudomonoid in the bicategory of categories: a balanced monoidal category whose twist
and whose double braiding are not identities. -/
def gradedBalanced : BalancedPseudomonoid symMonBicat.{0, 0} :=
  ofBalanced (GradedScalar ℤ ℤ) (GradedScalar.braidIso fun m n => m * n)
    (GradedScalar.twistIso fun n => n ^ 2)
    ((GradedScalar.hexagon_forward_iff _).2 fun x y z => mul_add x y z)
    ((GradedScalar.hexagon_reverse_iff _).2 fun x y z => by ring)
    ((GradedScalar.balance_iff _ _).2 fun x y => by ring)
    ((GradedScalar.twist_unit_iff _).2 (zero_pow two_ne_zero))

/-- The twist of `gradedBalanced` at an object of degree `n` has the value `n ^ 2`. -/
theorem gradedBalanced_twist_app (x : GradedScalar ℤ ℤ) :
    GradedScalar.Hom.val (gradedBalanced.twist.hom.toNatTrans.app x) = x.deg ^ 2 :=
  rfl

/-- The braiding of `gradedBalanced` at objects of degrees `m` and `n` has the value `m * n`. -/
theorem gradedBalanced_braid_app (x y : GradedScalar ℤ ℤ) :
    GradedScalar.Hom.val (gradedBalanced.braid.hom.toNatTrans.app (x, y)) = x.deg * y.deg :=
  rfl

/-- The twist of `gradedBalanced` is not the identity 2-cell. -/
theorem gradedBalanced_twist_ne : gradedBalanced.twist ≠ Iso.refl _ := by
  intro h
  have h' := congrArg (fun e => GradedScalar.Hom.val (e.hom.toNatTrans.app ⟨1⟩)) h
  exact one_ne_zero h'

/-- The double braiding of `gradedBalanced` is not the identity: at objects of degrees `m` and
`n` it has the value `2 * (m * n)`. -/
theorem gradedBalanced_doubleBraid_app (x y : GradedScalar ℤ ℤ) :
    GradedScalar.Hom.val ((BalancedPseudomonoid.doubleBraid CatCartesian.syllepsis
      gradedBalanced.mul gradedBalanced.braid).hom.toNatTrans.app (x, y)) =
        2 * (x.deg * y.deg) := by
  refine (congrArg GradedScalar.Hom.val (doubleBraid_app _ _ x y)).trans ?_
  change x.deg * y.deg + y.deg * x.deg = _
  ring

/-- Neither hexagon equation follows from the other equations of a balanced pseudomonoid.  On
the integers graded by the integers the braiding `3 * m ^ 2 * n` with the twist `n ^ 3`
satisfies the first hexagon equation, the balance equation and the unit equation, but not the
second hexagon equation. -/
theorem not_hexagonLaw'_cubic :
    BalancedPseudomonoid.HexagonLaw (A := Cat.of (GradedScalar ℤ ℤ)) CatCartesian.hexagonators
        (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
        (assocCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ)) (associatorNatIso _))
        (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
          (GradedScalar.braidIso fun m n => 3 * m ^ 2 * n)) ∧
      BalancedPseudomonoid.BalanceLaw (A := Cat.of (GradedScalar ℤ ℤ)) CatCartesian.syllepsis
        (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
        (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
          (GradedScalar.braidIso fun m n => 3 * m ^ 2 * n))
        (twistCell (GradedScalar.twistIso fun n => n ^ 3)) ∧
      BalancedPseudomonoid.TwistUnitLaw (A := Cat.of (GradedScalar ℤ ℤ))
        (unitFunctor (GradedScalar ℤ ℤ)).toCatHom
        (twistCell (GradedScalar.twistIso fun n : ℤ => n ^ 3)) ∧
      ¬ BalancedPseudomonoid.HexagonLaw' (A := Cat.of (GradedScalar ℤ ℤ))
        CatCartesian.hexagonators (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
        (assocCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ)) (associatorNatIso _))
        (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
          (GradedScalar.braidIso fun m n => 3 * m ^ 2 * n)) := by
  refine ⟨(hexagonLaw_graded_iff _).2 fun x y z => by ring,
    (balanceLaw_graded_iff _ _).2 fun x y => by ring,
    (twistUnitLaw_graded_iff _).2 (zero_pow three_ne_zero), fun h => ?_⟩
  have h' := (hexagonLaw'_graded_iff _).1 h 1 1 1
  norm_num at h'

/-- The mirror image: the braiding `3 * m * n ^ 2` with the twist `n ^ 3` satisfies the second
hexagon equation, the balance equation and the unit equation, but not the first hexagon
equation. -/
theorem not_hexagonLaw_cubic :
    BalancedPseudomonoid.HexagonLaw' (A := Cat.of (GradedScalar ℤ ℤ)) CatCartesian.hexagonators
        (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
        (assocCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ)) (associatorNatIso _))
        (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
          (GradedScalar.braidIso fun m n => 3 * m * n ^ 2)) ∧
      BalancedPseudomonoid.BalanceLaw (A := Cat.of (GradedScalar ℤ ℤ)) CatCartesian.syllepsis
        (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
        (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
          (GradedScalar.braidIso fun m n => 3 * m * n ^ 2))
        (twistCell (GradedScalar.twistIso fun n => n ^ 3)) ∧
      ¬ BalancedPseudomonoid.HexagonLaw (A := Cat.of (GradedScalar ℤ ℤ))
        CatCartesian.hexagonators (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
        (assocCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ)) (associatorNatIso _))
        (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
          (GradedScalar.braidIso fun m n => 3 * m * n ^ 2)) := by
  refine ⟨(hexagonLaw'_graded_iff _).2 fun x y z => by ring,
    (balanceLaw_graded_iff _ _).2 fun x y => by ring, fun h => ?_⟩
  have h' := (hexagonLaw_graded_iff _).1 h 1 1 1
  norm_num at h'

/-- The balance equation does not follow from the hexagon equations and the unit equation, and
it sees the double braiding: with the braiding `m * n`, neither the zero twist nor the additive
twist `n`, which is the tensor product of its values on the two factors, is balanced. -/
theorem not_balanceLaw_of_additive (θ : ℤ → ℤ) (hθ : ∀ x y, θ (x + y) = θ x + θ y) :
    ¬ BalancedPseudomonoid.BalanceLaw (A := Cat.of (GradedScalar ℤ ℤ)) CatCartesian.syllepsis
      (MonoidalCategory.tensor (GradedScalar ℤ ℤ)).toCatHom
      (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ))
        (GradedScalar.braidIso fun m n => m * n))
      (twistCell (GradedScalar.twistIso θ)) := by
  intro h
  have h' := (balanceLaw_graded_iff _ _).1 h 1 1
  rw [hθ] at h'
  norm_num at h'

end Graded

/-! ### The semion category: a balanced monoidal category whose associator is not trivial -/

section Semion

open CatCartesian MonoidalCategory

/-- The semion category, two objects with the scalars `i ^ a` as automorphisms, is a balanced
pseudomonoid in the bicategory of categories: a braided monoidal category with a twist whose
associator, braiding and twist are not identities. -/
def semionBalanced : BalancedPseudomonoid symMonBicat.{0, 0} :=
  ofBraidedCategory Semion Semion.twist Semion.twist_tensor Semion.twist_unit

/-- The associator of `semionBalanced` at the semion three times has the value `2`, the scalar
`-1`. -/
theorem semionBalanced_assoc_app :
    Semion.Hom.val (semionBalanced.assoc.hom.toNatTrans.app ((Semion.s, Semion.s), Semion.s)) =
      2 :=
  rfl

/-- The braiding of `semionBalanced` at the semion twice has the value `1`, the scalar `i`. -/
theorem semionBalanced_braid_app :
    Semion.Hom.val (semionBalanced.braid.hom.toNatTrans.app (Semion.s, Semion.s)) = 1 :=
  rfl

/-- The twist of `semionBalanced` at the semion has the value `1`, the scalar `i`. -/
theorem semionBalanced_twist_app :
    Semion.Hom.val (semionBalanced.twist.hom.toNatTrans.app Semion.s) = 1 :=
  rfl

/-- The double braiding of `semionBalanced` at the semion twice has the value `2`, the scalar
`-1`: the braiding is not a symmetry. -/
theorem semionBalanced_doubleBraid_app :
    Semion.Hom.val ((BalancedPseudomonoid.doubleBraid CatCartesian.syllepsis
      semionBalanced.mul semionBalanced.braid).hom.toNatTrans.app (Semion.s, Semion.s)) = 2 :=
  congrArg Semion.Hom.val (doubleBraid_app _ _ Semion.s Semion.s)

/-- The associator of the semion category is needed for its braiding: on the same objects and
morphisms with the zero associator, the graded scalars of degree in `ℤ/2` with values in `ℤ/4`,
no candidate braiding with the value `1` at degrees `(1, 1)` satisfies the first hexagon
equation. -/
theorem not_hexagonLaw_graded_of_semion (c : ZMod 2 → ZMod 2 → ZMod 4) (h : c 1 1 = 1) :
    ¬ BalancedPseudomonoid.HexagonLaw (A := Cat.of (GradedScalar (ZMod 2) (ZMod 4)))
      CatCartesian.hexagonators
      (MonoidalCategory.tensor (GradedScalar (ZMod 2) (ZMod 4))).toCatHom
      (assocCell (MonoidalCategory.tensor (GradedScalar (ZMod 2) (ZMod 4)))
        (associatorNatIso _))
      (braidCell (MonoidalCategory.tensor (GradedScalar (ZMod 2) (ZMod 4)))
        (GradedScalar.braidIso c)) := by
  intro hc
  have h' := Semion.two_mul_eq_zero_of_additive c ((hexagonLaw_graded_iff c).1 hc)
  rw [h] at h'
  exact absurd h' (by decide)

end Semion

/-! ### The models: the exchange of factors, the cells of natural isomorphisms, graded scalars -/

section Models

universe v u

open CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

/-- The cartesian symmetric monoidal bicategory of categories has the cartesian monoidal
bicategory of categories beneath it. -/
theorem symMonBicat_monoidal : symMonBicat.{v, u}.monoidal = monoidalBicategory :=
  rfl

/-- The symmetry of the cartesian symmetric monoidal bicategory of categories exchanges the two
factors of a pair of objects. -/
theorem symMonBicat_bApp_obj (C D : Cat.{v, u}) (x : C) (y : D) :
    (symMonBicat.symmetric.braiding.bApp C D).toFunctor.obj (x, y) = (y, x) :=
  rfl

/-- The symmetry of the cartesian symmetric monoidal bicategory of categories exchanges the two
factors of a pair of morphisms. -/
theorem symMonBicat_bApp_map (C D : Cat.{v, u}) {x x' : C} {y y' : D} (f : x ⟶ x')
    (g : y ⟶ y') :
    (symMonBicat.symmetric.braiding.bApp C D).toFunctor.map (f ×ₘ g) = g ×ₘ f :=
  rfl

/-- The exchange of factors is its own inverse: the inverse of the symmetry of `C` and `D`
exchanges the factors back. -/
theorem symMonBicat_bInvApp_obj (C D : Cat.{v, u}) (x : C) (y : D) :
    (symMonBicat.symmetric.braiding.bInvApp C D).toFunctor.obj (y, x) = (x, y) :=
  rfl

/-- The naturality 2-cells of the exchange of factors have identity components. -/
theorem symMonBicat_bNat_app {C C' D D' : Cat.{v, u}} (F : C ⟶ C') (G : D ⟶ D') (x : C)
    (y : D) :
    (symMonBicat.symmetric.braiding.bNat F G).hom.toNatTrans.app (x, y) =
      𝟙 (G.toFunctor.obj y, F.toFunctor.obj x) :=
  rfl

/-- The hexagonators of the exchange of factors have identity components. -/
theorem symMonBicat_hexR_app (A B C : Cat.{v, u}) (x : A) (y : B) (z : C) :
    (symMonBicat.symmetric.hexagonators.hexR A B C).hom.toNatTrans.app ((x, y), z) =
      𝟙 (y, (z, x)) :=
  rfl

/-- The hexagonators of the exchange of factors have identity components. -/
theorem symMonBicat_hexS_app (A B C : Cat.{v, u}) (x : A) (y : B) (z : C) :
    (symMonBicat.symmetric.hexagonators.hexS A B C).hom.toNatTrans.app (x, (y, z)) =
      𝟙 ((z, x), y) :=
  rfl

/-- The syllepsis of the exchange of factors has identity components. -/
theorem symMonBicat_syllepsis_app (A B : Cat.{v, u}) (x : A) (y : B) :
    (symMonBicat.symmetric.syllepsis.app A B).hom.toNatTrans.app (x, y) = 𝟙 (y, x) :=
  rfl

variable {V : Type u} [Category.{v} V] (T : V × V ⥤ V)

/-- The associator 2-cell of a natural isomorphism has its components. -/
theorem assocCell_app (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T)
    (p : (V × V) × V) : (assocCell T a).hom.toNatTrans.app p = a.hom.app p :=
  rfl

/-- The braiding 2-cell of a natural isomorphism has its components. -/
theorem braidCell_app (c : T ≅ CategoryTheory.Prod.swap V V ⋙ T) (p : V × V) :
    (braidCell T c).hom.toNatTrans.app p = c.hom.app p :=
  rfl

/-- The twist 2-cell of a natural automorphism of the identity functor has its components. -/
theorem twistCell_app (θ : 𝟭 V ≅ 𝟭 V) (x : V) : (twistCell θ).hom.toNatTrans.app x = θ.hom.app x :=
  rfl

end Models

section GradedModel

universe v u

open CatCartesian MonoidalCategory

variable {G : Type u} {A : Type v} [AddCommGroup A]

/-- Graded scalars: two objects have a morphism between them exactly when their degrees are
equal. -/
theorem gradedScalar_nonempty_hom_iff (x y : GradedScalar G A) :
    Nonempty (x ⟶ y) ↔ x.deg = y.deg :=
  ⟨fun ⟨f⟩ => f.deg_eq, fun h => ⟨⟨0, h⟩⟩⟩

/-- Graded scalars: a morphism is determined by its value, and every element of `A` is the
value of an endomorphism. -/
theorem gradedScalar_val_bijective (x : GradedScalar G A) :
    Function.Bijective fun f : x ⟶ x => GradedScalar.Hom.val f :=
  ⟨fun _ _ h => GradedScalar.hom_ext_iff.2 h, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩

/-- Graded scalars: composition adds the values and the identity has the value `0`. -/
theorem gradedScalar_val_comp {x y z : GradedScalar G A} (f : x ⟶ y) (g : y ⟶ z) :
    GradedScalar.Hom.val (f ≫ g) = GradedScalar.Hom.val f + GradedScalar.Hom.val g ∧
      GradedScalar.Hom.val (𝟙 x) = 0 :=
  ⟨rfl, rfl⟩

variable [AddCommMonoid G]

/-- Graded scalars: the tensor product adds the degrees of objects and the values of
morphisms, and the unit object has degree `0`. -/
theorem gradedScalar_tensor {x x' y y' : GradedScalar G A} (f : x ⟶ x') (g : y ⟶ y') :
    (x ⊗ y).deg = x.deg + y.deg ∧
      GradedScalar.Hom.val (f ⊗ₘ g) = GradedScalar.Hom.val f + GradedScalar.Hom.val g ∧
      (𝟙_ (GradedScalar G A)).deg = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Graded scalars: the associator and the unitors have the value `0`. -/
theorem gradedScalar_val_associator (x y z : GradedScalar G A) :
    GradedScalar.Hom.val (α_ x y z).hom = 0 ∧ GradedScalar.Hom.val (λ_ x).hom = 0 ∧
      GradedScalar.Hom.val (ρ_ x).hom = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Graded scalars: the candidate braiding of a function `c` has the value `c m n` at objects of
degrees `m` and `n`, and the candidate twist of a function `θ` has the value `θ n` at an object
of degree `n`. -/
theorem gradedScalar_val_braidIso (c : G → G → A) (θ : G → A) (x y : GradedScalar G A) :
    GradedScalar.Hom.val ((GradedScalar.braidIso c).hom.app (x, y)) = c x.deg y.deg ∧
      GradedScalar.Hom.val ((GradedScalar.twistIso θ).hom.app x) = θ x.deg :=
  ⟨rfl, rfl⟩

/-- The balanced pseudomonoid `gradedBalanced` has the pseudomonoid of the monoidal category of
graded scalars beneath it. -/
theorem gradedBalanced_toPseudomonoid :
    gradedBalanced.toPseudomonoid = ofMonoidalCategory (GradedScalar ℤ ℤ) :=
  rfl

end GradedModel

/-! ### A braided monoidal category whose braiding is not a symmetry -/

section Pointed

open CatCartesian MonoidalCategory TensorCat

/-- The pointed braided monoidal category of the bicharacter `2 ^ (x * y)` on `ℤ/3` with values
in `ℤ/7`, with the twist of its quadratic form, as a balanced pseudomonoid in the bicategory of
categories: a braided monoidal category, with the braiding of its instance, whose braiding is
not a symmetry. -/
def pointedBalanced : BalancedPseudomonoid symMonBicat.{0, 0} :=
  ofBraidedCategory (Pointed Pointed.bicharThree) Pointed.twistThree Pointed.twistThree_tensor
    Pointed.twistThree_unit

/-- The braiding of `pointedBalanced` has the braidings of the braided monoidal category as
its components. -/
theorem pointedBalanced_braid_app (x y : Pointed Pointed.bicharThree) :
    pointedBalanced.braid.hom.toNatTrans.app (x, y) = (β_ x y).hom :=
  rfl

/-- The double braiding of `pointedBalanced` is not the identity 2-cell: its component at the
object of degree `1`, taken twice, is the double braiding of the braided monoidal category,
which is not the identity. -/
theorem pointedBalanced_doubleBraid_ne :
    BalancedPseudomonoid.doubleBraid CatCartesian.syllepsis pointedBalanced.mul
      pointedBalanced.braid ≠ Iso.refl _ := by
  intro h
  have h' := congrArg (fun e => e.hom.toNatTrans.app ((⟨1⟩, ⟨1⟩) :
    Pointed Pointed.bicharThree × Pointed Pointed.bicharThree)) h
  exact Pointed.doubleBraiding_bicharThree_ne_id ((doubleBraid_app _ _ _ _).symm.trans h')

/-- The twist of `pointedBalanced` is not the identity 2-cell. -/
theorem pointedBalanced_twist_ne : pointedBalanced.twist ≠ Iso.refl _ := by
  intro h
  have h' := congrArg (fun e => e.hom.toNatTrans.app (⟨1⟩ : Pointed Pointed.bicharThree)) h
  exact Pointed.twistThree_app_ne_id h'

end Pointed

/-! ### The braiding and the twist of a balanced pseudomonoid of categories are natural -/

section BalancedNatural

universe v u

open CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

/-- The braiding of a balanced pseudomonoid in the bicategory of categories runs from the product
of `x` and `y` to the product of `y` and `x`: the symmetry of the bicategory of categories
followed by the multiplication sends the pair `(x, y)` to the product of `y` and `x`, and a pair
of morphisms to the product of the exchanged pair. -/
theorem braid_target_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u})
    {x x' y y' : P.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    (symMonBicat.symmetric.braiding.bApp P.carrier P.carrier ≫ P.mul).toFunctor.obj (x, y) =
        P.mul.toFunctor.obj (y, x) ∧
      (symMonBicat.symmetric.braiding.bApp P.carrier P.carrier ≫ P.mul).toFunctor.map (f ×ₘ g) =
        P.mul.toFunctor.map (g ×ₘ f) :=
  ⟨rfl, rfl⟩

/-- The braiding of a balanced pseudomonoid in the bicategory of categories is natural in both
objects. -/
theorem braid_naturality_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u})
    {x x' y y' : P.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    P.mul.toFunctor.map (f ×ₘ g) ≫ P.braid.hom.toNatTrans.app (x', y') =
      P.braid.hom.toNatTrans.app (x, y) ≫ P.mul.toFunctor.map (g ×ₘ f) :=
  P.braid.hom.toNatTrans.naturality (f ×ₘ g)

/-- The twist of a balanced pseudomonoid in the bicategory of categories is natural. -/
theorem twist_naturality_of_balanced (P : BalancedPseudomonoid symMonBicat.{v, u})
    {x y : P.carrier} (f : x ⟶ y) :
    f ≫ P.twist.hom.toNatTrans.app y = P.twist.hom.toNatTrans.app x ≫ f :=
  P.twist.hom.toNatTrans.naturality f

end BalancedNatural

/-! ### The category of the graded example -/

section GradedCarrier

open CatCartesian MonoidalCategory
open scoped CategoryTheory.Prod

/-- The objects of the category of `gradedBalanced` are the integers, by their degree. -/
theorem gradedBalanced_deg_bijective :
    Function.Bijective fun x : gradedBalanced.carrier => GradedScalar.deg x :=
  ⟨fun x y h => by cases x; cases y; exact congrArg _ h, fun n => ⟨⟨n⟩, rfl⟩⟩

/-- In the category of `gradedBalanced` two objects have a morphism between them exactly when
their degrees are equal. -/
theorem gradedBalanced_nonempty_hom_iff (x y : gradedBalanced.carrier) :
    Nonempty (x ⟶ y) ↔ GradedScalar.deg x = GradedScalar.deg y :=
  ⟨fun ⟨f⟩ => f.deg_eq, fun h => ⟨⟨0, h⟩⟩⟩

/-- In the category of `gradedBalanced` the endomorphisms of an object are the integers, by
their value. -/
theorem gradedBalanced_val_bijective (x : gradedBalanced.carrier) :
    Function.Bijective fun f : x ⟶ x => GradedScalar.Hom.val f :=
  ⟨fun _ _ h => GradedScalar.hom_ext_iff.2 h, fun a => ⟨⟨a, rfl⟩, rfl⟩⟩

/-- In the category of `gradedBalanced` the composition adds the values. -/
theorem gradedBalanced_val_comp {x y z : gradedBalanced.carrier} (f : x ⟶ y) (g : y ⟶ z) :
    GradedScalar.Hom.val (f ≫ g) = GradedScalar.Hom.val f + GradedScalar.Hom.val g :=
  rfl

/-- The multiplication of `gradedBalanced` adds the degrees of objects and the values of
morphisms. -/
theorem gradedBalanced_mul {x x' y y' : gradedBalanced.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    GradedScalar.deg (gradedBalanced.mul.toFunctor.obj (x, y)) =
        GradedScalar.deg x + GradedScalar.deg y ∧
      GradedScalar.Hom.val (gradedBalanced.mul.toFunctor.map (f ×ₘ g)) =
        GradedScalar.Hom.val f + GradedScalar.Hom.val g :=
  ⟨rfl, rfl⟩

/-- The associator of `gradedBalanced` has the value `0` at every triple of objects. -/
theorem gradedBalanced_assoc_app (x y z : gradedBalanced.carrier) :
    GradedScalar.Hom.val (gradedBalanced.assoc.hom.toNatTrans.app ((x, y), z)) = 0 :=
  rfl

end GradedCarrier

/-! ### Braidings of the graded scalars are bicharacters -/

section GradedBraiding

open CatCartesian MonoidalCategory

/-- The braiding of a balanced pseudomonoid on the graded scalars is a bicharacter.  If the
underlying pseudomonoid of a balanced pseudomonoid in the bicategory of categories is the
monoidal category of the integers graded by the integers, and its braiding has the values of a
function `c`, then `c` is additive in each variable: in the second by the first hexagon equation
and in the first by the second hexagon equation. -/
theorem braid_biadditive_of_graded (P : BalancedPseudomonoid symMonBicat.{0, 0})
    (c : ℤ → ℤ → ℤ) (hP : P.toPseudomonoid = ofMonoidalCategory (GradedScalar ℤ ℤ))
    (hc : HEq P.braid
      (braidCell (MonoidalCategory.tensor (GradedScalar ℤ ℤ)) (GradedScalar.braidIso c)))
    (x y z : ℤ) : c x (y + z) = c x y + c x z ∧ c (x + y) z = c x z + c y z := by
  revert hP hc
  obtain ⟨Q, b, t, h, h', -, -⟩ := P
  intro hP hc
  subst hP
  obtain rfl := eq_of_heq hc
  exact ⟨(hexagonLaw_graded_iff c).1 h x y z,
    ((hexagonLaw'_graded_iff c).1 h' x y z).trans (add_comm _ _)⟩

end GradedBraiding

end CategoryTheory.Bicategory.PseudomonoidSanity
