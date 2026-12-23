import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.NaturalMonoids
import Canon.Lemmas.InfinityCat.Operators.Monoidal
import Canon.Lemmas.InfinityCat.Operators.Operations

/-!
# Natural monoids in a category of operators

A commutative monoid in a category `P : E ⥤ Fin_*` of operators is a section of `P` that sends the
maps `ρ^i` to coCartesian arrows. A family of such sections, natural in a parameter, gives unital
multiplications on their values at `{*, 1}`, for which the morphisms of the parameters are
homomorphisms (Lurie, *Higher algebra*, 2.1.1 and 2.4.2).

## Main definitions

* `ComplementaryLemmas.AlgebraCoproducts.MonoidFamily`
* `ComplementaryLemmas.AlgebraCoproducts.MonoidFamily.naturalMonoids`
-/

universe w v u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

/-- A family of commutative monoids in a category `P : E ⥤ Fin_*` of operators, natural in the
objects of `B`. -/
structure MonoidFamily (B : Type*) [Category* B] {E : Type u} [Category.{v} E]
    (P : E ⥤ FinPtd.{w}) where
  /-- The sections, natural in the parameter. -/
  functor : B ⥤ FinPtd.{w} ⥤ E
  isHomLift (Z : B) {a b : FinPtd.{w}} (φ : a ⟶ b) : P.IsHomLift φ ((functor.obj Z).map φ)
  isHomLift_app {Z W : B} (f : Z ⟶ W) (a : FinPtd.{w}) :
    P.IsHomLift (𝟙 a) ((functor.map f).app a)
  isStronglyCocartesian (Z : B) (n : ℕ) (i : Fin n) :
    P.IsStronglyCocartesian (FinPtd.rho.{w} n i) ((functor.obj Z).map (FinPtd.rho.{w} n i))

namespace MonoidFamily

variable {B : Type*} [Category* B] {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  (m : MonoidFamily B P) {Z W : B}

theorem obj_obj (Z : B) (a : FinPtd.{w}) : P.obj ((m.functor.obj Z).obj a) = a :=
  have := m.isHomLift Z (𝟙 a)
  IsHomLift.domain_eq P (𝟙 a) ((m.functor.obj Z).map (𝟙 a))

/-- The object of a monoid. -/
def obj (Z : B) : Colour P :=
  ⟨(m.functor.obj Z).obj (FinPtd.of 1), m.obj_obj Z _⟩

/-- A homomorphism of monoids on their objects. -/
def map (f : Z ⟶ W) : m.obj Z ⟶ m.obj W :=
  ⟨(m.functor.map f).app (FinPtd.of 1), m.isHomLift_app f _⟩

/-- The value of a monoid at a map to `{*, 1}`, as an operation to its object. -/
def op (Z : B) {a : FinPtd.{w}} (φ : a ⟶ FinPtd.of 1) :
    (m.functor.obj Z).obj a ⟶ (m.obj Z).1 :=
  (m.functor.obj Z).map φ

theorem map_op (Z : B) {a b : FinPtd.{w}} (ψ : b ⟶ a) (φ : a ⟶ FinPtd.of 1) :
    (m.functor.obj Z).map ψ ≫ m.op Z φ = m.op Z (ψ ≫ φ) :=
  ((m.functor.obj Z).map_comp ψ φ).symm

@[reassoc]
theorem op_map (f : Z ⟶ W) {a : FinPtd.{w}} (φ : a ⟶ FinPtd.of 1) :
    m.op Z φ ≫ (m.map f).1 = (m.functor.map f).app a ≫ m.op W φ :=
  (m.functor.map f).naturality φ

theorem selection_op (Z : B) {a : FinPtd.{w}} (φ : a ⟶ FinPtd.of 1) :
    selection (m.op Z φ) = eqToHom (m.obj_obj Z a) ≫ φ :=
  selection_of_isHomLift _ (m.isHomLift Z φ)

/-- The projections of the values of a monoid make these tuples. -/
theorem isOperatorTuple (Z : B) (n : ℕ) :
    IsOperatorTuple P fun i : Fin n => m.op Z (FinPtd.rho.{w} n i) :=
  m.isStronglyCocartesian Z n

theorem disjoint_op (Z : B) :
    Disjoint (selection (m.op Z (FinPtd.rho.{w} 2 0)))
      (selection (m.op Z (FinPtd.rho.{w} 2 1))) := by
  rw [selection_op, selection_op]
  exact (disjoint_rho (by decide)).comp _

variable (hP : IsOperatorCategory P)

theorem isUniversalArrow_combine_op (Z : B) :
    IsUniversalArrow P (combine hP (m.op Z (FinPtd.rho.{w} 2 0))
      (m.op Z (FinPtd.rho.{w} 2 1)) (m.disjoint_op Z)) :=
  isUniversalArrow_combine hP _ ((m.isOperatorTuple Z 2).isUniversalArrow 0)
    ((m.isOperatorTuple Z 2).isUniversalArrow 1)

theorem selection_combine_op (Z : B) :
    selection (combine hP (m.op Z (FinPtd.rho.{w} 2 0)) (m.op Z (FinPtd.rho.{w} 2 1))
      (m.disjoint_op Z)) = selection (m.op Z (FinPtd.fold.{w} 2)) := by
  rw [selection_combine, selection_op, selection_op, selection_op, ← comp_union, fold_two]

/-- The multiplication of a monoid. -/
def mul (Z : B) : tensorColour hP (m.obj Z) (m.obj Z) ⟶ m.obj Z :=
  desc (m.isUniversalArrow_combine_op hP Z) (m.op Z (FinPtd.fold.{w} 2))
    (m.selection_combine_op hP Z)

/-- The multiplication of the components of a map. -/
theorem combine_mul (Z : B) {e : E} (q : e ⟶ (m.functor.obj Z).obj (FinPtd.of 2))
    {f g : e ⟶ (m.obj Z).1} (hf : q ≫ m.op Z (FinPtd.rho.{w} 2 0) = f)
    (hg : q ≫ m.op Z (FinPtd.rho.{w} 2 1) = g) (H : Disjoint (selection f) (selection g)) :
    combine hP f g H ≫ (m.mul hP Z).1 = q ≫ m.op Z (FinPtd.fold.{w} 2) := by
  subst hf hg
  rw [← comp_combine hP q _ _ (m.disjoint_op Z), Category.assoc, mul, fac_desc]

/-- The map from the empty pointed set. -/
def fromEmpty (a : FinPtd.{w}) : FinPtd.of 0 ⟶ a :=
  fun i => Fin.elim0 i

/-- The unit of a monoid. -/
def one (Z : B) : unitColour hP ⟶ m.obj Z :=
  desc (isUniversalArrow_unitOp hP ((m.functor.obj Z).obj (FinPtd.of 0)))
    (m.op Z (fromEmpty _)) (by
      rw [selection_unitOp, selection_op]
      funext k
      exact Fin.elim0 (cast (congrArg (fun a : FinPtd.{w} => Fin a.card) (m.obj_obj Z _)) k))

/-- The unit on any object. -/
theorem unitOp_one (Z : B) {e : E} (q : e ⟶ (m.functor.obj Z).obj (FinPtd.of 0)) :
    unitOp hP e ≫ (m.one hP Z).1 = q ≫ m.op Z (fromEmpty _) := by
  rw [← comp_unitOp hP q, Category.assoc, one, fac_desc]

theorem mul_naturality (f : Z ⟶ W) :
    m.mul hP Z ≫ m.map f = tensorMap hP (m.map f) (m.map f) ≫ m.mul hP W := by
  refine colourHom_ext (m.isUniversalArrow_combine_op hP Z) ?_
  rw [colourHom_comp_val, colourHom_comp_val, ← Category.assoc,
    m.combine_mul hP Z (𝟙 _) (Category.id_comp _) (Category.id_comp _), Category.id_comp, op_map,
    ← Category.assoc, combine_tensorMap]
  exact (m.combine_mul hP W ((m.functor.map f).app _) (m.op_map f _).symm (m.op_map f _).symm
    _).symm

theorem one_naturality (f : Z ⟶ W) : m.one hP Z ≫ m.map f = m.one hP W := by
  refine colourHom_ext (isUniversalArrow_unitOp hP ((m.functor.obj Z).obj (FinPtd.of 0))) ?_
  rw [colourHom_comp_val, ← Category.assoc, m.unitOp_one hP Z (𝟙 _), Category.id_comp, op_map,
    m.unitOp_one hP W ((m.functor.map f).app _)]

theorem op_id (Z : B) : m.op Z (𝟙 (FinPtd.of.{w} 1)) = 𝟙 (m.obj Z).1 :=
  (m.functor.obj Z).map_id _

/-- The map that selects no point gives the unit. -/
theorem op_none (Z : B) : m.op Z (a := FinPtd.of.{w} 1) (fun _ => none) =
    unitOp hP (m.obj Z).1 ≫ (m.one hP Z).1 :=
  ((m.unitOp_one hP Z ((m.functor.obj Z).map fun _ => none)).trans (m.map_op Z _ _)).symm

/-- The map from `{*, 1}` to a point of `{*, 1, 2}`. -/
def point (i : Fin 2) : FinPtd.of.{w} 1 ⟶ FinPtd.of 2 :=
  fun _ => some i

theorem point_comp_rho (i j : Fin 2) (h : i ≠ j) :
    point.{w} i ≫ FinPtd.rho 2 j = fun _ => none :=
  funext fun _ => if_neg h

theorem point_comp_rho_self (i : Fin 2) : point.{w} i ≫ FinPtd.rho 2 i = 𝟙 _ :=
  funext fun _ => (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

theorem point_comp_fold (i : Fin 2) : point.{w} i ≫ FinPtd.fold 2 = 𝟙 _ :=
  funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

theorem mul_one (Z : B) :
    tensorMap hP (𝟙 (m.obj Z)) (m.one hP Z) ≫ m.mul hP Z = (unitRight hP (m.obj Z)).hom := by
  refine colourHom_ext (isUniversalArrow_combine_unitRight hP (m.obj Z)) ?_
  rw [combine_id_unitRight, colourHom_comp_val, ← Category.assoc, combine_tensorMap]
  refine (m.combine_mul hP Z ((m.functor.obj Z).map (point 0)) ?_ ?_ _).trans ?_
  · rw [map_op, point_comp_rho_self, op_id]
    exact (Category.comp_id _).symm
  · rw [map_op, point_comp_rho _ _ (by decide), op_none]
  · rw [map_op, point_comp_fold, op_id]

theorem one_mul (Z : B) :
    tensorMap hP (m.one hP Z) (𝟙 (m.obj Z)) ≫ m.mul hP Z = (unitLeft hP (m.obj Z)).hom := by
  refine colourHom_ext (isUniversalArrow_combine_unitLeft hP (m.obj Z)) ?_
  rw [combine_id_unitLeft, colourHom_comp_val, ← Category.assoc, combine_tensorMap]
  refine (m.combine_mul hP Z ((m.functor.obj Z).map (point 1)) ?_ ?_ _).trans ?_
  · rw [map_op, point_comp_rho _ _ (by decide), op_none]
  · rw [map_op, point_comp_rho_self, op_id]
    exact (Category.comp_id _).symm
  · rw [map_op, point_comp_fold, op_id]

/-- The functor that sends a monoid to its object. -/
def colour : B ⥤ Colours hP where
  obj Z := m.obj Z
  map f := m.map f
  map_id Z := Subtype.ext (congrArg (fun t => t.app (FinPtd.of.{w} 1)) (m.functor.map_id Z))
  map_comp f g := Subtype.ext
    (congrArg (fun t => t.app (FinPtd.of.{w} 1)) (m.functor.map_comp f g))

/-- The multiplications and units of a family of commutative monoids. -/
def naturalMonoids : NaturalMonoids (m.colour hP) where
  mul Z := m.mul hP Z
  one Z := m.one hP Z
  mul_naturality f := m.mul_naturality hP f
  one_naturality f := m.one_naturality hP f
  one_mul Z := m.one_mul hP Z
  mul_one Z := m.mul_one hP Z

/-- The multiplication of a monoid is invertible if the value at the fold map is universal. -/
theorem isIso_mul (Z : B) (h : IsUniversalArrow P (m.op Z (FinPtd.fold.{w} 2))) :
    IsIso ((m.naturalMonoids hP).mul Z) :=
  (descIso (m.isUniversalArrow_combine_op hP Z) h (m.selection_combine_op hP Z)).isIso_hom

end MonoidFamily

end ComplementaryLemmas.AlgebraCoproducts
