/-
Coordinates and multiplications of planes along an inclusion of properties of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.MotionLaws

/-!
# Coordinates from a restricted functor

A functor on the families with a property restricts to the families with a stronger one.  As
coordinates and multiplications of planes only use the families of planes, those of the restricted
functor are ones of the functor.

## Main definitions

* `DiskFunctor.ofLE`: the restricted functor.
* `PlaneCoordinates.ofLE`, `PlaneMultiplication.ofLE`: coordinates and multiplications.

## Main results

* `PlaneMultiplication.IsBalanced.ofLE`: balance is kept.
-/

universe vA uA v u vC uC w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P P' : C → Prop}

/-- An object with the stronger property as one with the weaker. -/
abbrev leObj (hP : ∀ X, P' X → P X) (X : {X : C // P' X}) : {X : C // P X} :=
  ⟨X.1, hP _ X.2⟩

/-- The functor restricted to the objects with a stronger property. -/
abbrev ofLE (F : DiskFunctor.{v, u} hC P) (hP : ∀ X, P' X → P X) :
    DiskFunctor.{v, u} hC P' where
  obj X := F.obj (leObj hP X)
  map X Y := F.map (leObj hP X) (leObj hP Y)
  mapId X := F.mapId (leObj hP X)
  mapComp {X Y Z} := F.mapComp (D := leObj hP X) (D' := leObj hP Y) (D'' := leObj hP Z)
  mapComp_left {X Y Z} :=
    F.mapComp_left (D := leObj hP X) (D' := leObj hP Y) (D'' := leObj hP Z)
  mapComp_right {X Y Z} :=
    F.mapComp_right (D := leObj hP X) (D' := leObj hP Y) (D'' := leObj hP Z)
  mapComp_assoc {X Y Z W} := F.mapComp_assoc (D₀ := leObj hP X) (D₁ := leObj hP Y)
    (D₂ := leObj hP Z) (D₃ := leObj hP W)
  mapId_comp {X Y} := F.mapId_comp (D := leObj hP X) (D' := leObj hP Y)
  mapComp_id {X Y} := F.mapComp_id (D := leObj hP X) (D' := leObj hP Y)

/-- An element of the restriction as an element. -/
abbrev leElement {F : DiskFunctor.{v, u} hC P} (hP : ∀ X, P' X → P X)
    (X : (F.ofLE hP).Elements) : F.Elements :=
  ⟨leObj hP X.base, X.fibre⟩

/-- A morphism of elements of the restriction as one of elements. -/
abbrev leHom {F : DiskFunctor.{v, u} hC P} (hP : ∀ X, P' X → P X)
    {X Y : (F.ofLE hP).Elements} (f : X ⟶ Y) : leElement hP X ⟶ leElement hP Y :=
  ⟨Elements.Hom.base (X := X) (Y := Y) f, Elements.Hom.fibre (X := X) (Y := Y) f⟩

theorem leHom_comp {F : DiskFunctor.{v, u} hC P} (hP : ∀ X, P' X → P X)
    {X Y Z : (F.ofLE hP).Elements} (f : X ⟶ Y) (g : Y ⟶ Z) :
    leHom hP (f ≫ g) = leHom hP f ≫ leHom hP g :=
  rfl

end DiskFunctor

open DiskFunctor DiskFunctor.Elements MonoidalCategory

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P P' : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  (hP : ∀ X, P' X → P X) {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]

/-- Coordinates for the restriction, as coordinates. -/
def PlaneCoordinates.ofLE (K : PlaneCoordinates (F.ofLE hP) A) : PlaneCoordinates F A :=
  ⟨fun n => hP _ (K.mem n), K.one, K.mult, K.projIso, K.fullyFaithful⟩

/-- Picking is kept. -/
theorem PlaneCoordinates.leHom_sel (K : PlaneCoordinates (F.ofLE hP) A) {m n : ℕ}
    (σ : Fin n → Fin m) (hσ : Function.Injective σ) (x : Fin m → A) (y : Fin n → A)
    (h : ∀ j, x (σ j) = y j) :
    leHom hP (K.sel σ hσ x y h) = (K.ofLE hP).sel σ hσ x y h :=
  (K.ofLE hP).hom_ext fun j => (congrArg (leHom hP) (K.sel_π hσ x y h j)).trans
    ((K.ofLE hP).sel_π hσ x y h j).symm

variable [MonoidalCategory A] {K : PlaneCoordinates (F.ofLE hP) A}

/-- A multiplication for the restriction, as a multiplication. -/
def PlaneMultiplication.ofLE (O : PlaneMultiplication K) : PlaneMultiplication (K.ofLE hP) where
  mul x := leHom hP (O.mul x)
  mul_base := O.mul_base
  isIso_mul := O.isIso_mul
  mul_natural φ := congrArg (leHom hP) (O.mul_natural φ)
  unit x := leHom hP (O.unit x)
  unit_base := O.unit_base
  isIso_unit := O.isIso_unit
  unit_natural φ := congrArg (leHom hP) (O.unit_natural φ)

theorem PlaneMultiplication.leHom_fuseHom (O : PlaneMultiplication K) {r : ℕ}
    (x : Fin (r + 2) → A) : leHom hP (O.fuseHom x) = (O.ofLE hP).fuseHom x :=
  (K.ofLE hP).hom_ext_πTo (Fin.cases
    ((congrArg (leHom hP) (O.fuseHom_πTo_zero x rfl)).trans
      ((O.ofLE hP).fuseHom_πTo_zero x rfl).symm)
    fun j => (congrArg (leHom hP) (O.fuseHom_πTo_succ x j rfl)).trans
      ((O.ofLE hP).fuseHom_πTo_succ x j rfl).symm)

theorem PlaneMultiplication.leHom_dropHom (O : PlaneMultiplication K) {r : ℕ}
    (x : Fin r → A) : leHom hP (O.dropHom x) = (O.ofLE hP).dropHom x :=
  (K.ofLE hP).hom_ext_πTo (Fin.cases
    ((congrArg (leHom hP) (O.dropHom_πTo_zero x rfl)).trans
      ((O.ofLE hP).dropHom_πTo_zero x rfl).symm)
    fun j => (congrArg (leHom hP) (O.dropHom_πTo_succ x j rfl)).trans
      ((O.ofLE hP).dropHom_πTo_succ x j rfl).symm)

theorem PlaneMultiplication.leHom_fuseTo (O : PlaneMultiplication K) {r : ℕ}
    (X : Fin (r + 2) → A) (Y : Fin (r + 1) → A) (h : (Canon.DiscTuple.merge A r).obj X = Y) :
    leHom hP (O.fuseTo X Y h) = (O.ofLE hP).fuseTo X Y h :=
  congrArg (· ≫ Elements.lift (((K.ofLE hP).mult (r + 1)).map (eqToHom h)))
    (O.leHom_fuseHom hP X)

theorem PlaneMultiplication.leHom_dropTo (O : PlaneMultiplication K) {r : ℕ}
    (X : Fin r → A) (Y : Fin (r + 1) → A) (h : (Canon.DiscTuple.addUnit A r).obj X = Y) :
    leHom hP (O.dropTo X Y h) = (O.ofLE hP).dropTo X Y h :=
  congrArg (· ≫ Elements.lift (((K.ofLE hP).mult (r + 1)).map (eqToHom h)))
    (O.leHom_dropHom hP X)

theorem PlaneMultiplication.leHom_assocLeft (O : PlaneMultiplication K) (a b c : A) {r : ℕ}
    (T : Fin r → A) :
    leHom hP (O.assocLeft a b c T) = (O.ofLE hP).assocLeft a b c T :=
  congrArg₂ (fun f g => f ≫ g ≫ Elements.lift (((K.ofLE hP).mult (r + 1)).map
    (Canon.DiscTuple.consIso (α_ a b c) T).hom))
    (O.leHom_fuseTo hP _ _ _) (O.leHom_fuseTo hP _ _ _)

theorem PlaneMultiplication.leHom_assocRight (O : PlaneMultiplication K) (a b c : A) {r : ℕ}
    (T : Fin r → A) :
    leHom hP (O.assocRight a b c T) = (O.ofLE hP).assocRight a b c T := by
  rw [PlaneMultiplication.assocRight, leHom_comp, leHom_comp, leHom_comp, O.leHom_fuseTo hP,
    O.leHom_fuseTo hP, K.leHom_sel hP, K.leHom_sel hP]
  rfl

theorem PlaneMultiplication.leHom_unitLeftWord (O : PlaneMultiplication K) (a : A) {r : ℕ}
    (T : Fin r → A) :
    leHom hP (O.unitLeftWord a T) = (O.ofLE hP).unitLeftWord a T :=
  congrArg₂ (fun f g => f ≫ g ≫ Elements.lift (((K.ofLE hP).mult (r + 1)).map
    (Canon.DiscTuple.consIso (λ_ a) T).hom))
    (O.leHom_dropTo hP _ _ _) (O.leHom_fuseTo hP _ _ _)

theorem PlaneMultiplication.leHom_unitRightWord (O : PlaneMultiplication K) (a : A) {r : ℕ}
    (T : Fin r → A) :
    leHom hP (O.unitRightWord a T) = (O.ofLE hP).unitRightWord a T :=
  congrArg₂ (fun f g => f ≫ (K.ofLE hP).sel _ (Canon.swapFirst r).symm.injective _ _
      (cons_swapFirst_symm (𝟙_ A) a T) ≫ g ≫ Elements.lift (((K.ofLE hP).mult (r + 1)).map
    (Canon.DiscTuple.consIso (ρ_ a) T).hom))
    (O.leHom_dropTo hP _ _ _) (O.leHom_fuseTo hP _ _ _)

variable [BraidedCategory A]

theorem PlaneMultiplication.leHom_braidLeft (O : PlaneMultiplication K) (a b : A) {r : ℕ}
    (T : Fin r → A) :
    leHom hP (O.braidLeft a b T) = (O.ofLE hP).braidLeft a b T :=
  congrArg (· ≫ Elements.lift (((K.ofLE hP).mult (r + 1)).map
    (Canon.DiscTuple.consIso (β_ a b) T).hom)) (O.leHom_fuseTo hP _ _ _)

omit [BraidedCategory A] in
theorem PlaneMultiplication.leHom_braidRight (O : PlaneMultiplication K) (a b : A) {r : ℕ}
    (T : Fin r → A) :
    leHom hP (O.braidRight a b T) = (O.ofLE hP).braidRight a b T :=
  congrArg ((K.ofLE hP).sel _ (Canon.swapFirst r).symm.injective _ _
    (cons_swapFirst_symm a b T) ≫ ·) (O.leHom_fuseTo hP _ _ _)

variable [Canon.BalancedBraided A]

/-- A balanced multiplication for the restriction is balanced. -/
theorem PlaneMultiplication.IsBalanced.ofLE {O : PlaneMultiplication K} (h : O.IsBalanced) :
    (O.ofLE hP).IsBalanced where
  assoc a b c g γ ht :=
    (move_ext (O.leHom_assocRight hP a b c _).symm γ γ fun _ => rfl).trans
      ((congrArg (leHom hP) (h.assoc a b c g γ ht)).trans (O.leHom_assocLeft hP a b c _))
  unit_left a g γ ht :=
    (congrArg (leHom hP) (h.unit_left a g γ ht)).trans (O.leHom_unitLeftWord hP a _)
  unit_right a g γ ht :=
    (congrArg (leHom hP) (h.unit_right a g γ ht)).trans (O.leHom_unitRightWord hP a _)
  braiding a b g γ ht :=
    (move_ext (O.leHom_braidRight hP a b _).symm γ γ fun _ => rfl).trans
      ((congrArg (leHom hP) (h.braiding a b g γ ht)).trans (O.leHom_braidLeft hP a b _))
  twist a g γ ht := congrArg (leHom hP) (h.twist a g γ ht)

end FactorizationHomology.Bridge

end
