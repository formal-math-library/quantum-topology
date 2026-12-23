import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Defs

namespace DeEquivariantizationDefsSanity

open CategoryTheory MonoidalCategory

/-- `ℤ/2` under multiplication, as a monoid object of types. -/
local instance monObjZ2 : MonObj (ZMod 2) where
  one := TypeCat.ofHom fun _ => 1
  mul := TypeCat.ofHom fun p : ZMod 2 × ZMod 2 => p.1 * p.2
  one_mul := ConcreteCategory.hom_ext _ _ fun p : PUnit × ZMod 2 => one_mul p.2
  mul_one := ConcreteCategory.hom_ext _ _ fun p : ZMod 2 × PUnit => mul_one p.1
  mul_assoc := ConcreteCategory.hom_ext _ _ fun p : (ZMod 2 × ZMod 2) × ZMod 2 =>
    mul_assoc p.1.1 p.1.2 p.2

/-- THE MODEL: `A = ℤ/2` under multiplication in `Type`, a central commutative algebra through
the braiding of `Type`. -/
def algZ2 : CentralCommAlgebra (Type) where
  obj := Center.ofBraidedObj (ZMod 2)
  monObj := monObjZ2
  mul_central _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  one_central _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  mul_comm := ConcreteCategory.hom_ext _ _ fun p : ZMod 2 × ZMod 2 => mul_comm p.2 p.1

/-- The regular module `A = ℤ/2` of the model. -/
abbrev R : Mod (Type) algZ2.obj.1 := Mod.regular algZ2.obj.1

/-- VALUE of the right action: `m ⊗ a ↦ a m`; at `m = 1`, `a = 0` it is `0`. -/
theorem rightAct_value : algZ2.rightAct R ((1 : ZMod 2), (0 : ZMod 2)) = (0 : ZMod 2) := rfl

/-- VALUE of the first map of the pair of (68), `m ⊗ a ⊗ n ↦ ma ⊗ n`: at `(1, 0, 1)` it is
`(0, 1)`. -/
theorem pairL_value :
    algZ2.pairL R R (((1 : ZMod 2), (0 : ZMod 2)), (1 : ZMod 2)) = ((0 : ZMod 2), (1 : ZMod 2)) :=
  rfl

/-- VALUE of the second map of the pair of (68), `m ⊗ a ⊗ n ↦ m ⊗ an`: at `(1, 0, 1)` it is
`(1, 0)`. -/
theorem pairR_value :
    algZ2.pairR R R (((1 : ZMod 2), (0 : ZMod 2)), (1 : ZMod 2)) = ((1 : ZMod 2), (0 : ZMod 2)) :=
  rfl

/-- The pair of (68) is not one map twice at `A = ℤ/2`. -/
theorem pairL_ne_pairR : algZ2.pairL R R ≠ algZ2.pairR R R := fun h => by
  have h1 := congrArg (fun f => (f (((1 : ZMod 2), (0 : ZMod 2)), (1 : ZMod 2)) :
    ZMod 2 × ZMod 2)) h
  have h2 : ((0 : ZMod 2), (1 : ZMod 2)) = ((1 : ZMod 2), (0 : ZMod 2)) := h1
  exact absurd h2 (by decide)

/-- VALUE of the first printed map, `A ⊗ A` acting on `M₁ ⊗ M₂`: `(m₁ ⊗ m₂)(a ⊗ b) ⊗ c =
m₁a ⊗ m₂b ⊗ c`; at `m₁ = m₂ = 1`, `a = 0`, `b = c = 1` it is `(0, 1, 1)`. -/
theorem printedPairL_value :
    algZ2.printedPairL R R
        ((((1 : ZMod 2), (1 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))), (1 : ZMod 2)) =
      (((0 : ZMod 2), (1 : ZMod 2)), (1 : ZMod 2)) :=
  rfl

/-- VALUE of the second printed map, `A ⊗ A` acting on `A`: `x ⊗ (a ⊗ b) ⊗ c = x ⊗ abc`; at the
same point it is `(1, 1, 0)`. -/
theorem printedPairR_value :
    algZ2.printedPairR R R
        ((((1 : ZMod 2), (1 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))), (1 : ZMod 2)) =
      (((1 : ZMod 2), (1 : ZMod 2)), (0 : ZMod 2)) :=
  rfl

/-- At `A = ℤ/2` no `μ R R` of any `TargetData` is invertible: it coequalizes a pair of two
different maps. -/
theorem not_isIso_mu (m : MonoidalCategory (Mod (Type) algZ2.obj.1)) (t : algZ2.TargetData m) :
    ¬ IsIso (t.mu R R) := fun _ =>
  pairL_ne_pairR ((cancel_mono (t.mu R R)).mp (t.condition R R))

end DeEquivariantizationDefsSanity
