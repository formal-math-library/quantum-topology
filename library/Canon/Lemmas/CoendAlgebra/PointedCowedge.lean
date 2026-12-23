import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.TensorCat.PointedLinear

/-!
# Cowedges of the dual bifunctor on the pointed category of a bicharacter

In the pointed braided category `TensorCat.Pointed b` of a bicharacter `b`, with the left duals
of `TensorCat.Pointed.rigidCategory`, every family of scalars `l : G → R` gives a cowedge
`(𝟙, l(x) ev_x : x ⊗ ᘁx → 𝟙)` of the bifunctor `(Y, X) ↦ X ⊗ ᘁY`
(`TensorCat.Pointed.scalarCowedge`): for `l = 1` the evaluations (`evaluationCowedge`), for an
indicator function a cowedge with a single non-zero leg (`singleCowedge`).  All scalars are
explicit: the evaluation `x ⊗ ᘁx → 𝟙` is `1` and the double braiding of `ᘁx` with `y` is
`b(-x, y) b(y, -x)`.  These are test objects for notions on the coend of a braided category
with duals that is not symmetric.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] rigidCategory

/-- The double braiding of `ᘁx` with `y` is the scalar `b(-x, y) b(y, -x)`. -/
theorem scalar_monodromy_leftDual (x y : Pointed b) :
    scalar ((β_ (ᘁx) y).hom ≫ (β_ y (ᘁx)).hom) =
      b.toFun (-x.deg) y.deg * b.toFun y.deg (-x.deg) := by
  rw [scalar_comp, scalar_braiding_hom, scalar_braiding_hom,
    deg_leftDual]

/-- Two objects of the same degree are equal. -/
theorem eq_of_deg_eq {x y : Pointed b} (h : x.deg = y.deg) : x = y := by
  cases x
  cases y
  exact congrArg _ h

/-- The cowedge with apex `𝟙` whose leg at `x` is `l(x)` times the evaluation
`x ⊗ ᘁx → 𝟙`, for a family of scalars `l` indexed by the degrees. -/
def scalarCowedge (l : G → R) : Limits.Cowedge (leftDualBifunctor (Pointed b)) :=
  Limits.Cowedge.mk (𝟙_ (Pointed b)) (fun x => l x.deg • ε_ (ᘁx) x) (fun x y f => by
    by_cases h : x.deg = y.deg
    · obtain rfl := eq_of_deg_eq h
      change x ◁ (ᘁf) ≫ (l x.deg • ε_ (ᘁx) x) = f ▷ (ᘁx) ≫ (l x.deg • ε_ (ᘁx) x)
      rw [Linear.comp_smul, Linear.comp_smul, leftAdjointMate_comp_evaluation]
    · apply hom_ext
      change scalar (x ◁ (ᘁf) ≫ (l x.deg • ε_ (ᘁx) x)) =
        scalar (f ▷ (ᘁy) ≫ (l y.deg • ε_ (ᘁy) y))
      rw [scalar_comp, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
        scalar_eq_zero f h, scalar_eq_zero (ᘁf) fun h' => h (neg_injective h').symm,
        zero_mul, zero_mul])

/-- The apex of `scalarCowedge l` is the unit object. -/
theorem scalarCowedge_pt (l : G → R) : (scalarCowedge (b := b) l).pt = 𝟙_ (Pointed b) := rfl

/-- The leg of `scalarCowedge l` at `x` is the scalar `l(x)`. -/
theorem scalar_leg_scalarCowedge (l : G → R) (x : Pointed b) :
    scalar ((scalarCowedge (b := b) l).π x) = l x.deg := by
  change scalar (l x.deg • ε_ (ᘁx) x) = _
  rw [scalar_smul, scalar_evaluation_leftDual, smul_eq_mul, mul_one]

variable (b) in
/-- The cowedge `(𝟙, ev_x : x ⊗ ᘁx → 𝟙)` of all evaluations. -/
def evaluationCowedge : Limits.Cowedge (leftDualBifunctor (Pointed b)) :=
  scalarCowedge fun _ => 1

/-- The legs of the cowedge of evaluations have scalar `1`. -/
theorem scalar_leg_evaluationCowedge (x : Pointed b) :
    scalar ((evaluationCowedge b).π x) = 1 :=
  scalar_leg_scalarCowedge _ x

variable (b) in
/-- The cowedge with apex `𝟙` whose only non-zero leg is the evaluation at the degree `g`. -/
def singleCowedge [DecidableEq G] (g : G) : Limits.Cowedge (leftDualBifunctor (Pointed b)) :=
  scalarCowedge fun x => if x = g then 1 else 0

/-- The leg of `singleCowedge b g` at `x` has scalar `1` if `x` has degree `g`, and is zero
otherwise. -/
theorem scalar_leg_singleCowedge [DecidableEq G] (g : G) (x : Pointed b) :
    scalar ((singleCowedge b g).π x) = if x.deg = g then 1 else 0 :=
  scalar_leg_scalarCowedge _ x

end Pointed

end TensorCat
