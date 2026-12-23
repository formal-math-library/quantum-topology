/-
Homotopy fibres of maps of multisimplicial spaces.
-/
import Canon.HigherCat.ArrowSpace

/-!
# Homotopy fibres of maps of multisimplicial spaces

## Main definitions

* `HigherCat.Bridge.pointMap`: the degenerate images of an object at all levels.
* `HigherCat.Bridge.fibre`: the homotopy fibre of a map over an object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The constant diagram on a point. -/
abbrev point (n : ℕ) : NUpleSimplicialSpace.{u} n :=
  (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]

/-- The degenerate images of an object at all levels. -/
def pointMap (X : NUpleSimplicialSpace.{u} n) (p : X.Obj) : point n ⟶ X where
  app K := SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) p)
  naturality K L φ := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    rw [show toZero L.unop = φ.unop ≫ toZero K.unop from hom_zeroIndex_ext _ _, op_comp,
      X.map_comp]
    rfl

/-- The homotopy fibre of a map over an object. -/
noncomputable abbrev fibre {A B : NUpleSimplicialSpace.{u} n} (φ : A ⟶ B) (p : B.Obj) :
    NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor φ (pointMap B p)

end HigherCat.Bridge
