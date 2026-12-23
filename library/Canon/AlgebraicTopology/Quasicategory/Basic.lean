import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

universe u

open CategoryTheory CartesianMonoidalCategory Limits Simplicial

namespace SSet

structure HornFiller {X : SSet.{u}} {n : ℕ} {k : Fin (n + 1)} (σ₀ : (Λ[n, k] : SSet.{u}) ⟶ X) where
  simplex : Δ[n] ⟶ X
  fac : Λ[n, k].ι ≫ simplex = σ₀

def trivialFibrations : MorphismProperty SSet.{u} :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp

def Edge.Homotopic {X : SSet.{u}} {x y : X _⦋0⦌} (f g : Edge x y) : Prop :=
  Nonempty (Edge.CompStruct f (.id y) g) ∨ Nonempty (Edge.CompStruct g (.id y) f) ∨
    Nonempty (Edge.CompStruct (.id x) f g) ∨ Nonempty (Edge.CompStruct (.id x) g f)

noncomputable def homSpace (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} :=
  pullback
    (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X))
    (lift (const (X := Δ[0]) x) (const y))

end SSet
