/-
A 1-morphism of the componentwise-signature bordism bicategory out of the circle.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.CapDecomposition
import Canon.Lemmas.Bordism.CircleProduct
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoDim

/-!
# A cell with bounding manifolds over the circle

The cylinder over the circle, closed up to a torus by a one-holed torus at one end and a disc at
the other, and bounded by a solid torus, is a 1-morphism of the componentwise-signature bordism
bicategory whose ends have points.

## Main results

* `BordismB.CSig.exists_hom_circle`: a 1-morphism between two objects over the circle.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace CSig

open ClosedOrientedManifold (empty)

/-- There is a 1-morphism between two objects whose 1-manifolds are the circle. -/
theorem exists_hom_circle : ∃ (A B : Obj) (_ : Hom A B),
    A.manifold = circle ∧ B.manifold = circle := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  have := connectedSpace_circle
  have := connectedSpace_disc
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  obtain ⟨a₁, a₂, ha⟩ := exists_isGluing_self_cylinder W
  have hcomp : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [ConnectedSpace P]
      [PreconnectedSpace Q] (i : P → Q), IsComponentwise i := fun i =>
    ⟨fun w => ⟨Classical.arbitrary _, by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩,
      fun x y _ => by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  have := CircleProduct.connectedSpace_circleProd W (emptyBordism (empty 1) (empty 1))
  let f : Hom ⟨circle, W, hcomp _⟩ ⟨circle, disc, hcomp _⟩ :=
    { bordism := cylinder circle
      closed := SolidTorus.torus
      inclIn := j₁ ∘ a₁
      inclBordism := j₁ ∘ a₂
      inclOut := j₂
      isClosedUp := ⟨W, a₁, a₂, j₁, ha, h, rfl, rfl⟩
      bounding := CircleProduct.circleProd W (emptyBordism (empty 1) (empty 1))
      componentwise := hcomp _ }
  exact ⟨_, _, f, rfl, rfl⟩

end CSig

end BordismB
