/-
A representative of a 2-morphism of the componentwise-signature bordism bicategory over the circle.
-/
import Canon.Bordism.Circle
import Canon.Lemmas.Bordism.CapDecomposition
import Canon.Lemmas.Bordism.CircleProduct
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.Bordism.SignatureTorus
import Canon.Lemmas.Bordism.TwoCylinderUnit
import Canon.Lemmas.Bordism.TwoDim

/-!
# A representative over the circle

The 3-torus is closed up from the cylinder over the cylinder over the circle: the two 1-morphisms
of the cylinder over the circle bound `S¹ × W`, for a torus `W` without a disc, and the solid torus
`S¹ × D²`, and these two 3-manifolds make up `S¹ × S¹ × S¹`, which bounds `S¹ × (S¹ × D²)`.

## Main results

* `BordismB.CSig.exists_twoHom_circle`: a representative of a 2-morphism between two 1-morphisms
  between objects over the circle.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace CSig

open ClosedOrientedManifold (empty)

/-- The cylinder over a gluing of two bordisms is a horizontal gluing of the cylinders over them. -/
private theorem isHorizontalGluing_cylinder {M N P : ClosedOrientedManifold 1}
    {S : BordismB M N} {S' : BordismB N P} {A : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} (h : IsGluing S S' A a₁ a₂) :
    TwoBordism.IsHorizontalGluing (TwoBordism.cylinder S) (TwoBordism.cylinder S')
      (TwoBordism.cylinder A) a₁ a₂ a₁ a₂ (Prod.map id a₁) (Prod.map id a₂) :=
  ⟨h, h,
    ⟨⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
      ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
      ⟨h.range_prodMap_union, h.prodMap_eq_prodMap_iff⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_left q hq, h.preservesAt_prodMap_left q hq⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_right q hq, h.preservesAt_prodMap_right q hq⟩,
      h.isLocalDiffeomorphAt_cylinder_bicollar,
      TwoBordism.isFaceCollar_outCollar _, TwoBordism.isFaceCollar_inCollar _⟩,
    h.exists_cylinder_inCollar, h.exists_cylinder_outCollar,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- There is a representative of a 2-morphism between two 1-morphisms between objects over the
circle: its bordism is the cylinder over the cylinder over the circle, closed up to the 3-torus. -/
theorem exists_twoHom_circle : ∃ (A B : Obj) (f g : Hom A B) (_ : TwoHom f g),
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
  let g : Hom ⟨circle, W, hcomp _⟩ ⟨circle, disc, hcomp _⟩ :=
    { f with
      bounding := SolidTorus.solidTorus
      componentwise := SolidTorus.isComponentwise_solidTorus }
  obtain ⟨l₁, l₂, hl⟩ := TwoBordism.exists_isVerticalGluing_cylinder_right f.bounding
  exact ⟨_, _, f, g,
    { bordism := TwoBordism.cylinder (cylinder circle)
      closed := TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1))
        (emptyBordism (empty 1) (empty 1)) SolidTorus.ThreeTorus
        SolidTorus.threeTorusOrientation
      inclSource := Prod.map id j₁ ∘ l₁
      inclIn := Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₁ ∘ Prod.map id a₁
      inclBordism := Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₁ ∘ Prod.map id a₂
      inclOut := Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₂
      inclTarget := Prod.map id j₂
      isClosedUp := ⟨W, W, TwoBordism.cylinder W, TwoBordism.cylinder SolidTorus.torus,
        f.bounding, a₁, a₂, a₁, a₂, j₁, j₁, Prod.map id a₁, Prod.map id a₂, Prod.map id j₁,
        Prod.map id j₂, l₁, l₂, Prod.map id j₁, isHorizontalGluing_cylinder ha,
        isHorizontalGluing_cylinder h, ⟨rfl, rfl, rfl, rfl⟩, hl,
        CircleProduct.isSeamGluing_prodMap h, rfl, rfl, rfl, rfl⟩
      bounding := SolidTorus.bounding
      componentwise := SolidTorus.isComponentwise_bounding }, rfl, rfl⟩

end CSig

end BordismB
