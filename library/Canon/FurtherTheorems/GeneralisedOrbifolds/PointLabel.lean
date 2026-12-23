/-
The labels of the points of a foam with a graph of bimodules with crossings.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.RibbonGraph.CouponLabel

/-!
# The labels of points

The foam dual to a triangulated 3-manifold has a disc for every edge, a line for every triangle and
a point for every tetrahedron.  A special orbifold datum `(A, T, α, ᾱ, ψ, φ)` labels them by `A`,
`T` and `α` or `ᾱ`.  A ribbon graph of bimodules with crossings may lie on the discs, beside the
lines and points.  Then a line and the strand beside it are drawn as one ribbon, and the label of a
point is the composite of all that happens near it: the coupon of the graph, the crossings of its
strands with the lines, `α` or `ᾱ`, and weights `ψ`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.lineWith`: a line with a strand beside it.
* `FurtherTheorems.GeneralisedOrbifolds.IsPointLabel`: the label of a point.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum RibbonGraphB

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- Two lines `T` with strands `P`, `Q` on their left meet in a point `a` and go on with strands
`P'`, `Q'` on their left.  The strands meet in the coupon `g` on the left of both lines: `Q` crosses
the first line by `τ`, and `Q'` crosses it back by `τ'`. -/
def crossing {C : Type*} [Category* C] [MonoidalCategory C] {P Q P' Q' T : C}
    (τ : T ⊗ Q ⟶ Q ⊗ T) (a : T ⊗ T ⟶ T ⊗ T) (τ' : Q' ⊗ T ⟶ T ⊗ Q')
    (g : P ⊗ Q ⟶ P' ⊗ Q') : (P ⊗ T) ⊗ (Q ⊗ T) ⟶ (P' ⊗ T) ⊗ (Q' ⊗ T) :=
  𝟙 _ ⊗≫ P ◁ τ ▷ T ⊗≫ (g ⊗ₘ a) ⊗≫ P' ◁ τ' ▷ T ⊗≫ 𝟙 _

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- The line `T` with the strand `x` on its left, which may be missing, as one line `X ⊗ T`. -/
def lineWith (x : Option D.CrossingObject) : C :=
  x.elim D.T fun X => X.X ⊗ D.T

/-- The product of two colours, of which one or both may be missing and then count as `𝟙`, is that
of the list of those that are there. -/
def mergeUnits {V : Type*} [Category* V] [MonoidalCategory V] :
    ∀ x y : Option V, x.getD (𝟙_ V) ⊗ y.getD (𝟙_ V) ≅ tensorList (x.toList ++ y.toList)
  | some _, some _ => Iso.refl _
  | some X, none => ρ_ X
  | none, some Y => λ_ Y
  | none, none => λ_ (𝟙_ V)

variable [MonoidalCategory D.CrossingObject] (L : (CrossingObject.forget D).LaxMonoidal)

/-- The morphism `g` of `C` represents the morphism `f` of `C_A`.  The products of `C_A` are those
over `A`, quotients of the ones of `C` and, as `A` is a Frobenius algebra, summands of them: `g`
induces `f` on the quotients and has its image in the summand. -/
def Represents {P Q P' Q' : D.CrossingObject} (f : P ⊗ Q ⟶ P' ⊗ Q')
    (g : P.X ⊗ Q.X ⟶ P'.X ⊗ Q'.X) : Prop :=
  letI := L
  g ≫ (Functor.LaxMonoidal.μ (CrossingObject.forget D) P' Q' : _ ⟶ (P' ⊗ Q').X) =
      (Functor.LaxMonoidal.μ (CrossingObject.forget D) P Q : _ ⟶ (P ⊗ Q).X) ≫
        (CrossingObject.forget D).map f ∧
    g ≫ contraction P'.bimodule.actRight Q'.bimodule.actLeft = g

/-- A line without strand gets one of the unit colour. -/
def addStrand : ∀ x : Option D.CrossingObject, lineWith x ⟶ (x.getD (𝟙_ _)).X ⊗ D.T
  | none => letI := L
    (λ_ D.T).inv ≫
      (Functor.LaxMonoidal.ε (CrossingObject.forget D) : _ ⟶ (𝟙_ D.CrossingObject).X) ▷ D.T ≫
        contraction (𝟙_ D.CrossingObject).bimodule.actRight D.bimodule.actLeft
  | some X => 𝟙 (X.X ⊗ D.T)

/-- The **label of the point** of a tetrahedron `0 < 1 < 2 < 3` of sign `ε` in a foam with a graph
of `C_A`: the morphism `a` of `C`.

The line dual to the face without the vertex `i` has the strand `x i` on its left, which may be
missing.  The strands meet in the coupon `f` on the disc of the edge `03`: those of the lines `123`
and `012` cross the lines `013` and `023` there and back by the crossings of `C_A`.  The label is
the composite of all of this with `α` or `ᾱ`; missing strands are drawn in the unit colour and left
out again.  The region between the crossings has the point `ψ²`; of the points `ψ²` of the other
regions between strands and lines one `ψ` lies at each end, and `ψ⁻¹` at each gap between strands of
the coupon.

See more: cmrss-reshetikhin-turaev-tqfts p.20; cmrss-reshetikhin-turaev-tqfts p.21
Convention: the labels that the source puts at the points near that of the tetrahedron are composed to one. -/
def IsPointLabel (ε : ℤˣ) (x : Fin 4 → Option D.CrossingObject) (f : Arrow D.CrossingObject)
    (a : Arrow C) : Prop :=
  let X (i : Fin 4) := (x i).getD (𝟙_ D.CrossingObject)
  let M (i : Fin 4) := lineWith (x i)
  let ψ (i : Fin 4) := actRightBy (X i).bimodule.actRight D.psi.hom
  let meet (i j i' j' : Fin 4) (u u' : Fin 2) (p : D.T ⊗ D.T ⟶ D.T ⊗ D.T) : Prop :=
    ∃ (f₀ : X i ⊗ X j ⟶ X i' ⊗ X j') (g : (X i).X ⊗ (X j).X ⟶ (X i').X ⊗ (X j').X)
      (a₀ : M i ⊗ M j ⟶ M i' ⊗ M j'),
      f = Arrow.mk ((mergeUnits (x i) (x j)).inv ≫ f₀ ≫ (mergeUnits (x i') (x j')).hom) ∧
      Represents L f₀ g ∧ a = Arrow.mk a₀ ∧
      a₀ ≫ (addStrand L (x i') ⊗ₘ addStrand L (x j')) =
        (addStrand L (x i) ⊗ₘ addStrand L (x j)) ≫
          crossing (D.T ◁ ψ j ≫ (X j).tauBar u) (D.weightLeft ▷ D.T ≫ p)
            ((X j').tau u' ≫ D.T ◁ ψ j') g
  if ε = 1 then meet 2 0 1 3 1 0 D.alpha else meet 1 3 2 0 0 1 D.alphaBar

end FurtherTheorems.GeneralisedOrbifolds

end
