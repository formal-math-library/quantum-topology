/-
Graphical calculus in bordisms.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.RibbonGraph.Deformation
import Canon.Skein.Module.RibbonCoefficients

/-!
# Graphical calculus in bordisms

A ribbon graph in a bordism, coloured by a linear ribbon category, may be changed by a
diffeomorphism of the bordism and by graphical calculus: in an embedded cube, a combination of
ribbon diagrams whose value in the category is zero may be added.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsSkeinRelation`: the relations of graphical calculus.
* `FurtherTheorems.GeneralisedOrbifolds.skeinRelations`: what vanishes by these relations.
* `FurtherTheorems.GeneralisedOrbifolds.IsEqualInCalculus`: equality up to these relations.
-/

open BordismB CategoryTheory DGGPR RibbonGraphB Set
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type*} [CommRing k] {V : Type*} [Category* V] [Preadditive V] [Linear k V]
  [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] (θ : 𝟭 V ≅ 𝟭 V)
  {S S' : DecoratedSurface V}

/-- The graphs `R i` in the bordism `W`, with the coefficients `c i`, form a **skein relation** of
the ribbon category `V` with twist `θ`: they agree outside an embedded cube, where they show ribbon
diagrams `D i` with the same ends that can be deformed to expressions `E i` in elementary graphs,
and the sum of the values of these expressions with the coefficients `c i` is zero in `V`. -/
def IsSkeinRelation {W : BordismB S.surface S'.surface} {n : ℕ} (c : Fin n → k)
    (R : Fin n → CobordismGraph (S := S) (S' := S') W) : Prop :=
  ∃ (β : ℝ × ℝ × ℝ → W.carrier) (X Y : FreeMonoidalCategory (V × Bool))
    (D : Fin n → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (E : Fin n → RibbonDiagramB V X Y),
    let cube := β '' Icc 0 1
    IsOrientedCube W.orientation β ∧
    (∀ i j, ManifoldFigure.part (R i).figure cubeᶜ = ManifoldFigure.part (R j).figure cubeᶜ) ∧
    (∀ i, ManifoldFigure.part (R i).figure cube = Figure.image (𝓡∂ (2 + 1)) β (D i).figure) ∧
    (∀ i, ∃ D', (D i).IsDeformableTo D' ∧ D'.figure = (E i).figure) ∧
    ∑ i, c i • (E i).eval θ = 0

variable (k S S') in
/-- The combinations of bordisms from `S` to `S'` with graphs that **vanish in graphical calculus**:
those spanned by differences of diffeomorphic bordisms with graphs and by skein relations. -/
def skeinRelations : Submodule k (DecoratedCobordism S S' →₀ k) :=
  Submodule.span k
    ({x | ∃ M M' : DecoratedCobordism S S', M.IsDiffeomorphic M' ∧
        x = Finsupp.single M 1 - Finsupp.single M' 1} ∪
      {x | ∃ (W : BordismB S.surface S'.surface) (w : ℤ) (n : ℕ) (c : Fin n → k)
        (R : Fin n → CobordismGraph (S := S) (S' := S') W), IsSkeinRelation θ c R ∧
        x = ∑ i, Finsupp.single ⟨W, R i, w⟩ (c i)})

variable (k) in
/-- Two bordisms with `V`-coloured ribbon graphs are **equal by graphical calculus** in the
`k`-linear ribbon category `V` with twist `θ`: the bordisms are equivalent, and the difference of
the two vanishes in graphical calculus.

See more: cmrss-reshetikhin-turaev-tqfts p.14
Convention: calculus is linear in the coupons and includes diffeomorphisms of bordisms; `θ` may be any automorphism of the identity. -/
def IsEqualInCalculus (M M' : DecoratedCobordism S S') : Prop :=
  M.toBordismB.Equiv M'.toBordismB ∧
    Finsupp.single M 1 - Finsupp.single M' 1 ∈ skeinRelations k θ S S'

end FurtherTheorems.GeneralisedOrbifolds

end
