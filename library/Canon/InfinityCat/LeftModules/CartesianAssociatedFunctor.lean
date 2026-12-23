import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.PresentableFibration

/-!
# Functors associated to a Cartesian fibration

A Cartesian fibration over `S` determines, for an edge `f : s ⟶ t` of `S`, a functor from the
fibre over `t` to the fibre over `s`: the end of a transformation over `f` into the inclusion of
the fibre over `t` all of whose components are Cartesian edges.  More generally `C` and `D` may be
infinity-categories equivalent to the two fibres, and the functor goes from `D` to `C`.  For the
forgetful map from the left modules to the algebras these are the functors of restriction of
scalars.

## Main definitions

* `InfinityCat.StatementNotions.IsCartesianAssociatedFunctor p f g h₀ h₁`: `g` is associated to `p`,
  the edge `f` and the equivalences `h₀` and `h₁` into the fibres; these are identities if they
  are not named.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.StatementNotions

variable {X S C D : SSet.{u}}

/-- Let `h₀` and `h₁` be equivalences from infinity-categories `C` and `D` to the fibres of
`p : X ⟶ S` over the source `s` and the target `t` of an edge `f`.  A functor `g : D ⟶ C` is
*associated to `p`, `f`, `h₀` and `h₁`* if some map from `D` times `Δ[1]` to `X`, lying over `f`,
is `g` followed by `h₀` at `0`, is `h₁` at `1`, and has a `p`-Cartesian edge at every object of
`D`.

See more: lurie-htt p.353 ; lurie-ha p.529
Convention: `p` may be any map and `f` any edge of its base; over the 1-simplex and its non-degenerate edge this is the source's condition. Equivalences not named are identities: the functor is then between the fibres themselves. An edge is Cartesian when its opposite is coCartesian for the opposite of `p`. -/
def IsCartesianAssociatedFunctor (p : X ⟶ S) {s t : S _⦋0⦌} (f : Edge s t) (g : D ⟶ C)
    (h₀ : C ⟶ (fibre p s : SSet.{u}) := by exact 𝟙 _)
    (h₁ : D ⟶ (fibre p t : SSet.{u}) := by exact 𝟙 _) : Prop :=
  IsEquivalence h₀ ∧ IsEquivalence h₁ ∧ ∃ σ : D ⊗ Δ[1] ⟶ X,
    σ ≫ p = snd D Δ[1] ≫ yonedaEquiv.symm f.edge ∧
      ι₀ ≫ σ = g ≫ h₀ ≫ (fibre p s).ι ∧ ι₁ ≫ σ = h₁ ≫ (fibre p t).ι ∧
      ∀ d : D _⦋0⦌, IsCoCartesianEdge (opFunctor.map p)
        (opObjEquiv.symm (yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ σ)))

end InfinityCat.StatementNotions
