import Canon.AlgebraicGeometry.Spectral.FiniteFlat
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Pair edges and corepresentability from bijectivity
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

/-- An edge of a product, from an edge of each factor. -/
def pairEdge {X Y : SSet.{u}} {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌} (e : SSet.Edge x x')
    (f : SSet.Edge y y') : (X ⊗ Y).Edge (x, y) (x', y') :=
  .mk (e.edge, f.edge) (Prod.ext e.src_eq f.src_eq) (Prod.ext e.tgt_eq f.tgt_eq)

/-- An element of a functor to sets that is universal corepresents it. -/
def corepresentableByOfBijective {D : Type*} [Category* D] {F : D ⥤ Type*} {S : D}
    (x : F.obj S) (h : ∀ Y, Function.Bijective fun f : S ⟶ Y => F.map f x) :
      F.CorepresentableBy S where
  homEquiv := Equiv.ofBijective _ (h _)
  homEquiv_comp g f := by
    simp

end ComplementaryLemmas.FiniteFlat

end
