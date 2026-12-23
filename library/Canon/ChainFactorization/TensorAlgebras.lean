import Canon.ChainFactorization.HigherCentre
import Canon.ChainFactorization.HigherCentre.LeftModules
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The tensor product of algebras

The algebras over an ∞-operad in a symmetric monoidal ∞-category form a symmetric monoidal
∞-category under the pointwise tensor product.

## Main definitions

* `ChainFactorization.tensorAlgebras o q`: the algebras over `o` with their tensor product.
* `ChainFactorization.tensorAlgebras.toBifunctor M o q`: the maps to it as functors of two variables.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat Limits

noncomputable section

namespace ChainFactorization

variable {O V : SSet.{u}}

/-! ### The tensor product of algebras -/

/-- The map from `N(Fin_*)` to the maps from `O` to `N(Fin_*)` that sends the pointed set `⟨m⟩` to
`x ↦ ⟨m⟩ ∧ o x`. -/
def smashWith (o : O ⟶ NFin.{u}) : NFin.{u} ⟶ (ihom O).obj NFin.{u} :=
  curry ((β_ O NFin.{u}).hom ≫ smashProj (𝟙 _) o)

/-- The total space `Alg_O(V)^⊗` of the algebras in `q : V ⟶ N(Fin_*)` over the ∞-operad
`o : O ⟶ N(Fin_*)`, with their pointwise tensor product.  A simplex over the simplex `s` of pointed
finite sets is a family of maps from `O` to `V` that lies over `x ↦ s ∧ o x`, such that at every
vertex of the family the map sends inert edges to inert edges.  So a vertex over `⟨1⟩` is an algebra
over `O`, and one over `⟨m⟩` stands for `m` algebras. -/
def tensorAlgebras (o : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    (pullback ((ihom O).map q) (smashWith o)).Subcomplex :=
  fullSubcomplex _ {v | ∀ e : O _⦋1⦌, IsInertEdgeOver o e → IsInertEdgeOver q
    (((homVertexEquiv O V).symm
      ((pullback.fst ((ihom O).map q) (smashWith o)).app _ v)).app _ e)}

/-- The map from `Alg_O(V)^⊗` to the nerve of pointed finite sets. -/
def tensorAlgebras.proj (o : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    (tensorAlgebras o q : SSet.{u}) ⟶ NFin.{u} :=
  (tensorAlgebras o q).ι ≫ pullback.snd _ _

/-- The maps from `O` to `V` that the simplices of `Alg_O(V)^⊗` consist of. -/
def tensorAlgebras.maps (o : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    (tensorAlgebras o q : SSet.{u}) ⟶ (ihom O).obj V :=
  (tensorAlgebras o q).ι ≫ pullback.fst _ _

/-- The maps `F` from `M` to `Alg_O(V)^⊗` as functors of two variables `(x, y) ↦ F(x)(y)`. -/
def tensorAlgebras.toBifunctor (M : SSet.{u}) (o : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    (ihom M).obj (tensorAlgebras o q : SSet.{u}) ⟶ (ihom (M ⊗ O)).obj V :=
  curry ((β_ M O).hom ▷ _ ≫ (α_ O M _).hom ≫
    O ◁ ((ihom.ev M).app _ ≫ tensorAlgebras.maps o q) ≫ (ihom.ev O).app V)

end ChainFactorization
