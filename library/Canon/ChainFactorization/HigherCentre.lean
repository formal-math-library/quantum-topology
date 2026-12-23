import Canon.ChainFactorization.ModuleEnvelope
import Canon.InfinityCat.SymmetricMonoidal
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.ChainFactorization.EnvelopeActions

/-!
# Actions on an algebra and its centre

The algebras of a symmetric monoidal ∞-category over an operad form a monoidal ∞-category, and an
algebra in it can act on an algebra.  Both are described without choosing that monoidal
structure: an operad is given by its symmetric monoidal envelope, and an action on an algebra
`B` is a functor of two variables, the envelope of the left module operad and the envelope of
the given operad, that is symmetric monoidal in each and is `B` at the module colour.  A centre
of `B` is a final object of the ∞-category of these actions.

## Main definitions

* `ChainFactorization.FunBitensor r p q`: the functors of two variables that are symmetric
  monoidal in each.
* `ChainFactorization.algebraActions p q B`: the ∞-category of actions on the algebra `B`.
* `ChainFactorization.IsCentre p q B Z`: the action `Z` makes its algebra a centre of `B`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-! ### Functors of two variables -/

variable {C D E V : SSet.{u}}

/-- The functors of two variables from `r : C ⟶ N(Fin_*)` and `p : D ⟶ N(Fin_*)` to
`q : V ⟶ N(Fin_*)` that are *symmetric monoidal in each variable*: inside the simplicial set of
maps from `C ⊗ D` to `V`, the simplices that lie over the smash product of `r` and `p` and all
of whose vertices send a pair of coCartesian edges to a coCartesian edge.  Where composites of
coCartesian edges are coCartesian this is the same as sending to coCartesian edges the
coCartesian edges in each variable, the other one being held at a vertex.  Such a functor sends in particular pairs of
inert edges to inert edges, as a bifunctor of ∞-operads does, but asks more than that.  In the
sources, when `r` and `p` are envelopes of two ∞-operads, they correspond to the bifunctors of
∞-operads from the two to `q`, which is not proved in this library.

See more: lurie-ha p.220
See more: lurie-ha p.212
See more: lurie-ha p.185
Convention: a bifunctor of ∞-operads is read on symmetric monoidal envelopes: inert pairs to inert edges becomes coCartesian pairs to coCartesian edges, over the smash product, a pair being one edge in each variable, the other at a point (same if edges compose); defined for all maps to pointed finite sets. -/
def FunBitensor (r : C ⟶ NFin.{u}) (p : D ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    ((ihom (C ⊗ D)).obj V).Subcomplex :=
  fibre ((ihom (C ⊗ D)).map q) (homVertexEquiv _ NFin.{u} (smashProj r p)) ⊓
    fullSubcomplex ((ihom (C ⊗ D)).obj V) {x | ∀ (e : C _⦋1⦌) (e' : D _⦋1⦌),
      IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (((homVertexEquiv (C ⊗ D) V).symm x).app _ (e, e'))}

/-! ### Actions and centres -/

variable (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The ∞-category of *actions on the algebra* `B`, for the algebras that are symmetric monoidal
functors from `p : E ⟶ N(Fin_*)`, the envelope of an operad, to `q : V ⟶ N(Fin_*)`: the
functors of the two variables, a family of objects of `LM` and an object of `E`, that are
symmetric monoidal in each and are `B` at the module colour.  Such a functor is an associative
algebra in the monoidal ∞-category of these algebras together with its left action on `B`: in
the sources this ∞-category is the fibre over `B` of left modules in that monoidal ∞-category, a
comparison which is not proved in this library.

See more: lurie-ha p.886
See more: lurie-ha p.883
Convention: the fibre product over {B} is the strict fibre of restriction to the module colour, a categorical fibration for symmetric monoidal q; left modules in the pointwise monoidal structure on algebras are written as functors of two variables symmetric monoidal in each. -/
def algebraActions (B : (FunTensor p q : SSet.{u}) _⦋0⦌) :
    ((ihom (nerve ModuleFamily.{u} ⊗ E)).obj V).Subcomplex :=
  FunBitensor moduleEnvelope p q ⊓ fibre ((MonoidalClosed.pre (moduleInclusion E)).app V) B.1

/-- The action `Z` on the algebra `B` *exhibits its algebra as a centre of* `B`: it is a final
object of the ∞-category of actions on `B`, the space of maps to it from every action being
contractible.  In the sources a centraliser of the identity of `B`, where there is one, gives
such an action; this is not proved in this library.

See more: lurie-ha p.883
See more: lurie-ha p.886
Convention: final means that every space of maps into the object is contractible; a relation, a centre being unique up to equivalence where it exists. -/
def IsCentre (B : (FunTensor p q : SSet.{u}) _⦋0⦌)
    (Z : (algebraActions p q B : SSet.{u}) _⦋0⦌) : Prop :=
  IsHomTerminal (algebraActions p q B : SSet.{u}) Z

end ChainFactorization
