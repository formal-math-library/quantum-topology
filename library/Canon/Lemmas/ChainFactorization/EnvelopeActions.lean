import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.ChainFactorization.ModuleEnvelope

/-!
# Actions on an algebra, read on symmetric monoidal envelopes

A bifunctor of ∞-operads extends to the symmetric monoidal envelopes of its two variables, as a
functor that is symmetric monoidal in each of them.  Actions on an algebra have such a form too, in
which the centre of an algebra is computed.

## Main definitions

* `ChainFactorization.envelopeBifunctors r p q`: the functors of two variables that are symmetric
  monoidal in each.
* `ChainFactorization.envelopeActions p q B`: the actions on `B` among them.
* `ChainFactorization.IsEnvelopeCentre p q B Z`: the action `Z` is final among them.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace ChainFactorization

variable {C D E V : SSet.{u}}

/-- The functors of two variables from `r : C ⟶ N(Fin_*)` and `p : D ⟶ N(Fin_*)` to
`q : V ⟶ N(Fin_*)` that are symmetric monoidal in each variable: those over the smash product of `r`
and `p` that send every pair of coCartesian edges to a coCartesian edge. -/
def envelopeBifunctors (r : C ⟶ NFin.{u}) (p : D ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    ((ihom (C ⊗ D)).obj V).Subcomplex :=
  fibre ((ihom (C ⊗ D)).map q) (homVertexEquiv _ NFin.{u} (smashProj r p)) ⊓
    fullSubcomplex ((ihom (C ⊗ D)).obj V) {x | ∀ (e : C _⦋1⦌) (e' : D _⦋1⦌),
      IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (((homVertexEquiv (C ⊗ D) V).symm x).app _ (e, e'))}

/-- The inclusion `x ↦ (𝔪, x)` of `E` at the module colour `𝔪` of the left module operad. -/
def moduleInclusion (E : SSet.{u}) : E ⟶ nerve ModuleFamily.{u} ⊗ E :=
  lift (SSet.const (nerveEquiv.symm ModuleFamily.module)) (𝟙 E)

variable (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The actions on the symmetric monoidal functor `B`: the functors of the two variables, a family
of objects of `LM` and an object of `E`, that are symmetric monoidal in each and are `B` at the
module colour. -/
def envelopeActions (B : (FunTensor p q : SSet.{u}) _⦋0⦌) :
    ((ihom (nerve ModuleFamily.{u} ⊗ E)).obj V).Subcomplex :=
  envelopeBifunctors moduleEnvelope p q ⊓
    fibre ((MonoidalClosed.pre (moduleInclusion E)).app V) B.1

/-- The action `Z` on `B` is final among the actions on `B` on the envelopes. -/
def IsEnvelopeCentre (B : (FunTensor p q : SSet.{u}) _⦋0⦌)
    (Z : (envelopeActions p q B : SSet.{u}) _⦋0⦌) : Prop :=
  IsHomTerminal (envelopeActions p q B : SSet.{u}) Z

end ChainFactorization
