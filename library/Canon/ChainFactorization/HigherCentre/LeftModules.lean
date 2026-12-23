import Canon.ChainFactorization.HigherCentre
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Left modules in the algebras over an ∞-operad

The algebras over an ∞-operad `O` in a symmetric monoidal ∞-category form a symmetric monoidal
∞-category under the pointwise tensor product, and so an ∞-category that is left-tensored over
itself.  A left module in it is a section, over the ∞-operad `LM`, of the family of ∞-categories
that describes this.  It consists of two algebras over `O`, of which the first is moreover an
associative algebra in the algebras over `O` and acts on the second.  The centre of an algebra `B`
over `O` is a final object among the left modules whose second algebra is `B`.

## Main definitions

* `ChainFactorization.moduleOperad`: the ∞-operad `LM` of left modules, inside its envelope.
* `ChainFactorization.algebraTensor k p q`: the algebras with their tensor product, as a family over
  an ∞-operad `k`.
* `ChainFactorization.algebraModules p q`: the ∞-category of left modules in the algebras.
* `ChainFactorization.algebraModules.bifunctor p q`: a left module as a functor of two variables.
* `ChainFactorization.algebraModules.module p q`: the algebra on which a left module acts.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace ChainFactorization

/-- The ∞-operad `LM` of left modules as a part of its symmetric monoidal envelope
`moduleEnvelope`: the families with one point in each member. It is equivalent to the ∞-operad of
the pairs `(⟨n⟩, S)`, over pointed finite sets
(`ChainFactorization.exists_isEquivalence_moduleOperad`). -/
def moduleOperad : (nerve ModuleFamily.{u}).Subcomplex :=
  fullSubcomplex _ {x | Function.Bijective (nerveEquiv x).index}

/-- The map of the ∞-operad `LM` to the nerve of pointed finite sets. -/
abbrev moduleOperad.proj : (moduleOperad.{u} : SSet.{u}) ⟶ NFin.{u} :=
  moduleOperad.ι ≫ moduleEnvelope

/-- The module colour `𝔪` of the ∞-operad `LM`. -/
def moduleOperad.module : (moduleOperad.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm ModuleFamily.module, (vertex_mem_fullSubcomplex_iff _).2
    ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩

/-! ### The tensor product of algebras -/

section Tensor

variable {K O V : SSet.{u}} (k : K ⟶ NFin.{u}) (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The map that sends an object `a` of `K` to the map `x ↦ a ∧ x` from `O` to pointed finite
sets. -/
def smashFamily : K ⟶ (ihom O).obj NFin.{u} :=
  curry ((β_ O K).hom ≫ smashProj k p)

/-- The total space of `Alg_O(V)^⊗ ⟶ K`, for an ∞-operad `k : K ⟶ N(Fin_*)`: the algebras over the
∞-operad `p : O ⟶ N(Fin_*)` in the symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)` with their
pointwise tensor product, as a `K`-monoidal ∞-category.  A simplex over the simplex `s` of `K` is a
family of maps from `O` to `V` that lies over `x ↦ s ∧ x`, such that at every vertex of the family
the map sends inert edges to inert edges.  So a vertex over an object of `K` with one point is an
algebra, and one over an object with `m` points stands for `m` algebras. -/
def algebraTensor : (pullback ((ihom O).map q) (smashFamily k p)).Subcomplex :=
  fullSubcomplex _ {v | ∀ e : O _⦋1⦌, IsInertEdgeOver p e → IsInertEdgeOver q
    (((homVertexEquiv O V).symm ((pullback.fst ((ihom O).map q) (smashFamily k p)).app _ v)).app _
      e)}

/-- The map `Alg_O(V)^⊗ ⟶ K`. -/
abbrev algebraTensor.proj : (algebraTensor k p q : SSet.{u}) ⟶ K :=
  (algebraTensor k p q).ι ≫ pullback.snd _ _

/-- The value of an algebra at an object of `O`, for all algebras and all objects together. -/
def algebraTensor.evaluation : (algebraTensor k p q : SSet.{u}) ⊗ O ⟶ V :=
  (β_ _ _).hom ≫ uncurry ((algebraTensor k p q).ι ≫ pullback.fst _ _)

end Tensor

/-! ### Left modules in the algebras -/

variable {O V : SSet.{u}} (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The ∞-category `LMod(Alg_O(V))` of *left modules in the algebras* over the ∞-operad
`p : O ⟶ N(Fin_*)` in the symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)`: the ∞-category
`Alg_{/LM}(Alg_O(V)^⊗)` of the sections of `Alg_O(V)^⊗ ⟶ LM` that are maps of ∞-operads, where this
map is the `LM`-monoidal ∞-category that the algebras form under the pointwise tensor product, being
left-tensored over themselves.  At the colour `𝔞` of `LM` a left module is an associative algebra in
the algebras over `O`, at the colour `𝔪` the algebra on which that one acts.  For an ∞-operad `O`
and a symmetric monoidal ∞-category `V` the left modules in the algebras are exactly the bifunctors
of ∞-operads from `LM` and `O` to `V`: the two ∞-categories are isomorphic, and the isomorphism
sends a left module to its values (`ChainFactorization.exists_isIso_bifunctor`). The left modules
that act on an algebra `B` form an ∞-category that is equivalent to the one of the actions on `B`,
and the centres of `B` are its final objects
(`ChainFactorization.exists_algebraActions_isEquivalence_leftModules`).

See more: lurie-ha p.886
See more: lurie-ha p.507
See more: lurie-ha p.369
Convention: the ∞-operad D of p.886 is N(Fin_*), the bifunctor the smash product; defined for all maps p and q to the nerve of pointed finite sets. -/
def algebraModules : ((ihom (moduleOperad.{u} : SSet.{u})).obj
    (algebraTensor moduleOperad.proj p q : SSet.{u})).Subcomplex :=
  fibre ((ihom _).map (algebraTensor.proj moduleOperad.proj p q)) (homVertexEquiv _ _ (𝟙 _)) ⊓
    operadAlgebras moduleOperad.proj (algebraTensor.proj moduleOperad.proj p q ≫ moduleOperad.proj)

/-- A left module in the algebras as a functor of two variables: at an object `a` of `LM` and an
object `x` of `O` it is the value at `x` of the algebra at `a`. -/
def algebraModules.bifunctor :
    (algebraModules p q : SSet.{u}) ⟶ (ihom ((moduleOperad.{u} : SSet.{u}) ⊗ O)).obj V :=
  curry (lift (fst _ O ▷ _) (fst _ _ ≫ snd _ O) ≫
    uncurry (algebraModules p q).ι ▷ O ≫ algebraTensor.evaluation moduleOperad.proj p q)

/-- The forgetful functor from the left modules in the algebras to the algebras, which takes a left
module to the algebra on which it acts, its value at the module colour. -/
def algebraModules.module : (algebraModules p q : SSet.{u}) ⟶ (ihom O).obj V :=
  bifunctor p q ≫ (MonoidalClosed.pre (lift (SSet.const moduleOperad.module) (𝟙 O))).app V

end ChainFactorization
