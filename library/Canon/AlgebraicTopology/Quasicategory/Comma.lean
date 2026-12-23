import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Comma objects for simplicial sets

Given two maps `f : K ⟶ T` and `g : L ⟶ T` with a common target, we form the comma object
`f ↓ g`. A vertex of it is a vertex of `K`, a vertex of `L`, and an arrow of `T` from the image of
the first to the image of the second. Formally it is a pullback: the map taking `T ^ Δ[1]` to the
pair of endpoints is pulled back along `f ⊗ₘ g`. The endpoints are obtained by evaluating at the
two vertices of `Δ[1]`, and so live in `T ^ Δ[0]`; the isomorphism `SSet.toEHomStdSimplexZero`
identifies this with `T`.

No hypothesis is placed on the simplicial sets, nor are `f` and `g` required to be isofibrations.
When `K`, `L` and `T` are quasi-categories, this is what is called the comma quasi-category.

## Main definitions

* `SSet.comma`: the comma object, with projections `SSet.comma.toArrow` to the arrows of `T` and
  `SSet.comma.toProd` to the product of `K` and `L`.
* `SSet.hoEHomMap`: for a map `K ⟶ L`, the resulting functor from the homotopy category of `K ^ S`
  to that of `L ^ S`. The weak universal properties of comma objects are phrased with it.
-/

open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open SimplicialCategory Simplicial

universe u

noncomputable section

namespace SSet

variable (S : SSet.{u})

/-- The isomorphism from `S` to `S ^ Δ[0]` (`FieldTheoryResults.DefectTriple.isIso_toEHomStdSimplexZero`), given
as a map: each simplex goes to the family that is constant with that value.

Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Notation 2.1.6,
Definition 3.3.15 -/
def toEHomStdSimplexZero : S ⟶ sHom Δ[0] S :=
  (Functor.functorHomEquiv Δ[0] S S).symm
    { app := fun _ s => TypeCat.ofHom fun _ => s }

/-- Evaluation of `B ^ Δ[1]` at the vertex `i` of `Δ[1]`: precomposition with the map
`Δ[0] ⟶ Δ[1]` at that vertex. A family of arrows of `B`, given as a map `A : Δ[1] ⊗ W ⟶ B`, has the
restriction of `A` to the vertex `i` for its value here: `SSet.comp_evVertex_eq_iff`.

Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Notation 2.1.6,
Definition 3.3.15 -/
def evVertex (k : Fin 2) :
    sHom Δ[1] S ⟶ sHom Δ[0] S :=
  eHomWhiskerRight SSet (const (stdSimplex.obj₀Equiv.symm k)) S

variable {K L T : SSet.{u}}

/-- The comma object `p ↓ q`: the pullback along `p ⊗ₘ q` of the restriction of `B ^ Δ[1]` to
the source and the target of an arrow, the source lying over `p` and the target over `q`. For the
nerves of two functors `F` and `G` it is the nerve of Mathlib's comma category `Comma F G`, with the
same projections (`FurtherNotions.exists_nerve_comma_iso`); for quasi-categories `E`, `F`, `B` the
projection to `E` and `F` is an isofibration (`FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd`).
For quasi-categories the functor from the homotopy category of maps from `A` to `p ↓ q` to the comma
category of the functors induced by `p` and `q`, `SSet.commaComparison`, is surjective on objects,
full and conservative (`SSet.commaComparison_obj_surjective`, `SSet.full_commaComparison`,
`SSet.reflectsIsomorphisms_commaComparison`). For a map and the identity it is the space of pairs of
a point and a path that starts at its image (`Published3.Links.CommaObject.existsUnique_commaIso`).

See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15
and Proposition 3.3.18; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy
coherent nerves, arXiv:1808.09834, Definition 3.1.2
Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15
and Proposition 3.3.18; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy
coherent nerves, arXiv:1808.09834, Definition 3.1.2
Convention: it is defined for all simplicial sets, as the same pullback; the source asks `E`, `F` and `B` to be quasi-categories. -/
def comma (f : K ⟶ T) (g : L ⟶ T) : SSet.{u} :=
  pullback (lift (evVertex T 0) (evVertex T 1))
    ((f ≫ toEHomStdSimplexZero T) ⊗ₘ
      (g ≫ toEHomStdSimplexZero T))

/-- The first leg of the pullback `f ↓ g`, which remembers only the arrow of `T`.

See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15
and Proposition 3.3.18; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy
coherent nerves, arXiv:1808.09834, Definition 3.1.2
Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15
and Proposition 3.3.18; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy
coherent nerves, arXiv:1808.09834, Definition 3.1.2 -/
def comma.toArrow (f : K ⟶ T) (g : L ⟶ T) :
    comma f g ⟶ sHom Δ[1] T :=
  pullback.fst _ _

/-- The projection of `p ↓ q` to the product of `E` and `F`. There is a vertex of `p ↓ q` over a
pair `(e, f)` if and only if there is an arrow from `p e` to `q f` in `B`:
`ComplementaryLemmas.ProLeftAdjoint.exists_vertex_comma_iff`.

See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15
and Proposition 3.3.18; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy
coherent nerves, arXiv:1808.09834, Definition 3.1.2
Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.3.15
and Proposition 3.3.18; Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy
coherent nerves, arXiv:1808.09834, Definition 3.1.2 -/
def comma.toProd (f : K ⟶ T) (g : L ⟶ T) :
    comma f g ⟶ K ⊗ L :=
  pullback.snd _ _

/-- Postcomposition with `h : K ⟶ L`, regarded as a functor between the homotopy categories of
`K ^ S` and `L ^ S`.

Original citation: Riehl (2014), Categorical homotopy theory, p.271.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Notation 2.1.6,
Definition 3.3.15 -/
def hoEHomMap (h : K ⟶ L) :
    hoFunctor.obj (sHom S K) ⥤
      hoFunctor.obj (sHom S L) :=
  (hoFunctor.map (eHomWhiskerLeft SSet S h)).toFunctor

end SSet

end
