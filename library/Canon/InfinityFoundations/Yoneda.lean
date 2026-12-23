import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityFoundations.Yoneda.ClassifiedFibration
import Canon.InfinityFoundations.Yoneda.MapsFromRepresentables

/-!
# Left fibrations classified by functors to spaces, and the Yoneda embedding

A functor `F : B ⟶ Spaces` classifies the left fibrations over `B` that are equivalent over `B`
to the base change along `F` of the slice of spaces under the point.  A Yoneda embedding of an
infinity-category `C` is a map `j : C ⟶ P(C)` whose adjoint `Cᵒᵖ × C ⟶ Spaces` classifies the
left fibration of twisted arrows of `C`; thus its value at `(c, d)` is the space of maps from `c`
to `d`.

The Yoneda lemma compares two left fibrations over `Cᵒᵖ × P(C)`: the twisted arrows of `P(C)`
out of the representable presheaves, and the left fibration classified by evaluation.

## Main definitions

* `InfinityFoundations.IsClassifiedBySpaces p F`: the left fibration `p` is classified by `F`.
* `InfinityFoundations.IsYonedaEmbedding j`: `j` is a Yoneda embedding.
* `InfinityFoundations.IsYonedaEvaluation j χ φ`: `φ` is evaluation at the identities, natural in
  the object and the presheaf.
* `InfinityFoundations.IsYonedaMap j χ φ`: the same for a Yoneda functor of an infinity-category
  with the identification of its twisted arrows.
* `InfinityFoundations.IsSimplicialSetYonedaEmbedding y`: `y : S ⟶ P(S)` is a Yoneda embedding of
  a small simplicial set.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet

noncomputable section

namespace InfinityFoundations

section Classification

variable {B E : SSet.{w + 1}}

/-- The left fibration `p : E ⟶ B` is *classified by* `F : B ⟶ Spaces` when it is equivalent
over `B` to the base change along `F` of the universal left fibration. For a diagram on a small
simplicial set this says that `p` is equivalent to the unstraightening of `F`:
`InfinityFoundations.isClassifiedBySpaces_iff_isEquivalenceOver_elements`.

See more: lurie-htt p.231 ; lurie-htt p.230 -/
def IsClassifiedBySpaces (p : E ⟶ B) (F : B ⟶ kanComplexNerve.{w}) : Prop :=
  SSet.leftFibrations p ∧
    ∃ χ : E ⟶ classifiedFibration F,
      InfinityCat.IsEquivalenceOver p (classifiedFibration.proj F) χ

end Classification

variable {C : SSet.{w + 1}}

/-- Evaluation of presheaves, `Cᵒᵖ × P(C) ⟶ Spaces`: it sends `(c, G)` to `G c`.

See more: lurie-htt p.342 -/
def evaluation (C : SSet.{w + 1}) : C.op ⊗ presheaves.{w} C ⟶ kanComplexNerve.{w} :=
  (ihom.ev C.op).app kanComplexNerve.{w}

/-- The functor `Cᵒᵖ × C ⟶ Spaces` adjoint to `j : C ⟶ P(C)`: it sends `(c, d)` to the value
at `c` of the presheaf `j d`.

See more: lurie-htt p.333 ; lurie-ha p.804 -/
def adjointFunctor (j : C ⟶ presheaves.{w} C) : C.op ⊗ C ⟶ kanComplexNerve.{w} :=
  (C.op ◁ j) ≫ evaluation C

/-- A map `j : C ⟶ P(C)` is a *Yoneda embedding* when the adjoint functor `Cᵒᵖ × C ⟶ Spaces`
classifies the left fibration of twisted arrows of `C`, that is, when it is a mapping-space
functor of `C`. For a small infinity-category these are the maps naturally equivalent to Lurie's
embedding through the simplicial category `ℭ[C]` (HTT 5.1.3):
`FurtherNotions.YonedaRigid.isYonedaEmbedding_iff_rigidEmbedding`.

See more: lurie-ha p.804 ; lurie-htt p.333
Convention: twisted arrows are `sd C ⟶ Cᵒᵖ × C`, the left fibration opposite to Lurie's right one; `j` is characterised by this, not chosen; intended domain: an infinity-category C; for other simplicial sets the condition is kept as it stands, not claimed to be Lurie's embedding via fibrant replacement. -/
def IsYonedaEmbedding (j : C ⟶ presheaves.{w} C) : Prop :=
  IsClassifiedBySpaces (twistedDiagonal C) (adjointFunctor j)

/-- `φ` agrees with `χ` on the image under `j` of the arrows of `C`, up to natural equivalence
over the base. -/
def mapsFromRepresentables.AgreesOnArrows (j : C ⟶ presheaves.{w} C)
    (χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j))
    (φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)) : Prop :=
  InfinityCat.AreNaturallyEquivalentOver (classifiedFibration.proj (evaluation C))
    (mapsFromRepresentables.ofArrows j ≫ φ)
    (χ ≫ classifiedFibration.baseChange (C.op ◁ j) (evaluation C))

/-- A map `φ` from the maps `j c ⟶ G` to the values `G c`, over `Cᵒᵖ × P(C)`, is *evaluation at
the identities* for `j : C ⟶ P(C)` and `χ`, when on the image under `j` of the arrows of `C` it
is naturally equivalent over the base to `χ`.  Here `χ` attaches to an arrow `c ⟶ d` a point of
the value of `j d` at `c`.  So `φ` sends the identity of `j c` to the point of `(j c) c` attached
to the identity of `c`, and, being natural in `c` and `G`, a map `f : j c ⟶ G` to the image of
that point under `f`.  Such a map exists (`FurtherTheory.exists_isYonedaEvaluation_of_over`) and is
unique up to natural equivalence over the base
(`FurtherTheory.areNaturallyEquivalentOver_of_isYonedaEvaluation`).

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.276; Cisinski (2019), Higher Categories and Homotopical Algebra, p.275; Cisinski (2019), Higher Categories and Homotopical Algebra, p.274.
See more: Loregian, Coend calculus, arXiv:1501.02503; lurie-htt p.343
Convention: as in Theorem 5.8.13 (ii) of Cisinski, the map is characterised by its restriction along the image of the arrows of C, up to natural equivalence over the base; χ may be any map, the usual choice being the one exhibiting the adjoint of j as mapping-space functor; invertibility of φ is separate. -/
def IsYonedaEvaluation (j : C ⟶ presheaves.{w} C)
    (χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j))
    (φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)) : Prop :=
  φ ≫ classifiedFibration.proj (evaluation C) = mapsFromRepresentables.proj j ∧
    mapsFromRepresentables.AgreesOnArrows j χ φ

/-- The Yoneda map of an infinity-category `C`: the map from the space of maps `j c ⟶ G` to `G c`,
natural in `c` and `G`, of Theorem 5.8.13 (ii) of Cisinski.  The data are a Yoneda functor
`j : C ⟶ P(C)` and the map `χ` that exhibits its adjoint `Cᵒᵖ × C ⟶ Spaces` as the mapping-space
functor of `C`.

In the notation of 5.8.10 there, the maps `j c ⟶ G` form the left fibration `V` over
`Cᵒᵖ × P(C)`, the points of the values `G c` form `W`, and the twisted arrows of `C` are sent to
them by `v` and `w`.  The Yoneda map is the map `φ : V ⟶ W` over the base that is the identity on
these arrows (Remark 5.8.12), which means that `φ v` is equivalent to `w` over the base.  Thus it
carries the identity of `j c` to the point that `χ` attaches to the identity of `c`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.275; Cisinski (2019), Higher Categories and Homotopical Algebra, p.274; Cisinski (2019), Higher Categories and Homotopical Algebra, p.276.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040; Ando, Blumberg, Gepner, Hopkins, Rezk, Units
of ring spectra and Thom spectra, arXiv:0810.4535
Convention: the map is pinned by its restriction to the arrows of C, up to natural equivalence over the base; that it is an equivalence is a theorem and no part of this. -/
structure IsYonedaMap [Quasicategory C] (j : C ⟶ presheaves.{w} C)
    (χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j))
    (φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)) : Prop where
  /-- `j` is the Yoneda functor. -/
  isYonedaEmbedding : IsYonedaEmbedding j
  /-- `χ` exhibits the adjoint of `j` as mapping-space functor. -/
  exhibits : InfinityCat.IsEquivalenceOver (twistedDiagonal C)
    (classifiedFibration.proj (adjointFunctor j)) χ
  /-- `φ` lies over `Cᵒᵖ × P(C)`. -/
  over_base : φ ≫ classifiedFibration.proj (evaluation C) = mapsFromRepresentables.proj j
  /-- On the arrows of `C` it restricts to `χ`. -/
  restriction : mapsFromRepresentables.AgreesOnArrows j χ φ

/-- A map `y : S ⟶ P(S)` is a Yoneda embedding of a small simplicial set `S` when it is naturally
equivalent to a composite `S ⟶ C ⟶ P(C) ⟶ P(S)`: the first map is inner anodyne into a small
infinity-category `C`, the second is a Yoneda embedding of `C`, the last is restriction. By
`FurtherNotions.YonedaRigid.isSimplicialSetYonedaEmbedding_iff` this means that `y` is naturally
equivalent to Lurie's embedding, the adjoint of `ℭ[Sᵒᵖ × S] ⟶ ℭ[S]ᵒᵖ × ℭ[S] ⟶ Kan`, where the second
functor sends `(X, Y)` to `Sing |Hom(X, Y)|`.

See more: lurie-htt p.338 ; lurie-htt p.334
Convention: small is w-small levels; Lurie passes to a fibrant model of the simplicial category of S, here to a fibrant model C of S in simplicial sets. -/
def IsSimplicialSetYonedaEmbedding {S : SSet.{w + 1}} (y : S ⟶ presheaves.{w} S) : Prop :=
  ∃ (C : SSet.{w + 1}) (f : S ⟶ C) (j : C ⟶ presheaves.{w} C),
    Quasicategory C ∧ (∀ n, Small.{w} (C.obj n)) ∧ innerAnodyneExtensions f ∧
      IsYonedaEmbedding j ∧
      InfinityCat.AreNaturallyEquivalent y
        (f ≫ j ≫ (pre (opFunctor.map f)).app kanComplexNerve.{w})


end InfinityFoundations
