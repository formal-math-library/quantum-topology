import Canon.AlgebraicTopology.FactorizationHomology.Basic.FramedEnAlgebra
import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.InfinityCat.FullSubcomplex

/-!
# The category of discs among the oriented manifolds

The oriented `n`-manifolds and the spaces `Emb^or(M, N)` of orientation-preserving embeddings
form a topological category, since composition of embeddings is continuous for the smooth
compact-open topology. Its homotopy coherent nerve `OrientedMfld.nerve n` is the
`(∞,1)`-category `Mfld_n^{or,t}` as a quasicategory: its vertices are the oriented manifolds,
its edges the embeddings, its triangles the isotopies between a composite and a third embedding,
and so on. The category of discs `OrientedMfld.discNerve n` is its full subcategory on the
finite disjoint unions of copies of `ℝⁿ`.
-/

open CategoryTheory Simplicial Opposite

namespace OrientedMfld

variable (n : ℕ)

/-- The oriented `n`-manifolds form a category enriched in spaces: the space of morphisms from
`M` to `N` is `Emb^or(M, N)`, and composition is continuous. -/
instance instEnrichedCategoryTopCat : EnrichedCategory TopCat.{0} (OrientedMfld n) :=
  EnrichedCategory.ofContinuousComp _ continuous_comp

/-- The `(∞,1)`-category `Mfld_n^{or,t}` of oriented `n`-manifolds and orientation-preserving
embeddings, as a quasicategory: the homotopy coherent nerve of the topological category whose
spaces of morphisms are the spaces `Emb^or(M, N)`. -/
noncomputable abbrev nerve : SSet.{1} := topCoherentNerve (OrientedMfld n)

variable {n} in
/-- The oriented manifold that a vertex of `Mfld_n^{or,t}` stands for. -/
def nerveObj (v : (nerve n) _⦋0⦌) : OrientedMfld n := v.obj ⟨⟨0⟩⟩

/-- The category of discs `Disc_n^{or,t}`: the full subcategory of the `(∞,1)`-category
`Mfld_n^{or,t}` of oriented `n`-manifolds and orientation-preserving embeddings on the
manifolds that are disjoint unions of finitely many copies of `ℝⁿ`. A simplex of `Mfld_n^{or,t}`
lies in it exactly when all its vertices are such unions, so that between two of its objects it
has the whole mapping space `Emb^or` of `Mfld_n^{or,t}`.

See more: cooke-excision-skein-categories p.22
Convention: quasicategory model: Mfld_n^{or,t} is the homotopy coherent nerve of the topological category of the spaces Emb^or, Disc_n^{or,t} its full simplicial subset; the inclusion I is the inclusion `.ι` of this subset; the union of no copies, the empty manifold, is an object. -/
noncomputable def discNerve : (nerve n).Subcomplex :=
  InfinityCat.fullSubcomplex (nerve n) {v | IsDiscUnion (nerveObj v)}

end OrientedMfld
