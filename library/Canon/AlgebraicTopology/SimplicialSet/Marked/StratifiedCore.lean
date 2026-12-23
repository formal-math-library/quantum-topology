import Canon.AlgebraicTopology.SimplicialSet.Marked
import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked

universe u

namespace SSet.Stratified

/-- Construction ours: library glue between Riehl–Verity D.1.1 and marked simplicial sets. The
edge marking of a stratified simplicial set is the same simplicial set with its thin edges marked
(the degenerate edges are thin, hence marked); it forgets the thin simplices of dimension `≥ 2`.
A standard treatment gives only the ⸤special case⸥ direction (Lurie's marked simplicial sets among the
stratified ones), and even that embedding involves a choice, since the higher simplices could be
marked minimally or maximally.
Index convention: `X.thin n` is the set of thin `(n + 1)`-simplices, so `X.thin 0` is the set of
thin edges.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1; Riehl, Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, Remark 2.3.3; Verity, Weak complicial sets,
Part I, arXiv:math/0604414.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Verity, Weak complicial sets, Part I, arXiv:math/0604414.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Verity, Weak complicial sets, Part I, arXiv:math/0604414.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def edgeMarking (X : Stratified.{u}) : Marked.{u} :=
  ⟨X.toSSet, X.thin 0, X.degenerate_subset 0⟩

end SSet.Stratified
