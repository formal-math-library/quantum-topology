import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked

open CategoryTheory Simplicial SSet

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Complicial.Marked

/-- The maximally marked standard 1-simplex `Δ[1]♯`: every positive-dimensional simplex, in
particular the nondegenerate edge `0 → 1`, is thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1, Notation 1.3.2;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.1; Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, 2.3.3. -/
def stdSimplexOneSharp : SSet.Stratified.{0} :=
  SSet.Stratified.maximal Δ[1]

/-- The nondegenerate edge `0 → 1` of `Δ[1]` is thin in `Δ[1]♯`: the marking is not minimal. -/
theorem stdSimplexOneSharp_edge_thin :
    stdSimplex.edge 1 0 1 (by decide) ∈ stdSimplexOneSharp.thin 0 :=
  trivial

/-- The identity of `Δ[1]` as a map of marked simplicial sets `Δ[1]♭ ⟶ Δ[1]♯`, from the
minimal to the maximal marking: it carries degenerate simplices to (thin) simplices.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.3.1, Notation 1.3.2;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.1; Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, 2.3.3. -/
def flatToSharpStdSimplexOne :
    SSet.Stratified.Hom (SSet.Stratified.minimal Δ[1]) (SSet.Stratified.maximal Δ[1]) where
  hom := 𝟙 (Δ[1] : SSet.{0})
  map_thin _ _ _ := trivial

/-- The underlying simplicial map of `flatToSharpStdSimplexOne` is the identity of `Δ[1]`. -/
theorem flatToSharpStdSimplexOne_hom :
    flatToSharpStdSimplexOne.hom = 𝟙 (Δ[1] : SSet.{0}) :=
  rfl

end HT.Witnesses.AlgebraicTopology.Quasicategory.Complicial.Marked

