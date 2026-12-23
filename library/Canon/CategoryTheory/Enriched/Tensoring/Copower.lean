import Canon.CategoryTheory.Enriched.Tensoring
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Op

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The *tensor* `s ⊗ t` of an object `t` of an ∞-category `C` by an object `s` of `S`: with `K`
the Kan complex that `s` classifies, the apex of a colimit cocone (`SSet.IsColimitCocone`) of the
constant diagram `Kᵒᵖ ⟶ C` with value `t`. The usual hypothesis ⸤`C` cocomplete⸥ enters as the existence
`h` of this colimit; the colimit cocone is picked by choice.
The hypotheses that `K` is a Kan complex and `C` a quasi-category enter no body: they fix the
usual case and change no value.
Not claimed: that the value does not depend on the pick up to equivalence, the associated maps,
the associated bijections, and `s ⊗ e = s`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 6.3.6.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §4.4.4, Corollary 4.4.4.9 and the paragraph
after it; Cordier–Porter, Homotopy coherent category theory.
Catalogue: ht-con-copower-tensor-of-an-object-by-a-space. -/
noncomputable def spaceTensor (K : SSet.{u}) [K.KanComplex] {C : SSet.{u}} [C.Quasicategory]
    (t : C _⦋0⦌)
    (h : ∃ c : (coconeSpace (SSet.const t : K.op ⟶ C)) _⦋0⦌, IsColimitCocone c) : C _⦋0⦌ :=
  coconeApex h.choose

end SSet
