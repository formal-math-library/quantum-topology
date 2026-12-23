import Canon.AlgebraicTopology.Theta.FactorizationHomology
import Canon.AlgebraicTopology.Theta.Delooping
import Canon.Topology.Stratified.VariFramed
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor

universe u v

open CategoryTheory

namespace CategoryTheory.FramedTangleCategory

variable {M : Type u} [Category.{v} M] (W₁ W₂ : MorphismProperty M) (R : M)

/-- The projection `Tangᶠʳ_{n⊂n+k} → Mfdˢᶠʳ_{n+k}` remembering the ambient manifold of a tangle,
`(ℝᵏ → W ↪ D) ↦ D`: a tangle category object is an arrow `(ℝᵏ → W) ⟶ (ℝᵏ → D)` of `M_{ℝᵏ/}` whose
first leg is a closed creation and whose second is an embedding, and the projection takes the
target of its codomain. Corollary 3.9 shows the source's projection is a left fibration; for free
`W₁ W₂` this is a hypothesis; its strict fibre over `D` is `FramedTangle W₁ W₂ R D`.
See more: Ayala–Francis, The cobordism hypothesis, Corollary 3.9, p. 22.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.10, p. 22.
Catalogue: qt-def-tangle-classifying-functor. -/
abbrev forget : FramedTangleCategory W₁ W₂ R ⥤ M :=
  ObjectProperty.ι _ ⋙ Arrow.rightFunc ⋙ Under.forget R

/-- The tangle-classifying functor `Tangᶠʳ_{n⊂n+k} : Mfdᶠʳ,ˢᶠʳ_{n+k} → Spaces`, the straightening
of the left fibration `forget : Tangᶠʳ_{n⊂n+k} → Mfdˢᶠʳ_{n+k}`: the manifold `D` goes to the
classifying space `|N(Tangᶠʳ_{n⊂n+k} ×_M M_{/D})|` of the category of tangles `ℝᵏ → W ↪ D'` with
a map `D' → D` (the moduli space of framed codimension-`k` tangles in `D`), and `D → D'` acts by
postcomposition. For a left fibration this is the fibre over `D` up to homotopy.
This is the 1-categorical shadow of Definition 3.10: `M` is an ordinary category, the comma
categories are 1-categories, and the source's base `Mfdˢᶠʳ_{n+k}`, an ∞-category, is not
an instance; the source's values there (the configuration spaces of Remark 3.13) are out of
its reach.
Nothing here makes `forget` a left fibration; without one the comma value may be nonempty over a
`D` that carries no tangle.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.10, p. 22.
Catalogue: qt-def-tangle-classifying-functor. -/
noncomputable def classifyingFunctor : M ⥤ TopCat.{max u v} :=
  CostructuredArrow.functor (forget W₁ W₂ R) ⋙ nerveFunctor ⋙ SSet.toTop

end CategoryTheory.FramedTangleCategory
