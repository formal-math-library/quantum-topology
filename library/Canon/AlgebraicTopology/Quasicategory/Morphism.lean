import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Groupoid
/-!
# Morphisms of a quasi-category

Compositions and homotopies of edges of a simplicial set, both given by two-simplices, the morphisms
of every dimension between two vertices, and the statement that the quasi-categories whose homotopy
category is a groupoid are the Kan complexes.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

namespace Edge

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- Given morphisms `f : x → y` and `g : y → z` in a simplicial set `X`, an edge `h : x → z` is a
*candidate composition* of `g` and `f` if the inner horn `(g, •, f) : Λ²₁ → X` extends to a
2-simplex `σ : Δ² → X` with `d₀σ = g`, `d₂σ = f` and `d₁σ = h`.
See more: Groth, A short course on ∞-categories, §1.1, unnumbered (discussion before
Digression 1.8).
Catalogue: ht-con-composition-in-an-category. -/
def IsCandidateComp (f : Edge x y) (g : Edge y z) (h : Edge x z) : Prop :=
  Nonempty (CompStruct f g h)

/-- A *homotopy* `σ : f → g` between parallel morphisms `f g : x → y` of a simplicial set: a
2-simplex with boundary `∂σ = (g, f, id_x)`, that is `d₀σ = g`, `d₁σ = f` and `d₂σ = id_x`.
The morphisms are homotopic, `f ≃ g`, if `Nonempty (f.Homotopy g)`; this is Mathlib's relation
`SSet.Truncated.HomotopicR g f` (arguments swapped) on the 2-truncation of `X`.
See more: Groth, A short course on ∞-categories, Definition 1.11.
Catalogue: ht-def-homotopy-of-morphisms-in-an-category. -/
abbrev Homotopy (f g : Edge x y) : Type u :=
  CompStruct (Edge.id x) g f

/-- The *constant homotopy* `κ_f := s₀f : f → f` of a morphism `f : x → y`: the degenerate
2-simplex `s₀f`, whose boundary is `(f, f, id_x)`.
See more: Groth, A short course on ∞-categories, §1.1, unnumbered (within the discussion of
Proposition 1.13).
Catalogue: ht-def-constant-homotopy. -/
def constHomotopy (f : Edge x y) : f.Homotopy f :=
  CompStruct.idComp f

end Edge

/-- An *`n`-morphism* from `x` to `y` in a simplicial set `X`: an `(n+1)`-simplex `τ`
(equivalently a map `Δ^{n+1} → X`) whose restriction to the face `Δ^{0,…,n}` is the totally
degenerate `n`-simplex on `x` and whose restriction to the vertex `Δ^{n+1}` is `y`.
Indexing: Groth's general formula (an `n`-morphism is a map `Δ^{n+1} → X`) and his label
⸢2-morphism⸣ for a homotopy (a map `Δ² → X`) disagree by one. `HigherMorphism X n` follows the
formula, so it is an `(n+1)`-morphism in the usual count: index `0` gives the morphisms
(1-morphisms) `x → y` and index `1` the homotopies between them (2-morphisms).
See more: Groth, A short course on ∞-categories, Remark 1.16(ii).
Catalogue: ht-def-n-morphism-in-an-category. -/
structure HigherMorphism (X : SSet.{u}) (n : ℕ) (x y : X _⦋0⦌) where
  /-- The underlying `(n+1)`-simplex. -/
  simplex : X _⦋n + 1⦌
  /-- The face `Δ^{0,…,n}` is the totally degenerate `n`-simplex on `x`. -/
  initial : X.δ (Fin.last (n + 1)) simplex = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x
  /-- The last vertex is `y`. -/
  final : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op simplex = y

/-- The *homotopy hypothesis* in the form of Groth's Corollary 1.22: ∞-groupoids are Kan
complexes, i.e. a quasi-category `X` is a Kan complex iff its homotopy category `hX` is a
groupoid. (Grothendieck's principle that spaces and ∞-groupoids are the same, with Kan complexes
as the simplicial models of spaces.)
See more: Groth, A short course on ∞-categories, Example 1.1, unnumbered (named principle).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Hypothesis 1.1.
Catalogue: ht-def-homotopy-hypothesis. -/
def HomotopyHypothesis : Prop :=
  ∀ (X : SSet.{u}) [X.Quasicategory], KanComplex X ↔ IsGroupoid (hoFunctor.obj X)

end SSet
