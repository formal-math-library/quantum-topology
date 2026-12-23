/-
String-net spaces of oriented surfaces.
-/
import Canon.BordismPresentation.StringNet.Value
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# String-net spaces

The string-net space of a part of an oriented surface is spanned by the coloured graphs there,
modulo the combinations that agree outside an embedded disc and whose values in that disc add up
to zero.

## Main definitions

* `BordismPresentation.StringNet.IsNullGraph`: a null combination of graphs.
* `BordismPresentation.StringNet.NetSpace`: the string-net space `Z_SN(U)`.
* `BordismPresentation.StringNet.netClass`: the class of a combination of graphs.
* `BordismPresentation.StringNet.inclusion`: the map induced by an inclusion of parts.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

universe w s v u

namespace BordismPresentation.StringNet

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  (σ : SurfaceOrientation S) (U : Set S)

/-- A null combination `c₁Γ₁ + ⋯ + cₙΓₙ` of coloured graphs in `U`: an embedded disc `h` in
`U` to whose boundary all the graphs are transversal, outside which they coincide, and in which
they have values on the same legs that add up to zero with the coefficients of the
combination. -/
def IsNullGraph (c : ColouredGraph C σ U →₀ k) : Prop :=
  ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → ColouredGraph C σ U) (L : List (Leg C)) (h : ℂ → S)
    (y : Fin n → (𝟙_ C ⟶ legsObj L)),
    IsEmbeddedDisc σ U h ∧ (∀ i, HasValue (G i).toGraphData h unitSquare L (y i)) ∧
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) ∧
    ∑ i, x i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)

/-- The subspace spanned by the null combinations, for all embedded discs of `U`.

A null combination is one whose values in a disc add up to zero. In the source these are the values
of Theorem 2.3, and so they are here: a graph that crosses the boundary of the disc transversally has
exactly one value on its legs, that of the theorem (`BordismPresentation.StringNets.exists_hasValue`,
`BordismPresentation.StringNet.IsEvaluation.eq_of_hasValue`).

See more: kirillov-string-net-turaev-viro p.7
See more: standard textbooks
Convention: the null graphs of the source, with the empty boundary value; a disc is an embedded square, and having values on given legs says that the graphs cross its boundary transversally. -/
noncomputable def nullSubspace : Submodule k (ColouredGraph C σ U →₀ k) :=
  Submodule.span k {c | IsNullGraph k C σ U c}

/-- The string-net space of the part `U` of an oriented surface without boundary, for a linear
pivotal category: the formal combinations of coloured graphs in `U` modulo the null combinations
of all embedded discs in `U`. For `U` the surface without finitely many points it is
`H^string(Σ − P)`, for `U` the whole surface `H^string(Σ)`.

See more: kirillov-string-net-turaev-viro p.6
See more: kirillov-string-net-turaev-viro p.7
See more: juhasz-tqft-via-surgery p.7
See more: kirillov-string-net-turaev-viro p.7
Convention: Definition 3.1 for surfaces without boundary, as in Theorem 5.1, so the empty boundary value; for any part `U` and any linear pivotal category, as bilinearity of ⊗ enters no formula. A disc is an embedded square, and values on given legs mean transversal crossings at those legs. -/
abbrev NetSpace : Type max w s v u :=
  (ColouredGraph C σ U →₀ k) ⧸ nullSubspace k C σ U

variable {C U}

/-- The class of a formal combination of coloured graphs in the string-net space, `⟨Γ⟩` for a
combination `Γ`: the quotient map. The class of one graph `G` is that of `Finsupp.single G 1`.

See more: kirillov-string-net-turaev-viro p.7
See more: juhasz-tqft-via-surgery p.7
See more: kirillov-string-net-turaev-viro p.7 -/
noncomputable def netClass : (ColouredGraph C σ U →₀ k) →ₗ[k] NetSpace k C σ U :=
  (nullSubspace k C σ U).mkQ

variable {U' : Set S}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Null combinations stay null when the graphs are read in a larger part. -/
theorem nullSubspace_le_comap (hU : U ⊆ U') : nullSubspace k C σ U ≤
    (nullSubspace k C σ U').comap (Finsupp.lmapDomain k k (ColouredGraph.ofSubset hU)) :=
  Submodule.span_le.2 fun c hc => by
    obtain ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩ := hc
    exact Submodule.subset_span ⟨n, x, fun i => (G i).ofSubset hU, L, h, y,
      hd.mono hU, hy, ha, hv,
      by simp [map_sum, Finsupp.lmapDomain_apply]⟩

/-- The linear map of string-net spaces that reads a coloured graph in `U` as one in a larger
part `U'`; from a surface without some points to the surface it fills the punctures in.

See more: kirillov-string-net-turaev-viro p.9
Convention: defined for every inclusion of parts of one surface; that it is onto when finitely many points are filled in is Lemma 3.7 and not part of the definition. -/
noncomputable def inclusion (hU : U ⊆ U') : NetSpace k C σ U →ₗ[k] NetSpace k C σ U' :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k (ColouredGraph.ofSubset hU))
    (nullSubspace_le_comap k σ hU)

end BordismPresentation.StringNet
