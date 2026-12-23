import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Data.Finset.Sort

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {K : SSet.{u}}

/-- May's `X̄ = ⊔_{n ≥ 0} Kₙ × Δⁿ` for a simplicial set `K` (the set of pairs of an `n`-simplex and
a point of the topological `n`-simplex); for a space `X`, `K = S(X)` gives `⊔ Sₙ X × Δⁿ`.
See more: May, A concise course in algebraic topology, p. 125, prose.
Catalogue: ht-def-nondegenerate-point-of-x. -/
abbrev SimplexPoint (K : SSet.{u}) : Type u :=
  Σ n : ℕ, K _⦋n⦌ × _root_.stdSimplex ℝ (Fin (n + 1))

namespace SimplexPoint

/-- A point `(x, u)` of `X̄` is *nondegenerate* if `x` is a nondegenerate simplex and `u` is an
interior point of `Δⁿ` (every barycentric coordinate positive); the point of `Δ⁰` is interior.
See more: May, A concise course in algebraic topology, p. 125, prose.
Catalogue: ht-def-nondegenerate-point-of-x. -/
def IsNondegenerate (p : K.SimplexPoint) : Prop :=
  p.2.1 ∈ K.nonDegenerate p.1 ∧ ∀ i, 0 < p.2.2 i

/-- May's `λ : X̄ → X̄`: if `x = f^* y` with `f : ⦋n⦌ ⟶ ⦋m⦌` epi (a composite of degeneracies
`s_{j_p} ⋯ s_{j_1}`) and `y` nondegenerate (Eilenberg–Zilber), then `λ(x, u) = (y, f_* u)`.
See more: May, A concise course in algebraic topology, p. 125, prose.
Catalogue: ht-con-normalization-maps-and-on-x. -/
noncomputable def normalizeDegeneracy (p : K.SimplexPoint) : K.SimplexPoint :=
  have h := K.exists_nonDegenerate p.2.1
  ⟨h.choose, h.choose_spec.choose_spec.choose_spec.choose.1,
    _root_.stdSimplex.map h.choose_spec.choose.toOrderHom p.2.2⟩

/-- May's `ρ : X̄ → X̄`: if `u = ι_* v` for the face `ι : ⦋k⦌ ↪ ⦋n⦌` onto the support of `u`
(a composite of coface maps `δ_{i_q} ⋯ δ_{i_1}`) and `v` interior, then `ρ(x, u) = (ι^* x, v)`.
See more: May, A concise course in algebraic topology, p. 125, prose.
Catalogue: ht-con-normalization-maps-and-on-x. -/
noncomputable def normalizeFace (p : K.SimplexPoint) : K.SimplexPoint :=
  let s := Finset.univ.filter fun i ↦ p.2.2 i ≠ 0
  have hs : s.card = s.card - 1 + 1 := by
    refine (Nat.sub_add_cancel (Finset.card_pos.2 ?_)).symm
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((_root_.stdSimplex.sum_eq_one p.2.2).symm ▸ one_ne_zero : ∑ i, p.2.2 i ≠ 0)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  ⟨s.card - 1, K.map (SimplexCategory.mkHom (s.orderEmbOfFin hs).toOrderHom).op p.2.1,
    ⟨fun j ↦ p.2.2 (s.orderEmbOfFin hs j), fun j ↦ _root_.stdSimplex.zero_le _ _, by
      change ∑ j, p.2.2 ((s.orderEmbOfFin hs).toEmbedding j) = 1
      rw [← Finset.sum_map Finset.univ (s.orderEmbOfFin hs).toEmbedding (fun i ↦ p.2.2 i),
        Finset.map_orderEmbOfFin_univ, Finset.sum_filter_ne_zero, _root_.stdSimplex.sum_eq_one]⟩⟩

end SimplexPoint

/-- The Δ-set `Y_Δ` underlying a simplicial set `Y`: `Y` restricted along the injective
order-preserving maps of `Δ`, keeping every simplex and only the face maps.
Original citation: Hatcher, Algebraic Topology, p. 538.
See more: Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221,
Definition 2.10.
Catalogue: ht-con-the-complex-y-underlying-a-simplicial-set. -/
def deltaSet (Y : SSet.{u}) : SemiSimplicialObject (Type u) :=
  (SemiSimplicialObject.restriction (Type u)).obj Y

/-- The thick geometric realization `|Y_Δ| = ∫^{[n] ∈ Δ_inj} Yₙ × Δⁿ` of a simplicial set: the fat
realization of `Y` regarded as a discrete simplicial space, making the face identifications of
`Y_Δ` but none along degeneracies.
Original citation: Hatcher, Algebraic Topology, p. 538.
See more: Nikolaus and Scholze, On topological cyclic homology, arXiv:1707.01799, Remark B.8; Dugger,
A primer on homotopy colimits.
Catalogue: ht-def-thick-geometric-realization. -/
noncomputable def thickRealization : SSet.{u} ⥤ TopCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj TopCat.discrete ⋙
    SimplicialObject.fatGeometricRealization

end SSet

namespace TopCat

/-- May's `ΓX`, the geometric realization of the singular simplicial set of a space `X`:
`ΓX = |S(X)| = (⊔ₙ Sₙ X × Δⁿ)/∼` with `(f, δᵢ u) ∼ (dᵢ f, u)` and `(f, σᵢ v) ∼ (sᵢ f, v)`,
functorial in `X`.
See more: May, A concise course in algebraic topology, §16.2, unnumbered, prose.
Catalogue: ht-con-geometric-realization. -/
noncomputable def singularRealization : TopCat.{u} ⥤ TopCat.{u} :=
  TopCat.toSSet ⋙ SSet.toTop

end TopCat
