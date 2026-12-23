import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# Structured simplices over a vector bundle

The structure of a structured simplex is an isomorphism of vector bundles from the vertical
tangent bundle of the family onto the pullback of the bundle.  This file reads it in the product
of the total space of the family and of the total space of the bundle: the map from the vertical
tangent bundle to this product is a topological embedding, and its range is the pullback.
-/

open Bundle Filter Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The map from the vertical tangent bundle of a structured simplex to the product of the total
space of the family and of the total space of the bundle `E` is a topological embedding: the
vertical tangent bundle is homeomorphic to its image, the pullback of `E` along the map to the
base. -/
theorem StrSimplex.isEmbedding_total (σ : StrSimplex F E r n d k l) :
    IsEmbedding fun q : verticalBundle σ.M => ((q.1.1 : Total r d l), σ.total q) :=
  σ.toPBordSimplex.isEmbedding_of_continuous σ.base σ.triv σ.continuous_triv

/-- The map from the vertical tangent bundle of a structured simplex to the product of the total
space of the family and of the total space of the bundle has the pullback of the bundle as its
range: the pairs of a point `x` of the family and of a vector in the fibre over the image of `x`
in the base. -/
theorem StrSimplex.range_total (σ : StrSimplex F E r n d k l) :
    Set.range (fun q : verticalBundle σ.M => ((q.1.1 : Total r d l), σ.total q)) =
      {p | ∃ hx : p.1 ∈ σ.M, p.2.proj = σ.base ⟨p.1, hx⟩} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.2.1, rfl⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨x, b, y⟩ := p
    dsimp only at hx hb
    subst hb
    refine ⟨⟨(x, ((σ.triv ⟨x, hx⟩).symm y).1), hx, ((σ.triv ⟨x, hx⟩).symm y).2⟩, ?_⟩
    refine Prod.ext rfl ?_
    change TotalSpace.mk' F (σ.base ⟨x, hx⟩) (σ.triv ⟨x, hx⟩ ((σ.triv ⟨x, hx⟩).symm y)) = _
    rw [LinearEquiv.apply_symm_apply]

end HigherBord
