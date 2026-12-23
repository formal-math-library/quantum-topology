/-
The spine bases of a connected surface.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.SpanTop
import Canon.Homfly.GraphBasis.Proofs.Pairing.ModelCount
import Canon.Homfly.GraphBasis.Proofs.SpineVectors
import Canon.Lemmas.FurtherTheory.HandlebodySpine.Connected

/-!
# The spine bases of a connected surface

The fillings with the manifold of a spine span, they lie in the span of the colourings of the
spine, and the colourings with vectors at the vertices are no more than the weight of the marks in
the genus, which is at most the dimension.

## Main results

* `SkeinStructure.GraphBasis.hasSpineBases_of_connectedSpace`.
-/

open CategoryTheory MonoidalCategory DGGPR Module
open RibbonDiagramB.OtherBridge (nest)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {value : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty → k}
  {ι : Type*} [Fintype ι] {V : ι → C}

/-- **The spine bases of a connected surface**, from the pairings on the models, the spanning of
the colourings among the fillings with the manifold of a spine and the count of the colourings. -/
theorem hasSpineBases_of_connectedSpace (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (e : ι ≃ TensorCat.SimpleClass C)
    (he : ∀ i, Nonempty ((e i).out ≅ V i)) {dual : ι → ι}
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) (hT : IsLocalTheory θ obj map μ u)
    (hfin : ∀ S, Module.Finite k (obj S))
    (hvalue : ∀ X, u.hom ≫ map X ≫ u.inv = value X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    (hpair : ∀ (G : ℕ) (l : Model.Lagrangian G) (r : List (ι × Bool)),
      Pairing.IsPaired θ value V (Pairing.pairingSurface G l (r.map fun p => (V p.1, p.2)))
        (nest (r.map fun p => (V p.1, p.2))) G)
    {G A : C} (htrade : HasTradeLaw map u G A) {a : k} (ha : a ≠ 0)
    (hloop : RibbonDiagramB.eval θ (loopExpr A) =
      a • RibbonDiagramB.eval θ (RibbonDiagramB.id FreeMonoidalCategory.unit))
    {S : DecoratedSurface C} [ConnectedSpace S.surface.carrier]
    (hpush : ∀ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine →
      ∀ (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) M.toBordismB) (n : ℤ),
        fillingVector map u (⟨M.toBordismB, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) ∈
          Submodule.span k (spineVectors map u V M))
    (ν : MarkedPoint C S.surface → ι) (hν : ∀ p ∈ S.marks, V (ν p) = p.colour)
    (hcount : ∀ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine →
      ∀ g, Nonempty (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier) →
        Nat.card (Σ c : M.edgeColourings V, ∀ v, Fin (finrank k (vertexSpace V M c v))) ≤
          genusWeight dual (fusionWeight k V) g (∑ p ∈ S.finite_marks.toFinset,
            {if p.positive then ν p else dual (ν p)})) :
    HasSpineBases map u V S := by
  intro M hM
  have := IsSpine.connectedSpace hM
  refine ⟨top_le_iff.1 ?_, ?_⟩
  · rw [← span_manifoldVectors_eq_top hT htrade ha hloop M.toBordismB, Submodule.span_le]
    rintro _ ⟨T, n, rfl⟩
    exact hpush M hM T n
  · obtain ⟨g, hg, hle⟩ := Pairing.exists_genusWeight_le_finrank hmod hS e he hdual hT.functor hfin
      hvalue hpair S ν hν
    exact (hcount M hM g hg).trans hle

end SkeinStructure.GraphBasis

end
