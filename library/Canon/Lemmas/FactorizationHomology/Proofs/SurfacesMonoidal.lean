/-
The symmetric monoidal infinity-category of surfaces.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNervePair
import Canon.Lemmas.Links2.Proofs.OperadicNerve.Surfaces

/-!
# The symmetric monoidal infinity-category of surfaces

The surfaces with a framing or an orientation are the objects of an infinity-category whose
morphisms are the embeddings, and their disjoint unions make it symmetric monoidal.

## Main results

* `FactorizationHomology.isSymmetricMonoidal_mfld2Op`
-/

universe u

open CategoryTheory InfinityCat

namespace FactorizationHomology

/-- `FactorizationHomology.Mfld2Op` is the infinity-category of framed or oriented surfaces and
their embeddings, the homotopy coherent nerve of the topological category of these, and it is
symmetric monoidal: the tensor product of two surfaces is their disjoint union. -/
theorem isSymmetricMonoidal_mfld2Op (s : Bool) :
    Nonempty (SimplicialNerve (Surface.Cat.{u} s) ≅
      (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1})) ∧
    IsSymmetricMonoidal (Mfld2Op.{u} s).2 ∧
    ∀ {A B S : Surface.{u} s} {inl : A ⟶ S} {inr : B ⟶ S}
      (h : IsBinaryDisjointUnion (Surface.forget.{u} s) A B S inl inr),
      IsCoCartesianEdge (Mfld2Op.{u} s).2 (OperadicNerve.edge
        (OperadicNerve.Fam.Hom.ofPair inl inr h.1.1 h.1.2 h.2.1)) := by
  refine ⟨?_, ?_, fun h => OperadicNerve.isCoCartesianEdge_edge_ofPair h⟩
  · have := Published2.Links.OperadicNerve.isIso_nerveToUnderlying.{u} s
    exact ⟨asIso (Mfld2Op.nerveToUnderlying.{u} s)⟩
  · exact OperadicNerve.isSymmetricMonoidal_proj _ _
      ⟨(Surface.plane.{u} s).restrict ⊥, Surface.isEmpty_restrict_bot _,
        fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
      fun A B =>
        let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, h⟩

end FactorizationHomology
