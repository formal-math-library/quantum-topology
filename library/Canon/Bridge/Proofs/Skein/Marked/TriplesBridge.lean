/-
The two reduced skein algebras from a correspondence which respects crossings.
-/
import Canon.Bridge.Proofs.Skein.Marked.Bridge
import Canon.Bridge.Proofs.Skein.Marked.TrivialLoop

/-!
# The reduced skein algebras from crossings alone

A correspondence of classes which takes links to the lowered axes of their good bands respects
trivial components and arcs parallel to the boundary from tangles to links, and trivial components
from links to tangles.  So the reduced skein algebras agree as soon as it respects crossings both
ways and arcs parallel to the boundary from links to tangles.

## Main results

* `Skein.MarkedBridge.nonempty_reducedAlgEquiv_of_triples`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- **The reduced skein algebras are isomorphic** along a correspondence of classes which respects
crossings both ways and arcs parallel to the boundary. -/
theorem nonempty_reducedAlgEquiv_of_triples (hB : IsDual S B)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (ho : S.orientation = o.toOther)
    (R : Type*) [CommRing R] (A : Rˣ)
    {e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ} (he : IsAxisCorrespondence hB e)
    (htriple : ∀ Lp L0 Li : MarkedLink (𝓡∂ 2) B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      ∃ α αA αB, CorrespondsTo e Lp α ∧ CorrespondsTo e L0 αA ∧ CorrespondsTo e Li αB ∧
        IsStatedKauffmanTriple S.puncturedOrientation α αA αB)
    (htriple' : ∀ α αA αB, S.IsLink α → S.IsLink αA → S.IsLink αB →
      IsStatedKauffmanTriple S.puncturedOrientation α αA αB →
        ∃ Lp L0 Li, CorrespondsTo e Lp α ∧ CorrespondsTo e L0 αA ∧ CorrespondsTo e Li αB ∧
          MarkedLink.IsSkeinTriple o Lp L0 Li)
    (hparallel : ∀ L : MarkedLink (𝓡∂ 2) B, L.HasBoundaryParallelArc →
      S.toReducedSkeinAlgebra R A (tangleSkein R A e (MarkedLinkClass.mk L)) = 0) :
    Nonempty (ReducedSkeinAlgebra o B R A ≃ₐ[R] S.ReducedSkeinAlgebra R A) := by
  have hgood : ∀ T : MarkedCurves S.carrier B,
      ∃ (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ)
        (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ),
        IsGoodParam B c a ∧ IsAxis B c a T.loop T.arc ∧
          ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreLevel B (a j) t = 0 := fun T =>
    (exists_goodParam S.orientation hB.finite T).imp fun _ =>
      Exists.imp fun _ h => ⟨h.1, h.2.1, fun j t _ => h.2.2 j t⟩
  refine nonempty_reducedAlgEquiv o R A e (tangleSkein_of_isSkeinTriple R A e htriple)
    (tangleSkein_eq_of_isTrivialUnion hB o ho R A e he) ?_ hparallel fun α h hp =>
      linkSkein_mem_boundaryParallelSubmodule hB o R A e hgood he α h hp
  rintro a b (⟨α, αA, αB, h, hA, hB', hK, rfl, rfl⟩ | ⟨β, α, h, h', hK, rfl, rfl⟩)
  · obtain ⟨Lp, L0, Li, hp, h0, hi, hT⟩ := htriple' α αA αB h hA hB' hK
    rw [map_add, map_smul, map_smul, hp.lift_linkVector R A, h0.lift_linkVector R A,
      hi.lift_linkVector R A, ← sub_eq_zero, ← sub_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inl ⟨Lp, L0, Li, hT, rfl⟩))
  · rw [map_smul, MarkedSurface.linkVector, MarkedSurface.linkVector, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, one_smul, one_smul]
    exact linkSkein_eq_of_isStatedTrivialLoop hB o ho R A e he
      (fun T => (hgood T).imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1⟩) h h' hK

end Skein.MarkedBridge
