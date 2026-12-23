/-
The reduced links span the skein module of arcs and links.
-/
import Canon.Bridge.Proofs.RogerYang.Resolve
import Canon.Bridge.Proofs.RogerYang.Disc
import Canon.Lemmas.Skein.RogerYang.Span.Merge
import Canon.Lemmas.Skein.RogerYang.Span.Reduced
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Punctured

/-!
# The reduced links span

On a closed surface with finitely many punctures the crossingless links without inessential
components and with at most one end at every puncture span the skein module of arcs and links,
over every commutative ring and for all values of the variables.  The ends are straightened and
merged by the puncture relation, the crossings are resolved, and knots bounding discs with at
most one puncture are removed.

## Main statements

* `Skein.RogerYang.Span.span_reduced`: the spanning.
* `Skein.RogerYang.Span.span_reduced_of_isPuncturedSurface`: for a punctured surface.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein.RogerYang.Span

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [CompactSpace Sbar] {S : Type*} [TopologicalSpace S]
  {ι : S → Sbar} (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
  (u : ↥(range ι)ᶜ → Rˣ)

/-- **The reduced links span** the skein module of a compact surface with finitely many
punctures. -/
theorem span_reduced (hι : IsEmbedding ι) (hV : ((range ι)ᶜ).Finite) :
    Submodule.span R (reducedSet ι o R s u) = ⊤ := by
  classical
  have : SecondCountableTopology Sbar :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Sbar
  have hχ : ∀ v : Sbar, ∃ χ : OpenPartialHomeomorph Sbar ℂ, IsEndChart (range ι)ᶜ χ v := fun v =>
    exists_isEndChart v (hV.sdiff.isClosed)
  choose χ hχ using hχ
  exact span_reduced_eq_top_of hι (fun v _ => hχ v)
    (fun n m c a h _ hs => Merge.mk_mem_span_fewerArcs o R s u hV h hs)
    (simpleEndsSet_subset_span_crossinglessSet o R s u hV χ)
    (fun L n m c a i hL ha hd => Disc.exists_fewerKnots_of_disc o R s hV u L n m c a i hL ha hd)

omit [CompactSpace Sbar] in
/-- The reduced links span the skein module of a punctured surface. -/
theorem span_reduced_of_isPuncturedSurface {g p : ℕ} (h : Surface.IsPuncturedSurface ι g p) :
    Submodule.span R (reducedSet ι o R s u) = ⊤ := by
  obtain ⟨hT, hι, hV, -⟩ := h
  have : CompactSpace Sbar := hT.compactSpace
  exact span_reduced o R s u hι.isEmbedding hV

end Skein.RogerYang.Span
