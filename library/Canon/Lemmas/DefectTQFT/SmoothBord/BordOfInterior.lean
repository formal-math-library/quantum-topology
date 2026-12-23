/-
Decorated bordisms from their interior and their collars.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Decorated
import Canon.Lemmas.OrientedStratified.BordOfInterior

/-!
# Decorated bordisms from the interior and the collars

A compact space that consists of an open decorated manifold and the ends of two collars, along which
the strata and their labels are those of the ends, is a decorated bordism.

## Main definition

* `DefectTQFT.DecoratedBord.ofInterior`
-/

open Set OrientedStratified

noncomputable section

universe u

namespace DefectTQFT

variable {n : ℕ} {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}
  {M N : DecoratedClosed F} {X U : Type} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X] [TopologicalSpace U]

/-- A compact space with a decorated interior `T` and collars of its ends, as a decorated bordism.
The labels are those of `T` and, along the collars, those of the ends. -/
def DecoratedBord.ofInterior {T : Decorated fullSpace L U} {f : U → X}
    {c : M.carrier × (Ici 0 : Set ℝ) → X} {d : N.carrier × (Ici 0 : Set ℝ) → X}
    (h : IsCollared (M := M.toClosed) (N := N.toClosed) T.toStratification f c d)
    (hT : T.IsFrontierFinite univ) (hF : ∀ x, T.IsModelledAt ((adjacencyLevel (n + 1)).models F) x)
    (label : X → Σ i, L i) (hf : ∀ x, label (f x) = T.label x)
    (hc : ∀ p, label (c p) = M.label p.1) (hd : ∀ p, label (d p) = N.label p.1) :
    DecoratedBord M N where
  toBord := h.toBord hT
  label := label
  label_in := hc
  label_out := hd
  isLabelledAt x hx := by
    obtain ⟨y, rfl⟩ := h.interior_strat.le hx
    obtain ⟨S, hS, g, hg, ⟨z, rfl⟩, hi⟩ := hF y
    exact ⟨_, ⟨S, hS, rfl⟩, f ∘ g, h.isOpenEmbedding.comp hg, ⟨z, rfl⟩, fun y =>
      ⟨(hi y).1.toHalf.comp (h.isOrientedIsoAt (g y)), (hf (g y)).trans (hi y).2⟩⟩

end DefectTQFT

end
