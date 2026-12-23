/-
Circles on the levels of parts of a bordism, and the parts of the reversed bordism.
-/
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Part
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.RadialDisc
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Parts and their levels

The map of a part is an embedding, so circles and homotopies in the levels between those of the
part lift to it; a circle of one of the two levels is a circle of that end.  On the reversed
bordism a part is a part of `a + b - f` with the levels exchanged.

## Main results

* `BordismPresentation.IsPart.exists_outCircle`, `BordismPresentation.IsPart.exists_inCircle`:
  circles of the two levels.
* `BordismPresentation.IsPart.sameCircle`: circles which are the same inside a part.
* `BordismPresentation.IsPart.reverse`: parts of the reversed bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N A B : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ}
  {c d : ℝ} {V : BordismB A B} {j : V.carrier → W.carrier}

namespace IsPart

/-- The map of a part, as a continuous map. -/
def map (h : IsPart W f c d V j) : C(V.carrier, W.carrier) :=
  ⟨j, h.contMDiff.continuous⟩

/-- The map of a part is an embedding. -/
theorem isEmbedding (h : IsPart W f c d V j) : Topology.IsEmbedding h.map :=
  (h.map.continuous.isClosedEmbedding h.injective).isEmbedding

/-- A point with value between the levels is in the part. -/
theorem mem_range (h : IsPart W f c d V j) {x : W.carrier} (hx : f x ∈ Icc c d) : x ∈ range j :=
  h.range_eq ▸ hx

/-- A circle of the upper level is the circle of a circle of the outgoing end. -/
theorem exists_outCircle (h : IsPart W f c d V j) (a : C(Circle, W.carrier))
    (ha : ∀ u, f (a u) = d) :
    ∃ σ : C(Circle, B.carrier), (h.map.comp V.outEnd).comp σ = a := by
  have hi : Topology.IsClosedEmbedding (h.map.comp V.outEnd) :=
    (h.map.comp V.outEnd).continuous.isClosedEmbedding fun y y' e =>
      congrArg Prod.snd (V.injective_outCollar (h.injective e))
  have hex : ∀ u, ∃ y, h.map (V.outEnd y) = a u := fun u => by
    obtain ⟨v, hv⟩ := h.mem_range (x := a u) ⟨(ha u).symm ▸ h.lt.le, (ha u).le⟩
    obtain ⟨y, hy⟩ := h.exists_outEnd_eq (v := v) (by rw [hv]; exact ha u)
    exact ⟨y, (congrArg j hy).trans hv⟩
  choose s hs using hex
  exact ⟨⟨s, hi.isInducing.continuous_iff.2
    ((funext hs : (h.map.comp V.outEnd) ∘ s = a) ▸ a.continuous)⟩, ContinuousMap.ext hs⟩

/-- A circle of the lower level is the circle of a circle of the incoming end. -/
theorem exists_inCircle (h : IsPart W f c d V j) (a : C(Circle, W.carrier))
    (ha : ∀ u, f (a u) = c) :
    ∃ σ : C(Circle, A.carrier), (h.map.comp V.inEnd).comp σ = a := by
  have hi : Topology.IsClosedEmbedding (h.map.comp V.inEnd) :=
    (h.map.comp V.inEnd).continuous.isClosedEmbedding fun y y' e =>
      congrArg Prod.snd (V.injective_inCollar (h.injective e))
  have hex : ∀ u, ∃ y, h.map (V.inEnd y) = a u := fun u => by
    obtain ⟨v, hv⟩ := h.mem_range (x := a u) ⟨(ha u).ge, (ha u).le.trans h.lt.le⟩
    obtain ⟨y, hy⟩ := h.exists_inEnd_eq (v := v) (by rw [hv]; exact ha u)
    exact ⟨y, (congrArg j hy).trans hv⟩
  choose s hs using hex
  exact ⟨⟨s, hi.isInducing.continuous_iff.2
    ((funext hs : (h.map.comp V.inEnd) ∘ s = a) ▸ a.continuous)⟩, ContinuousMap.ext hs⟩

/-- Circles of a part which are the same in `W` inside a set between the levels are the same in
the part, inside its preimage. -/
theorem sameCircleOn (h : IsPart W f c d V j) {S : Set W.carrier}
    {σ τ : C(Circle, V.carrier)} (hS : ∀ x ∈ S, f x ∈ Icc c d)
    (hst : Surgery.SameCircleOn S (h.map.comp σ) (h.map.comp τ)) :
    Surgery.SameCircleOn (j ⁻¹' S) σ τ :=
  hst.lift h.isEmbedding fun _ hx => h.mem_range (hS _ hx)

/-- Circles of a part which are the same in `W` between the levels are the same in the part. -/
theorem sameCircle (h : IsPart W f c d V j) {S : Set W.carrier}
    {σ τ : C(Circle, V.carrier)} (hS : ∀ x ∈ S, f x ∈ Icc c d)
    (hst : Surgery.SameCircleOn S (h.map.comp σ) (h.map.comp τ)) :
    Surgery.SameCircle σ τ :=
  (h.sameCircleOn hS hst).sameCircle

/-- A part of a function is, reversed, a part of its opposite shifted, with the levels
exchanged. -/
theorem reverse (h : IsPart W f c d V j) (s : ℝ) :
    IsPart W.reverse (fun x => s - f x) (s - d) (s - c) V.reverse j := by
  refine ⟨by linarith [h.lt], h.contMDiff, h.injective, fun [_] => @h.contMDiffOn_invFun ‹_›,
    h.isLocalDiffeomorphAt, fun v hv => Manifold.Orientation.preservesAt_neg_neg_iff.2
      (h.preservesAt v hv), ?_, ?_, ?_, fun v hv => ?_⟩
  · refine h.range_eq.trans (Set.ext fun x => ?_)
    show f x ∈ Icc c d ↔ s - f x ∈ Icc (s - d) (s - c)
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · obtain ⟨ε, hε, he⟩ := h.outCollar
    refine ⟨ε, hε, fun p hp => ?_⟩
    show s - f (j (V.outCollar p)) = _
    rw [he p hp]
    ring
  · obtain ⟨ε, hε, he⟩ := h.inCollar
    refine ⟨ε, hε, fun p hp => ?_⟩
    show s - f (j (V.inCollar p)) = _
    rw [he p hp]
    ring
  · obtain ⟨h1, h2⟩ := h.mem_Ioo v hv
    exact ⟨by linarith, by linarith⟩

end IsPart

end BordismPresentation
