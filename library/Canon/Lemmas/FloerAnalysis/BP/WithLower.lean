/-
A pointed diagram with another family of lower circles, and with the two families exchanged.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.HS.CircleBand

/-!
# Changing one family of a diagram on its surface

Handleslides change one family of circles and keep the surface.  This file names the resulting
diagrams, the exchange of the two families, and the arcs along which circles are slid.

## Main definitions

* `FloerAnalysis.BP.IsLowerFamily D γ`: the family `γ` can replace the lower circles of `D`.
* `FloerAnalysis.BP.withLower`: the diagram with this family.
* `FloerAnalysis.BP.swap`: the diagram with the two families exchanged.
* `FloerAnalysis.BP.SlideStep`: a handleslide of diagrams with further points.
* `FloerAnalysis.BP.IsClearingArc D Z i η`: an arc from the lower circle `i` along which the other
  lower circles are slid over it.
-/

open Set Function
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.BP

/-- What the family `γ` must satisfy to replace the lower circles of `D`. -/
structure IsLowerFamily (D : PointedDiagram) (γ : Fin D.d → Circle → D.Surface) : Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)
  disjoint : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))
  transverse : ∀ i j s t, γ i s = D.upper j t →
    (conj (HeegaardFloer.velocity (γ i) s) * HeegaardFloer.velocity (D.upper j) t).im ≠ 0
  w_notMem : ∀ m, D.w m ∉ ⋃ i, range (γ i)
  component : ∀ p ∉ ⋃ i, range (γ i), ∃! m, D.w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p

variable {D : PointedDiagram}

/-- The diagram with another family of lower circles. -/
abbrev withLower (D : PointedDiagram) (γ : Fin D.d → Circle → D.Surface)
    (h : IsLowerFamily D γ) : PointedDiagram :=
  { D with
    lower := γ
    lower_isSmoothEmbedding := h.isSmoothEmbedding
    lower_disjoint := h.disjoint
    transverse := h.transverse
    w_notMem := fun m => fun hm => hm.elim (h.w_notMem m) fun hu => D.w_notMem m (Or.inr hu)
    lower_component := h.component }

/-- The lower circles of a diagram are such a family. -/
theorem isLowerFamily_lower (D : PointedDiagram) : IsLowerFamily D D.lower :=
  ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, D.transverse,
    fun m hm => D.w_notMem m (Or.inl hm), D.lower_component⟩

/-- The diagram with the two families exchanged. -/
abbrev swap (D : PointedDiagram) : PointedDiagram :=
  { D with
    lower := D.upper
    upper := D.lower
    lower_isSmoothEmbedding := D.upper_isSmoothEmbedding
    upper_isSmoothEmbedding := D.lower_isSmoothEmbedding
    lower_disjoint := D.upper_disjoint
    upper_disjoint := D.lower_disjoint
    transverse := fun i j s t h h0 => D.transverse j i t s h.symm (by
      rw [show ∀ x y : ℂ, (conj x * y).im = -(conj y * x).im from fun x y => by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring, h0, neg_zero])
    w_notMem := fun m hm => D.w_notMem m hm.symm
    lower_component := D.upper_component
    upper_component := D.lower_component }

/-- A handleslide of diagrams with further points. -/
abbrev SlideStep (P Q : Σ E : PointedDiagram, Set E.Surface) : Prop :=
  PointedDiagram.IsHandleslide P.1 P.2 Q.1 Q.2

/-- Exchanging the two families keeps handleslides. -/
theorem isHandleslide_swap {D' : PointedDiagram} {Z : Set D.Surface} {Z' : Set D'.Surface}
    (h : PointedDiagram.IsHandleslide D Z D' Z') :
    PointedDiagram.IsHandleslide (swap D) Z (swap D') Z' := by
  obtain ⟨e, hw, hz, h⟩ := h
  exact ⟨e, hw, hz, h.symm⟩

/-- An arc `η` on `[0, 1]` from the lower circle `i`, which it meets nowhere else, off the upper
circles and, before its end, off the marked points, transverse to the lower circles and not
ending on one. -/
structure IsClearingArc (D : PointedDiagram) (Z : Set D.Surface) (i : Fin D.d)
    (η : ℝ → D.Surface) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ η
  injOn : InjOn η (Icc 0 1)
  velocity_ne : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocity η t ≠ 0
  start : η 0 ∈ range (D.lower i)
  only_start : ∀ t ∈ Ioc (0 : ℝ) 1, η t ∉ range (D.lower i)
  end_notMem : η 1 ∉ ⋃ l, range (D.lower l)
  upper_notMem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∉ ⋃ l, range (D.upper l)
  marked_notMem : ∀ t ∈ Ico (0 : ℝ) 1, η t ∉ range D.w ∪ Z
  transverse : ∀ l s, ∀ t ∈ Icc (0 : ℝ) 1, D.lower l s = η t →
    signedArea (HeegaardFloer.velocity (D.lower l) s) (curveVelocity η t) ≠ 0

/-- The parameters at which a clearing arc meets the lower circles after its start. -/
def arcCrossings (D : PointedDiagram) (η : ℝ → D.Surface) : Set ℝ :=
  {t ∈ Ioc (0 : ℝ) 1 | η t ∈ ⋃ l, range (D.lower l)}

end FloerAnalysis.BP

end
