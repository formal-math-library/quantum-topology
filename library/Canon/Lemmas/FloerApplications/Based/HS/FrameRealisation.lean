/-
The realisation of the nice model by the circles of a slide frame.
-/
import Canon.Lemmas.FloerApplications.Based.HS.NiceRealisation
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceModel

/-!
# The nice model of a frame as a realisation

When the lower circles of a based diagram are those of a slide frame before the slide and the upper
ones are the nice family at a small depth, the picture on the frame gives a realisation of the nice
model with known places: the core is the image of the plane picture, and the bigons of the thin
pairs lie in the bands of the frame.

## Main results

* `FarFloer.Based.NiceRealisation.IsFramed`: the places.
* `FarFloer.Based.exists_isFramed`: the realisation.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.NiceModel
open FarFloer.Signs (SlideFrame frameMargin niceAt niceIndex exists_niceTable)

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {K : Set D.Surface}

/-- A realisation of the nice model is the picture of the nice family of depth `e` on a frame. -/
structure NiceRealisation.IsFramed (B : SlideFrame D.Surface D.d K) (e : ℝ)
    (R : NiceRealisation D {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}) : Prop where
  /-- The lower circles are those before the slide. -/
  lower_eq : D.lower = B.coreCurve
  /-- The upper circles are the nice family. -/
  upper_eq : D.upper = niceAt B e 1
  /-- The numbering is that of the frame. -/
  idx_eq : R.idx = niceIndex B
  /-- The regions of the core are the images of the plane ones. -/
  region_core : ∀ r, R.table.region (.inl r) = B.chart '' B.shape.planeRegion e r
  /-- The crossings of the core are the images of the plane ones, `true` being below the axis. -/
  crossing_core : ∀ c, ∃ z, R.table.crossing (.inl c) = B.chart z ∧
    roundForm (B.shape.lowerEnds c.1).1 (B.shape.lowerEnds c.1).2 z = 0 ∧
    roundForm (B.shape.upperEnds e c.1).1 (B.shape.upperEnds e c.1).2 z = 0 ∧
    if c.2 then z.im < 0 else 0 < z.im
  /-- The other regions are between the circles and the graphs of a sine in the bands. -/
  region_thin : ∀ l, R.table.region (.inr l) =
    B.shell l.1 '' {q | if l.2 then 0 < q.2 ∧ q.2 < 1 / 8 * Real.sin q.1
      else q.2 < 0 ∧ 1 / 8 * Real.sin q.1 < q.2}

/-- **The realisation of the nice model on a frame.** -/
theorem exists_isFramed {B : SlideFrame D.Surface D.d K} {e : ℝ}
    (he : B.shape.IsPictureSmall e (frameMargin B)) (heδ : e < B.δ) (hlow : D.lower = B.coreCurve)
    (hup : D.upper = niceAt B e 1) (hw : range D.w ⊆ K) :
    ∃ R : NiceRealisation D {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}, R.IsFramed B e := by
  have h := exists_niceTable he heδ hw
  rw [← hlow, ← hup] at h
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := h fun p hp =>
    let ⟨m, hm, _⟩ := D.lower_component p hp
    ⟨_, mem_range_self m, hm⟩
  exact ⟨⟨niceIndex B, T, h1, h2, fun c => .inl (h3 c)⟩, hlow, hup, rfl, h4, h5, h6⟩

end FarFloer.Based

end
