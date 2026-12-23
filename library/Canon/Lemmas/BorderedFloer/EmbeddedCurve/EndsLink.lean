/-
The ends of one-dimensional moduli spaces, described by the images of embedded curves.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link

/-!
# Ends of moduli spaces and images of curves

The four kinds of ends of a one-dimensional space of embedded curves are in bijection with those of
the space of images.
-/

open scoped Manifold
open Set HeegaardFloer

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} (hJ : J ∈ H.admissibleStructures) (x y : H.Generator)
  (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
include hJ

/-- The two-story ends by images. -/
theorem bijOn_twoStoryEnds :
    BijOn (Prod.map id (Prod.map id (Prod.map MapClass.image MapClass.image)))
      (H.twoStoryEnds J x y n ρs) (H.imageStoryEnds J x y n ρs) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, l, c, d⟩ ⟨hl, n₁, n₂, hn, h₁, h₂, hc, hd⟩
    exact ⟨hl, n₁, n₂, hn, h₁, h₂, (bijOn_image hJ _ _ _ _).mapsTo hc,
      (bijOn_image hJ _ _ _ _).mapsTo hd⟩
  · rintro a ⟨-, _, _, -, -, -, hc, hd⟩ b ⟨-, _, _, -, -, -, hc', hd'⟩ e
    exact Prod.ext (congrArg Prod.fst e :) <| Prod.ext (congrArg (fun e => e.2.1) e :) <|
      Prod.ext (MapClass.eq_of_image_eq hc hc' (congrArg (fun e => e.2.2.1) e :))
        (MapClass.eq_of_image_eq hd hd' (congrArg (fun e => e.2.2.2) e :))
  · rintro ⟨w, l, c, d⟩ ⟨hl, n₁, n₂, hn, h₁, h₂, hc, hd⟩
    obtain ⟨c, hc, rfl⟩ := (bijOn_image hJ _ _ _ _).surjOn hc
    obtain ⟨d, hd, rfl⟩ := (bijOn_image hJ _ _ _ _).surjOn hd
    exact ⟨(w, l, c, d), ⟨hl, n₁, n₂, hn, h₁, h₂, hc, hd⟩, rfl⟩

/-- The join curve ends by images. -/
theorem bijOn_joinCurveEnds : BijOn (Prod.map id (Prod.map id MapClass.image))
    (H.joinCurveEnds J x y n ρs) (H.imageJoinEnds J x y n ρs) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, ρ, c⟩ ⟨hi, hρ, h, hc⟩
    exact ⟨hi, hρ, h, (bijOn_image hJ _ _ _ _).mapsTo hc⟩
  · rintro a ⟨-, -, -, hc⟩ b ⟨-, -, -, hc'⟩ e
    exact Prod.ext (congrArg Prod.fst e :) <| Prod.ext (congrArg (fun e => e.2.1) e :)
      (MapClass.eq_of_image_eq hc hc' (congrArg (fun e => e.2.2) e :))
  · rintro ⟨i, ρ, c⟩ ⟨hi, hρ, h, hc⟩
    obtain ⟨c, hc, rfl⟩ := (bijOn_image hJ _ _ _ _).surjOn hc
    exact ⟨(i, ρ, c), ⟨hi, hρ, h, hc⟩, rfl⟩

/-- The odd shuffle curve ends by images. -/
theorem bijOn_oddShuffleEnds : BijOn (Prod.map id (Prod.map id MapClass.image))
    (H.oddShuffleEnds J x y n ρs) (H.imageShuffleEnds J x y n ρs) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, ρ, c⟩ ⟨hi, hρ, h, hc⟩
    exact ⟨hi, hρ, h, (bijOn_image hJ _ _ _ _).mapsTo hc⟩
  · rintro a ⟨-, -, -, hc⟩ b ⟨-, -, -, hc'⟩ e
    exact Prod.ext (congrArg Prod.fst e :) <| Prod.ext (congrArg (fun e => e.2.1) e :)
      (MapClass.eq_of_image_eq hc hc' (congrArg (fun e => e.2.2) e :))
  · rintro ⟨i, ρ, c⟩ ⟨hi, hρ, h, hc⟩
    obtain ⟨c, hc, rfl⟩ := (bijOn_image hJ _ _ _ _).surjOn hc
    exact ⟨(i, ρ, c), ⟨hi, hρ, h, hc⟩, rfl⟩

/-- The collisions of neighbouring levels by images. -/
theorem bijOn_collisionEnds : BijOn (Prod.map id MapClass.image)
    (H.collisionEnds J x y n ρs) (H.imageCollisionEnds J x y n ρs) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, c⟩ ⟨hi, hρ, h, hc⟩
    exact ⟨hi, hρ, h, (bijOn_image hJ _ _ _ _).mapsTo hc⟩
  · rintro a ⟨_, -, -, hc⟩ b ⟨_, -, -, hc'⟩ e
    exact Prod.ext (congrArg Prod.fst e :)
      (MapClass.eq_of_image_eq hc hc' (congrArg Prod.snd e :))
  · rintro ⟨i, c⟩ ⟨hi, hρ, h, hc⟩
    obtain ⟨c, hc, rfl⟩ := (bijOn_image hJ _ _ _ _).surjOn hc
    exact ⟨(i, c), ⟨hi, hρ, h, hc⟩, rfl⟩

end BorderedFloer.AnalyticBorderedDiagram
