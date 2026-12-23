import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.BarNatan.IsotopyValue
import Canon.Bridge.Proofs.Knot.Movie.CircleData

/-!
# The Euler characteristic of births and deaths

Births and deaths between frames have Euler characteristic one.

## Main results

* `Knot.IsBirthStep.eulerCharacteristic_eq`, `Knot.IsDeathStep.eulerCharacteristic_eq`.
-/

noncomputable section

open CategoryTheory Canon Canon.BarNatan Canon.LinkHomology
open scoped Manifold

namespace Knot

open Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A birth has Euler characteristic one. -/
theorem IsBirthStep.eulerCharacteristic_eq (h : IsBirthStep F G E s) :
    AlgebraicTopology.eulerCharacteristic E.surface = 1 := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, -, -⟩ := h.exists_movie
  have hs : T.IsSliceAt 1 G.link.toPeriodOne := T.slice_one
  rw [← LinkCobordism.eulerCharacteristic_toSlab,
    ← Canon.LinkCobordism.degree_eq_eulerCharacteristic hT
      (((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hL hw₁).cons _ hb1 hs hw₂)]
  simp [Canon.LinkHomology.Movie.degree, Canon.LinkHomology.MovieStep.degree]

/-- A death has Euler characteristic one. -/
theorem IsDeathStep.eulerCharacteristic_eq (h : IsDeathStep F G E s) :
    AlgebraicTopology.eulerCharacteristic E.surface = 1 := by
  obtain ⟨T, a, L, W, M, hT, ha0, ha1, hL, hw₁, hw₂, -, -⟩ := h.exists_movie
  have hs : T.IsSliceAt 1 G.link.toPeriodOne := T.slice_one
  rw [← LinkCobordism.eulerCharacteristic_toSlab,
    ← Canon.LinkCobordism.degree_eq_eulerCharacteristic hT
      (((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha0 hL hw₁).cons _ ha1 hs hw₂)]
  simp [Canon.LinkHomology.Movie.degree, Canon.LinkHomology.MovieStep.degree]

end Knot

end
