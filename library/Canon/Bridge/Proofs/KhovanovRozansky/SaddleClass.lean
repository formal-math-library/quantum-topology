import Canon.Bridge.Proofs.KhovanovRozansky.DressedMovieClass
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie

/-!
# The class of a saddle step

The cobordism of a saddle step has a movie of a relabelling, a saddle and a relabelling that
underlie the step, so it has the class of this dressed saddle.

## Main results

* `KhovanovRozansky.isDressedClass_frameClass_of_isSaddleStep`.
-/

noncomputable section

open Canon.LinkHomology (DressedStep)
open Canon.LinkHomology.KhovanovRozansky

namespace KhovanovRozansky

variable {n : ℕ} (hn : 0 < n) {X Y : Σ P : Diagram.PD, P.Orientation}
  {F : Knot.Frame X} {G : Knot.Frame Y}

/-- A saddle step has the class of a dressed saddle that underlies it. -/
theorem isDressedClass_frameClass_of_isSaddleStep {s : Knot.MovieStep X Y}
    {E : Knot.LinkCobordism F.link G.link} (hk : s.kind = .saddle)
    (hs : Knot.IsSaddleStep F G E s) : IsDressedClass s (frameClass hn F G E) := by
  obtain ⟨T, a, c, C, band, L, L', V, V', pre, post, hT, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃,
    hμ⟩ := hs.exists_underlies hk
  exact isDressedClass_frameClass_of_movie hn _ hμ hT ha hac hc hL hL' hw₁ hw₂ hw₃

end KhovanovRozansky

end
