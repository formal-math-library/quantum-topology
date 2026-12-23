/-
Tracks of isotopies of oriented links of Euclidean space.
-/
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack

/-!
# Every isotopy has a track

An isotopy of oriented links may reparametrize its last link, so its track takes the coframe of
that link near the top.

## Main results

* `Knot.Link.Isotopy.exists_isTrackOf`.
-/

open scoped Manifold

noncomputable section

namespace Knot.Link

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Every isotopy has a track. -/
theorem Isotopy.exists_isTrackOf (f : Isotopy L L') : ∃ S : LinkCobordism L L', S.IsTrackOf f :=
  ⟨f.track (Equiv.refl _) fun _ _ => rfl, f.isTrackOf_track _ _⟩

end Knot.Link

end
