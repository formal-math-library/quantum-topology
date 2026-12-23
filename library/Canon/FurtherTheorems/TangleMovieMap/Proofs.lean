/-
The map of a tangle cobordism does not depend on its movie: proof.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.End
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.StepMaps
import Canon.FurtherTheorems.TangleMovieMap.Statements

/-!
# Projective invariance for tangle cobordisms: proof

* `FurtherTheorems.TangleMovieMap.exists_isMap_and_smul_eq_smul_proved`: every movie of a tangle
  cobordism has a map, and the maps of two movies of one cobordism are proportional.
-/

open FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleMovieMap

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G : Frame ε}

/-- **Every movie of a tangle cobordism has a map, unique up to rational factors**, proved.

Route: the source compares the maps of the two sides of every movie move, which lie in spaces of
morphisms of dimension one.  Here there are no movie moves.  All frames are closed by the mirror
image of the first tangle outside the box, so that a movie becomes one of links; tensored with the
identity of the outside, its map induces on link homology the map of the closed cobordism, up to a
rational factor, whatever the movie
(`FurtherTheorems.TangleCobordism.exists_areMapsOf`).  By duality the homology of the closed diagram
consists of the morphisms from the complex of the first tangle, so the map of the movie is
determined (`FurtherTheorems.TangleCobordism.IsMorphism.isNullMorphism`).  The theorem for links is the
one of this library. -/
theorem exists_isMap_and_smul_eq_smul_proved {n : ℕ} (hn : 0 < n)
    (S : TangleCobordism F.tangle G.tangle) (z : Movie F G) (hz : z.Presents S) :
    (∃ φ, z.IsMap n S φ) ∧ ∀ (z' : Movie F G) φ φ', z.IsMap n S φ → z'.IsMap n S φ' →
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ s • φ = t • φ' :=
  TangleCobordism.exists_isMap_and_smul_eq_smul_of_stepsHaveMaps
    (TangleCobordism.stepsHaveMaps hn F) S z hz

end FurtherTheorems.TangleMovieMap
