/-
Every pair of pants of a marking allows a braiding.
-/
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMovesTests.Exchange
import Canon.Lemmas.FurtherNotions.SeamMovesTests.TurnedStar

/-!
# Existence of braidings

In one pair of pants of a marking the graph is exchanged for its preimage under the half twist.

## Main results

* `FurtherNotions.SeamMoves.exists_braiding`: markings by straight triangles.
* `FurtherNotions.SeamMoves.exists_braiding_star`: markings by stars with a distinguished edge.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar FurtherTheory

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {φ : ℂ → S}

/-- **Every pair of pants allows a braiding**, which changes the seams there and nothing else. -/
theorem exists_braiding {M : Marking X IsStraightTriangle}
    (h : HasGraph M φ 2 pantsHoles standardSeams ∅) :
    ∃ M' : Marking X IsStraightTriangle, IsBraidingMove M M' ∧ M'.curves = M.curves ∧
      M'.points = M.points ∧ M'.edges = M.edges \ (fun s => φ '' s) '' standardSeams ∪
        (fun s => φ '' (halfTwist ⁻¹' s)) '' standardSeams := by
  obtain ⟨M', hc, hp, he, -⟩ := exists_halfTwist_preimage h.1 h.2.1
  obtain ⟨h1, h2⟩ := Marking.seamsIn_exchange (h.2.1 ▸ he) (forall_mem_image.2 fun s hs =>
    nonempty_turned φ hs)
  have hd : ∀ N : Marking X IsStraightTriangle, N.distinguished = ∅ := fun N =>
    N.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1
  refine ⟨M', ⟨_, _, φ, isStraightTriangle_iff.2 ⟨rfl, rfl, rfl, rfl⟩, h,
    ⟨hc ▸ hp ▸ h.1, ?_, ?_⟩,
    ⟨_, subset_rfl, h.1.2.2.1⟩, ⟨_, subset_rfl, hc ▸ h.1.2.2.1⟩, by rw [hc], by rw [hp], h2.symm,
    by rw [hd, hd]⟩, hc, hp, he⟩
  · rw [h1, image_image]
    rfl
  · simp [hd, seamsIn]

/-- **Every pair of pants of a marking by stars allows a braiding**, which exchanges its star with
the distinguished edge for their preimages under the half twist. -/
theorem exists_braiding_star {M : FurtherTheory.Marking X} {G D : Set (Set ℂ)}
    (hG : IsStandardGraph 2 pantsHoles G D) (h : HasGraph M φ 2 pantsHoles G D) :
    ∃ M' : FurtherTheory.Marking X, IsBraidingMove M M' ∧ M'.curves = M.curves ∧
      HasGraph M' φ 2 pantsHoles ((fun s => halfTwist ⁻¹' s) '' G)
        ((fun s => halfTwist ⁻¹' s) '' D) := by
  obtain ⟨M', hc, hp, he, hd, ho⟩ := exists_turned_star hG h.1
  have h' : HasGraph M' φ 2 pantsHoles ((fun s => halfTwist ⁻¹' s) '' G)
      ((fun s => halfTwist ⁻¹' s) '' D) := ⟨hc ▸ hp ▸ h.1, he, hd⟩
  exact ⟨M', ⟨G, D, φ, hG, h, h', ho⟩, hc, h'⟩

end FurtherNotions.SeamMoves
