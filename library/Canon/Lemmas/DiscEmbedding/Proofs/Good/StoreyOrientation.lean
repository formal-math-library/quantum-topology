/-
The orientation of the caps of a storey.
-/
import Canon.Lemmas.DiscEmbedding.Grope.SocketOrientation
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarOrientation

/-!
# The caps of a storey share one orientation

Discs on positive framed circles are positive, and the sockets of their stages are positive for
the opposite orientation. So all caps of a storey on positive circles have one orientation, which
depends only on the parity of the height.

## Main results

* `DiscEmbedding.IsStorey.exists_preservesOrientation`.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {X S : Set M} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {κ : Type u}
  {C : κ → ℂ × ℂ → M} {n : ℕ}

/-- **The caps of a storey on positive circles share one orientation.** -/
theorem IsStorey.exists_preservesOrientation (h : IsStorey J X C n P S)
    (hdim : finrank ℝ EM = 4) (hC : ∀ k, IsTube J circlePeriods (C k))
    (hpos : ∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (C k ∘ collarSwap) 0) :
    ∀ d ∈ P, d.2.PreservesOrientation (if Even n then ν else -ν) o := by
  induction h generalizing ν with
  | @caps X κ _ C D hX hcol hD =>
    rintro d rfl
    rw [if_pos (by simp)]
    exact D.preservesOrientation_of_hasCollar hdim C hC hpos fun k =>
      ⟨0, (turnCircle_zero (C k)).symm ▸ hcol k⟩
  | @stage X κ _ C n A B PA PB T hX hcol hoff hself hA hB ihA ihB =>
    have hT : T.PreservesOrientation ν o :=
      T.toPlumbedDiscs.preservesOrientation_of_hasCollar hdim C hC hpos fun k =>
        ⟨0, (turnCircle_zero (C k)).symm ▸ hcol k⟩
    intro d hd
    have hd' : d.2.PreservesOrientation (if Even n then -ν else - -ν) o := by
      rcases hd with hd | hd
      · exact ihA (fun q => T.isTube_socket true q) (fun q => T.preservesAt_socket hT true q) d hd
      · exact ihB (fun q => T.isTube_socket false q) (fun q => T.preservesAt_socket hT false q) d hd
    by_cases hn : Even n
    · rw [if_pos hn] at hd'
      rwa [if_neg (by simp [Nat.even_add_one, hn])]
    · have e : - -ν = ν := neg_neg ν
      rw [if_neg hn, e] at hd'
      rwa [if_pos (by simp [Nat.even_add_one, hn])]

end DiscEmbedding
