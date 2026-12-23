/-
The cut-off functions on a wide strip exist.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs

/-!
# Cut-off functions on a wide strip exist

Functions on a wide strip are cut off near finitely many points and behind the edges. For each place
there are cut-off functions.

## Main results

* `FloerAnalysis.exists_isPointCutoff`: cut-off functions near finitely many points.
* `FloerAnalysis.exists_isEdgeCutoff`: cut-off functions behind the edges.
-/

open Metric Set
open scoped ContDiff Manifold

namespace FloerAnalysis

/-- **There are cut-off functions** near finitely many points. -/
theorem exists_isPointCutoff {Z : Set ℂ} (hZ : Z.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ τ, IsPointCutoff r Z τ := by
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    hZ.isClosed isOpen_thickening.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (self_subset_thickening hr Z))
  exact ⟨f, f.contMDiff.contDiff, hf, fun hz => eventually_nhdsSet_iff_forall.1 h0 _ hz,
    fun hz => h1.self_of_nhdsSet _ hz⟩

/-- **There are cut-off functions** behind the edges of a strip. -/
theorem exists_isEdgeCutoff {d : ℕ} {p q : Fin d → Bool → ℝ}
    (h : ∀ j, q j false < p j false ∧ p j true < q j true) : ∃ η, IsEdgeCutoff p q η := by
  have h1 (j : Fin d) : Disjoint (Ioo (q j false) (q j true))ᶜ (Icc (p j false) (p j true)) :=
    disjoint_compl_left_iff_subset.2 fun s hs => ⟨(h j).1.trans_le hs.1, hs.2.trans_lt (h j).2⟩
  choose f h0 h1 hf using fun j => exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ) (n := ⊤)
    isOpen_Ioo.isClosed_compl isClosed_Icc (h1 j)
  exact ⟨fun j => f j, fun j => (f j).contMDiff.contDiff, hf,
    fun hs => (h1 _).self_of_nhdsSet _ hs, fun hs => (h0 _).self_of_nhdsSet _ hs⟩

end FloerAnalysis
