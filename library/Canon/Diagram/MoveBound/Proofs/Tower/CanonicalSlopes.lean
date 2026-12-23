/-
A homeomorphism of space between polyhedral tori is homotopic on the torus to a bounded bijection.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CanonicalSlopes.Chart
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Exists

/-!
# Canonical slopes

Both polyhedral tori have flat coordinates with boundedly many pieces.  In them the periods of a
homeomorphism of space are bounded by the slopes of the two sides, so on the torus it is homotopic
to a bijection with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_homotopic`
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A homeomorphism of space between polyhedral tori is homotopic on the torus to a bounded
bijection.** -/
theorem exists_pieces_homotopic (t : ℕ) (T T' : Set (EuclideanSpace ℝ (Fin 3)))
    (hT : IsPolyhedronWith t T) (hT' : IsPolyhedronWith t T')
    (hom : Nonempty (T ≃ₜ Circle × Circle))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hH : H '' T = T') :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hc : ContinuousOn g T)
      (hb : BijOn g T (H '' T)), HasPiecesOn (iteratedExp 20 (t + 10)) g T ∧
      (⟨hb.mapsTo.restrict, hc.mapsToRestrict hb.mapsTo⟩ : C(T, ↥(H '' T))).Homotopic
        (H.image T : C(T, ↥(H '' T))) := by
  subst hH
  obtain ⟨c, d, hc⟩ := hT.exists_torusChart hom
  obtain ⟨c', d', hc'⟩ := hT'.exists_torusChart (hom.map fun φ => (H.image T).symm.trans φ)
  obtain ⟨g, hg, hb, hpieces, hhom⟩ := exists_pieces_homotopic_of_charts H hT hT' hom hc hc'
  refine ⟨g, hg, hb, hpieces.mono ?_, hhom⟩
  set x := t + 10
  have hx : 0 < x := Nat.add_pos_right t (by norm_num)
  calc iteratedExp 8 (t + iteratedExp 10 x + 10) ≤ iteratedExp 8 (iteratedExp 11 x) := by
        refine iteratedExp_mono_right 8 (le_trans ?_ (two_mul_iteratedExp_le 10 hx))
        have := self_le_iteratedExp 10 x
        omega
    _ = iteratedExp 19 x := (iteratedExp_add 8 11 x).symm
    _ ≤ iteratedExp 20 x := iteratedExp_le_iteratedExp (by norm_num) le_rfl

end LowDimensionalTopology.Tower
