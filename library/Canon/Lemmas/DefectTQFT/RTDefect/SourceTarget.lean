/-
The source and target maps of the labels of walls.
-/
import Canon.DefectTQFT.RTDefect.Data.Sides
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Canon.Lemmas.DefectTQFT.RTDefect.PointSigns
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallChart

/-!
# The source and target maps of the labels of walls

## Main results

* `DefectTQFT.RTDefect.exists_sourceTarget`: the sides of walls are given by two maps from the
  labels of walls to those of regions.
-/

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex FieldTheoryResults.RTDefect

/-- **The source and target maps** `s` and `t` from the labels of walls to those of regions.  The
region beside a wall with the label `x` in a bordism has the label `t x` if an arrow into it,
followed by a positive frame of the wall, is a positive frame of the bordism, and the label `s x`
otherwise.

The wall is drawn at a triangle `f`, with a vertex `w` off the ends of the bordism, and the arrow
leads to the vertex `v` of a tetrahedron over this triangle. -/
theorem exists_sourceTarget (D : DefectData.{u} 3) : ∃ s t : D.Label 2 → D.Label 3,
    (∀ x a b, LeadsBetween x a b ↔ a = s x ∧ b = t x) ∧
    ∀ {M N : DefectObj D} (P : DefectBordism M N) {f : Finset ℕ} {v w : ℕ} {x r},
      f.card = 3 → w ∈ f → v ∉ f →
      w ∉ P.inMap '' M.complex.vertices → w ∉ P.outMap '' N.complex.vertices →
      P.complex.label f = some ⟨2, x⟩ → P.complex.label {w} = some ⟨2, x⟩ →
      P.complex.label (insert v f) = some ⟨3, r⟩ →
      r = if P.complex.orient f * (P.complex.orient (insert v f) * shuffleSign f {v}) = 1
        then t x else s x := by
  have key (x : D.Label 2) : ∃ p : D.Label 3 × D.Label 3, LeadsBetween x p.1 p.2 := by
    obtain ⟨S, hS, hsph⟩ := D.exists_isDefectSphere 2 x 1
    obtain ⟨a, b, he⟩ := exists_equivalent_twoPointSphere hsph
    exact ⟨(a, b), hS.symm.trans (class_mk_eq_mk_iff.2 he)⟩
  choose p hp using key
  refine ⟨fun x => (p x).1, fun x => (p x).2, fun x a b => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · exact twoPointSphere_eq_iff.1 (h.symm.trans (hp x))
  · exact h.1 ▸ h.2 ▸ hp x
  · intro M N P f v w x r hf3 hwf hv hin hout hf hw hr
    obtain ⟨W⟩ := exists_wallModel (P.isModelled w (mem_faces.2 (by rw [hw]; rfl)) hin hout) hw
      (hp x) (Nat.zero_le _)
    obtain ⟨q, hq⟩ := exists_support_eq (P := P.complex) (mem_faces.2 (by rw [hr]; rfl))
    have hl : P.complex.labelAt q = some ⟨3, r⟩ := (congrArg P.complex.label hq).trans hr
    have hqw : 0 < q.1 w := (q.2.1 w).lt_of_ne'
      ((ne_zero_iff_mem_support q w).2 (hq ▸ Finset.mem_insert_of_mem hwf))
    have hpos : 0 < W.coord q 0 ↔
        P.complex.orient f * (P.complex.orient (insert v f) * shuffleSign f {v}) = 1 := by
      rw [W.coord_pos_iff hwf hf hf3 (Nat.zero_le _) hv hr hq, sideSign_eq, pow_zero]
    rcases W.labelAt_coord q hqw with ⟨-, e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩
    · simp [hl] at e
    · rw [if_neg fun h1 => (hpos.2 h1).not_gt h0]
      simpa [hl] using e
    · rw [if_pos (hpos.1 h0)]
      simpa [hl] using e

end DefectTQFT.RTDefect

end
