/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Segment

/-!
# The identifications of the turned stage

A triangle of the turned stage has its own three corners: a half of a gap has the bottom, an end
across the gap and the top.  Points of two triangles are one point of the page only with the same
weights at these corners.  A point inside the side from the bottom to the top of a half of a gap is
in the halves of this gap only, and the two triangles at a slit are apart inside the slit.

## Main definitions

* `FieldTheoryResults.PinchCollar.turnedCorners`: the corners of the triangles in increasing order.

## Main results

* `FieldTheoryResults.PinchCollar.turnedWeight_eq_of_tri_eq`: one point has one family of weights.
* `FieldTheoryResults.PinchCollar.eq_gap_of_tri_eq`, `tri_slot_ne`: the sides of the gaps and the slits.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex weight spread)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ}

/-- The corners of a triangle of the turned stage in increasing order. -/
def turnedCorners : Index n → Fin 3 → Vertex n
  | .inl (k, false) => ![.bottom, .leftEnd k, .rightEnd k]
  | .inl (k, true) => ![.leftEnd k, .rightEnd k, .top]
  | .inr (.inl (g, b)) => ![.bottom, bif b then gapRight g else gapLeft g, .top]
  | .inr (.inr false) => ![.bottom, .leftDown, .leftUp]
  | .inr (.inr true) => ![.rightDown, .rightUp, .top]

/-- The corners of the numbered triangles. -/
abbrev turnedRow (n : ℕ) (i : Fin (4 * (n + 1))) : Fin 3 → Vertex n :=
  turnedCorners ((number n).symm i)

/-- The point of the tetrahedron of a turn over a point of a half of its gap. -/
def halfLift (b : Bool) (q : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 4) :=
  stdSimplex.map (lowerFace turnOrder (!b)).succAbove q

/-- The weights of a half of a gap are those of that point. -/
theorem turnedWeight_gap (g : Fin (n + 1)) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    weight (turnedRow n) (number n (.inr (.inl (g, b)))) q =
      spread (gapCorners g) (halfLift b q) := by
  have h := Model.weight_face (tri := turnedRow n) (v := gapCorners g)
    (i := number n (.inr (.inl (g, b)))) (σ := 1) (a := lowerFace turnOrder (!b)) (fun l => by
      simp only [turnedRow, Equiv.symm_apply_apply]
      cases b <;> fin_cases l <;> rfl) q
  rwa [show stdSimplex.map (⇑(1 : Equiv.Perm (Fin 3))) q = q from stdSimplex.map_id_apply q] at h

/-- Off the gaps the corners are those of the row. -/
theorem rowCorners_eq_turned {x : Index n} (hx : ∀ g b, x ≠ .inr (.inl (g, b))) :
    rowCorners n (number n x) = turnedRow n (number n x) := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · cases b
    · exact (rowCorners_slot k).1.trans (by simp [turnedRow, turnedCorners])
    · exact (rowCorners_slot k).2.trans (by simp [turnedRow, turnedCorners])
  · exact absurd rfl (hx g b)
  · refine (congrArg Prod.fst (rowTable_number _)).trans (funext fun l => ?_)
    simp only [turnedRow, Equiv.symm_apply_apply]
    cases b <;> fin_cases l <;> rfl

variable (w : List (Fin (n - 1) × Bool))

/-- A point of the turned stage in the first stage of the book. -/
theorem exists_book (x : Index n) (q : stdSimplex ℝ (Fin 3)) :
    ∃ (z : Index n) (q' : stdSimplex ℝ (Fin 3)),
      (turnedLayering w).tri 0 (number n x) q = (bookSchedule w).tri 0 (number n z) q' ∧
      (((∀ g b, x ≠ .inr (.inl (g, b))) ∧ z = x ∧
          weight (rowCorners n) (number n z) q' = weight (turnedRow n) (number n x) q) ∨
        ∃ g b c, x = .inr (.inl (g, b)) ∧ z = .inr (.inl (g, c)) ∧
          weight (rowCorners n) (number n z) q' =
            spread (gapCorners g) (foldCoords (halfLift b q))) := by
  by_cases hx : ∃ g b, x = .inr (.inl (g, b))
  · obtain ⟨g, b, rfl⟩ := hx
    have hp : ∀ c, (gapFlip g).pair c = number n (.inr (.inl (g, !c))) := fun c => by
      cases c <;> rfl
    obtain ⟨c, q', e, hw⟩ := exists_turned_eq w g (!b) q
    rw [hp, hp, Bool.not_not] at e
    rw [hp] at hw
    exact ⟨_, q', e, Or.inr ⟨g, b, !c, rfl, rfl, hw⟩⟩
  · push Not at hx
    refine ⟨x, q, ?_, Or.inl ⟨hx, rfl, ?_⟩⟩
    · rw [(turnedLayering_of_notGap w fun g b e => by
        cases b
        · exact hx g true ((number n).injective e).symm
        · exact hx g false ((number n).injective e).symm).1]
      rfl
    · funext v
      unfold Model.weight
      rw [rowCorners_eq_turned hx]

/-- Two halves of one gap give one point only from one point of the tetrahedron of the turn. -/
theorem halfLift_eq_of_tri_eq {g : Fin (n + 1)} {b b' : Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (turnedLayering w).tri 0 (number n (.inr (.inl (g, b)))) q =
      (turnedLayering w).tri 0 (number n (.inr (.inl (g, b')))) q') :
    halfLift b q = halfLift b' q' := by
  have hp : ∀ c, number n (.inr (.inl (g, c))) = (gapFlip g).pair !c := fun c => by cases c <;> rfl
  rw [hp, hp, (turnedLayering_gap w g _).1, (turnedLayering_gap w g _).1] at h
  refine Model.eq_of_proj_eq_of_weight ((gapQuad_spec w g).1 h) ?_
  simp only [halfLift, Model.lowWeight_face]

/-- In a book triangle with both ends across a gap the turned triangle is a half of this gap. -/
theorem eq_gap_of_weights {g : Fin (n + 1)} {x z : Index n} {q' : stdSimplex ℝ (Fin 3)}
    (hz : (∀ g' b, x ≠ .inr (.inl (g', b))) ∧ z = x ∨
      ∃ g' b c, x = .inr (.inl (g', b)) ∧ z = .inr (.inl (g', c)))
    (hR : weight (rowCorners n) (number n z) q' (gapRight g) ≠ 0)
    (hL : weight (rowCorners n) (number n z) q' (gapLeft g) ≠ 0) :
    ∃ b, x = .inr (.inl (g, b)) := by
  have mem : ∀ v, weight (rowCorners n) (number n z) q' v ≠ 0 → v ∈ range (row z) := fun v hv => by
    obtain ⟨l, hl, -⟩ := Model.exists_corner hv
    rw [show rowCorners n (number n z) = row z ∘ turnover (rowClockwise z) from
      congrArg Prod.fst (rowTable_number z)] at hl
    exact ⟨_, hl⟩
  obtain ⟨c, hc⟩ := eq_gap_of_corners g (mem _ hR) (mem _ hL)
  rcases hz with ⟨hne, rfl⟩ | ⟨g', b, c', rfl, rfl⟩
  · exact absurd hc (hne g c)
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hc
    exact ⟨b, by rw [hc.1]⟩

/-- Away from one of the ends across the gap the fold does nothing. -/
theorem spread_fold_eq {g : Fin (n + 1)} {y : stdSimplex ℝ (Fin 4)}
    (h : spread (gapCorners g) (foldCoords y) (gapRight g) = 0 ∨
      spread (gapCorners g) (foldCoords y) (gapLeft g) = 0) :
    foldCoords y = y := by
  obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply y
  have h₁ : spread (gapCorners g) (foldCoords y) (gapRight g) = foldCoords y 1 :=
    Model.spread_apply (gapCorners_injective g) _ 1
  have h₂ : spread (gapCorners g) (foldCoords y) (gapLeft g) = foldCoords y 2 :=
    Model.spread_apply (gapCorners_injective g) _ 2
  have hm : min (y 0) (y 3) = 0 := by
    have : (0 : ℝ) ≤ min (y 0) (y 3) := le_min (y.2.1 0) (y.2.1 3)
    rcases h with h | h
    · rw [h₁, f₁] at h
      linarith [(show (0 : ℝ) ≤ y 1 from y.2.1 1)]
    · rw [h₂, f₂] at h
      linarith [(show (0 : ℝ) ≤ y 2 from y.2.1 2)]
  refine stdSimplex.ext (funext fun m => ?_)
  fin_cases m <;> simp [f₀, f₁, f₂, f₃, hm]

/-- **One point of the page has one family of weights at the corners of the turned stage.** -/
theorem turnedWeight_eq_of_tri_eq {x x' : Index n} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (turnedLayering w).tri 0 (number n x) q = (turnedLayering w).tri 0 (number n x') q') :
    weight (turnedRow n) (number n x) q = weight (turnedRow n) (number n x') q' := by
  by_cases hs : ∃ g b b', x = .inr (.inl (g, b)) ∧ x' = .inr (.inl (g, b'))
  · obtain ⟨g, b, b', rfl, rfl⟩ := hs
    rw [turnedWeight_gap, turnedWeight_gap, halfLift_eq_of_tri_eq w h]
  obtain ⟨z, r, e, hz⟩ := exists_book w x q
  obtain ⟨z', r', e', hz'⟩ := exists_book w x' q'
  have hW : weight (rowCorners n) (number n z) r = weight (rowCorners n) (number n z') r' :=
    weight_eq_of_tri_eq w (e.symm.trans (h.trans e'))
  have key : ∀ {x x' z z' : Index n} {q r r' : stdSimplex ℝ (Fin 3)},
      ((∀ g b, x ≠ .inr (.inl (g, b))) ∧ z = x ∧
          weight (rowCorners n) (number n z) r = weight (turnedRow n) (number n x) q ∨
        ∃ g b c, x = .inr (.inl (g, b)) ∧ z = .inr (.inl (g, c)) ∧
          weight (rowCorners n) (number n z) r =
            spread (gapCorners g) (foldCoords (halfLift b q))) →
      ((∀ g b, x' ≠ .inr (.inl (g, b))) ∧ z' = x' ∨
        ∃ g b c, x' = .inr (.inl (g, b)) ∧ z' = .inr (.inl (g, c))) →
      weight (rowCorners n) (number n z) r = weight (rowCorners n) (number n z') r' →
      (¬∃ g b b', x = .inr (.inl (g, b)) ∧ x' = .inr (.inl (g, b'))) →
      weight (rowCorners n) (number n z) r = weight (turnedRow n) (number n x) q := by
    rintro x x' z z' q r r' (⟨-, -, hx⟩ | ⟨g, b, c, rfl, rfl, hx⟩) hz' hW hs
    · exact hx
    rw [hx, turnedWeight_gap, spread_fold_eq (g := g) ?_]
    by_contra hne
    push Not at hne
    rw [← hx, hW] at hne
    obtain ⟨b', hb'⟩ := eq_gap_of_weights hz' hne.1 hne.2
    exact hs ⟨g, b, b', rfl, hb'⟩
  rw [← key hz (hz'.imp (fun h => ⟨h.1, h.2.1⟩)
      fun ⟨g, b, c, h₁, h₂, _⟩ => ⟨g, b, c, h₁, h₂⟩) hW hs,
    hW, key hz' (hz.imp (fun h => ⟨h.1, h.2.1⟩)
      fun ⟨g, b, c, h₁, h₂, _⟩ => ⟨g, b, c, h₁, h₂⟩) hW.symm
      fun ⟨g, b, b', h₁, h₂⟩ => hs ⟨g, b', b, h₂, h₁⟩]

/-- **Inside the side from the bottom to the top of a half of a gap there are only the halves of
this gap.** -/
theorem eq_gap_of_tri_eq {g : Fin (n + 1)} {b : Bool} {x' : Index n}
    {q q' : stdSimplex ℝ (Fin 3)}
    (h : (turnedLayering w).tri 0 (number n (.inr (.inl (g, b)))) q =
      (turnedLayering w).tri 0 (number n x') q')
    (h₀ : 0 < q 0) (h₂ : 0 < q 2) : ∃ b', x' = .inr (.inl (g, b')) := by
  obtain ⟨z, r, e, hz⟩ := exists_book w (.inr (.inl (g, b))) q
  obtain ⟨z', r', e', hz'⟩ := exists_book w x' q'
  have hW := weight_eq_of_tri_eq w (e.symm.trans (h.trans e'))
  obtain ⟨hne, -, -⟩ | ⟨g', b', c, hg, rfl, hx⟩ := hz
  · exact absurd rfl (hne g b)
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  obtain ⟨-, f₁, f₂, -⟩ := foldCoords_apply (halfLift b q)
  have hy : halfLift b q 0 = q 0 ∧ halfLift b q 3 = q 2 := by
    cases b
    · exact ⟨stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 0,
        stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 2⟩
    · exact ⟨stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 0,
        stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 2⟩
  have hm : 0 < min (halfLift b q 0) (halfLift b q 3) :=
    lt_min (hy.1.symm ▸ h₀) (hy.2.symm ▸ h₂)
  refine eq_gap_of_weights (z := z') (q' := r')
    (hz'.imp (fun h => ⟨h.1, h.2.1⟩) fun ⟨g, b, c, a₁, a₂, _⟩ => ⟨g, b, c, a₁, a₂⟩) ?_ ?_ <;>
    rw [← hW, hx]
  · rw [show gapRight g = gapCorners g 1 from rfl, Model.spread_apply (gapCorners_injective g), f₁]
    linarith [show (0 : ℝ) ≤ halfLift b q 1 from (halfLift b q).2.1 1]
  · rw [show gapLeft g = gapCorners g 2 from rfl, Model.spread_apply (gapCorners_injective g), f₂]
    linarith [show (0 : ℝ) ≤ halfLift b q 2 from (halfLift b q).2.1 2]

/-- **The two triangles at a slit are apart inside it.** -/
theorem tri_slot_ne (k : Fin n) {q q' : stdSimplex ℝ (Fin 3)} (h₀ : q 0 = 0) (h₁ : 0 < q 1)
    (h₂ : 0 < q 2) : (turnedLayering w).tri 0 (number n (.inl (k, false))) q ≠
      (turnedLayering w).tri 0 (number n (.inl (k, true))) q' := by
  intro h
  have hb : ∀ b, ∀ g c, (gapFlip g).pair c ≠ number n (.inl (k, b)) := fun b g c e => by
    cases c <;> simpa using (number n).injective e
  rw [(turnedLayering_of_notGap w (hb false)).1, (turnedLayering_of_notGap w (hb true)).1] at h
  change (bookSchedule w).tri 0 _ q = (bookSchedule w).tri 0 _ q' at h
  rw [tri_zero_eq, tri_zero_eq] at h
  have he := ((Model.stage_eq_iff _ _ _ _ _).1 h).2 k
  change Model.OnSlit (fun j => anticlockwise (rowTable n j)) _ _ k →
    Model.side (fun j => anticlockwise (rowTable n j)) _ k =
      Model.side (fun j => anticlockwise (rowTable n j)) _ k at he
  have hw : ∀ v, weight (fun j => anticlockwise (rowTable n j)) (number n (.inl (k, false)))
      (stdSimplex.map (turnover (rowTable n (number n (.inl (k, false)))).2) q) v =
      weight (rowCorners n) (number n (.inl (k, false))) q v :=
    congrFun (weight_anticlockwise _ q)
  have hs := Model.sum_simplex q
  have he' := he ⟨by
      rw [Model.OnEdge, hw, hw]
      simp only [Model.weight, (rowCorners_slot k).1, Fin.sum_univ_three]
      simp
      linarith, by
      rw [hw]
      simp [Model.weight, (rowCorners_slot k).1, Fin.sum_univ_three]
      linarith, by
      rw [hw]
      simp [Model.weight, (rowCorners_slot k).1, Fin.sum_univ_three]
      linarith⟩
  simp [Model.side, anticlockwise_rowTable, rowStage, row, Fin.exists_fin_succ] at he'

end FieldTheoryResults.PinchCollar

end
