/-
The points of the first and the last triangles of a book in straight coordinates.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookDrawn

/-!
# The triangles at the seam in straight coordinates

Up to the first window a book map has the first triangles at their straight places, from the
last window on it has the last ones at those of the first, one turn earlier.

## Main results

* `FieldTheoryResults.Orbifold.bookMap_tri_start`: next to the seam after it.
* `FieldTheoryResults.Orbifold.bookMap_tri_end`: next to the seam before it.
-/

open Set
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookFlips bookWord bookLayering rowTable slots InSpan turnover anticlockwise after
    monodromy_bookWord renameTri)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n N : ℕ}

/-- A point of an anticlockwise triangle is that of the ordered one with the weights turned. -/
theorem point_turnover (c : Fin n → ℂ) (T : Fin N → Stages.Ordered (Vertex n)) (i : Fin N)
    (q : stdSimplex ℝ (Fin 3)) :
    point (position c) (fun i => anticlockwise (T i)) i (stdSimplex.map (turnover (T i).2) q) =
      point (position c) (fun i => (T i).1) i q := by
  have hw : ∀ l, (stdSimplex.map (turnover (T i).2) q : stdSimplex ℝ (Fin 3))
      (turnover (T i).2 l) = q l := fun l => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter, (turnover (T i).2).injective.eq_iff]
  unfold point
  rw [← Equiv.sum_comp (turnover (T i).2)]
  exact Finset.sum_congr rfl fun l _ => by rw [hw]; simp only [Stages.anticlockwise_turnover]

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t d o g)

/-- The first triangles are at their straight places up to the first window. -/
theorem bookMap_tri_start (i : Fin (4 * (n + 1))) {q : stdSimplex ℝ (Fin 3)}
    (hq : (bookSchedule w).tri 0 i q ∈ innerPage n) {s : Icc (0 : ℝ) 1}
    (hs : InSpan (bookFlips w).length 0 s) :
    P.bookMap ((bookSchedule w).tri 0 i q, s) = bookChart P.quot (bookWord w)
      (bookSchedule w).time
      (toSpace (point (position (centres (bookWord w) ((bookSchedule w).time s)))
        (fun i => (rowTable n i).1) i q) s) := by
  set hr := bookSchedule w
  have hm := hr.motion_tri (Nat.zero_le (bookFlips w).length) i q
  have hb : ¬ IsBound (fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)) i
      (stdSimplex.map (turnover (after (rowTable n) ((bookFlips w).take 0) i).2) q) := fun hb => by
    rw [isBound_iff_notMem (hr.isStage_start (Nat.zero_le _)), ← hm] at hb
    exact hb (by simpa [hr.motion_zero] using hq)
  show P.quot (hr.isotopy (s, hr.tri 0 i q), s) = _
  rw [hr.isotopy_tri (Nat.zero_le _) hs,
    Cell.bookChart_stage hr (Cell.quot_one P (monodromy_bookWord w)) rfl
      (hr.isStage_time (Nat.zero_le _) hs) hb,
    point_turnover _ (fun j => after (rowTable n) ((bookFlips w).take 0) j)]
  rfl

/-- The last triangles are at the places of the first, one turn earlier, from the last window
on. -/
theorem bookMap_tri_end (i : Fin (4 * (n + 1))) {q : stdSimplex ℝ (Fin 3)}
    (hq : (bookSchedule w).tri (bookFlips w).length i q ∈ innerPage n) {s : Icc (0 : ℝ) 1}
    (hs : InSpan (bookFlips w).length (bookFlips w).length s) :
    P.bookMap ((bookSchedule w).tri (bookFlips w).length i q, s) = bookChart P.quot (bookWord w)
      (bookSchedule w).time
      (toSpace (point (position (centres (bookWord w) ((bookSchedule w).time s)))
        (fun i => (after (rowTable n) (bookFlips w) i).1) i q) ((s : ℝ) - 1)) := by
  set hr := bookSchedule w
  have hm := hr.motion_tri (le_refl (bookFlips w).length) i q
  have hb : ¬ IsBound (fun i => anticlockwise (after (rowTable n)
      ((bookFlips w).take (bookFlips w).length) i)) i
      (stdSimplex.map (turnover (after (rowTable n)
        ((bookFlips w).take (bookFlips w).length) i).2) q) := fun hb => by
    rw [isBound_iff_notMem (hr.isStage_start le_rfl), ← hm] at hb
    exact hb (((hr.isFixedIsotopy_motion _).mem_innerPage_iff 1 _).2 hq)
  show P.quot (hr.isotopy (s, hr.tri _ i q), s) = _
  rw [hr.isotopy_tri le_rfl hs,
    Cell.bookChart_stage hr (Cell.quot_one P (monodromy_bookWord w)) rfl
      (hr.isStage_time le_rfl hs) hb,
    point_turnover _ (fun j => after (rowTable n) ((bookFlips w).take (bookFlips w).length) j),
    List.take_length]
  rw [show (s : ℝ) - 1 = (s : ℝ) + ((-1 : ℤ) : ℝ) by push_cast; ring, Cell.bookChart_add_int]

end FieldTheoryResults.Orbifold

end
