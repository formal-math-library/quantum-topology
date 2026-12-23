/-
The slice Bennequin bound for the grid invariant τ.
-/
import Canon.KnotFloer.Tau.Proofs.PositiveBraid
import Canon.Lemmas.Braid.MarkedWord

/-!
# The slice Bennequin bound for `τ`

Inserting two positive letters after each negative letter of a braid word gives the braid of the
positive word with the same generators, whose level is known, and each pair of letters raises a
level by at most one.  So no diagram of the closure of a word of exponent sum `e` on `s` strands
has a class below the level `(e - s + 1) / 2`.

## Main results

* `GridConcordance.le_of_hasHatCycle_closedBraid`: the bound for the classes of a diagram.
-/

open scoped Manifold
open Grid Grid.Diagram

namespace GridConcordance

/-- Two positive letters after each negative one give a word whose element of the free group is
the positive word of the same generators. -/
theorem exists_sublist_freeGroup_mk_eq {α : Type*} (w : List (α × Bool)) :
    ∃ v : List (α × Bool), w.Sublist v ∧
      v.length = w.length + 2 * w.countP (fun x => !x.2) ∧
      FreeGroup.mk v = FreeGroup.mk (w.map fun x => (x.1, true)) := by
  induction w with
  | nil => exact ⟨[], List.Sublist.refl _, rfl, rfl⟩
  | cons x w ih =>
    obtain ⟨v, hv, hlen, hmk⟩ := ih
    obtain ⟨i, b⟩ := x
    cases b
    · refine ⟨(i, false) :: (i, true) :: (i, true) :: v,
        .cons_cons _ (.cons _ (.cons _ hv)), ?_, ?_⟩
      · simp only [List.length_cons, List.countP_cons, hlen, Bool.not_false, if_true]
        omega
      · have h : FreeGroup.mk ((i, false) :: (i, true) :: (i, true) :: v) =
            FreeGroup.mk ((i, true) :: v) :=
          Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (x := i) (b := false))
        rw [h, ← List.singleton_append, ← FreeGroup.mul_mk, hmk, FreeGroup.mul_mk,
          List.singleton_append, List.map_cons]
    · refine ⟨(i, true) :: v, hv.cons_cons _, ?_, ?_⟩
      · simp only [List.length_cons, List.countP_cons, hlen, Bool.not_true]
        simp
        omega
      · rw [← List.singleton_append, ← FreeGroup.mul_mk, hmk, FreeGroup.mul_mk,
          List.singleton_append, List.map_cons]

variable {s : ℕ}

/-- **The slice Bennequin bound.**  If the closure of a word of exponent sum `e` on `s` strands is
a knot and `2 g = e - s + 1`, no diagram of the knot has a class below the level `g`. -/
theorem le_of_hasHatCycle_closedBraid {w : List (Fin (s - 1) × Bool)}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hC : Braid.IsClosedBraid w C)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hCK : C.toSphere.IsotopicB K) {g : ℤ}
    (hg : 2 * g = (w.length : ℤ) - 2 * w.countP (fun x => !x.2) - s + 1)
    {m : ℕ} {G : Grid.Diagram (m + 2)} (hG : G.Presents K) {i : Fin (m + 2)} {a : ℤ}
    (ha : G.HasHatCycle i a) : g ≤ a := by
  obtain ⟨v, hwv, hlen, hmk⟩ := exists_sublist_freeGroup_mk_eq w
  obtain ⟨hw, hGw⟩ := hG.drawsWord hC hCK
  obtain ⟨f, hf, -⟩ := hC
  have hperm : Braid.strandPerm v = Braid.strandPerm w := by
    rw [Braid.strandPerm_eq_toPerm_inv, hmk, ← Braid.strandPerm_eq_toPerm_inv]
    exact Braid.MarkedWord.strandPerm_eq_of_map_fst_eq (by simp [List.map_map, Function.comp_def])
  have hv := Braid.ClosedBraid.isClosedBraid_closedBraid v f (by rwa [hperm])
  obtain ⟨D, hD, hiso⟩ :=
    hv.exists_isotopic_of_mk_eq (w' := (w.map Prod.fst).map fun j => (j, true))
      (by rw [hmk, List.map_map]; rfl)
  obtain ⟨n, G', -, hG'⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl
    (Braid.ClosedBraid.closedBraid v f (by rwa [hperm])).toSphere
  obtain ⟨m', rfl⟩ := hG'.exists_add_two
  obtain ⟨hv', hG'v⟩ := hG'.drawsWord hv (Knot.Link.IsotopicB.refl _)
  have hup := (hasHatCycle_of_sublist hG.comp_eq hG'.comp_eq hwv
    (k := (w.countP fun x => !x.2 : ℕ)) (by omega) hw hv' hGw hG'v i 0 a).1 ha
  have := (hasHatCycle_positiveWord hD hiso.toSphere.symm
    (g := g + (w.countP fun x => !x.2 : ℕ)) (by simp only [List.length_map]; omega) hG' 0).2 _ hup
  omega

end GridConcordance
