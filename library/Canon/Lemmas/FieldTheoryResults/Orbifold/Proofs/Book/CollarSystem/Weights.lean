/-
Exponents with given sums on the classes of edges.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedWeights

/-!
# Exponents with given sums

Any numbers at the middles of the edges are the sums of exponents: all of a number is put on one
edge with that middle.

## Main results

* `FieldTheoryResults.Orbifold.exists_centreShare_eq`: exponents with given sums.
-/

open Function DefectTQFT

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- **Exponents with given sums on the classes of edges.** -/
theorem exists_centreShare_eq (f : W → ℕ) :
    ∃ w : Fin T.card → Fin 4 → Fin 4 → ℕ, ∀ x ∈ T.edgeCentres, centreShare T w x = f x := by
  classical
  let slot : ∀ x ∈ T.edgeCentres, CentreSlot T := fun x hx =>
    let h := T.mem_edgeCentres.1 hx
    (h.choose, ⟨(h.choose_spec.choose, h.choose_spec.choose_spec.choose),
      h.choose_spec.choose_spec.choose_spec.1⟩)
  have hslot : ∀ x hx, T.edgeCentre (slot x hx).1 (slot x hx).2.1.1 (slot x hx).2.1.2 = x :=
    fun x hx => (T.mem_edgeCentres.1 hx).choose_spec.choose_spec.choose_spec.2
  let U : CentreSlot T → ℕ := fun s =>
    if s = slot (T.edgeCentre s.1 s.2.1.1 s.2.1.2)
        (T.mem_edgeCentres.2 ⟨_, _, _, s.2.2, rfl⟩) then
      f (T.edgeCentre s.1 s.2.1.1 s.2.1.2) else 0
  refine ⟨slotExponents U, fun x hx => ?_⟩
  have hU : ∀ s : CentreSlot T, T.edgeCentre s.1 s.2.1.1 s.2.1.2 = x →
      U s = if s = slot x hx then f x else 0 := fun s h => by
    subst h
    rfl
  unfold centreShare centreShareAt
  rw [Fintype.sum_eq_single (slot x hx).1 fun t ht => Finset.sum_eq_zero fun c _ => ?_,
    Fintype.sum_eq_single (slot x hx).2.1 fun c hc => ?_]
  · rw [if_pos ⟨(slot x hx).2.2, hslot x hx⟩, slotExponents, dif_pos (slot x hx).2.2]
    exact (hU _ (hslot x hx)).trans (if_pos rfl)
  · split_ifs with h
    · rw [slotExponents, dif_pos h.1,
        hU ((slot x hx).1, ⟨(c.1, c.2), h.1⟩) h.2,
        if_neg fun e => hc (congrArg (fun s : CentreSlot T => s.2.1) e)]
    · rfl
  · split_ifs with h
    · rw [slotExponents, dif_pos h.1, hU (t, ⟨(c.1, c.2), h.1⟩) h.2,
        if_neg fun e => ht (congrArg (fun s : CentreSlot T => s.1) e)]
    · rfl

end FieldTheoryResults.Orbifold
