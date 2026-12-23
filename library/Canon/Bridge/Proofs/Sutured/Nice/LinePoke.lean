/-
Fingers of isomorphic maps with fixed lines.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LineIso
import Canon.Bridge.Proofs.Sutured.Nice.Walk

/-!
# Fingers of isomorphic maps

A renaming of the darts carries a finger to a finger, and the maps after them are renamed alike.

## Main results

* `Sutured.Nice.LineMap.Iso.exists_betaFinger`.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice.LineMap

variable {L L' : LineMap}

/-- The renaming backwards. -/
protected def Iso.symm (g : Iso L L') : Iso L' L where
  toEquiv := g.toEquiv.symm
  sA y := g.toEquiv.injective (by rw [← g.sA]; simp)
  sB y := g.toEquiv.injective (by rw [← g.sB]; simp)
  fA y := g.toEquiv.injective (by rw [← g.fA]; simp)
  fB y := g.toEquiv.injective (by rw [← g.fB]; simp)
  parity y := by rw [← g.parity, Equiv.apply_symm_apply]
  marked y := by rw [← g.marked, Equiv.apply_symm_apply]
  fixedA y := by rw [← g.fixedA, Equiv.apply_symm_apply]
  fixedB y := by rw [← g.fixedB, Equiv.apply_symm_apply]

variable (g : Iso L L') {t a : L.toMap.Dart}

/-- The ends of the renamed crossed edge. -/
theorem Iso.alphaEnd_map (p : Fin 1 × Bool × Bool) :
    alphaEnd (fun _ : Fin 1 => g.toEquiv a) p = g.toEquiv (alphaEnd (fun _ : Fin 1 => a) p) := by
  rcases p with ⟨i, _ | _, _ | _⟩ <;> simp [alphaEnd, g.sA, g.fA]

/-- The ends of the renamed pushed edge. -/
theorem Iso.betaEnd_map (p : Bool × Bool) :
    betaEnd (g.toEquiv t) p = g.toEquiv (betaEnd t p) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [betaEnd, g.sB, g.fB]

include g in
/-- A finger can be renamed. -/
theorem Iso.canPush (h : L.toMap.CanPush t fun _ : Fin 1 => a) :
    L'.toMap.CanPush (g.toEquiv t) fun _ : Fin 1 => g.toEquiv a where
  parity_eq i := by rw [g.parity, g.parity]; exact h.parity_eq i
  separated i l hil := absurd (Fin.ext (by omega)) hil
  not_marked := (g.marked t).not.2 h.not_marked
  not_marked_near i := (g.marked a).not.2 (h.not_marked_near i)
  not_marked_far i := i.elim0

/-- The maps after renamed fingers are renamed alike. -/
def Iso.poke (h : L.toMap.CanPush t fun _ : Fin 1 => a) :
    Iso (L.poke h) (L'.poke (g.canPush h)) where
  toEquiv := g.toEquiv.sumCongr (Equiv.refl (Fin 1 × Bool × Bool × Bool))
  sA x := by
    show pushSA _ _ (Sum.map g.toEquiv id x) = Sum.map g.toEquiv id (pushSA t _ x)
    rcases x with x | ⟨i, e, f, _ | _⟩
    · by_cases hx : ∃ p, alphaEnd (fun _ : Fin 1 => a) p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSA, ← g.alphaEnd_map, (g.canPush h).alphaEnd_injective.extend_apply,
          h.alphaEnd_injective.extend_apply]
      · have hx' : ¬∃ p, alphaEnd (fun _ : Fin 1 => g.toEquiv a) p = g.toEquiv x := by
          simpa [g.alphaEnd_map] using hx
        simp [pushSA, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', g.sA]
    · simp [pushSA, g.alphaEnd_map]
    · simp [pushSA]
  sB x := by
    show pushSB _ _ (Sum.map g.toEquiv id x) = Sum.map g.toEquiv id (pushSB t _ x)
    rcases x with x | ⟨i, e, _ | _, k⟩
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSB, ← g.betaEnd_map, (betaEnd_injective _).extend_apply]
      · have hx' : ¬∃ p, betaEnd (g.toEquiv t) p = g.toEquiv x := by
          simpa [g.betaEnd_map] using hx
        simp [pushSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', g.sB]
    all_goals obtain rfl : i = 0 := Fin.ext (by omega)
    · simp [pushSB, g.betaEnd_map]
    · rfl
  fA := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [congrArg Sum.inl (g.fA x), rfl]
  fB := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [congrArg Sum.inl (g.fB x), rfl]
  parity := by
    rintro (x | ⟨i, e, f, k⟩)
    · exact g.parity x
    · show xor (xor (xor (L'.toMap.parity (g.toEquiv t)) e) f) k = _
      rw [g.parity]
      rfl
  marked x := by
    show pushMarked _ _ (Sum.map g.toEquiv id x) ↔ pushMarked t _ x
    rcases x with x | ⟨i, e, _ | _, _ | _⟩ <;>
      simp only [pushMarked, Sum.map_inl, Sum.map_inr, id_eq, g.fA, g.fB, g.marked]
  fixedA := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [g.fixedA x, g.fixedA a]
  fixedB := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [g.fixedB x, Iff.rfl]

/-- A finger of the renamed map is a renamed finger. -/
theorem Iso.exists_betaFinger {L₁ : LineMap} (g : Iso L L') (h : BetaFinger L' L₁) :
    ∃ L₀, BetaFinger L L₀ ∧ Nonempty (Iso L₀ L₁) := by
  obtain ⟨h, hs, free, star⟩ := h
  rename_i t a
  refine ⟨_, .mk (g.symm.canPush h) (g.symm.sameFace hs) ?_ ?_, ⟨(g.symm.poke h).symm⟩⟩
  · exact fun e => free ((g.symm.fixedB t).1 e)
  · intro hst
    refine star ?_
    have h1 := g.sameFace hst
    rw [← g.fB] at h1
    simpa [Iso.symm] using h1

end Sutured.Nice.LineMap
