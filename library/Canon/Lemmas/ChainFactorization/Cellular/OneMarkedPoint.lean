/-
Discs with one marked point as surfaces.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Nodal

/-!
# The disc with one marked point

A disc with one open marked point is a surface when both ends of the interval at that point carry
the brane of the disc.

* `ChainFactorization.isNodal_openIn_iff`: an incoming interval.
* `ChainFactorization.isNodal_openOut_iff`: an outgoing interval.
-/

universe u

namespace ChainFactorization

variable {L : Type u}

/-- The disc of the brane `l` with one incoming interval from `s` to `t` is a surface exactly when
`s` and `t` are `l`. -/
theorem isNodal_openIn_iff (l s t : L) :
    CellList.IsNodal ([.disc [(0, some l)], .openIn 0 0] :
      CellList (⟨0, 1, fun _ => s, fun _ => t⟩ : OpenClosedBoundary L)
        ⟨0, 0, Fin.elim0, Fin.elim0⟩) ↔ s = l ∧ t = l := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : some l = some s ∧ some l = some t := h.openIn_labels 0 0 (by simp)
    exact ⟨(Option.some.inj h'.1).symm, (Option.some.inj h'.2).symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp [CellList.slots, CellItem.word],
      by simp [CellList.slots, CellItem.word, CellItem.ends], List.Perm.refl _, List.Perm.refl _,
      List.Perm.refl _, List.Perm.refl _, by simp, by simp, by simp, fun o x h => ?_, by simp,
      by simp, fun x hx h => ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
    · obtain ⟨rfl, rfl⟩ : o = 0 ∧ x = 0 := by simpa using h
      exact ⟨rfl, rfl⟩
    · obtain rfl : x = 0 := by simpa [CellList.slots, CellItem.word] using hx
      simp [CellList.labelAfter, CellItem.word] at h

/-- The disc of the brane `l` with one outgoing interval from `s` to `t` is a surface exactly when
`s` and `t` are `l`. -/
theorem isNodal_openOut_iff (l s t : L) :
    CellList.IsNodal ([.disc [(0, some l)], .openOut 0 0] :
      CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
        ⟨0, 1, fun _ => s, fun _ => t⟩) ↔ s = l ∧ t = l := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : some l = some t ∧ some l = some s := h.openOut_labels 0 0 (by simp)
    exact ⟨(Option.some.inj h'.2).symm, (Option.some.inj h'.1).symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp [CellList.slots, CellItem.word],
      by simp [CellList.slots, CellItem.word, CellItem.ends], List.Perm.refl _, List.Perm.refl _,
      List.Perm.refl _, List.Perm.refl _, by simp, by simp, by simp, by simp, fun o x h => ?_,
      by simp, fun x hx h => ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
    · obtain ⟨rfl, rfl⟩ : o = 0 ∧ x = 0 := by simpa using h
      exact ⟨rfl, rfl⟩
    · obtain rfl : x = 0 := by simpa [CellList.slots, CellItem.word] using hx
      simp [CellList.labelAfter, CellItem.word] at h

end ChainFactorization
