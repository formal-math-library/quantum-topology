import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Tangle.StringLink

/-!
# The orientation of a string link

A string link of Chmutov, Duzhin and Mostovoy has no orientation.  `TangleB.IsStringLink` asks that
the strings run from the top face to the bottom face.  Every string link has exactly one orientation
of this kind.

* `Checks.StringLink.existsUnique_isStringLink_reverseArcs`: exactly one choice of directions for
  the strings makes them run downwards.
* `Checks.StringLink.isReparam_of_carrier_eq`: string links with the same image are the same
  oriented tangle.
-/

open TangleB

namespace Checks.StringLink

variable {n : ℕ} {p q : Fin n → ℝ} {T T' : TangleB n 0}

/-- The two ends of a vertical line between the faces of a box are different. -/
theorem top_ne_bottom (T : TangleB n 0) (x : ℝ) : ((x, 0, T.height) : ℝ × ℝ × ℝ) ≠ (x, 0, 0) :=
  fun h => T.height_pos.ne' (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h)

/-- If the ends of each string lie vertically above each other, in either order, then exactly one
choice of strings to be reversed gives a string link. -/
theorem existsUnique_isStringLink_reverseArcs (hw : T.width = 1)
    (hT : ∀ i, (T.arc i 0 = (p i, 0, T.height) ∧ T.arc i 1 = (p i, 0, 0)) ∨
      (T.arc i 0 = (p i, 0, 0) ∧ T.arc i 1 = (p i, 0, T.height))) :
    ∃! s : Fin n → Bool, (T.reverseArcs s).IsStringLink p := by
  have key (s : Fin n → Bool) : (T.reverseArcs s).IsStringLink p ↔
      ∀ i, (s i = true ↔ T.arc i 0 = (p i, 0, 0)) := by
    refine ⟨fun h i => ?_, fun h => ⟨hw, fun i => ?_⟩⟩
    · have h0 := (h.2 i).1
      rw [reverseArcs_arc, reverseArcs_height] at h0
      rcases hT i with h' | h' <;> cases hs : s i <;>
        simp_all [top_ne_bottom T (p i), (top_ne_bottom T (p i)).symm]
    · have hi := h i
      rw [reverseArcs_arc, reverseArcs_arc, reverseArcs_height]
      rcases hT i with h' | h' <;> cases hs : s i <;> simp_all [top_ne_bottom T (p i)]
  classical
  exact ⟨fun i => decide (T.arc i 0 = (p i, 0, 0)), (key _).2 fun i => decide_eq_true_iff,
    fun s hs => funext fun i => Bool.eq_iff_iff.2 (((key s).1 hs i).trans decide_eq_true_iff.symm)⟩

/-- Two string links in boxes of the same height with the same image differ by a change of
parametrisation that preserves the directions of the strings. -/
theorem isReparam_of_carrier_eq (hT : T.IsStringLink p) (hT' : T'.IsStringLink q)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) : T.IsReparam T' := by
  obtain ⟨s, r, σ, τ, φ, ψ, h⟩ := exists_isReparam_reverse_of_carrier_eq
    (hT.1.trans hT'.1.symm) hh hc
  have hs : s = fun _ => false := funext fun i => by
    obtain ⟨-, h0, -, hi⟩ := h.2.2.1 i
    have e := hi 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, (hT'.2 _).1, reverse_arc] at e
    cases hsi : s i
    · rfl
    · have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) e
      simp [hsi, revParam, (hT.2 i).2, T'.height_pos.ne'] at this
  have hT0 : T.reverse s r = T := ext_of rfl rfl (fun i t => by rw [reverse_arc, hs]; rfl)
    fun j => j.elim0
  exact ⟨σ, τ, φ, ψ, hT0 ▸ h⟩

end Checks.StringLink
