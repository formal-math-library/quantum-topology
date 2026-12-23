/-
Three annuli in a ring.
-/
import Canon.ClarkMorrisonWalker.LocalPicture
import Mathlib.Tactic

/-!
# Three annuli in a ring

The type of a Klein bottle that three parallel circles cut into annuli.

## Main definitions

* `ClarkMorrisonWalker.SurfaceTest.kleinBottle`.

## Main results

* `ClarkMorrisonWalker.SurfaceTest.kleinBottle_spec`.
-/

namespace ClarkMorrisonWalker.SurfaceTest

open Sum

/-- Three annuli in a ring, each glued to the next along a closed two-sided seam with its fringe
into the earlier one. -/
noncomputable def kleinBottle :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := Fin 3
  Region := Fin 3
  seamOf m :=
    m.elim (fun m => m.elim PEmpty.elim PEmpty.elim) fun m => m.elim PEmpty.elim PEmpty.elim
  regionOf p := Sum.elim PEmpty.elim (Sum.elim PEmpty.elim fun x => bif x.2 then x.1 else x.1 + 1) p
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler _ := 0
  dots _ := 0
  seam_ends z := .inl fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
    fun m => m.elim PEmpty.elim PEmpty.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    have : IsEmpty (EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty) :=
      inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
    let e : Bool ≃
        {p : BoundaryPiece DisorientedSmoothing.empty DisorientedSmoothing.empty (Fin 3) //
          Sum.elim PEmpty.elim (Sum.elim PEmpty.elim fun x => bif x.2 then x.1 else x.1 + 1) p =
            r} :=
      ⟨fun b => ⟨inr (inr (bif b then r else r - 1, b)), by
          cases b
          · show r - 1 + 1 = r
            simp
          · rfl⟩,
        fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p.1, fun b => rfl, by
          rintro ⟨c | c | ⟨z, b⟩, h⟩
          · exact c.elim
          · exact c.elim
          · refine Subtype.ext (congrArg (fun x => inr (inr (x, b))) ?_)
            subst h
            cases b
            · show z + 1 - 1 = z
              simp
            · rfl⟩
    have hc : Nat.card (BoundaryCurveOf (S := DisorientedSmoothing.empty)
        (T := DisorientedSmoothing.empty) (Z := Fin 3)
        (fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
          fun m => m.elim PEmpty.elim PEmpty.elim)
        (fun p => Sum.elim PEmpty.elim
          (Sum.elim PEmpty.elim fun x => bif x.2 then x.1 else x.1 + 1) p) r) = 2 :=
      ((DisorientedSurface.natCard_boundaryCurve_of_isEmpty _ _ r).trans
        (Nat.card_congr e).symm).trans (by simp)
    refine Eq.trans (b := (2 - 2 * (0 : ℕ) - (2 : ℕ) : ℤ)) (by norm_num) ?_
    exact congrArg (fun n : ℕ => (2 - 2 * (0 : ℕ) - n : ℤ)) hc.symm

/-- **A closed disoriented surface that is not orientable**: every seam of the ring lies between two
different regions, the Euler characteristic is zero, and no choice of signs for the regions is
opposite across every seam, so the underlying surface is a Klein bottle. -/
theorem kleinBottle_spec :
    kleinBottle.eulerChar = 0 ∧
      (∀ z, kleinBottle.regionOf (inr (inr (z, true))) ≠
        kleinBottle.regionOf (inr (inr (z, false)))) ∧
      ¬ ∃ sign : kleinBottle.Region → Bool, ∀ z,
        sign (kleinBottle.regionOf (inr (inr (z, false)))) =
          !sign (kleinBottle.regionOf (inr (inr (z, true)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have : IsEmpty (EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty) :=
      inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
    rw [DisorientedSurface.eulerChar, Nat.card_of_isEmpty]
    simp [kleinBottle]
  · intro z
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k = z := ⟨z, rfl⟩
    show k ≠ k + 1
    simp
  · rintro ⟨sign, h⟩
    have h0 := h (0 : Fin 3)
    have h1 := h (1 : Fin 3)
    have h2 := h (2 : Fin 3)
    change sign (1 : Fin 3) = !sign (0 : Fin 3) at h0
    change sign (2 : Fin 3) = !sign (1 : Fin 3) at h1
    change sign (0 : Fin 3) = !sign (2 : Fin 3) at h2
    rw [h0] at h1
    rw [h1] at h2
    cases hs : sign (0 : Fin 3) <;> rw [hs] at h2 <;> cases h2

end ClarkMorrisonWalker.SurfaceTest
