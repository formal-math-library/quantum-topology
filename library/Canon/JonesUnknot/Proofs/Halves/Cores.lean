/-
Parts of knot diagrams grow from closed parts.
-/
import Canon.JonesUnknot.Proofs.Halves.PeeledDiscs

/-!
# Cores

Take crossings off a part of a prime diagram, one after the other, as long as at most six arcs lead
out of it.  One ends with a single crossing, or with a part from which no further crossing comes
off.  The part grows from this core without ever having more than six ends.

## Main result

* `RefinedNotions.JonesUnknot.exists_core`: what grows to the core of a part grows to the part.
-/

open Diagram

namespace RefinedNotions.JonesUnknot

variable {P : PD} {X : Set P.Crossing}

/-- **A part with at most six ends grows from its core**, that is, from a part that does not lose a
crossing without having more than six ends. -/
theorem exists_core (hP : P.IsPrime) (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) (h6 : P.numOut X ≤ 6) :
    ∃ C ⊆ X, C.Nonempty ∧ P.numOut C ≤ 6 ∧ (∀ c ∈ C, (C \ {c}).Nonempty → 6 < P.numOut (C \ {c})) ∧
      ∀ {S : Disc} {m : ℕ → ℕ} {k : ℕ}, S.IsGrown k → (∀ n, 6 ≤ m n) → S.GrowsOver m P C →
        S.GrowsOver m P X := by
  induction hn : X.ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h : ∃ c ∈ X, (X \ {c}).Nonempty ∧ P.numOut (X \ {c}) ≤ 6
    · obtain ⟨c, hc, hne, h6'⟩ := h
      have hne' := hX'.mono (Set.compl_subset_compl.2 (Set.sdiff_subset (s := X) (t := {c})))
      obtain ⟨C, hCX, hC, hC6, hclosed, hgrow⟩ := ih _
        (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hc) hne hne' h6' rfl
      refine ⟨C, hCX.trans Set.sdiff_subset, hC, hC6, hclosed, fun hS hm hG => ?_⟩
      have hins : insert c (X \ {c}) = X := Set.insert_sdiff_self_of_mem hc
      have hdisc : ∀ {Y : Set P.Crossing}, Y.Nonempty → P.numOut Y ≤ 6 → P.IsDiscPart Y :=
        fun hY h => hP.isDiscPart_of_numOut_lt hY (by omega)
      have hi : ∃ i, (P.edge (c, i)).1 ∈ X \ {c} := by
        by_contra! hi
        have h1 := PD.numOut_union (S := {c}) (K := X \ {c}) (by
          rintro ⟨d, i⟩ hd
          obtain rfl : d = c := hd
          exact hi i) (by simp)
        have h2 := hP.four_le_numOut (Set.singleton_nonempty c) (hne.mono fun x hx => hx.2)
        have h3 := hP.four_le_numOut hne hne'
        rw [Set.singleton_union, hins] at h1
        omega
      have h1 := (hgrow hS hm hG).insert hS hP (hdisc hne h6') (c := c) (fun h => h.2 rfl) hi
      rw [hins] at h1
      exact h1 (hdisc hX h6) hX' (h6.trans (hm _))
    · push Not at h
      exact ⟨X, subset_rfl, hX, h6, h, fun _ _ => id⟩

end RefinedNotions.JonesUnknot
