/-
The half edges at a vertex of a planar spine use different slots.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Spine

/-!
# Slots

Two bands that leave a vertex by the same slot would share their windows; so the half edges at
a vertex have different slots, and the loops have different vertices, at which every other half
edge is in the slot `0`.

## Main results

* `Standardisation.PlanarSpine.slot_injective`, `leaf_injective`, `slot_eq_zero_of_ends_leaf`.
-/

noncomputable section

open Set Complex

namespace Standardisation.PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- Half edges at one vertex have different slots. -/
theorem slot_injective {e e' : Fin nE} {b b' : Bool} (hv : S.ends e b = S.ends e' b')
    (hs : S.slot e b = S.slot e' b') : e = e' ∧ b = b' := by
  have hm : ∀ c : Bool, (⟨if c then 1 else 0, 0⟩ : ℂ) ∈ bandRect := fun c => by
    rw [bandRect, mem_reProdIm]
    cases c <;> norm_num
  have h : S.band e ⟨if b then 1 else 0, 0⟩ = S.band e' ⟨if b' then 1 else 0, 0⟩ := by
    rw [(S.band_eq e b _ (hm b) rfl).eq_of_nhds, (S.band_eq e' b' _ (hm b') rfl).eq_of_nhds, hv,
      hs]
    congr 1
    cases b <;> cases b' <;> simp [arm]
  obtain rfl : e = e' := by
    by_contra hne
    exact disjoint_left.1 (S.disjoint_band e e' hne) ⟨_, hm b, rfl⟩ (h ▸ ⟨_, hm b', rfl⟩)
  obtain ⟨O, -, hRO, -, hi, -⟩ := S.band_embedded e
  have := congrArg Complex.re (hi (hRO (hm b)) (hRO (hm b')) h)
  refine ⟨rfl, ?_⟩
  cases b <;> cases b' <;> simp at this ⊢

/-- The slots of the two ends of a loop are `1` and `2`. -/
theorem slot_loop_cases (i : Fin g) :
    (S.slot (S.loop i) false = 1 ∧ S.slot (S.loop i) true = 2) ∨
      S.slot (S.loop i) false = 2 ∧ S.slot (S.loop i) true = 1 := by
  have hne : S.slot (S.loop i) false ≠ S.slot (S.loop i) true := fun h =>
    Bool.false_ne_true (S.slot_injective (S.ends_loop i).symm h).2
  have h0 := S.slot_loop i false
  have h1 := S.slot_loop i true
  revert h0 h1 hne
  generalize S.slot (S.loop i) false = a
  generalize S.slot (S.loop i) true = b
  fin_cases a <;> fin_cases b <;> simp

/-- A half edge at the vertex of a loop is an end of the loop or is in the slot `0`. -/
theorem slot_eq_zero_of_ends_leaf {e : Fin nE} {b : Bool} {i : Fin g} (hv : S.ends e b = S.leaf i)
    (he : e ≠ S.loop i) : S.slot e b = 0 := by
  by_contra h0
  obtain ⟨c, hc⟩ : ∃ c, S.slot (S.loop i) c = S.slot e b := by
    rcases S.slot_loop_cases i with h | h
    · generalize hk : S.slot e b = k at h0 ⊢
      fin_cases k
      · exact absurd rfl h0
      · exact ⟨false, h.1⟩
      · exact ⟨true, h.2⟩
    · generalize hk : S.slot e b = k at h0 ⊢
      fin_cases k
      · exact absurd rfl h0
      · exact ⟨true, h.2⟩
      · exact ⟨false, h.1⟩
  have hvc : S.ends (S.loop i) c = S.ends e b := by
    rw [hv]
    cases c
    · rfl
    · exact S.ends_loop i
  exact he (S.slot_injective hvc hc).1.symm

/-- Different loops have different vertices. -/
theorem leaf_injective : Function.Injective S.leaf := by
  intro i j h
  by_contra hij
  exact S.slot_loop i false
    (S.slot_eq_zero_of_ends_leaf (i := j) h fun he => hij (S.loop_injective he))

end Standardisation.PlanarSpine
