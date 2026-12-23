import Canon.Diagram.TwistRegions
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting twist regions

The twist regions of a link diagram are counted by naming a crossing in each: if every crossing is
led to the chosen crossing of its twist region by passing several times to a crossing on a common
bigon, there are as many twist regions as chosen crossings.

## Main results

* `ComplementaryLemmas.natCard_sameTwistRegion`: the number of twist regions.
-/

open Diagram

namespace ComplementaryLemmas

/-- **The number of twist regions.**  The map `f` leads every crossing to itself or to a crossing on
a common bigon, and after `k` steps two crossings on a common bigon are at the same place; the
places reached are as many as there are twist regions. -/
theorem natCard_sameTwistRegion {D : PD} (f : D.Crossing → D.Crossing) (k : ℕ)
    (hf : ∀ c, f c = c ∨ D.BoundBigon c (f c))
    (hk : ∀ c c', D.BoundBigon c c' → f^[k] c = f^[k] c') :
    Nat.card (Quot D.SameTwistRegion) = (Finset.univ.image f^[k]).card := by
  have hchain : ∀ (n : ℕ) (c : D.Crossing), D.SameTwistRegion c (f^[n] c) := fun n => by
    induction n with
    | zero => exact fun c => .refl c
    | succ n ih =>
      intro c
      rw [Function.iterate_succ_apply]
      refine .trans _ _ _ ?_ (ih (f c))
      rcases hf c with h | h
      · rw [h]
        exact .refl c
      · exact .rel _ _ h
  have hconst : ∀ c c', D.SameTwistRegion c c' → f^[k] c = f^[k] c' := fun c c' h => by
    induction h with
    | rel c c' h => exact hk c c' h
    | refl c => rfl
    | symm c c' _ ih => exact ih.symm
    | trans c c' c'' _ _ ih ih' => exact ih.trans ih'
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (.ofBijective (Quot.lift (fun c => ⟨f^[k] c, by simp⟩)
    fun c c' h => Subtype.ext (hconst c c' h)) ⟨?_, ?_⟩)
  · rintro ⟨c⟩ ⟨c'⟩ h
    have h : f^[k] c = f^[k] c' := congrArg Subtype.val h
    exact Quot.sound ((hchain k c).trans _ _ _ (h ▸ (hchain k c').symm))
  · rintro ⟨c, hc⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨Quot.mk _ c, rfl⟩

end ComplementaryLemmas
