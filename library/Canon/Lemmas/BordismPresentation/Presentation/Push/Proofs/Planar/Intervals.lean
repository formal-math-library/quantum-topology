/-
The twists of segments of a row by their first and last letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Segments

/-!
# Intervals of a row

The twist of the segment of the letters `k` with `i ≤ k < j` is the twist of an initial segment
behind `i` letters.  These twists generate the twists of segments, so a subgroup containing them
contains all of them.  The ends of pairs of one colour are a row of that colour.

## Main definitions

* `Push.intervalTwist`: the twist of the letters from `i` up to `j`.

## Main results

* `Push.headSegment_eq_one`: segments beyond the row are trivial.
* `Push.intervalTwist_mem`, `Push.segmentSubgroup_map_le`: the intervals generate.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a) {q : ℕ} (c : Fin q)
  (μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c))
  (σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d))
  (θ : Aut (𝟙 a))

/-- The twist of the letters from `s` up to `t`, excluding `t`. -/
def intervalTwist : (L : List PUnit.{o + 1}) → ℕ → ℕ → Aut (row m i c L)
  | [], _, _ => 1
  | _ :: _, _, 0 => 1
  | _ :: L, 0, t + 1 => headSegment m i c μ σ θ L (constNest c L) t
  | _ :: L, s + 1, t + 1 => behindLetter (Forest.act m q c) _ (intervalTwist L s t)

variable {m i c μ σ θ}

/-- A segment beyond the row is trivial. -/
theorem headSegment_eq_one : ∀ (L : List PUnit.{o + 1}) (j : ℕ), L.length < j →
    headSegment m i c μ σ θ L (constNest c L) j = 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _ => rfl
  | _ :: L, j + 1, h => by
    rw [headSegment_cons_self, headSegment_eq_one L j (by simpa using h), map_one]

/-- The intervals are twists of segments. -/
theorem intervalTwist_mem : ∀ (L : List PUnit.{o + 1}) (s t : ℕ),
    intervalTwist m i c μ σ θ L s t ∈ segmentSubgroup m i μ σ θ L (constNest c L)
  | [], _, _ => one_mem _
  | _ :: _, _, 0 => one_mem _
  | x :: L, 0, t + 1 => headSegment_mem x L _ t
  | x :: L, s + 1, t + 1 => behindLetter_mem x (intervalTwist_mem L s t)

/-- A subgroup with the images of all intervals has the images of all twists of segments. -/
theorem segmentSubgroup_map_le : ∀ (L : List PUnit.{o + 1}) {G : Type*} [Group G]
    (φ : Aut (row m i c L) →* G) (H : Subgroup G),
    (∀ s t, s < t → t ≤ L.length → φ (intervalTwist m i c μ σ θ L s t) ∈ H) →
      (segmentSubgroup m i μ σ θ L (constNest c L)).map φ ≤ H
  | [], _, _, φ, H, _ => by
    rw [segmentSubgroup, Subgroup.map_bot]
    exact bot_le
  | x :: L, _, _, φ, H, hH => by
    rw [Subgroup.map_le_iff_le_comap, segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · refine fun g hg => ?_
      obtain ⟨g', hg', rfl⟩ := hg
      exact segmentSubgroup_map_le L (φ.comp (behindLetter (Forest.act m q c) _)) H
        (fun s t hst ht => hH (s + 1) (t + 1) (Nat.succ_lt_succ hst) (by simpa using ht))
        ⟨g', hg', rfl⟩
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      rcases Nat.lt_or_ge L.length j with hj | hj
      · rw [headSegment_eq_one L j hj, map_one]
        exact one_mem _
      · exact hH 0 (j + 1) (Nat.succ_pos j) (by simpa using hj)

end BordismPresentation.Push
