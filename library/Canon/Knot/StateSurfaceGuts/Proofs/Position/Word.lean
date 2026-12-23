/-
The word of a path that crosses a disc system finitely often.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Words of crossing paths

A path that meets the middle discs at finitely many times, each time going from one side of a
disc to the other, has the product of the letters of these crossings for its word, and the word
has a letter for each crossing exactly when no two consecutive crossings go back through one
side.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.CrossesAt`: a path goes through a disc at a time.

## Main results

* `SkeinStructure.Guts.DiscSystem.word_eq_mk_of_crossesAt`: the word of such a path.
* `SkeinStructure.Guts.DiscSystem.length_word_eq_iff`: when it has no cancellation.
-/

open Set Topology Filter FreeGroup
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- The path `γ` goes through the disc `l.1` at the time `s`, upwards when `l.2` holds and
downwards otherwise. -/
def CrossesAt {x y : X} (γ : Path x y) (l : Fin m × Bool) (s : I) : Prop :=
  γ s ∈ range (D.slab l.1) ∧
    (∀ᶠ t in 𝓝[>] s, γ t ∈ D.slab l.1 '' {p | 0 < height l.2 * p.2}) ∧
    ∀ᶠ t in 𝓝[<] s, γ t ∈ D.slab l.1 '' {p | height l.2 * p.2 < 0}

variable {D} [T2Space X] {x y : X} {γ : Path x y}

/-- The height of a point in a slab is the one it is given by. -/
theorem crossings_g_slab (i : Fin m) (p : Metric.closedBall (0 : ℂ) 1 × ℝ) :
    D.crossings.g (some i) (D.slab i p) = if 0 ≤ p.2 then FreeGroup.of i else 1 := by
  simp [crossings, (D.isOpenEmbedding_slab i).injective.mem_set_image]

/-- Near a time the lift of a path follows one primitive. -/
theorem eventually_lift_eq (γ : Path x y) {a : Option (Fin m)} {s : I}
    (ha : γ s ∈ D.crossings.U a) : ∀ᶠ t in 𝓝 s, (D.crossings.lift γ t).val =
      (D.crossings.lift γ s).val * (D.crossings.g a (γ s))⁻¹ * D.crossings.g a (γ t) := by
  filter_upwards [(D.crossings.lift γ).continuous.continuousAt.preimage_mem_nhds
    ((D.crossings.isOpen_sheet a
      ((D.crossings.lift γ s).val * (D.crossings.g a (γ s))⁻¹)).mem_nhds
        ⟨by rwa [D.crossings.pt_lift], by rw [D.crossings.pt_lift, inv_mul_cancel_right]⟩)]
    with t ht
  have := ht.2
  rwa [D.crossings.pt_lift] at this

/-- Between two times with no meeting of the middle discs the lift keeps its value. -/
theorem lift_val_eq_of_forall_notMem (γ : Path x y) {a b : I}
    (h : ∀ t ∈ uIcc a b, γ t ∉ D.middle) :
    (D.crossings.lift γ a).val = (D.crossings.lift γ b).val := by
  have hloc : IsLocallyConstant fun t : uIcc a b => (D.crossings.lift γ t).val := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_lift_eq γ (a := none) (h t t.2))] with t' ht'
    have hg : ∀ z, D.crossings.g none z = 1 := fun z => rfl
    rw [ht', hg, hg, inv_one, mul_one, mul_one]
  have : PreconnectedSpace (uIcc a b) := Subtype.preconnectedSpace isPreconnected_uIcc
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, left_mem_uIcc⟩ ⟨b, right_mem_uIcc⟩

/-- At a crossing the value of the lift is multiplied by its letter. -/
theorem CrossesAt.eventually_lift_val_eq {l : Fin m × Bool} {s : I} (h : D.CrossesAt γ l s) :
    ∀ᶠ t in 𝓝[<] s, ∀ᶠ t' in 𝓝[>] s,
      (D.crossings.lift γ t').val = (D.crossings.lift γ t).val * FreeGroup.mk [l] := by
  obtain ⟨hs, hr, hl⟩ := h
  have hev := eventually_lift_eq γ (a := some l.1) (by simpa [crossings] using hs)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hl] with t ht ⟨p, hp, hpt⟩
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hr] with t' ht' ⟨p', hp', hpt'⟩
  rw [ht, ht', ← hpt, ← hpt', crossings_g_slab, crossings_g_slab]
  obtain ⟨i, b⟩ := l
  cases b
  · simp only [height, Bool.false_eq_true, if_false, mem_ofPred_eq] at hp hp'
    rw [if_pos (by linarith : 0 ≤ p.2), if_neg (by linarith : ¬ 0 ≤ p'.2)]
    simp [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, mul_assoc]
  · simp only [height, if_true, mem_ofPred_eq] at hp hp'
    rw [if_neg (by linarith : ¬ 0 ≤ p.2), if_pos (by linarith : 0 ≤ p'.2)]
    simp [FreeGroup.of, mul_assoc]

/-- **The word of a crossing path.**  A path that meets the middle discs at the times `s k` only,
crossing there by the letters `l k`, has their product for its word. -/
theorem word_eq_mk_of_crossesAt {n : ℕ} {s : Fin n → I} (hs : StrictMono s)
    (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1) (l : Fin n → Fin m × Bool)
    (hmid : ∀ t, γ t ∈ D.middle → t ∈ range s) (hl : ∀ k, D.CrossesAt γ (l k) (s k)) :
    D.word γ = FreeGroup.mk (List.ofFn l) := by
  suffices key : ∀ (k : ℕ) (hk : k ≤ n) (t : I), t ∉ range s →
      (∀ j : Fin n, s j < t ↔ (j : ℕ) < k) →
      (D.crossings.lift γ t).val = FreeGroup.mk ((List.ofFn l).take k) by
    have h1 := key n le_rfl 1 (fun ⟨k, hk⟩ => (hs1 k).ne hk) fun j => iff_of_true (hs1 j) j.2
    rw [List.take_of_length_le (by simp)] at h1
    exact h1
  intro k
  induction k with
  | zero =>
    intro _ t ht hlt
    rw [List.take_zero, ← lift_val_eq_of_forall_notMem γ (a := 0) (b := t) fun u hu hm => ?_,
      D.crossings.lift_zero]
    · rfl
    · obtain ⟨j, rfl⟩ := hmid u hm
      rw [uIcc_of_le (show (0 : I) ≤ t from t.2.1)] at hu
      exact (Nat.not_lt_zero _) ((hlt j).1 (lt_of_le_of_ne hu.2 fun e => ht ⟨j, e⟩))
  | succ k ih =>
    intro hk t ht hlt
    set j : Fin n := ⟨k, hk⟩
    have hjt : s j < t := (hlt j).2 (Nat.lt_succ_self k)
    have hev := (hl j).eventually_lift_val_eq
    have hne0 : (𝓝[<] s j).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0 j⟩
    have hne1 : (𝓝[>] s j).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hs1 j⟩
    have hfinite : (range s).Finite := finite_range s
    have hbelow : ∀ᶠ u in 𝓝[<] s j, u < s j ∧ ∀ i, s i ≠ u ∧ (s i < s j → s i < u) := by
      refine eventually_and.2 ⟨eventually_mem_nhdsWithin, eventually_all.2 fun i => ?_⟩
      rcases lt_trichotomy (s i) (s j) with h | h | h
      · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with u hu
        exact ⟨hu.ne, fun _ => hu⟩
      · filter_upwards [eventually_mem_nhdsWithin] with u (hu : u < s j)
        exact ⟨h ▸ hu.ne', fun hi => absurd h hi.ne⟩
      · filter_upwards [eventually_mem_nhdsWithin] with u (hu : u < s j)
        exact ⟨(hu.trans h).ne', fun hi => absurd h hi.le.not_gt⟩
    obtain ⟨u, hu, ⟨huj, hu'⟩⟩ := (hev.and hbelow).exists
    have hu_val := ih (Nat.le_of_succ_le hk) u (fun ⟨i, hi⟩ => (hu' i).1 hi) fun i => by
      refine ⟨fun hi => ?_, fun hi => (hu' i).2 (hs hi)⟩
      by_contra hc
      exact absurd (hi.trans huj) ((hs.monotone (show j ≤ i from Nat.le_of_not_lt hc)).not_gt)
    obtain ⟨v, hv, hvt, hvj⟩ := (hu.and (((eventually_lt_nhds hjt).filter_mono
      nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
    have hvjt : s j < v := hvj
    have hconst : (D.crossings.lift γ t).val = (D.crossings.lift γ v).val := by
      refine (lift_val_eq_of_forall_notMem γ fun w hw hm => ?_).symm
      obtain ⟨i, rfl⟩ := hmid w hm
      rw [uIcc_of_le hvt.le] at hw
      have hi : (i : ℕ) < k + 1 := (hlt i).1 (lt_of_le_of_ne hw.2 fun e => ht ⟨i, e⟩)
      exact absurd (hvjt.trans_le hw.1)
        (hs.monotone (show i ≤ j from Nat.le_of_lt_succ hi)).not_gt
    rw [hconst, hv, hu_val, mul_mk, List.take_succ_eq_append_getElem (by simpa using hk)]
    simp [j]

/-- The word of a crossing path has a letter for each crossing exactly when no crossing is
undone by the next one. -/
theorem length_word_eq_iff {n : ℕ} (l : Fin n → Fin m × Bool) :
    (FreeGroup.mk (List.ofFn l)).toWord.length = n ↔
      ∀ (k : ℕ) (hk : k + 1 < n), (l ⟨k, by omega⟩).1 = (l ⟨k + 1, hk⟩).1 →
        (l ⟨k, by omega⟩).2 = (l ⟨k + 1, hk⟩).2 := by
  rw [toWord_mk]
  constructor
  · intro h k hk
    have := (IsReduced.of_reduce_eq ((reduce.red (L := List.ofFn l)).sublist.eq_of_length
      (by simpa using h)))
    exact fun he => by
      have h' := List.isChain_iff_getElem.1 this k (by simpa using hk)
      simpa using h' (by simpa using he)
  · intro h
    rw [IsReduced.reduce_eq ?_, List.length_ofFn]
    refine List.isChain_iff_getElem.2 fun k hk => ?_
    simpa using h k (by simpa using hk)

end SkeinStructure.Guts.DiscSystem

end
