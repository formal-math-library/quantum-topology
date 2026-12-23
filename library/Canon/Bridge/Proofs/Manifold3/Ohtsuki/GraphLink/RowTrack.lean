import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotWord

/-!
# Tracks in a row of slots

Pure tracks of at most one unit of time run one in each slot of a row. When each deforms from the
track of a word, the closure of the row is isotopic, component by component, to the closed link of
a word of the product of the braids.

## Main definitions

* `Canon.StrandSystem.Track.row`: the tracks in a row of unit slots.

## Main results

* `Canon.StrandSystem.Track.exists_word_row`: the word of the row.
* `Canon.StrandSystem.exists_word_tripleTracks`: the closure of a row of tracks of slots is the
  closed link of a product of conjugated blocks.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

namespace StrandSystem

open BraidWord (track)
open BraidGroup (toPerm ofWord)

namespace Track

variable {n d : ℕ}

/-- A track of no motion. -/
theorem point_eq_base_of_perm (T : Track n) (hp : T.perm = 1) (hl : T.len ≤ 1) (p : Fin n)
    {τ : ℝ} (h : τ ≤ 0 ∨ 1 ≤ τ) : T.point p τ = base p := by
  rcases h with h | h
  · exact T.before p τ h
  · rw [T.after p τ (hl.trans h), hp, Equiv.Perm.one_apply]

/-- Where the tracks in unit slots have the point `p` at a time. -/
def rowPoint (T : Fin d → Track n) (p : Fin n) (τ : ℝ) : ℝ × ℝ :=
  base p + ∑ k, ((T k).point p (τ - (k : ℕ)) - base p)

/-- In the slot `k` only the track `T k` moves. -/
theorem rowPoint_eq (T : Fin d → Track n) (hp : ∀ k, (T k).perm = 1) (hl : ∀ k, (T k).len ≤ 1)
    (k : Fin d) {τ : ℝ} (h : (k : ℕ) ≤ τ ∧ τ ≤ (k : ℕ) + 1) (p : Fin n) :
    rowPoint T p τ = (T k).point p (τ - (k : ℕ)) := by
  rw [rowPoint, Finset.sum_eq_single k (fun j _ hj => ?_) (fun hk => absurd (Finset.mem_univ k) hk),
    add_sub_cancel]
  refine sub_eq_zero.2 (point_eq_base_of_perm _ (hp j) (hl j) p ?_)
  rcases lt_or_gt_of_ne hj with hjk | hjk
  · right
    have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
    linarith [h.1]
  · left
    have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hjk
    linarith [h.2]

/-- Before the first slot and after the last one the row rests. -/
theorem rowPoint_rest (T : Fin d → Track n) (hp : ∀ k, (T k).perm = 1) (hl : ∀ k, (T k).len ≤ 1)
    (p : Fin n) {τ : ℝ} (h : τ ≤ 0 ∨ (d : ℝ) ≤ τ) : rowPoint T p τ = base p := by
  rw [rowPoint, Finset.sum_eq_zero fun k _ => sub_eq_zero.2
    (point_eq_base_of_perm _ (hp k) (hl k) p ?_), add_zero]
  rcases h with h | h
  · left
    linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
  · right
    have : ((k : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
    linarith

/-- **Pure tracks in a row of unit slots.** -/
def row (T : Fin d → Track n) (hp : ∀ k, (T k).perm = 1) (hl : ∀ k, (T k).len ≤ 1) : Track n where
  perm := 1
  len := d
  point := rowPoint T
  len_nonneg := d.cast_nonneg
  contDiff p := contDiff_const.add (ContDiff.sum fun k _ =>
    (((T k).contDiff p).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
  injective τ p q e := by
    by_cases h : τ ≤ 0 ∨ (d : ℝ) ≤ τ
    · exact base_injective (((rowPoint_rest T hp hl p h).symm.trans e).trans
        (rowPoint_rest T hp hl q h))
    · simp only [not_or, not_le] at h
      have hfl : (⌊τ⌋₊ : ℕ) < d := (Nat.floor_lt h.1.le).2 h.2
      have hm : ((⟨⌊τ⌋₊, hfl⟩ : Fin d) : ℕ) ≤ τ ∧ τ ≤ ((⟨⌊τ⌋₊, hfl⟩ : Fin d) : ℕ) + 1 :=
        ⟨Nat.floor_le h.1.le, (Nat.lt_floor_add_one τ).le⟩
      refine (T ⟨⌊τ⌋₊, hfl⟩).injective (τ - ((⟨⌊τ⌋₊, hfl⟩ : Fin d) : ℕ)) ?_
      exact ((rowPoint_eq T hp hl _ hm p).symm.trans e).trans (rowPoint_eq T hp hl _ hm q)
  before p τ h := rowPoint_rest T hp hl p (.inl h)
  after p τ h := by simpa using rowPoint_rest T hp hl p (.inr h)

/-- **A row of deformed words is a word of the product.** -/
theorem exists_deforms_row : ∀ {d : ℕ} (T : Fin d → Track n) (hp : ∀ k, (T k).perm = 1)
    (hl : ∀ k, (T k).len ≤ 1) (V : Fin d → BraidWord n), (∀ k, (track (V k)).Deforms (T k)) →
    ∃ w : BraidWord n, ofWord w = (List.ofFn fun k => ofWord (V k)).prod ∧
      (track w).Deforms (row T hp hl)
  | 0, T, hp, hl, _, _ => ⟨[], by simp, deforms_of_point_eq (by simp [row, track])
      fun p τ => by simp [row, rowPoint, track, BraidWord.strandX, BraidWord.strandY, base]⟩
  | d + 1, T, hp, hl, V, hV => by
    obtain ⟨w, hw, hd⟩ := exists_deforms_row (fun k => T k.castSucc) (fun k => hp _) (fun k => hl _)
      (fun k => V k.castSucc) fun k => hV _
    refine ⟨w ++ V (Fin.last d), by
      rw [BraidGroup.ofWord_append, hw, List.ofFn_succ', List.prod_concat], ?_⟩
    refine (deforms_of_point_eq ?_ fun p τ => (BraidWord.track_append_point w _ p τ).symm).trans
      ((hd.appendAt (hV (Fin.last d)) le_rfl (d' := (d : ℝ)) le_rfl).trans
        (deforms_of_point_eq ?_ fun p τ => ?_))
    · simp [BraidWord.track_append_perm, Track.appendAt]
    · simp [Track.appendAt, row, hp]
    · simp only [Track.appendAt, row, rowPoint, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last, Equiv.Perm.one_apply, add_assoc]

/-- The closure of a row of deformed words is a closed link of the product, each component kept. -/
theorem exists_word_row (T : Fin d → Track n) (hp : ∀ k, (T k).perm = 1)
    (hl : ∀ k, (T k).len ≤ 1) (V : Fin d → BraidWord n) (hV : ∀ k, (track (V k)).Deforms (T k)) :
    ∃ w : BraidWord n, ofWord w = (List.ofFn fun k => ofWord (V k)).prod ∧
      ∀ (L : ℝ) (hdL : (row T hp hl).len ≤ L) (hL : 0 < L),
        w.closedLink.IsIsotopicMatching ((row T hp hl).close L hdL hL).toLink w.componentAt
          ((row T hp hl).close L hdL hL).componentOf := by
  obtain ⟨w, hw, hd⟩ := exists_deforms_row T hp hl V hV
  exact ⟨w, hw, fun L hdL hL =>
    hd.isIsotopicMatching_close w.length_le_succ w.succ_length_pos hdL hL⟩

end Track

/-- **A row of tracks of slots closes to the closed link of a product of conjugated blocks.** For
increasing positions in each slot there are braids that take the first three positions there; any
motions in the slots to which pure words deform give a closed link of the product of the words,
among the first three strands, conjugated by these braids. -/
theorem exists_word_tripleTracks {N d : ℕ} (hN : 3 ≤ N) (t : Fin d → Fin 3 → Fin N)
    (ht : ∀ k, StrictMono (t k)) :
    ∃ u : Fin d → BraidGroup N, (∀ k q, toPerm (u k) (Fin.castLE hN q) = t k q) ∧
      ∀ (W : Fin d → BraidWord 3), (∀ k, toPerm (ofWord (W k)) = 1) →
      ∀ {F : Fin d → Fin 3 → ℝ → ℝ × ℝ} (hF : ∀ k, IsTripleMotion (F k))
        (H : Fin d → ℝ → Fin 3 → ℝ → ℝ × ℝ),
        (∀ k q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H k x.1 q x.2) →
        (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q τ, τ ≤ 0 ∨ 1 ≤ τ → H k s q τ = base q) →
        (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ, Injective fun q => H k s q τ) →
        (∀ k q τ, H k 0 q τ = (track (W k)).point q (τ * (W k).length)) →
        (∀ k q τ, H k 1 q τ = F k q τ) →
        ∃ w : BraidWord N,
          ofWord w = (List.ofFn fun k => u k * BraidGroup.shift 0 (show 0 + 3 ≤ N by omega)
            (ofWord (W k)) * (u k)⁻¹).prod ∧
          ∀ (L : ℝ) (hdL : (d : ℝ) ≤ L) (hL : 0 < L),
            w.closedLink.IsIsotopicMatching
              ((Track.row (fun k => tripleTrack (ht k) (hF k)) (fun _ => rfl)
                fun _ => le_rfl).close L hdL hL).toLink w.componentAt
              ((Track.row (fun k => tripleTrack (ht k) (hF k)) (fun _ => rfl)
                fun _ => le_rfl).close L hdL hL).componentOf := by
  choose u hu hword using fun k => exists_word_deforms_tripleTrack (ht k) hN
  refine ⟨fun k => ofWord (u k), hu, fun W hW F hF H hH hrest hinj h₀ h₁ => ?_⟩
  choose V hV hd using fun k =>
    hword k (W k) (hW k) (hF k) (H k) (hH k) (hrest k) (hinj k) (h₀ k) (h₁ k)
  obtain ⟨w, hw, hm⟩ := Track.exists_word_row (fun k => tripleTrack (ht k) (hF k)) (fun _ => rfl)
    (fun _ => le_rfl) V hd
  exact ⟨w, hw.trans (congrArg List.prod (congrArg List.ofFn (funext hV))), hm⟩

end StrandSystem

end Canon

end
