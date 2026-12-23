/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns

/-!
# Signs of listings under renamings and starrings of edges

The sign of a listing of a top simplex, `natSign`, changes only with the order of the listing.  A
renaming carries it along; in a starred complex it is that of the listing with the new vertex
replaced by the end of the edge that is missing.

## Main results

* `DefectTQFT.natSign_map_swap`: an exchange of two members changes the sign;
* `DefectTQFT.StratifiedComplex.natSign_orient_map`: renamings;
* `DefectTQFT.StratifiedComplex.natSign_starEdge_of_notMem`,
  `DefectTQFT.StratifiedComplex.natSign_starEdge_left`,
  `DefectTQFT.StratifiedComplex.natSign_starEdge_right`: starrings.
-/

open Finset

noncomputable section

namespace DefectTQFT

/-- Exchanging two members of a set changes the sign of its listing. -/
theorem relabelSign_swap {a b : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    relabelSign (Equiv.swap a b) s = -1 := by
  set e := s.orderEmbOfFin (k := s.card) rfl with he
  obtain ⟨i, hi⟩ : ∃ i, e i = a := Set.mem_range.1 (by rw [he, range_orderEmbOfFin]; exact ha)
  obtain ⟨j, hj⟩ : ∃ j, e j = b := Set.mem_range.1 (by rw [he, range_orderEmbOfFin]; exact hb)
  have hsw : Equiv.swap a b ∘ e = e ∘ Equiv.swap i j := funext fun l => by
    simp only [Function.comp_apply, ← hi, ← hj, e.injective.swap_apply]
  have h0 : inversions (List.ofFn e) = 0 :=
    inversions_eq_zero (List.pairwise_ofFn.2 fun l l' h => e.monotone h.le)
  have hs : (List.ofFn e).toFinset = s := by
    rw [toFinset_ofFn, ← coe_inj, coe_image, coe_univ, Set.image_univ, he, range_orderEmbOfFin]
  have h := neg_one_pow_inversions_map (g := Equiv.swap a b) (List.nodup_ofFn.2 e.injective)
    (Equiv.swap a b).injective.injOn
  rw [h0, pow_zero, one_mul, hs, List.map_ofFn, hsw, neg_one_pow_inversions_ofFn,
    Equiv.Perm.sign_swap fun hij : i = j => hab (by rw [← hi, ← hj, hij])] at h
  exact h.symm

/-- Exchanging two members of a listing changes its sign. -/
theorem natSign_map_swap (σ : Finset ℕ → ℤˣ) {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) : natSign σ (l.map (Equiv.swap a b)) = -natSign σ l := by
  have hs : (l.map (Equiv.swap a b)).toFinset = l.toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ?_, fun hx =>
      ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self ..⟩⟩
    all_goals (rw [Equiv.swap_apply_def]; split_ifs <;> assumption)
  rw [natSign, natSign, hs, neg_one_pow_inversions_map hl (Equiv.swap a b).injective.injOn,
    relabelSign_swap (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb) hab, mul_neg_one, mul_neg]

namespace StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c}

/-- A renaming carries the sign of a listing of a top simplex along. -/
theorem natSign_orient_map {f : ℕ → ℕ} (hf : Set.InjOn f K.vertices) {l : List ℕ} (hl : l.Nodup)
    (ht : K.IsTop l.toFinset) :
    natSign (K.map f).orient (l.map f) = natSign K.orient l := by
  have hinj : Set.InjOn f (l.toFinset : Set ℕ) := hf.mono (coe_subset_vertices ht.mem_faces)
  rw [natSign, natSign, show (l.map f).toFinset = l.toFinset.image f by ext x; simp,
    (orient_map_image hf ht).2, neg_one_pow_inversions_map hl hinj]
  calc K.orient l.toFinset * relabelSign f l.toFinset *
        ((-1) ^ inversions l * relabelSign f l.toFinset)
      = K.orient l.toFinset * (-1) ^ inversions l *
          (relabelSign f l.toFinset * relabelSign f l.toFinset) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, mul_one]

variable {p q w : ℕ}

/-- A listing without the new vertex keeps its sign. -/
theorem natSign_starEdge_of_notMem {l : List ℕ} (ht : (K.starEdge p q w).IsTop l.toFinset)
    (hw : w ∉ l) : natSign (K.starEdge p q w).orient l = natSign K.orient l := by
  rw [natSign, natSign, orient_starEdge_of_notMem ht (mt List.mem_toFinset.1 hw)]

/-- A listing with the new vertex and one end `a` of the edge has the sign of that with the other
end `b` in the place of the new vertex. -/
theorem natSign_starEdge_aux {l : List ℕ} (hl : l.Nodup)
    (ht : (K.starEdge p q w).IsTop l.toFinset) (hw : w ∈ l) {a b : ℕ}
    (hab : {a, b} = ({p, q} : Finset ℕ)) (ha : a ∈ l) (hb : b ∉ l)
    (haw : a ≠ w) (hren : (if p ∈ l.toFinset then q else p) = b) :
    natSign (K.starEdge p q w).orient l = natSign K.orient (l.map (Function.update id w b)) := by
  have hg : ∀ x, starRenaming p q w l.toFinset x = Function.update id w b x := fun x => by
    simp only [starRenaming, Function.update_apply, id_eq, hren]
  have hinj : Set.InjOn (Function.update id w b) (l.toFinset : Set ℕ) := by
    intro x hx y hy hxy
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hx hy
    simp only [Function.update_apply, id_eq] at hxy
    split_ifs at hxy with h h' h'
    exacts [h.trans h'.symm, absurd (hxy ▸ hy) hb, absurd (hxy ▸ hx) hb, hxy]
  have himg : (l.map (Function.update id w b)).toFinset = starParent p q w l.toFinset := by
    ext x
    simp only [starParent, List.mem_toFinset, if_pos hw, List.mem_map, mem_union, mem_erase,
      Function.update_apply, id_eq, ← hab, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, hy, hyx⟩
      split_ifs at hyx with h
      exacts [Or.inr (Or.inr hyx.symm), Or.inl ⟨hyx ▸ h, hyx ▸ hy⟩]
    · rintro (⟨hx, hxl⟩ | rfl | rfl)
      · exact ⟨x, hxl, if_neg hx⟩
      · exact ⟨x, ha, if_neg haw⟩
      · exact ⟨w, hw, if_pos rfl⟩
  rw [natSign, natSign, orient_starEdge_of_mem ht (List.mem_toFinset.2 hw), himg,
    relabelSign_congr fun x _ => hg x, neg_one_pow_inversions_map hl hinj]
  ac_rfl

/-- A listing with the new vertex and the first end of the edge. -/
theorem natSign_starEdge_left {l : List ℕ} (hl : l.Nodup)
    (ht : (K.starEdge p q w).IsTop l.toFinset) (hw : w ∈ l) (hp : p ∈ l)
    (hpw : p ≠ w) :
    natSign (K.starEdge p q w).orient l = natSign K.orient (l.map (Function.update id w q)) :=
  natSign_starEdge_aux hl ht hw rfl hp
    (fun hq => (mem_faces_starEdge.1 ht.mem_faces).1 (by simp [insert_subset_iff, hp, hq]))
    hpw (if_pos (List.mem_toFinset.2 hp))

/-- A listing with the new vertex and the second end of the edge. -/
theorem natSign_starEdge_right {l : List ℕ} (hl : l.Nodup)
    (ht : (K.starEdge p q w).IsTop l.toFinset) (hw : w ∈ l) (hq : q ∈ l)
    (hqw : q ≠ w) :
    natSign (K.starEdge p q w).orient l = natSign K.orient (l.map (Function.update id w p)) :=
  have hp : p ∉ l := fun hp =>
    (mem_faces_starEdge.1 ht.mem_faces).1 (by simp [insert_subset_iff, hp, hq])
  natSign_starEdge_aux hl ht hw (pair_comm q p) hq hp
    hqw (if_neg fun h => hp (List.mem_toFinset.1 h))

end StratifiedComplex

end DefectTQFT
