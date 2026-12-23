/-
Signed boxes along a matching of slots.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.EdgeFlips
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BorromeanBox
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxJacobi

/-!
# Signed boxes along a matching

Boxes are taken on the strands of a matching of slots, each with a sign, and seen modulo weight
two. Their alternating class over all forgotten strands keeps when both signs along one strand are
changed, and vanishes modulo the next step when two boxes that meet along all their strands are
inverse to each other.

## Main definitions

* `Canon.BraidGroup.signedBox`, `Canon.BraidGroup.matchedAlternation`.

## Main results

* `Canon.BraidGroup.matchedAlternation_flip`, `Canon.BraidGroup.matchedAlternation_mem_of_theta`.
-/

noncomputable section

open Function Canon.OhtsukiBrunnian
open scoped commutatorElement

namespace Canon.BraidGroup

variable {N d j : ℕ}

/-- A box with a sign, as a pure braid. -/
def signedBox (f : Fin 3 → Fin N) (b : Bool) : pureBraidGroup N :=
  cond b ⁅chosenBand (f 0) (f 1), chosenBand (f 1) (f 2)⁆
    ⁅chosenBand (f 0) (f 1), chosenBand (f 1) (f 2)⁆⁻¹

/-- A signed box as a braid. -/
theorem coe_signedBox (f : Fin 3 → Fin N) (b : Bool) :
    (signedBox f b : BraidGroup N) =
      cond b (tripleBox (f 0) (f 1) (f 2)) (tripleBox (f 0) (f 1) (f 2))⁻¹ := by
  cases b <;> rfl

/-- The opposite sign gives the inverse box. -/
theorem signedBox_not (f : Fin 3 → Fin N) (b : Bool) :
    signedBox f (!b) = (signedBox f b)⁻¹ := by
  cases b <;> simp [signedBox]

/-- A signed box lies in the first term of the lower central series. -/
theorem signedBox_mem (f : Fin 3 → Fin N) (b : Bool) :
    signedBox f b ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup N)) 1 := by
  have h : ⁅chosenBand (f 0) (f 1), chosenBand (f 1) (f 2)⁆ ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup N)) 1 :=
    commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
      (i := 0) (j := 0) le_rfl
  cases b
  exacts [inv_mem h, h]

/-- A signed box as an entry at its three positions. -/
def signedEntry (f : Fin 3 → Fin N) (b : Bool) : BracketEntry N :=
  (1, {f 0, f 1} ∪ {f 1, f 2}, signedBox f b)

/-- The positions of a signed box. -/
theorem mem_signedEntry {f : Fin 3 → Fin N} {b : Bool} {p : Fin N} :
    p ∈ (signedEntry f b).2.1 ↔ ∃ k, f k = p := by
  simp only [signedEntry, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, eq_comm (b := p)]
  tauto

/-- A signed box on three different strands is a box entry. -/
theorem isBoxEntry_signedEntry {f : Fin 3 → Fin N} (hf : Injective f) (b : Bool) :
    IsBoxEntry (signedEntry f b) := by
  have h₀ : IsBracketEntry (signedEntry f true) := by
    let p : BandIndex N :=
      ⟨(f 0, f 1, chosenBand (f 0) (f 1)), isBand_chosenBand (hf.ne (by decide))⟩
    let q : BandIndex N :=
      ⟨(f 1, f 2, chosenBand (f 1) (f 2)), isBand_chosenBand (hf.ne (by decide))⟩
    refine ⟨le_rfl, ?_, .inl ?_⟩
    · show IsBracket bandValue bandSupport (0 + 1) (bandSupport p ∪ bandSupport q)
        ⁅bandValue p, bandValue q⁆
      exact .comm p (.of q) (Finset.not_disjoint_iff.2 ⟨f 1, by simp [bandSupport, p],
        by simp [bandSupport, q]⟩)
    · have : ({f 0, f 1, f 2} : Finset (Fin N)).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, hf.ne (by decide), hf.ne (by decide), hf.ne (by decide),
          rfl⟩
      refine this.ge.trans (Finset.card_le_card fun p hp => ?_)
      simp only [signedEntry, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      tauto
  cases b
  exacts [IsBoxEntry.inv ⟨h₀, rfl⟩, ⟨h₀, rfl⟩]

/-- Pure braids congruent modulo weight two, as braids. -/
theorem modTerm_two_eq_iff {x y : pureBraidGroup N} :
    modTerm (pureBraidGroup N) 2 x = modTerm (pureBraidGroup N) 2 y ↔
      (x : BraidGroup N) * (y : BraidGroup N)⁻¹ ∈ pureSeries N 2 := by
  rw [mk'_eq_iff, ← coe_mem_pureSeries_iff]
  rfl

/-- A box at the positions in another order is the box or its inverse. -/
theorem exists_signedBox_perm {f : Fin 3 → Fin N} (hf : Injective f) (π : Equiv.Perm (Fin 3))
    (σ : Bool) : ∃ b : Bool, modTerm (pureBraidGroup N) 2 (signedBox (f ∘ π) σ) =
      modTerm (pureBraidGroup N) 2 (signedBox f b) := by
  obtain ⟨b, hb⟩ := exists_sign_tripleBox_perm_mem hf π
  rw [← coe_signedBox] at hb
  have h : modTerm (pureBraidGroup N) 2 (signedBox (f ∘ π) true) =
      modTerm (pureBraidGroup N) 2 (signedBox f b) := modTerm_two_eq_iff.2 hb
  cases σ with
  | true => exact ⟨b, h⟩
  | false => exact ⟨!b, by rw [signedBox_not f b, map_inv, ← h, ← map_inv, ← signedBox_not]; rfl⟩

/-- A box at two exchanged positions is the inverse box. -/
theorem signedBox_swap {f : Fin 3 → Fin N} (hf : Injective f) {k l : Fin 3} (hkl : k ≠ l)
    (b : Bool) : modTerm (pureBraidGroup N) 2 (signedBox (f ∘ Equiv.swap k l) b) =
      modTerm (pureBraidGroup N) 2 (signedBox f (!b)) := by
  suffices h : modTerm (pureBraidGroup N) 2 (signedBox (f ∘ Equiv.swap k l) true) =
      modTerm (pureBraidGroup N) 2 (signedBox f false) by
    cases b with
    | true => exact h
    | false =>
      rw [show signedBox (f ∘ Equiv.swap k l) false = (signedBox (f ∘ Equiv.swap k l) true)⁻¹ from
        rfl, map_inv, h, ← map_inv, ← signedBox_not]
  set π := Equiv.swap k l
  have hπ : π 1 = 2 + π 0 ∧ π 2 = 1 + π 0 :=
    (by decide : ∀ k l : Fin 3, k ≠ l →
      Equiv.swap k l 1 = 2 + Equiv.swap k l 0 ∧ Equiv.swap k l 2 = 1 + Equiv.swap k l 0) k l hkl
  refine modTerm_two_eq_iff.2 ?_
  rw [coe_signedBox, coe_signedBox]
  simp only [cond_true, cond_false, inv_inv, comp_apply, hπ.1, hπ.2]
  have hd : ∀ r : Fin 3, r ≠ 1 + r ∧ r ≠ 2 + r ∧ 1 + r ≠ 2 + r := by decide
  have h₂ := tripleBox_mul_tripleBox_swap_mem (hf.ne (hd (π 0)).1) (hf.ne (hd (π 0)).2.1)
    (hf.ne (hd (π 0)).2.2)
  have h₃ : tripleBox (f 0) (f 1) (f 2) * (tripleBox (f (π 0)) (f (1 + π 0)) (f (2 + π 0)))⁻¹ ∈
      pureSeries N 2 := by
    simpa [mul_inv_rev] using inv_mem (tripleBox_mul_inv_add_mem hf (π 0))
  exact (normal_pureSeries N 2).mem_comm (by simpa [mul_assoc] using mul_mem h₃ h₂)

/-- The alternating class of the product of signed boxes. -/
def matchedAlternation (t : Fin d → Fin 3 → Fin N) (ε : Fin d → Bool) :
    HomologySphereClass →₀ ℚ :=
  fullAlternation (List.ofFn fun v => signedBox (t v) (ε v)).prod

/-- Products of braids of the first term in another order are congruent. -/
theorem modTerm_prod_perm {l l' : List (pureBraidGroup N)} (hp : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup N)) 1) :
    modTerm (pureBraidGroup N) 2 l.prod = modTerm (pureBraidGroup N) 2 l'.prod := by
  rw [map_list_prod, map_list_prod]
  refine (hp.map _).prod_eq' (List.pairwise_of_forall_mem_list fun x hx y _ => ?_)
  obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
  exact mk'_mul_comm (r := 0) (hl x hx') y

/-- The class of congruent products. -/
theorem fullAlternation_eq_of_modTerm (hj : 3 * j ≤ 2 * N) {β β' : pureBraidGroup N}
    (hβ : β ∈ Subgroup.lowerCentralSeries ⊤ 1)
    (h : modTerm (pureBraidGroup N) 2 β' = modTerm (pureBraidGroup N) 2 β) :
    fullAlternation β' - fullAlternation β ∈ yGraphFiltration ℚ (j + 1) :=
  fullAlternation_congr hj hβ ((mk'_eq_iff _).1 h)

variable {τ : Equiv.Perm (Fin d × Fin 3)} {t : Fin d → Fin 3 → Fin N}

/-- The two boxes on a strand go to the end. -/
theorem exists_others (ht : ∀ a b : Fin d × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    (v : Fin d) (k : Fin 3) (hne : (τ (v, k)).1 ≠ v) :
    ∃ o : List (Fin d), (List.finRange d).Perm (o ++ [v, (τ (v, k)).1]) ∧
      (∀ w ∈ o, w ≠ v ∧ w ≠ (τ (v, k)).1) ∧ ∀ w ∈ o, ∀ i, t w i ≠ t v k := by
  set u := (τ (v, k)).1
  set o := ((List.finRange d).erase v).erase u
  have hnd := List.nodup_finRange d
  have ho : ∀ w ∈ o, w ≠ v ∧ w ≠ u := fun w hw =>
    ⟨(hnd.mem_erase_iff.1 (List.mem_of_mem_erase hw)).1, ((hnd.erase v).mem_erase_iff.1 hw).1⟩
  refine ⟨o, ?_, ho, fun w hw i h => ?_⟩
  · have h₁ := List.perm_cons_erase (List.mem_finRange v)
    have h₂ := List.perm_cons_erase
      (hnd.mem_erase_iff.2 ⟨hne, List.mem_finRange u⟩)
    exact (h₁.trans (h₂.cons v)).trans ((List.perm_append_comm).trans (by simp; rfl)).symm
  · rcases (ht (v, k) (w, i)).1 h.symm with e | e
    · exact (ho w hw).1 (congrArg Prod.fst e).symm
    · exact (ho w hw).2 (congrArg Prod.fst e).symm

/-- **The signs along a strand may both be changed.** -/
theorem matchedAlternation_flip (hj : 3 * j ≤ 2 * N) (hloop : ∀ a, (τ a).1 ≠ a.1)
    (ht : ∀ a b : Fin d × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    (hinj : ∀ v, Injective (t v)) (v : Fin d) (k : Fin 3) (ε : Fin d → Bool) :
    matchedAlternation t ε - matchedAlternation t (update
        (update ε v (!ε v)) (τ (v, k)).1 (!ε (τ (v, k)).1)) ∈ yGraphFiltration ℚ (j + 1) := by
  obtain ⟨o, hperm, ho, hfree⟩ := exists_others ht v k (hloop (v, k))
  set u := (τ (v, k)).1
  have hp : ∃ i, t u i = t v k := ⟨(τ (v, k)).2, ((ht _ _).2 (.inr rfl)).symm⟩
  set ε' := update (update ε v (!ε v)) u (!ε u)
  have hu : ε' u = !ε u := update_self _ _ _
  have hv : ε' v = !ε v := by
    rw [show ε' v = update ε v (!ε v) v from update_of_ne (hloop (v, k)).symm _ _, update_self]
  have hrest : ∀ w ∈ o, ε' w = ε w := fun w hw => by
    simp [ε', update_of_ne (ho w hw).1, update_of_ne (ho w hw).2]
  set l := o.map fun w => signedEntry (t w) (ε w)
  have key : ∀ δ : Fin d → Bool, (∀ w ∈ o, δ w = ε w) →
      matchedAlternation t δ - fullAlternation ((l.map fun e => e.2.2).prod *
        (signedBox (t v) (δ v) * signedBox (t u) (δ u))) ∈ yGraphFiltration ℚ (j + 1) := by
    intro δ hδ
    have hl : l.map (fun e => e.2.2) = o.map fun w => signedBox (t w) (δ w) := by
      rw [List.map_map]
      exact List.map_congr_left fun w hw => by simp [signedEntry, hδ w hw]
    refine fullAlternation_eq_of_modTerm hj ?_ ?_
    · rw [hl]
      refine mul_mem (list_prod_mem fun x hx => ?_)
        (mul_mem (signedBox_mem _ _) (signedBox_mem _ _))
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
      exact signedBox_mem _ _
    · rw [hl, List.ofFn_eq_map, modTerm_prod_perm (hperm.map _) fun x hx => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact signedBox_mem _ _,
        List.map_append, List.prod_append]
      simp
  have h₁ := key ε fun w _ => rfl
  have h₂ := key ε' hrest
  rw [hu, hv, signedBox_not, signedBox_not] at h₂
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := (t v k).2; omega⟩
  have h₃ := fullAlternation_flip hj (t v k) l (fun e he => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact ⟨isBoxEntry_signedEntry (hinj w) _, fun h => by
        obtain ⟨i, hi⟩ := mem_signedEntry.1 h; exact hfree w hw i hi⟩)
    (isBoxEntry_signedEntry (hinj v) (ε v)) (isBoxEntry_signedEntry (hinj u) (ε u))
    (mem_signedEntry.2 ⟨k, rfl⟩) (mem_signedEntry.2 hp)
  convert sub_mem (add_mem h₁ h₃) h₂ using 1
  simp only [signedEntry]
  abel

/-- Two boxes that meet along all their strands and are inverse to each other give nothing. -/
theorem matchedAlternation_mem_of_theta (hj : 3 * j ≤ 2 * N) (hloop : ∀ a, (τ a).1 ≠ a.1)
    (ht : ∀ a b : Fin d × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    (hinj : ∀ v, Injective (t v)) (v : Fin d) (ε : Fin d → Bool)
    (h : modTerm (pureBraidGroup N) 2 (signedBox (t v) (ε v)) =
      modTerm (pureBraidGroup N) 2 (signedBox (t (τ (v, 0)).1) (!ε (τ (v, 0)).1))) :
    matchedAlternation t ε ∈ yGraphFiltration ℚ (j + 1) := by
  obtain ⟨o, hperm, ho, hfree⟩ := exists_others ht v 0 (hloop (v, 0))
  set u := (τ (v, 0)).1
  set l := o.map fun w => signedEntry (t w) (ε w)
  have hl : l.map (fun e => e.2.2) = o.map fun w => signedBox (t w) (ε w) := by
    rw [List.map_map]; rfl
  refine (Submodule.sub_mem_iff_left _ (fullAlternation_prod_mem hj l (fun e he => ?_)
    (p := t v 0) fun e he hp => ?_)).1 (fullAlternation_eq_of_modTerm hj ?_ ?_)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    exact isBoxEntry_signedEntry (hinj w) _
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, hi⟩ := mem_signedEntry.1 hp
    exact hfree w hw i hi
  · rw [hl]
    refine list_prod_mem fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact signedBox_mem _ _
  · rw [hl, List.ofFn_eq_map, modTerm_prod_perm (hperm.map _) fun x hx => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact signedBox_mem _ _,
      List.map_append, List.prod_append, map_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul]
    rw [h, signedBox_not, map_inv, inv_mul_cancel, mul_one]

end Canon.BraidGroup

end
