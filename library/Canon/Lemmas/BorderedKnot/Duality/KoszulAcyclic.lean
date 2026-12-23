/-
The Koszul complex is acyclic away from weight zero.
-/
import Canon.Lemmas.BorderedKnot.Duality.KoszulCells

/-!
# Acyclicity of the Koszul complex

Fix a block of the Koszul complex of weight `Z`, not zero.  Some point `i` is good: each frame at
`i` is then a ladder, and a cycle on a ladder has a primitive.  The lowest level of a cycle only
sees the arrows at `i`, so primitives of its ladders remove it, and as levels are bounded the
cycle is a boundary.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.exists_goodPoint`: a good point exists.
* `BorderedKnot.Duality.exists_eq_dKoszul`: cycles of weight not zero are boundaries.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement SliceState

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {Z : ℕ → ℕ} {i : ℕ}
  {p q p₀ : DualElement m k S × PureElement m k S}

/-- The excess has the parity of the weight and is no larger. -/
theorem IsBlockPair.excess_bound (h : IsBlockPair x y Z p) (t : ℕ) :
    |excess m x.compl.1 y.1 t| ≤ Z t ∧ Even ((Z t : ℤ) - excess m x.compl.1 y.1 t) := by
  have h1 := h.admits_left.min_le t
  have h1' := h.admits_left.parity t
  have h2 := h.admits_right.min_le t
  have h2' := h.admits_right.parity t
  have hc := p.2.left.countFrom_compl t
  have hZ := h.weight_eq t
  simp only [PureElement.totalWeight] at hZ
  simp only [excess]
  rw [Int.even_iff] at h1' h2' ⊢
  rw [abs_le] at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · constructor <;> omega
  · split at hZ <;> split at hZ <;> omega

/-- Neighbouring excesses differ by one at most. -/
theorem excess_succ (x y : IdemState m k) {t : ℕ} (ht : t ≤ m) :
    |excess m x.compl.1 y.1 t - excess m x.compl.1 y.1 (t + 1)| ≤ 1 := by
  have := countFrom_eq_succ_add_ind x.compl.1 t
  have := countFrom_eq_succ_add_ind y.1 t
  have := ind_le_one x.compl.1 t
  have := ind_le_one y.1 t
  simp only [excess, abs_le]
  omega

/-- A point at which the ladders are exact. -/
def GoodPoint (x y : IdemState m k) (Z : ℕ → ℕ) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ m ∧
    (3 ≤ Z i ∨
    (Z i = 2 ∧ (i - 1 = 0 ∨ Z (i - 1) = 0 ∨
      (Z (i - 1) = 1 ∧ excess m x.compl.1 y.1 (i - 1) = 1))) ∨
    (Z i = 1 ∧ excess m x.compl.1 y.1 i = 1 ∧ (i = m ∨ Z (i + 1) = 0)) ∨
    (Z i = 1 ∧ excess m x.compl.1 y.1 i = -1 ∧ (i - 1 = 0 ∨ Z (i - 1) = 0)))

/-- A block of weight not zero has a good point. -/
theorem exists_goodPoint (h : IsBlockPair x y Z p) (hZ : ∃ t, Z t ≠ 0) :
    ∃ i, GoodPoint x y Z i := by
  classical
  have hsupp : ∀ t, Z t ≠ 0 → 1 ≤ t ∧ t ≤ m := by
    intro t ht
    by_contra hn
    rw [← h.weight_eq t] at ht
    have hn' : t = 0 ∨ m < t := by omega
    have h1 : t ∉ p.1.gens := fun hg => hn (Finset.mem_Icc.1
      (Finset.mem_inter.1 (p.1.gens_subset hg)).2)
    have h2 : t ∉ p.2.gens := fun hg => hn (Finset.mem_Icc.1
      (Finset.mem_inter.1 (p.2.gens_subset hg)).2)
    simp [PureElement.totalWeight, p.1.support t hn', p.2.support t hn', h1, h2] at ht
  -- to the right of a weight one with excess one there is a good point
  have walk : ∀ d t, m - t = d → 1 ≤ t → t ≤ m → Z t = 1 →
      excess m x.compl.1 y.1 t = 1 → ∃ i, GoodPoint x y Z i := by
    intro d
    induction d with
    | zero =>
      intro t hd h1 h2 hZ he
      exact ⟨t, h1, h2, Or.inr (Or.inr (Or.inl ⟨hZ, he, Or.inl (by omega)⟩))⟩
    | succ d ih =>
      intro t hd h1 h2 hZ he
      rcases (show Z (t + 1) = 0 ∨ Z (t + 1) = 1 ∨ Z (t + 1) = 2 ∨ 3 ≤ Z (t + 1) by omega) with
        h0 | h0 | h0 | h0
      · exact ⟨t, h1, h2, Or.inr (Or.inr (Or.inl ⟨hZ, he, Or.inr h0⟩))⟩
      · obtain ⟨hb, hp⟩ := h.excess_bound (t + 1)
        have hs := excess_succ x y h2
        rw [h0, abs_le] at hb
        rw [h0, Int.even_iff] at hp
        rw [abs_le] at hs
        exact ih (t + 1) (by omega) (by omega) (by omega) h0 (by omega)
      · exact ⟨t + 1, by omega, by omega, Or.inr (Or.inl ⟨h0, Or.inr (Or.inr (by simp [hZ, he]))⟩)⟩
      · exact ⟨t + 1, by omega, by omega, Or.inl h0⟩
  set n := Nat.find hZ with hn
  obtain ⟨h1, h2⟩ := hsupp n (Nat.find_spec hZ)
  have hpred : n - 1 = 0 ∨ Z (n - 1) = 0 :=
    Or.inr (by_contra fun hne => Nat.find_min hZ (show n - 1 < n by omega) hne)
  have hn0 := Nat.find_spec hZ
  rw [← hn] at hn0
  rcases (show Z n = 1 ∨ Z n = 2 ∨ 3 ≤ Z n by omega) with h0 | h0 | h0
  · obtain ⟨hb, hp⟩ := h.excess_bound n
    rw [h0, abs_le] at hb
    rw [h0, Int.even_iff] at hp
    rcases (show excess m x.compl.1 y.1 n = 1 ∨ excess m x.compl.1 y.1 n = -1 by omega) with he | he
    · exact walk _ n rfl h1 h2 h0 he
    · exact ⟨n, h1, h2, Or.inr (Or.inr (Or.inr ⟨h0, he, hpred⟩))⟩
  · exact ⟨n, h1, h2, Or.inr (Or.inl ⟨h0, hpred.elim Or.inl fun h => Or.inr (Or.inl h)⟩)⟩
  · exact ⟨n, h1, h2, Or.inl h0⟩

/-- A good point makes the frame of each pair good. -/
theorem GoodPoint.isGood (hi : GoodPoint x y Z i) (hp : IsBlockPair x y Z p) :
    IsGood m i y.1 x.compl.1 p.2.weight p.1.weight (Z i) := by
  have hsmall : ∀ t, Z t ≤ 1 → p.2.weight t + p.1.weight t = Z t := fun t ht => by
    have := hp.weight_eq t
    simp only [PureElement.totalWeight] at this
    split at this <;> split at this <;> omega
  obtain ⟨-, -, h | ⟨h, h'⟩ | ⟨h, he, h'⟩ | ⟨h, he, h'⟩⟩ := hi
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    rcases h' with h' | h' | ⟨h', he⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl (by have := hsmall _ (le_of_eq_of_le h' (Nat.zero_le _)); omega))
    · exact Or.inr (Or.inr ⟨(hsmall _ h'.le).trans h', he⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨h, he, h'.imp_right fun h' => ?_⟩))
    have := hsmall _ (le_of_eq_of_le h' (Nat.zero_le _))
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨h, he, h'.imp_right fun h' => ?_⟩))
    have := hsmall _ (le_of_eq_of_le h' (Nat.zero_le _))
    omega

/-- What a pair looks like away from `i`. -/
def frameKey (i : ℕ) (p : DualElement m k S × PureElement m k S) :
    (ℕ → ℤ) × (ℕ → ℕ) × (ℕ → ℕ) × Finset ℕ × Finset ℕ :=
  (Function.update (countFrom p.2.left.1) i 0, Function.update p.2.weight i 0,
    Function.update p.1.weight i 0, p.2.gens.erase i, p.1.gens.erase i)

/-- A cell has the frame of its pair. -/
theorem IsCell.frameKey_eq {β γ : ℕ} {J J' : Finset ℕ} (h : IsCell p₀ i β γ J J' q)
    (hJ : J.erase i = p₀.2.gens.erase i) (hJ' : J'.erase i = p₀.1.gens.erase i) :
    frameKey i q = frameKey i p₀ := by
  simp only [frameKey, h.weight_left, h.weight_right, Function.update_idem, h.gens_left,
    h.gens_right, hJ, hJ', Prod.mk.injEq, and_true]
  funext t
  rcases eq_or_ne t i with rfl | ht
  · simp
  · simp [ht, h.agree t ht]

/-- A pair with the same frame is in a cell. -/
theorem isCell_of_frameKey_eq (h : frameKey i q = frameKey i p₀) :
    IsCell p₀ i (q.2.weight i) (q.1.weight i) q.2.gens q.1.gens q := by
  simp only [frameKey, Prod.mk.injEq] at h
  refine ⟨fun t ht => ?_, funext fun t => ?_, funext fun t => ?_, rfl, rfl⟩
  · simpa [ht] using congrFun h.1 t
  all_goals
    rcases eq_or_ne t i with rfl | ht
    · simp
    · first
        | simpa [ht] using congrFun h.2.1 t
        | simpa [ht] using congrFun h.2.2.1 t

/-- Pairs with one frame have one level. -/
theorem level_eq_of_frameKey (h : frameKey i q = frameKey i p) : level i q = level i p := by
  simp only [frameKey, Prod.mk.injEq] at h
  obtain ⟨-, h1, -, h3, h4⟩ := h
  have hs : ∑ t ∈ (Finset.Icc 1 m).erase i, q.2.totalWeight t =
      ∑ t ∈ (Finset.Icc 1 m).erase i, p.2.totalWeight t := Finset.sum_congr rfl fun t ht => by
    have ht' := (Finset.mem_erase.1 ht).1
    have e : t ∈ q.2.gens ↔ t ∈ p.2.gens := by
      simpa [ht'] using Finset.ext_iff.1 h3 t
    have e' := congrFun h1 t
    simp only [Function.update_of_ne ht'] at e'
    simp only [PureElement.totalWeight, e, e']
  simp only [level, h3, h4, hs]

/-- A neighbour has the frame. -/
theorem frameKey_eq_of_isEdge (h : IsEdge i q p) : frameKey i q = frameKey i p := by
  rcases h with ⟨-, -, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, -, hc⟩ <;>
    exact hc.frameKey_eq (by simp) (by simp)

/-- Values at cells read from a pair of the same frame. -/
theorem cellValue_rebase {β γ β' γ' : ℕ} {J J' K K' : Finset ℕ}
    (h : IsCell p₀ i β' γ' K K' p) (f : Koszul m k S) :
    cellValue x y Z p i β γ J J' f = cellValue x y Z p₀ i β γ J J' f := by
  classical
  unfold cellValue
  exact Finset.sum_congr (Finset.filter_congr fun q _ => h.rebase) fun _ _ => rfl

open Classical in
/-- A cycle is a boundary on the lowest level of one frame. -/
theorem exists_local (hi : GoodPoint x y Z i) (hp₀ : IsBlockPair x y Z p₀) {f : Koszul m k S}
    (hf : InBlock x y Z f) (hd : dKoszul f = 0)
    (hlow : ∀ q, entry f q ≠ 0 → level i p₀ ≤ level i q) :
    ∃ g : Koszul m k S, InBlock x y Z g ∧ (∀ q, entry g q ≠ 0 → frameKey i q = frameKey i p₀) ∧
      ∀ p, IsBlockPair x y Z p → frameKey i p = frameKey i p₀ →
        entry (dKoszul g) p = entry f p := by
  have hgood := hi.isGood hp₀
  obtain ⟨hi1, him, -⟩ := hi
  have hF := blockFrame x y p₀ hi1 him
  set cls := (block x y Z).filter (fun q : DualElement m k S × PureElement m k S =>
    frameKey i q = frameKey i p₀) with hcls
  -- the candidate with given values on the pairs of the frame
  have key : ∀ c : DualElement m k S × PureElement m k S → ZMod 2,
      InBlock x y Z (∑ q ∈ cls, c q • unit q) ∧
        (∀ q, entry (∑ q ∈ cls, c q • unit q) q ≠ 0 → frameKey i q = frameKey i p₀) ∧
        ∀ q ∈ cls, entry (∑ q ∈ cls, c q • unit q) q = c q := by
    intro c
    have he : ∀ q, entry (∑ q ∈ cls, c q • unit q) q = if q ∈ cls then c q else 0 := fun q => by
      simp only [entry_sum, entry_smul, entry_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => (he q).trans (if_pos hq)⟩ <;>
    · rw [he] at hq
      have := (ite_ne_right_iff.1 hq).1
      rw [hcls, Finset.mem_filter, mem_block] at this
      first | exact this.1 | exact this.2
  have hmem : ∀ q, IsBlockPair x y Z q → frameKey i q = frameKey i p₀ → q ∈ cls := fun q h h' =>
    Finset.mem_filter.2 ⟨mem_block.2 h, h'⟩
  have hzero : ∀ p, entry (dKoszul f) p = 0 := fun p => by rw [hd]; simp [entry, coeff_eq]
  set G := p₀.2.gens.erase i with hG
  set G' := p₀.1.gens.erase i with hG'
  have hGsub : G ⊆ S ∩ Finset.Icc 1 m := (Finset.erase_subset _ _).trans p₀.2.gens_subset
  have hG'sub : G' ⊆ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m :=
    (Finset.erase_subset _ _).trans p₀.1.gens_subset
  have hiG : i ∉ G := Finset.notMem_erase _ _
  have hiG' : i ∉ G' := Finset.notMem_erase _ _
  have hoff : ∀ t, t ≠ i → (t ∈ G ↔ t ∈ p₀.2.gens) ∧ (t ∈ G' ↔ t ∈ p₀.1.gens) := fun t ht => by
    simp [G, G', ht]
  have hoffI : ∀ t, t ≠ i → (t ∈ insert i G ↔ t ∈ p₀.2.gens) ∧
      (t ∈ insert i G' ↔ t ∈ p₀.1.gens) := fun t ht => by simp [G, G', ht]
  have hIcc : i ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hi1, him⟩
  have hlev : ∀ p, frameKey i p = frameKey i p₀ → ∀ q, entry f q ≠ 0 → level i p ≤ level i q :=
    fun p hp q hq => (level_eq_of_frameKey hp).trans_le (hlow q hq)
  -- the shape of a pair of the frame
  have hshape : ∀ q : DualElement m k S × PureElement m k S, IsBlockPair x y Z q →
      frameKey i q = frameKey i p₀ → q.2.gens.erase i = G ∧ q.1.gens.erase i = G' := fun q _ h => by
    simp only [frameKey, Prod.mk.injEq] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  have hwt : ∀ q : DualElement m k S × PureElement m k S, IsBlockPair x y Z q →
      q.2.weight i + (if i ∈ q.2.gens then 2 else 0) +
        (q.1.weight i + if i ∈ q.1.gens then 2 else 0) = Z i := fun q hq => by
    have := hq.weight_eq i
    simp only [PureElement.totalWeight] at this
    omega
  by_cases hiS : i ∈ S
  · -- the exterior generator sits in the value
    have hno : ∀ q : DualElement m k S × PureElement m k S, i ∉ q.1.gens := fun q hq =>
      (Finset.mem_sdiff.1 (Finset.mem_inter.1 (q.1.gens_subset hq)).1).2 hiS
    have hIsub : insert i G ⊆ S ∩ Finset.Icc 1 m :=
      Finset.insert_subset (Finset.mem_inter.2 ⟨hiS, hIcc⟩) hGsub
    let a : ℕ → ZMod 2 := fun β => if β ≤ Z i then cellValue x y Z p₀ i β (Z i - β) G G' f else 0
    let u : ℕ → ZMod 2 := fun β => if 2 ≤ β ∧ β ≤ Z i then
      cellValue x y Z p₀ i (β - 2) (Z i - β) (insert i G) G' f else 0
    have L := hF.isLadder_slot hgood
    obtain ⟨a', u', ha', hu', h0, hA, hQ⟩ := L.exists_primitive (a := a) (q := u)
      (fun β h => by
        simp only [a] at h
        split_ifs at h with hβ
        exacts [⟨hβ, slot_of_cellValue_ne_zero h⟩, absurd rfl h])
      (fun β h => by
        simp only [u] at h
        split_ifs at h with hβ
        exacts [⟨hβ.1, hβ.2, slot_of_cellValue_ne_zero h⟩, absurd rfl h])
      (fun β hβ => by
        obtain ⟨p, hp, hc⟩ := exists_cell hp₀ hi1 him hβ.2 hGsub hG'sub hoff
          (by have := hβ.1; simp [hiG, hiG']; omega)
        have hpk := hc.frameKey_eq (by simp [G]) (by simp [G'])
        have := entry_dKoszul_eq_two hp hf hi1 him (hlev p hpk) (2 ≤ β + 1) True (β - 1)
          (Z i - (β + 1)) β (Z i - β) (insert i G) G' G G' (fun q he => by
            rcases he with ⟨_, h2, h⟩ | ⟨h2, -⟩ | ⟨-, h⟩ | ⟨h2, -⟩ | ⟨-, -, h⟩
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self] at h
              simp only [hc.weight_left, Function.update_self] at h2
              exact Or.inl ⟨h2, h⟩
            · exact absurd h2 (hno p)
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self] at h
              have := hβ.1
              exact Or.inr ⟨trivial, by rwa [show Z i - (β + 1) + 1 = Z i - β by omega] at h⟩
            · simp [hc.gens_left, hiG] at h2
            · exact absurd (show i ∈ q.1.gens by simp [h.gens_right]) (hno q))
          (fun h2 q h => Or.inl ⟨by simp [hc.gens_left, hiG], by simpa [hc.weight_left] using h2,
            by simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right] using h⟩)
          (fun _ q h => Or.inr (Or.inr (Or.inl ⟨by simp [hc.weight_left], by
            have := hβ.1
            simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
              show Z i - (β + 1) + 1 = Z i - β by omega] using h⟩)))
          (fun h2 _ => Or.inl (by omega))
        rw [hzero, cellValue_rebase hc, cellValue_rebase hc, if_pos trivial] at this
        simp only [a, u, hβ.1, and_true, show β ≤ Z i from (Nat.le_succ β).trans hβ.1, if_true,
          show β + 1 - 2 = β - 1 by omega]
        exact this.symm)
      (fun β hβ => by
        obtain ⟨p, hp, hc⟩ := exists_cell hp₀ hi1 him hβ.2.2 hIsub hG'sub
          (fun t ht => ⟨(hoffI t ht).1, (hoff t ht).2⟩)
          (by have := hβ.2.1; simp [hiG']; omega)
        rw [show β + 2 - 2 = β by omega] at hc
        have hpk := hc.frameKey_eq (by simp [G]) (by simp [G'])
        have := entry_dKoszul_eq_two hp hf hi1 him (hlev p hpk) (1 ≤ β) True (β - 1)
          (Z i - (β + 1)) β (Z i - β) (insert i G) G' G G' (fun q he => by
            have hZ := hβ.2.1
            rcases he with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
            · simp [hc.gens_left] at h2
            · exact absurd h2 (hno p)
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self] at h
              simp only [hc.weight_left, Function.update_self] at h2
              exact Or.inl ⟨h2, by rwa [show Z i - (β + 2) + 1 = Z i - (β + 1) by omega] at h⟩
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self, Finset.erase_insert hiG] at h
              exact Or.inr ⟨trivial, by rwa [show Z i - (β + 2) + 2 = Z i - β by omega] at h⟩
            · exact absurd (show i ∈ q.1.gens by simp [h.gens_right]) (hno q))
          (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨by simpa [hc.weight_left] using h2, by
            have := hβ.2.1
            simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
              show Z i - (β + 2) + 1 = Z i - (β + 1) by omega] using h⟩)))
          (fun _ q h => Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc.gens_left], by
            have := hβ.2.1
            simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
              Finset.erase_insert hiG, show Z i - (β + 2) + 2 = Z i - β by omega] using h⟩))))
          (fun h2 _ => Or.inl (by omega))
        rw [hzero, cellValue_rebase hc, cellValue_rebase hc, if_pos trivial] at this
        simp only [a, u, show β + 1 ≤ Z i from (Nat.le_succ _).trans hβ.2.1, and_true,
          show β ≤ Z i from (Nat.le_add_right β 2).trans hβ.2.1, if_true,
          show β + 1 - 2 = β - 1 by omega, show 2 ≤ β + 1 ↔ 1 ≤ β by omega]
        exact this.symm)
    let c : DualElement m k S × PureElement m k S → ZMod 2 := fun q =>
      if i ∈ q.2.gens then u' (q.2.weight i + 2) else a' (q.2.weight i)
    set g := ∑ q ∈ cls, c q • unit q with hg
    obtain ⟨hg1, hg2, hg3⟩ := key c
    rw [← hg] at hg1 hg2 hg3
    -- the values of the candidate at the cells
    have va : ∀ β, β ≤ Z i → cellValue x y Z p₀ i β (Z i - β) G G' g = a' β := by
      intro β hβ
      by_cases hs : Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight β (Z i - β)
      · obtain ⟨q, hq, hc⟩ := exists_cell hp₀ hi1 him hs hGsub hG'sub hoff
          (by simp [hiG, hiG']; omega)
        rw [cellValue_eq hq hi1 him hc, hg3 q (hmem q hq (hc.frameKey_eq (by simp [G])
          (by simp [G'])))]
        simp [c, hc.gens_left, hc.weight_left, hiG]
      · rw [show a' β = 0 from by_contra fun h => hs (ha' β h).2]
        exact by_contra fun h => hs (slot_of_cellValue_ne_zero h)
    have vu : ∀ β, 2 ≤ β → β ≤ Z i →
        cellValue x y Z p₀ i (β - 2) (Z i - β) (insert i G) G' g = u' β := by
      intro β h2 hβ
      by_cases hs : Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight (β - 2) (Z i - β)
      · obtain ⟨q, hq, hc⟩ := exists_cell hp₀ hi1 him hs hIsub hG'sub
          (fun t ht => ⟨(hoffI t ht).1, (hoff t ht).2⟩) (by simp [hiG']; omega)
        rw [cellValue_eq hq hi1 him hc, hg3 q (hmem q hq (hc.frameKey_eq (by simp [G])
          (by simp [G'])))]
        simp [c, hc.gens_left, hc.weight_left, show β - 2 + 2 = β by omega]
      · rw [show u' β = 0 from by_contra fun h => hs (hu' β h).2.2]
        exact by_contra fun h => hs (slot_of_cellValue_ne_zero h)
    have hu'0 : ∀ β, β < 2 → u' β = 0 := fun β hβ => by_contra fun h => by
      have := (hu' β h).1
      omega
    refine ⟨g, hg1, hg2, fun p hp hpk => ?_⟩
    have hc := isCell_of_frameKey_eq hpk
    obtain ⟨hGp, hG'p⟩ := hshape p hp hpk
    have hG'e : p.1.gens = G' := by rw [← hG'p, Finset.erase_eq_of_notMem (hno p)]
    have hw := hwt p hp
    rw [if_neg (hno p), add_zero] at hw
    have hlev' : ∀ q, entry g q ≠ 0 → level i p ≤ level i q := fun q hq =>
      (level_eq_of_frameKey ((hg2 q hq).trans hpk.symm)).ge
    by_cases hip : i ∈ p.2.gens
    · -- a pair with the exterior generator
      rw [if_pos hip] at hw
      have hGe : p.2.gens = insert i G := by rw [← hGp, Finset.insert_erase hip]
      have := entry_dKoszul_eq_two hp hg1 hi1 him hlev' (1 ≤ p.2.weight i) True
        (p.2.weight i - 1) (p.1.weight i + 1) (p.2.weight i) (p.1.weight i + 2) (insert i G) G' G G'
        (fun q he => by
          rcases he with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
          · exact absurd hip h2
          · exact absurd h2 (hno p)
          · exact Or.inl ⟨h2, by rwa [hGe, hG'e] at h⟩
          · exact Or.inr ⟨trivial, by rwa [hGp, hG'e] at h⟩
          · exact absurd (show i ∈ q.1.gens by simp [h.gens_right]) (hno q))
        (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨h2, by rwa [hGe, hG'e]⟩)))
        (fun _ q h => Or.inr (Or.inr (Or.inr (Or.inl ⟨hip, by rwa [hGp, hG'e]⟩))))
        (fun h2 _ => Or.inl (by omega))
      rw [cellValue_rebase hc, cellValue_rebase hc, if_pos trivial] at this
      rw [this]
      obtain ⟨β, hβ⟩ : ∃ β, p.2.weight i = β := ⟨_, rfl⟩
      have hγ : p.1.weight i = Z i - (β + 2) := by omega
      have hf' : entry f p = u (β + 2) := by
        have hcp : IsCell p₀ i β (Z i - (β + 2)) (insert i G) G' p := by
          rwa [hβ, hγ, hGe, hG'e] at hc
        simp only [u, show 2 ≤ β + 2 ∧ β + 2 ≤ Z i by omega, and_self, if_true,
          Nat.add_sub_cancel, cellValue_eq hp hi1 him hcp]
      have hfirst : (if 1 ≤ β then cellValue x y Z p₀ i (β - 1) (Z i - (β + 1)) (insert i G) G' g
          else 0) = u' (β + 1) := by
        split_ifs with h1
        · rw [← vu (β + 1) (by omega) (by omega), show β + 1 - 2 = β - 1 by omega]
        · exact (hu'0 _ (by omega)).symm
      rw [hβ, hγ, show Z i - (β + 2) + 1 = Z i - (β + 1) by omega,
        show Z i - (β + 2) + 2 = Z i - β by omega, hfirst, va β (by omega), hf']
      exact hQ β ⟨by omega, by omega, by
        have := hc.slot hp
        rwa [hβ, hγ, ← show β + 2 - 2 = β by omega] at this⟩
    · -- a pair without it
      rw [if_neg hip, add_zero] at hw
      have hGe : p.2.gens = G := by rw [← hGp, Finset.erase_eq_of_notMem hip]
      have := entry_dKoszul_eq_two hp hg1 hi1 him hlev' (2 ≤ p.2.weight i) (1 ≤ p.2.weight i)
        (p.2.weight i - 2) (p.1.weight i) (p.2.weight i - 1) (p.1.weight i + 1) (insert i G) G' G G'
        (fun q he => by
          rcases he with ⟨_, h2, h⟩ | ⟨h2, -⟩ | ⟨h2, h⟩ | ⟨h2, -⟩ | ⟨-, -, h⟩
          · exact Or.inl ⟨h2, by rwa [hGe, hG'e] at h⟩
          · exact absurd h2 (hno p)
          · exact Or.inr ⟨h2, by rwa [hGe, hG'e] at h⟩
          · exact absurd h2 hip
          · exact absurd (show i ∈ q.1.gens by simp [h.gens_right]) (hno q))
        (fun h2 q h => Or.inl ⟨hip, h2, by rwa [hGe, hG'e]⟩)
        (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨h2, by rwa [hGe, hG'e]⟩)))
        (fun h2 _ => Or.inl (by omega))
      rw [cellValue_rebase hc, cellValue_rebase hc] at this
      rw [this]
      obtain ⟨β, hβ⟩ : ∃ β, p.2.weight i = β := ⟨_, rfl⟩
      have hγ : p.1.weight i = Z i - β := by omega
      have hf' : entry f p = a β := by
        have hcp : IsCell p₀ i β (Z i - β) G G' p := by rwa [hβ, hγ, hGe, hG'e] at hc
        simp only [a, show β ≤ Z i by omega, if_true, cellValue_eq hp hi1 him hcp]
      rw [hβ, hγ, hf']
      rcases β with _ | β
      · simp [h0]
      · have hfirst : (if 2 ≤ β + 1 then
            cellValue x y Z p₀ i (β + 1 - 2) (Z i - (β + 1)) (insert i G) G' g else 0) =
              u' (β + 1) := by
          split_ifs with h1
          · exact vu (β + 1) h1 (by omega)
          · exact (hu'0 _ (by omega)).symm
        rw [hfirst, if_pos (by omega), Nat.add_sub_cancel,
          show Z i - (β + 1) + 1 = Z i - β by omega, va β (by omega)]
        exact hA β ⟨by omega, by
          have := hc.slot hp
          rwa [hβ, hγ] at this⟩
  · -- the exterior generator sits in the argument
    have hno : ∀ q : DualElement m k S × PureElement m k S, i ∉ q.2.gens := fun q hq =>
      hiS (Finset.mem_inter.1 (q.2.gens_subset hq)).1
    have hIsub : insert i G' ⊆ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m :=
      Finset.insert_subset (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hIcc, hiS⟩, hIcc⟩) hG'sub
    have swap : ∀ {β γ : ℕ}, Slot m i (Finset.range (m + 1) \ p₀.2.left.1) x.compl.1 y.1
        p₀.1.weight p₀.2.weight γ β ↔
        Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight β γ := hF.slot_swap_iff
    let a : ℕ → ZMod 2 := fun γ => if γ ≤ Z i then cellValue x y Z p₀ i (Z i - γ) γ G G' f else 0
    let u : ℕ → ZMod 2 := fun γ => if 2 ≤ γ ∧ γ ≤ Z i then
      cellValue x y Z p₀ i (Z i - γ) (γ - 2) G (insert i G') f else 0
    have L := hF.swap.isLadder_slot hgood.swap
    obtain ⟨a', u', ha', hu', hA, hQ⟩ := L.exists_primitive' (a := a) (q := u)
      (fun γ h => by
        simp only [a] at h
        split_ifs at h with hγ
        exacts [⟨hγ, swap.2 (slot_of_cellValue_ne_zero h)⟩, absurd rfl h])
      (fun γ h => by
        simp only [u] at h
        split_ifs at h with hγ
        exacts [⟨hγ.1, hγ.2, swap.2 (slot_of_cellValue_ne_zero h)⟩, absurd rfl h])
      (fun γ hγ => by
        obtain ⟨p, hp, hc⟩ := exists_cell hp₀ hi1 him (swap.1 hγ.2) hGsub hG'sub hoff
          (by have := hγ.1; simp [hiG, hiG']; omega)
        have hpk := hc.frameKey_eq (by simp [G]) (by simp [G'])
        have := entry_dKoszul_eq_two hp hf hi1 him (hlev p hpk) (γ + 1 ≤ Z i) (γ + 2 ≤ Z i)
          (Z i - (γ + 1)) (γ + 1) (Z i - (γ + 2)) γ G G' G (insert i G') (fun q he => by
            rcases he with ⟨-, -, h⟩ | ⟨h2, -⟩ | ⟨h2, h⟩ | ⟨h2, -⟩ | ⟨-, h2, h⟩
            · exact absurd (show i ∈ q.2.gens by simp [h.gens_left]) (hno q)
            · simp [hc.gens_right, hiG'] at h2
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self] at h
              simp only [hc.weight_left, Function.update_self] at h2
              exact Or.inl ⟨by omega, by
                rwa [show Z i - γ - 1 = Z i - (γ + 1) by omega] at h⟩
            · exact absurd h2 (hno p)
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self] at h
              simp only [hc.weight_left, Function.update_self] at h2
              exact Or.inr ⟨by omega, by
                rwa [show Z i - γ - 2 = Z i - (γ + 2) by omega] at h⟩)
          (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨by simp [hc.weight_left]; omega, by
            simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
              show Z i - γ - 1 = Z i - (γ + 1) by omega] using h⟩)))
          (fun h2 q h => Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hc.gens_right, hiG'],
            by simp [hc.weight_left]; omega, by
              simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                show Z i - γ - 2 = Z i - (γ + 2) by omega] using h⟩))))
          (fun h2 h3 => Or.inl (by omega))
        rw [hzero, cellValue_rebase hc, cellValue_rebase hc] at this
        simp only [a, u, Nat.le_add_left, true_and, Nat.add_sub_cancel]
        exact this.symm)
      (fun γ hγ => by
        obtain ⟨h2γ, hγZ, hγs⟩ := hγ
        obtain ⟨p, hp, hc⟩ := exists_cell hp₀ hi1 him (swap.1 hγs) hGsub hIsub
          (fun t ht => ⟨(hoff t ht).1, (hoffI t ht).2⟩) (by simp [hiG]; omega)
        have hpk := hc.frameKey_eq (by simp [G]) (by simp [G'])
        have := entry_dKoszul_eq_two hp hf hi1 him (hlev p hpk) True (γ + 1 ≤ Z i)
          (Z i - γ) γ (Z i - (γ + 1)) (γ - 1) G G' G (insert i G') (fun q he => by
            rcases he with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h2, h⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
            · exact absurd (show i ∈ q.2.gens by simp [h.gens_left]) (hno q)
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self, Finset.erase_insert hiG',
                show γ - 2 + 2 = γ by omega] at h
              exact Or.inl ⟨trivial, h⟩
            · rw [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
                Function.update_self, Function.update_self] at h
              simp only [hc.weight_left, Function.update_self] at h2
              exact Or.inr ⟨by omega, by
                rwa [show Z i - γ - 1 = Z i - (γ + 1) by omega,
                  show γ - 2 + 1 = γ - 1 by omega] at h⟩
            · exact absurd h2 (hno p)
            · simp [hc.gens_right] at h2)
          (fun _ q h => Or.inr (Or.inl ⟨by simp [hc.gens_right], by
            simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
              Finset.erase_insert hiG', show γ - 2 + 2 = γ by omega] using h⟩))
          (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨by simp [hc.weight_left]; omega, by
            simpa [hc.weight_left, hc.weight_right, hc.gens_left, hc.gens_right,
              show Z i - γ - 1 = Z i - (γ + 1) by omega,
              show γ - 2 + 1 = γ - 1 by omega] using h⟩)))
          (fun _ h3 => Or.inl (by omega))
        rw [hzero, cellValue_rebase hc, cellValue_rebase hc, if_pos trivial] at this
        simp only [a, u, hγZ, if_true, show 2 ≤ γ + 1 by omega, true_and,
          show γ + 1 - 2 = γ - 1 by omega]
        exact this.symm)
    let c : DualElement m k S × PureElement m k S → ZMod 2 := fun q =>
      if i ∈ q.1.gens then u' (q.1.weight i + 2) else a' (q.1.weight i)
    set g := ∑ q ∈ cls, c q • unit q with hg
    obtain ⟨hg1, hg2, hg3⟩ := key c
    rw [← hg] at hg1 hg2 hg3
    have va : ∀ γ, (if γ ≤ Z i then cellValue x y Z p₀ i (Z i - γ) γ G G' g else 0) = a' γ := by
      intro γ
      split_ifs with hγ
      · by_cases hs : Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight (Z i - γ) γ
        · obtain ⟨q, hq, hc⟩ := exists_cell hp₀ hi1 him hs hGsub hG'sub hoff
            (by simp [hiG, hiG']; omega)
          rw [cellValue_eq hq hi1 him hc, hg3 q (hmem q hq (hc.frameKey_eq (by simp [G])
            (by simp [G'])))]
          simp [c, hc.gens_right, hc.weight_right, hiG']
        · rw [show a' γ = 0 from by_contra fun h => hs (swap.1 (ha' γ h).2)]
          exact by_contra fun h => hs (slot_of_cellValue_ne_zero h)
      · exact (by_contra fun h => hγ (ha' γ (Ne.symm h)).1)
    have vu : ∀ γ, 2 ≤ γ →
        (if γ ≤ Z i then cellValue x y Z p₀ i (Z i - γ) (γ - 2) G (insert i G') g else 0) =
          u' γ := by
      intro γ h2
      split_ifs with hγ
      · by_cases hs : Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight (Z i - γ) (γ - 2)
        · obtain ⟨q, hq, hc⟩ := exists_cell hp₀ hi1 him hs hGsub hIsub
            (fun t ht => ⟨(hoff t ht).1, (hoffI t ht).2⟩) (by simp [hiG]; omega)
          rw [cellValue_eq hq hi1 him hc, hg3 q (hmem q hq (hc.frameKey_eq (by simp [G])
            (by simp [G'])))]
          simp [c, hc.gens_right, hc.weight_right, show γ - 2 + 2 = γ by omega]
        · rw [show u' γ = 0 from by_contra fun h => hs (swap.1 (hu' γ h).2.2)]
          exact by_contra fun h => hs (slot_of_cellValue_ne_zero h)
      · exact (by_contra fun h => hγ (hu' γ (Ne.symm h)).2.1)
    refine ⟨g, hg1, hg2, fun p hp hpk => ?_⟩
    have hc := isCell_of_frameKey_eq hpk
    obtain ⟨hGp, hG'p⟩ := hshape p hp hpk
    have hGe : p.2.gens = G := by rw [← hGp, Finset.erase_eq_of_notMem (hno p)]
    have hw := hwt p hp
    rw [if_neg (hno p), add_zero] at hw
    have hlev' : ∀ q, entry g q ≠ 0 → level i p ≤ level i q := fun q hq =>
      (level_eq_of_frameKey ((hg2 q hq).trans hpk.symm)).ge
    by_cases hip : i ∈ p.1.gens
    · rw [if_pos hip] at hw
      have hG'e : p.1.gens = insert i G' := by rw [← hG'p, Finset.insert_erase hip]
      have := entry_dKoszul_eq_two hp hg1 hi1 him hlev' True (1 ≤ p.2.weight i)
        (p.2.weight i) (p.1.weight i + 2) (p.2.weight i - 1) (p.1.weight i + 1) G G' G (insert i G')
        (fun q he => by
          rcases he with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h2, h⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
          · exact absurd (show i ∈ q.2.gens by simp [h.gens_left]) (hno q)
          · exact Or.inl ⟨trivial, by rwa [hGe, hG'p] at h⟩
          · exact Or.inr ⟨h2, by rwa [hGe, hG'e] at h⟩
          · exact absurd h2 (hno p)
          · exact absurd hip h2)
        (fun _ q h => Or.inr (Or.inl ⟨hip, by rwa [hGe, hG'p]⟩))
        (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨h2, by rwa [hGe, hG'e]⟩)))
        (fun _ h2 => Or.inl (by omega))
      rw [cellValue_rebase hc, cellValue_rebase hc, if_pos trivial] at this
      rw [this]
      obtain ⟨γ, hγ⟩ : ∃ γ, p.1.weight i + 2 = γ := ⟨_, rfl⟩
      have hβ : p.2.weight i = Z i - γ := by omega
      have hη : p.1.weight i = γ - 2 := by omega
      have hf' : entry f p = u γ := by
        have hcp : IsCell p₀ i (Z i - γ) (γ - 2) G (insert i G') p := by
          rwa [hβ, hη, hGe, hG'e] at hc
        simp only [u, show 2 ≤ γ ∧ γ ≤ Z i by omega, and_self, if_true,
          cellValue_eq hp hi1 him hcp]
      have e1 := va γ
      have e2 := vu (γ + 1) (by omega)
      rw [if_pos (show γ ≤ Z i by omega)] at e1
      rw [show γ + 1 - 2 = γ - 1 by omega, show Z i - (γ + 1) = Z i - γ - 1 by omega] at e2
      rw [hβ, hη, hf', show γ - 2 + 2 = γ by omega, show γ - 2 + 1 = γ - 1 by omega, e1,
        ← hQ γ ⟨by omega, by omega, swap.2 (by
          have := hc.slot hp
          rwa [hβ, hη] at this)⟩, ← e2]
      simp only [show 1 ≤ Z i - γ ↔ γ + 1 ≤ Z i by omega]
    · rw [if_neg hip, add_zero] at hw
      have hG'e : p.1.gens = G' := by rw [← hG'p, Finset.erase_eq_of_notMem hip]
      have := entry_dKoszul_eq_two hp hg1 hi1 him hlev' (1 ≤ p.2.weight i) (2 ≤ p.2.weight i)
        (p.2.weight i - 1) (p.1.weight i + 1) (p.2.weight i - 2) (p.1.weight i) G G' G (insert i G')
        (fun q he => by
          rcases he with ⟨-, -, h⟩ | ⟨h2, -⟩ | ⟨h2, h⟩ | ⟨h2, -⟩ | ⟨_, h2, h⟩
          · exact absurd (show i ∈ q.2.gens by simp [h.gens_left]) (hno q)
          · exact absurd h2 hip
          · exact Or.inl ⟨h2, by rwa [hGe, hG'e] at h⟩
          · exact absurd h2 (hno p)
          · exact Or.inr ⟨h2, by rwa [hGe, hG'e] at h⟩)
        (fun h2 q h => Or.inr (Or.inr (Or.inl ⟨h2, by rwa [hGe, hG'e]⟩)))
        (fun h2 q h => Or.inr (Or.inr (Or.inr (Or.inr ⟨hip, h2, by rwa [hGe, hG'e]⟩))))
        (fun _ h2 => Or.inl (by omega))
      rw [cellValue_rebase hc, cellValue_rebase hc] at this
      rw [this]
      obtain ⟨γ, hγ⟩ : ∃ γ, p.1.weight i = γ := ⟨_, rfl⟩
      have hβ : p.2.weight i = Z i - γ := by omega
      have hf' : entry f p = a γ := by
        have hcp : IsCell p₀ i (Z i - γ) γ G G' p := by rwa [hβ, hγ, hGe, hG'e] at hc
        simp only [a, show γ ≤ Z i by omega, if_true, cellValue_eq hp hi1 him hcp]
      have e1 := va (γ + 1)
      have e2 := vu (γ + 2) (by omega)
      rw [show Z i - (γ + 1) = Z i - γ - 1 by omega] at e1
      rw [Nat.add_sub_cancel, show Z i - (γ + 2) = Z i - γ - 2 by omega] at e2
      rw [hβ, hγ, hf', ← hA γ ⟨by omega, swap.2 (by
          have := hc.slot hp
          rwa [hβ, hγ] at this)⟩, ← e1, ← e2]
      simp only [show 1 ≤ Z i - γ ↔ γ + 1 ≤ Z i by omega,
        show 2 ≤ Z i - γ ↔ γ + 2 ≤ Z i by omega]

/-- Cycles of weight not zero are boundaries. -/
theorem exists_eq_dKoszul {f : Koszul m k S} (hf : InBlock x y Z f) (hd : dKoszul f = 0)
    (hZ : ∃ t, Z t ≠ 0) : ∃ g, InBlock x y Z g ∧ dKoszul g = f := by
  classical
  have hzero : InBlock x y Z (0 : Koszul m k S) := fun p h => by simp [entry, coeff_eq] at h
  by_cases hne : (block (m := m) (k := k) (S := S) x y Z).Nonempty
  swap
  · refine ⟨0, hzero, ext_entry fun p => ?_⟩
    rw [show entry f p = 0 from by_contra fun h => hne ⟨p, mem_block.2 (hf p h)⟩]
    simp [entry, coeff_eq]
  obtain ⟨p₁, hp₁⟩ := hne
  obtain ⟨i, hi⟩ := exists_goodPoint (mem_block.1 hp₁) hZ
  obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ block (S := S) x y Z, level i p < N :=
    ⟨(block x y Z).sup (level i) + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup hp)⟩
  suffices ∀ d n (f : Koszul m k S), n + d = N → InBlock x y Z f → dKoszul f = 0 →
      (∀ q, entry f q ≠ 0 → n ≤ level i q) → ∃ g, InBlock x y Z g ∧ dKoszul g = f from
    this N 0 f (by omega) hf hd fun _ _ => Nat.zero_le _
  intro d
  induction d with
  | zero =>
    intro n f hn hf _ hlow
    refine ⟨0, hzero, ext_entry fun p => ?_⟩
    rw [show entry f p = 0 from by_contra fun h => by
      have := hN p (mem_block.2 (hf p h))
      have := hlow p h
      omega]
    simp [entry, coeff_eq]
  | succ d ih =>
    intro n f hn hf hd hlow
    -- one primitive for each frame of the level
    set B := (block x y Z).filter (fun p : DualElement m k S × PureElement m k S =>
      level i p = n) with hB
    have hloc : ∀ p₀ ∈ B, ∃ g : Koszul m k S, InBlock x y Z g ∧
        (∀ q, entry g q ≠ 0 → frameKey i q = frameKey i p₀) ∧
        ∀ p, IsBlockPair x y Z p → frameKey i p = frameKey i p₀ →
          entry (dKoszul g) p = entry f p := fun p₀ hp₀ => by
      rw [hB, Finset.mem_filter, mem_block] at hp₀
      exact exists_local hi hp₀.1 hf hd fun q hq => hp₀.2 ▸ hlow q hq
    choose! g hg1 hg2 hg3 using hloc
    have : Nonempty (DualElement m k S × PureElement m k S) := ⟨p₁⟩
    let rep : _ → DualElement m k S × PureElement m k S :=
      Function.invFunOn (frameKey i) (↑B : Set (DualElement m k S × PureElement m k S))
    have hrep : ∀ κ ∈ B.image (frameKey i), rep κ ∈ B ∧ frameKey i (rep κ) = κ := fun κ hκ => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hκ
      exact Function.invFunOn_pos (s := (↑B : Set _)) ⟨p, hp, rfl⟩
    set G := ∑ κ ∈ B.image (frameKey i), g (rep κ) with hG
    have hGblock : InBlock x y Z G := fun p hp => by
      rw [hG, entry_sum] at hp
      obtain ⟨κ, hκ, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact hg1 _ (hrep κ hκ).1 p h
    have hfblock : InBlock x y Z (f + dKoszul G) := fun p hp => by
      rw [entry_add] at hp
      by_contra h
      rw [show entry f p = 0 from by_contra fun h' => h (hf p h'),
        show entry (dKoszul G) p = 0 from by_contra fun h' => h (hGblock.dKoszul p h'),
        add_zero] at hp
      exact hp rfl
    obtain ⟨g', hg', hd'⟩ := ih (n + 1) (f + dKoszul G) (by omega) hfblock
      (by rw [map_add, hd, dKoszul_dKoszul, add_zero]) (fun p hp => by
        by_contra hlt
        have hpb := hfblock p hp
        rw [entry_add, hG, map_sum, entry_sum] at hp
        have hrest : ∀ κ ∈ B.image (frameKey i), frameKey i p ≠ κ → level i p ≤ n →
            entry (dKoszul (g (rep κ))) p = 0 := fun κ hκ hne hle => by
          rw [entry_dKoszul (hg1 _ (hrep κ hκ).1)]
          refine Finset.sum_eq_zero fun q _ => by_contra fun h => ?_
          obtain ⟨hrB, hrk⟩ := hrep κ hκ
          have hq := hg2 _ hrB q (left_ne_zero_of_mul h)
          have hql : level i q = n := (level_eq_of_frameKey hq).trans (Finset.mem_filter.1 hrB).2
          rcases edge_or_level_lt hi.1 (right_ne_zero_of_mul h) with ⟨he, -⟩ | hlt
          · exact hne (((frameKey_eq_of_isEdge he).symm.trans hq).trans hrk)
          · omega
        rcases Nat.lt_or_ge (level i p) n with hl | hl
        · rw [show entry f p = 0 from by_contra fun h => by have := hlow p h; omega,
            Finset.sum_eq_zero fun κ hκ => hrest κ hκ (fun e => ?_) hl.le, add_zero] at hp
          · exact hp rfl
          · obtain ⟨hrB, hrk⟩ := hrep κ hκ
            have := (level_eq_of_frameKey (e.trans hrk.symm)).trans (Finset.mem_filter.1 hrB).2
            omega
        · have hpn : level i p = n := by omega
          have hκ : frameKey i p ∈ B.image (frameKey i) := Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨mem_block.2 hpb, hpn⟩)
          obtain ⟨hrB, hrk⟩ := hrep _ hκ
          rw [Finset.sum_eq_single _ (fun κ h hne => hrest κ h (Ne.symm hne) hpn.le)
            (fun h => absurd hκ h), hg3 _ hrB p hpb hrk.symm, ZModModule.add_self] at hp
          exact hp rfl)
    refine ⟨g' + G, fun p hp => ?_, ?_⟩
    · rw [entry_add] at hp
      by_cases h : entry g' p = 0
      · rw [h, zero_add] at hp
        exact hGblock p hp
      · exact hg' p h
    · rw [map_add, hd', add_assoc, ZModModule.add_self, add_zero]

end BorderedKnot.Duality
