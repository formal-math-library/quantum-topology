import Canon.Lemmas.CombinatorialMap.GenusZeroGluing
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.List

/-!
# Planar maps of freely trivial words

A freely trivial word is the boundary word of a one-vertex map of genus zero: pair the letters
that cancel. Cutting the vertex into several, each a segment of the cycle, keeps genus zero.

* `CombinatorialMapB.IsGenusZero.mul_swap_right_of_fixed`: two isolated darts become an edge.
* `CombinatorialMapB.IsGenusZero.mul_swap_left_split`: any cut of a vertex keeps genus zero.
* `CombinatorialMapB.exists_genusZero_matching`: the map of a freely trivial word.
* `CombinatorialMapB.IsGenusZero.exists_split_append`: cutting a cycle given as a list.
-/

namespace CombinatorialMapB

open Equiv

variable {D : Type*} [DecidableEq D]

/-- **An edge from two isolated darts** keeps genus zero. -/
theorem IsGenusZero.mul_swap_right_of_fixed [Finite D] {σ β : Perm D} {x y : D} (hxy : x ≠ y)
    (hσ : σ x = x) (hβ : β x = x) (h : IsGenusZero σ β) : IsGenusZero σ (β * swap x y) := by
  rw [isGenusZero_iff] at h ⊢
  have hrel : ¬ (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid β) x y := fun hh =>
    hxy (eq_of_sup_rel_of_apply_eq hσ hβ (Setoid.symm' _ hh)).symm
  have hb : ¬ β.SameCycle x y := fun hh =>
    hrel ((le_sup_right : Perm.SameCycle.setoid β ≤ _) hh)
  have hf : ¬ (σ * β).SameCycle x y := fun hh => hrel (Perm.sameCycle_setoid_mul_le σ β hh)
  have h1 := Perm.card_cycles_mul_swap_of_not_sameCycle β hb
  have h2 := Perm.card_cycles_mul_swap_of_not_sameCycle (σ * β) hf
  rw [mul_assoc] at h2
  have hk := Setoid.card_quotient_eq_add_one_of_merge
    (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid β)
    (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid (β * swap x y)) x y
    (sup_le le_sup_left fun u v huv =>
      (le_sup_right : Perm.SameCycle.setoid (β * swap x y) ≤ _)
        (Perm.SameCycle.mul_swap_of_not_sameCycle hb huv))
    ((le_sup_right : Perm.SameCycle.setoid (β * swap x y) ≤ _)
      (Perm.sameCycle_mul_swap_self_of_not_sameCycle hb)) hrel
    (fun u v huv => by
      let m : Setoid D := ⟨_, Setoid.merge_equivalence
        (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid β) x y⟩
      have hm1 : Perm.SameCycle.setoid σ ≤ m := fun u v huv =>
        Or.inl ((le_sup_left : Perm.SameCycle.setoid σ ≤ _) huv)
      have hm2 : Perm.SameCycle.setoid (β * swap x y) ≤ m := fun u v huv =>
        sameCycle_mul_swap_merge _ le_sup_right huv
      exact (sup_le hm1 hm2) huv)
  omega

/-- **Cutting a vertex** keeps genus zero: either two faces merge or a piece falls in two. -/
theorem IsGenusZero.mul_swap_left_split [Finite D] {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    {x y : D} (hxy : x ≠ y) (hσ : σ.SameCycle x y) (h : IsGenusZero σ α) :
    IsGenusZero (σ * swap x y) α := by
  by_cases hφ : (σ * α).SameCycle (α x) (α y)
  swap
  · exact h.mul_swap_left_of_sameCycle hα hxy hσ hφ
  have hne : α x ≠ α y := fun hh => hxy (α.injective hh)
  have h3 := Perm.card_cycles_add_le (σ * swap x y) α
  rw [isGenusZero_iff] at h ⊢
  have h1 := Perm.card_cycles_mul_swap_of_sameCycle σ hσ hxy
  have h2 := Perm.card_cycles_mul_swap_of_sameCycle (σ * α) hφ hne
  rw [← mul_swap_mul_eq σ α hα] at h2
  have hrs : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α ≤
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α :=
    sup_le (fun u v huv => (le_sup_left : Perm.SameCycle.setoid σ ≤ _)
      (Perm.SameCycle.of_mul_swap_of_sameCycle hxy hσ huv)) le_sup_right
  have hmerge : ∀ u v, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) u v →
      (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) u v ∨
      ((Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) u x ∧
        (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) v y) ∨
      ((Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) u y ∧
        (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) v x) := by
    intro u v huv
    let m : Setoid D := ⟨_, Setoid.merge_equivalence
      (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) x y⟩
    have hm1 : Perm.SameCycle.setoid σ ≤ m := fun u v huv => by
      have huv' : (σ * swap x y * swap x y).SameCycle u v := by
        rw [Perm.mul_swap_mul_swap]
        exact huv
      exact sameCycle_mul_swap_merge _ le_sup_left huv'
    have hm2 : Perm.SameCycle.setoid α ≤ m := fun u v huv =>
      Or.inl ((le_sup_right : Perm.SameCycle.setoid α ≤ _) huv)
    exact (sup_le hm1 hm2) huv
  by_cases hS : (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) x y
  · have hSeq : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α =
        Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α := by
      refine le_antisymm hrs fun u v huv => ?_
      rcases hmerge u v huv with h4 | ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact h4
      · exact Setoid.trans' _ h4 (Setoid.trans' _ hS (Setoid.symm' _ h5))
      · exact Setoid.trans' _ h4 (Setoid.trans' _ (Setoid.symm' _ hS) (Setoid.symm' _ h5))
    rw [hSeq] at h3
    omega
  · have hk := Setoid.card_quotient_eq_add_one_of_merge
      (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α)
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y hrs
      ((le_sup_left : Perm.SameCycle.setoid σ ≤ _) hσ) hS hmerge
    omega

/-- The cycle of a list extended by one point. -/
theorem formPerm_concat_concat (l : List D) (p x : D) :
    (l ++ [p, x]).formPerm = (l ++ [p]).formPerm * swap p x := by
  induction l with
  | nil => simp
  | cons a l ih => cases l <;> simp_all [mul_assoc]

/-- The value of a letter in a group. -/
def letterValue {β G : Type*} [Group G] (ν : β → G) (a : β × Bool) : G :=
  cond a.2 (ν a.1) (ν a.1)⁻¹

/-- A letter followed by its inverse. -/
theorem letterValue_mul_not {β G : Type*} [Group G] (ν : β → G) (a : β) (e : Bool) :
    letterValue ν (a, e) * letterValue ν (a, !e) = 1 := by
  cases e <;> simp [letterValue]

/-- **The map of a freely trivial word.** The darts of the list are paired, inverse letters with
one another, so that the one-vertex map has genus zero and the positions agree along the edges. -/
theorem exists_genusZero_matching [Finite D] {β G : Type*} [Group G] (ν : β → G)
    (lab : D → β × Bool) (pos : D → G) (l : List D) (hl : l.Nodup)
    (hmk : FreeGroup.mk (l.map lab) = 1)
    (hpos : ∀ x ∈ l, pos (l.formPerm x) = pos x * letterValue ν (lab x)) :
    ∃ α : Perm D, (∀ d, α (α d) = d) ∧ (∀ d, d ∉ l → α d = d) ∧
      (∀ d ∈ l, α d ≠ d ∧ α d ∈ l ∧ lab (α d) = ((lab d).1, !(lab d).2) ∧
        pos (α d) = pos d * letterValue ν (lab d)) ∧
      IsGenusZero l.formPerm α := by
  classical
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hl0 : l = []
  · subst hl0
    refine ⟨1, fun _ => rfl, fun _ _ => rfl, by simp, ?_⟩
    rw [List.formPerm_nil, isGenusZero_iff, mul_one, sup_idem, Perm.card_cycles_one]
    omega
  obtain ⟨u, a, e, v, hred⟩ : ∃ u a e v, l.map lab = u ++ (a, e) :: (a, !e) :: v := by
    have h1 : FreeGroup.reduce (l.map lab) = [] := by
      rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_one]
    have h2 : FreeGroup.Red (l.map lab) [] := h1 ▸ FreeGroup.reduce.red
    rcases h2.cases_head with h3 | ⟨L, h3, -⟩
    · exact absurd (List.map_eq_nil_iff.1 h3) hl0
    · generalize l.map lab = L₁ at h3
      obtain @⟨u, v, a, e⟩ := h3
      exact ⟨u, a, e, v, rfl⟩
  obtain ⟨lu, lxyv, rfl, rfl, hrest⟩ := List.map_eq_append_iff.1 hred
  obtain ⟨x, lyv, rfl, hx, hrest⟩ := List.map_eq_cons_iff.1 hrest
  obtain ⟨y, lv, rfl, hy, rfl⟩ := List.map_eq_cons_iff.1 hrest
  clear hred hrest hl0
  have hrot : (lu ++ x :: y :: lv).rotate (lu.length + 2) = lv ++ lu ++ [x, y] := by
    rw [show lu ++ x :: y :: lv = (lu ++ [x, y]) ++ lv by simp,
      show lu.length + 2 = (lu ++ [x, y]).length by simp, List.rotate_append_length_eq]
    simp
  have hperm : (lu ++ x :: y :: lv).formPerm = (lv ++ lu ++ [x, y]).formPerm := by
    rw [← hrot, List.formPerm_rotate _ hl]
  have hnd : (lv ++ lu ++ [x, y]).Nodup := hrot ▸ List.nodup_rotate.2 hl
  have hmem : ∀ d, d ∈ lu ++ x :: y :: lv ↔ d ∈ lv ++ lu ++ [x, y] := fun d => by
    rw [← hrot, List.mem_rotate]
  set l' := lv ++ lu with hl'
  have hnd' : l'.Nodup := (List.nodup_append.1 hnd).1
  have hxy : x ≠ y := by simpa using (List.nodup_append.1 hnd).2.1
  have hxl : x ∉ l' := fun h => (List.nodup_append.1 hnd).2.2 x h x (by simp) rfl
  have hyl : y ∉ l' := fun h => (List.nodup_append.1 hnd).2.2 y h y (by simp) rfl
  have hfix : l'.formPerm x = x ∧ l'.formPerm y = y :=
    ⟨List.formPerm_apply_of_notMem hxl, List.formPerm_apply_of_notMem hyl⟩
  have hval : letterValue ν (lab x) * letterValue ν (lab y) = 1 := by
    rw [hx, hy]; exact letterValue_mul_not ν a e
  have hmk' : FreeGroup.mk (l'.map lab) = 1 := by
    simp only [hl', List.map_append, List.map_cons, hx, hy] at hmk ⊢
    rw [← FreeGroup.mul_mk] at hmk ⊢
    have : FreeGroup.mk ((a, e) :: (a, !e) :: lv.map lab) = FreeGroup.mk (lv.map lab) :=
      Quot.sound FreeGroup.Red.Step.cons_not
    rw [this] at hmk
    exact mul_eq_one_comm.1 hmk
  have hpos' : ∀ d ∈ l' ++ [x, y],
      pos ((l' ++ [x, y]).formPerm d) = pos d * letterValue ν (lab d) := fun d hd => by
    rw [← hperm]; exact hpos d ((hmem d).2 hd)
  rw [hperm]
  simp only [hmem]
  rcases List.eq_nil_or_concat' l' with he | ⟨q, p, he⟩
  · simp only [he, List.nil_append, List.formPerm_pair, List.mem_cons, List.not_mem_nil,
      or_false] at hpos' ⊢
    refine ⟨swap x y, swap_apply_self x y,
      fun d hd => swap_apply_of_ne_of_ne (fun h => hd (.inl h)) fun h => hd (.inr h), ?_, ?_⟩
    · rintro d (rfl | rfl)
      · refine ⟨by simpa using hxy.symm, by simp, by simp [hx, hy], ?_⟩
        simpa using hpos' d (.inl rfl)
      · refine ⟨by simpa using hxy, by simp, by simp [hx, hy], ?_⟩
        simpa using hpos' d (.inr rfl)
    · have h1 : IsGenusZero (1 : Perm D) 1 := by
        rw [isGenusZero_iff, mul_one, sup_idem, Perm.card_cycles_one]
        omega
      have h2 := IsGenusZero.mul_swap_right_of_fixed hxy rfl rfl h1
      rw [one_mul] at h2
      have h3 := IsGenusZero.mul_swap_left_of_sameCycle_face (swap_apply_self x y) (x := x) (y := y)
        (fun hs => hxy (eq_of_sameCycle_of_apply_eq (x := x) rfl hs.symm).symm)
        (by rw [one_mul, swap_apply_left, swap_apply_right]; exact ⟨1, by simp⟩) h2
      rwa [one_mul] at h3
  have hf : (l' ++ [x, y]).formPerm = l'.formPerm * swap p x * swap x y := by
    rw [show l' ++ [x, y] = (q ++ [p]) ++ [x, y] by rw [he],
      formPerm_concat_concat, show q ++ [p] ++ [x] = q ++ [p, x] by simp,
      formPerm_concat_concat, he]
  have hpl : p ∈ l' := by simp [he]
  have hpx : p ≠ x := fun h => hxl (h ▸ hpl)
  have hpy : p ≠ y := fun h => hyl (h ▸ hpl)
  have hpos'' : ∀ d ∈ l', pos (l'.formPerm d) = pos d * letterValue ν (lab d) := by
    intro d hd
    have hdx : d ≠ x := fun h => hxl (h ▸ hd)
    have hdy : d ≠ y := fun h => hyl (h ▸ hd)
    have h := hpos' d (List.mem_append_left _ hd)
    rw [hf] at h
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hdx hdy] at h
    by_cases hdp : d = p
    · subst hdp
      have hX := hpos' x (by simp)
      have hY := hpos' y (by simp)
      rw [hf] at hX hY
      simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, hfix.1,
        swap_apply_of_ne_of_ne hpy.symm hxy.symm, hfix.2] at hX hY h
      rw [hY, hX, mul_assoc, hval, mul_one]
      exact h
    · simpa [swap_apply_of_ne_of_ne hdp hdx] using h
  have hlen : l'.length < n := by
    rw [← hn, ← List.length_rotate (lu ++ x :: y :: lv) (lu.length + 2), hrot]; simp
  obtain ⟨α, hα, hout, hin, hg⟩ := ih _ hlen l' hnd' hmk' hpos'' rfl
  have hαx := hout x hxl
  have hαy := hout y hyl
  have hα' : ∀ d, (α * swap x y) ((α * swap x y) d) = d := by
    intro d
    by_cases hdx : d = x
    · simp [hdx, hαy, hαx]
    by_cases hdy : d = y
    · simp [hdy, hαx, hαy]
    · have h1 : α d ≠ x := fun h => hdx (α.injective (h.trans hαx.symm))
      have h2 : α d ≠ y := fun h => hdy (α.injective (h.trans hαy.symm))
      simp [swap_apply_of_ne_of_ne hdx hdy, swap_apply_of_ne_of_ne h1 h2, hα]
  refine ⟨α * swap x y, hα', fun d hd => ?_, fun d hd => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hd.2.1 hd.2.2, hout d (by simp [l', hd.1])]
  · rcases List.mem_append.1 hd with hd | hd
    · have hdx : d ≠ x := fun h => hxl (h ▸ hd)
      have hdy : d ≠ y := fun h => hyl (h ▸ hd)
      obtain ⟨h1, h2, h3, h4⟩ := hin d hd
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hdx hdy]
      exact ⟨h1, List.mem_append_left _ h2, h3, h4⟩
    · have hX := hpos' x (by simp)
      have hY := hpos' y (by simp)
      rw [hf] at hX hY
      simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne hpy.symm hxy.symm, hfix.2] at hX hY
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp only [Perm.mul_apply, swap_apply_left, hαy]
        exact ⟨hxy.symm, by simp, by simp [hx, hy], hX⟩
      · simp only [Perm.mul_apply, swap_apply_right, hαx]
        exact ⟨hxy, by simp, by simp [hx, hy], by rw [hX, mul_assoc, hval, mul_one]⟩
  · have h1 := hg.mul_swap_right_of_fixed hxy hfix.1 hαx
    have h2 := h1.mul_swap_left_of_not_rel hα' (x := p) (y := x) fun hh => by
      rcases eq_or_eq_of_sup_rel_of_fixed hα' hfix.1 (by simp [hαy, hfix.2]) hh with h | h
      · exact hpx h
      · exact hpy (by simpa [hαy] using h)
    have hfy : (l'.formPerm * swap p x) y = y := by
      simp [swap_apply_of_ne_of_ne hpy.symm hxy.symm, hfix.2]
    have h3 := h2.mul_swap_left_of_sameCycle_face hα' (x := x) (y := y)
      (fun hs => hxy (eq_of_sameCycle_of_apply_eq hfy hs)) (Perm.SameCycle.symm ⟨1, by
        simp [hαy, hαx, swap_apply_of_ne_of_ne hpy.symm hxy.symm, hfix.2]⟩)
    rwa [hf]

/-- The cycle of a concatenation. -/
theorem formPerm_append (A₀ B₀ : List D) (a b : D)
    (h : (A₀ ++ [a] ++ (B₀ ++ [b])).Nodup) :
    (A₀ ++ [a] ++ (B₀ ++ [b])).formPerm =
      (A₀ ++ [a]).formPerm * (B₀ ++ [b]).formPerm * swap a b := by
  have hgen : ∀ (A : List D) (c : D) (C : List D),
      (A ++ [a] ++ c :: C).formPerm = (A ++ [a]).formPerm * swap a c * (c :: C).formPerm := by
    intro A c C
    induction A with
    | nil => simp
    | cons z A ih => cases A <;> simp_all [mul_assoc]
  have hnot : a ∉ B₀ ++ [b] := fun ha =>
    (List.nodup_append.1 h).2.2 a (by simp) a ha rfl
  obtain ⟨c, C, hC⟩ : ∃ c C, B₀ ++ [b] = c :: C := by cases B₀ <;> simp
  rw [hC, hgen, mul_assoc, mul_assoc]
  congr 1
  rw [swap_mul_eq_mul_swap]
  congr 2
  · exact Perm.inv_eq_iff_eq.2 (List.formPerm_apply_of_notMem (hC ▸ hnot)).symm
  · refine Perm.inv_eq_iff_eq.2 ?_
    have h2 := List.formPerm_apply_getLast c C
    have hb : (c :: C).getLast (by simp) = b := by simp [← hC]
    rw [hb] at h2
    exact h2.symm

/-- A permutation that agrees with the cycle of a list on its points has them on one cycle. -/
theorem sameCycle_of_agree {σ : Perm D} {l : List D} (hl : l.Nodup)
    (hσ : ∀ z ∈ l, σ z = l.formPerm z) {x y : D} (hx : x ∈ l) (hy : y ∈ l) : σ.SameCycle x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have key : ∀ k (hk : k < l.length), σ.SameCycle l[0] l[k] := by
    intro k
    induction k with
    | zero => intro hk; exact Perm.SameCycle.refl σ _
    | succ k ih =>
      intro hk
      have : σ l[k] = l[k + 1] := by
        rw [hσ _ (List.getElem_mem _), List.formPerm_apply_lt_getElem _ hl k hk]
      exact this ▸ Perm.sameCycle_apply_right.2 (ih (by omega))
  exact (key i hi).symm.trans (key j hj)

/-- **Cutting a cycle given as a list** into two parts keeps genus zero. -/
theorem IsGenusZero.exists_split_append [Finite D] {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    (h : IsGenusZero σ α) {A B : List D} (hnd : (A ++ B).Nodup)
    (hσ : ∀ z ∈ A ++ B, σ z = (A ++ B).formPerm z) :
    ∃ σ' : Perm D, IsGenusZero σ' α ∧ (∀ z, z ∉ A ++ B → σ' z = σ z) ∧
      (∀ z ∈ A, σ' z = A.formPerm z) ∧ (∀ z ∈ B, σ' z = B.formPerm z) := by
  rcases List.eq_nil_or_concat' A with rfl | ⟨A₀, a, rfl⟩
  · exact ⟨σ, h, fun _ _ => rfl, by simp, by simpa using hσ⟩
  rcases List.eq_nil_or_concat' B with rfl | ⟨B₀, b, rfl⟩
  · exact ⟨σ, h, fun _ _ => rfl, by simpa using hσ, by simp⟩
  have hd := List.nodup_append.1 hnd
  have hab : a ≠ b := hd.2.2 a (by simp) b (by simp)
  refine ⟨σ * swap a b, h.mul_swap_left_split hα hab
    (sameCycle_of_agree hnd hσ (by simp) (by simp)), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne] <;> rintro rfl <;> simp at hz
  all_goals
    have hz' : z ∈ A₀ ++ [a] ++ (B₀ ++ [b]) := by simp at hz ⊢; tauto
    have hs : swap a b z ∈ A₀ ++ [a] ++ (B₀ ++ [b]) := by
      by_cases h1 : z = a
      · simp [h1]
      by_cases h2 : z = b
      · simp [h2]
      · rwa [swap_apply_of_ne_of_ne h1 h2]
    rw [Perm.mul_apply, hσ _ hs, formPerm_append A₀ B₀ a b hnd, Perm.mul_apply, Perm.mul_apply,
      swap_apply_self]
  · rw [List.formPerm_apply_of_notMem fun hzB => hd.2.2 z hz z hzB rfl]
  · exact List.formPerm_apply_of_notMem
      fun hzA => hd.2.2 _ hzA _ (List.formPerm_apply_mem_of_mem hz) rfl

end CombinatorialMapB
