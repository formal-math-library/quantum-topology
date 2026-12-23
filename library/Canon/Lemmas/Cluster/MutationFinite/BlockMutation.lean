import Canon.Lemmas.Cluster.MutationFinite.BlockTable
import Mathlib.Data.List.GetD

/-!
# Decomposable matrices are closed under mutation

Block decomposability is kept by mutations, so the mutation class of a decomposable matrix has
entries bounded by two and is finite; and mutations at dead ends reach a decomposition into
arrows and oriented triangles.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

variable {V : Type*} [DecidableEq V]

/-- The entry of a list at a label, with a default value. -/
def pick (u : List V) (d : V) (n : ℕ) : V := u.getD n d

omit [DecidableEq V] in
/-- The entry of a list at a label below its length. -/
theorem pick_eq (u : List V) (d : V) {n : ℕ} (h : n < u.length) : pick u d n = u[n] :=
  List.getD_eq_getElem _ _ h

/-- A valid row of a table applies to blocks that are its labelled blocks carried along a list of
distinct indices. -/
theorem exists_replace_of_checkOK {u : List V} (hu : u.Nodup) {m p : ℕ} (hm : m ≤ u.length)
    (hp : p < m) {old₀ new₀ : List (Block ℕ)} (hold : ∀ b ∈ old₀, ∀ x ∈ b.vert, x < m)
    (hok : CheckOK m p old₀ new₀) (d : V) :
    (∀ b ∈ new₀.map (Block.map (pick u d)), b.Valid) ∧
      (∀ i j, blockSum (new₀.map (Block.map (pick u d))) i j =
        matrixMutation id (Matrix.of (blockSum (old₀.map (Block.map (pick u d)))))
          (pick u d p) i j) ∧
      slotSum (new₀.map (Block.map (pick u d))) (pick u d p) ≤ 2 ∧
      ∀ i, i ≠ pick u d p → slotSum (new₀.map (Block.map (pick u d))) i ≤
        slotSum (old₀.map (Block.map (pick u d))) i := by
  set φ := pick u d with hφ
  obtain ⟨hv, hs, he⟩ := hok
  have hinj : ∀ x < m, ∀ y < m, φ x = φ y → x = y := by
    intro x hx y hy h
    rw [hφ, pick_eq u d (by omega), pick_eq u d (by omega)] at h
    exact hu.getElem_inj_iff.1 h
  have hnv : ∀ b ∈ new₀, ∀ x ∈ b.vert, x < m := fun b hb => (hv b hb).2
  have key : ∀ {L : List (Block ℕ)}, (∀ b ∈ L, ∀ x ∈ b.vert, x < m) → ∀ i < m,
      ∀ b ∈ L, ∀ x ∈ b.vert, φ x = φ i → x = i :=
    fun hL i hi b hb x hx => hinj x (hL b hb x hx) i hi
  have outside : ∀ {L : List (Block ℕ)}, (∀ b ∈ L, ∀ x ∈ b.vert, x < m) → ∀ v,
      (∀ i < m, φ i ≠ v) → ∀ b ∈ L.map (Block.map φ), v ∉ b.vert := by
    intro L hL v hv b hb hvb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hvb
    exact hv x (hL b₀ hb₀ x hx) rfl
  refine ⟨fun b hb => ?_, fun i j => ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    exact (hv b₀ hb₀).1.map fun x hx y hy => hinj x (hnv b₀ hb₀ x hx) y (hnv b₀ hb₀ y hy)
  · have hsum : ∀ {L : List (Block ℕ)}, (∀ b ∈ L, ∀ x ∈ b.vert, x < m) → ∀ a < m, ∀ b < m,
        blockSum (L.map (Block.map φ)) (φ a) (φ b) = blockSum L a b :=
      fun hL a ha b hb => blockSum_map _ (key hL a ha) (key hL b hb)
    by_cases hi : ∃ a < m, φ a = i
    · by_cases hj : ∃ b < m, φ b = j
      · obtain ⟨a, ha, rfl⟩ := hi
        obtain ⟨b, hb, rfl⟩ := hj
        rw [hsum hnv a ha b hb, he a ha b hb]
        by_cases hk : a = p ∨ b = p
        · rw [matrixMutation_of_eq id _ p a b hk, matrixMutation_of_eq id _ (φ p) (φ a) (φ b)
            (hk.imp (congrArg φ) (congrArg φ))]
          simp [hsum hold a ha b hb]
        · rw [not_or] at hk
          rw [matrixMutation_of_ne id _ p a b hk.1 hk.2,
            matrixMutation_of_ne id _ (φ p) (φ a) (φ b) (fun h => hk.1 (hinj a ha p hp h))
              (fun h => hk.2 (hinj b hb p hp h))]
          simp [hsum hold a ha b hb, hsum hold a ha p hp, hsum hold p hp b hb]
      · push Not at hj
        rw [blockSum_eq_zero_right (outside hnv j hj)]
        simp [matrixMutation, blockSum_eq_zero_right (outside hold j hj)]
    · push Not at hi
      rw [blockSum_eq_zero_left (outside hnv i hi)]
      simp [matrixMutation, blockSum_eq_zero_left (outside hold i hi)]
  · rw [slotSum_map _ (key hnv p hp)]
    simpa using hs p hp
  · by_cases h : ∃ a < m, φ a = i
    · obtain ⟨a, ha, rfl⟩ := h
      rw [slotSum_map _ (key hnv a ha), slotSum_map _ (key hold a ha)]
      have := hs a ha
      rwa [if_neg (fun h => hi (congrArg φ h))] at this
    · push Not at h
      rw [slotSum_eq_zero (outside hnv i h)]
      exact Nat.zero_le _

/-- Every way of continuing a list of distinct indices by the vertices of a second block occurs
among the completions. -/
theorem exists_mem_completions {o₁ o₂ : ℕ} (d : V) :
    ∀ (l : List V) (pos : ℕ) (u : List V), u.Nodup → l.Nodup →
      (∀ q x, l[q]? = some x → x ∈ u → x ∈ u.take o₁ ∧ pos + q < o₂) →
      ∃ idx ∈ completions o₁ o₂ l.length pos u.length, ∃ u' : List V,
        u'.Nodup ∧ u <+: u' ∧ (∀ n ∈ idx, n < u'.length) ∧ idx.map (pick u' d) = l
  | [], _, u, hu, _, _ => ⟨[], by simp [completions], u, hu, List.prefix_rfl, by simp, rfl⟩
  | x :: l, pos, u, hu, hl, h => by
    rw [List.nodup_cons] at hl
    by_cases hx : x ∈ u
    · obtain ⟨hx1, hpos⟩ := h 0 x (by simp) hx
      obtain ⟨idx, hidx, u', hu', hpre, hlt, hmap⟩ :=
        exists_mem_completions (o₁ := o₁) (o₂ := o₂) d l (pos + 1) u hu hl.2 fun q y hy hyu => by
          have := h (q + 1) y (by simpa using hy) hyu
          exact ⟨this.1, by omega⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx1
      rw [List.length_take] at ha
      refine ⟨a :: idx, ?_, u', hu', hpre, ?_, ?_⟩
      · simp only [List.length_cons, completions, List.mem_append, List.mem_map]
        left
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨a, List.mem_range.2 (by omega), List.mem_map.2 ⟨idx, hidx, rfl⟩⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by have := hpre.length_le; omega, hlt⟩
      · rw [List.map_cons, hmap, pick_eq _ _ (by have := hpre.length_le; omega),
          List.getElem_take, hpre.getElem (by omega)]
    · obtain ⟨idx, hidx, u', hu', hpre, hlt, hmap⟩ :=
        exists_mem_completions (o₁ := o₁) (o₂ := o₂) d l (pos + 1) (u ++ [x])
          (hu.append (List.nodup_singleton x) (by simpa using hx)) hl.2 fun q y hy hyu => by
          have hyx : y ≠ x := fun e => hl.1 (e ▸ List.mem_of_getElem? hy)
          simp only [List.mem_append, List.mem_singleton, hyx, or_false] at hyu
          have := h (q + 1) y (by simpa using hy) hyu
          exact ⟨((List.prefix_append u [x]).take o₁).subset this.1, by omega⟩
      have hlen : u.length < u'.length := by
        have := hpre.length_le
        simp at this
        omega
      refine ⟨u.length :: idx, ?_, u', hu', (List.prefix_append u [x]).trans hpre, ?_, ?_⟩
      · simp only [List.length_cons, completions, List.mem_append, List.mem_map]
        exact Or.inr ⟨idx, by simpa using hidx, rfl⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hlen, hlt⟩
      · rw [List.map_cons, hmap, pick_eq _ _ hlen,
          ← hpre.getElem (i := u.length) (by simp)]
        simp

/-- The labels of a list are below its bound, and the bound is the least such number. -/
theorem labelBound_spec (l : List ℕ) : ∀ c, c ≤ labelBound c l ∧ (∀ x ∈ l, x < labelBound c l) ∧
    ∀ N, c ≤ N → (∀ x ∈ l, x < N) → labelBound c l ≤ N := by
  induction l with
  | nil => exact fun c => ⟨le_rfl, by simp, fun N h _ => h⟩
  | cons a l ih =>
    intro c
    obtain ⟨h1, h2, h3⟩ := ih (max c (a + 1))
    simp only [labelBound, List.foldl_cons] at h1 h2 h3 ⊢
    refine ⟨by omega, ?_, fun N hN h => h3 N ?_ fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, h2⟩
    · have := h a (List.mem_cons_self ..)
      omega

omit [DecidableEq V] in
/-- A lone block carried from its own labels is the block. -/
theorem singleBlock_map {b : Block V} (hb : b.Valid) (u : List V) (hu : b.vert <+: u) (d : V) :
    (singleBlock b.kind).map (pick u d) = b := by
  obtain ⟨t, l⟩ := b
  simp only [singleBlock, Block.map, Block.mk.injEq, true_and]
  refine List.ext_getElem (by simpa using hb.1.symm) fun n h1 h2 => ?_
  have h2' : n < l.length := h2
  have hlen := hu.length_le
  simp only [List.getElem_map, List.getElem_range]
  rw [pick_eq _ _ (by simp at hlen; omega), hu.getElem h2']

/-- The replacement of the only block at an index by the row of the table. -/
theorem IsDecomposition.mutate_single {L rest : List (Block V)} {A : Matrix V V ℤ}
    (hL : IsDecomposition L A) {b : Block V} (hperm : L.Perm (b :: rest)) {p : ℕ}
    (hp : p < b.vert.length) (hrest : ∀ c ∈ rest, b.vert[p] ∉ c.vert)
    {new₀ : List (BlockType × List ℕ)} (hnew : (singleTable b.kind).lookup p = some new₀) :
    IsDecomposition
      ((labelBlocks new₀).map (Block.map (pick b.vert b.vert[p])) ++ rest)
      (matrixMutation id A b.vert[p]) := by
  have hbv := hL.valid b (hperm.symm.subset (List.mem_cons_self ..))
  have hpc : p < b.kind.card := hbv.1 ▸ hp
  have hok : CheckOK b.kind.card p [singleBlock b.kind] (labelBlocks new₀) := by
    have h := singleOK_eq_true b.kind
    simp only [singleOK, List.all_eq_true, List.mem_range] at h
    have := h p hpc
    rw [hnew] at this
    exact of_decide_eq_true this
  obtain ⟨h1, h2, h3, h4⟩ := exists_replace_of_checkOK hbv.2 hbv.1.ge hpc
    (by simp [singleBlock]) hok b.vert[p]
  simp only [List.map_cons, List.map_nil, singleBlock_map hbv b.vert List.prefix_rfl,
    pick_eq _ _ hp] at h2 h3 h4
  exact hL.mutate_replace (old := [b]) (by simpa using hperm) hrest h1 h2 h3 h4

/-- **Mutations keep block decomposability.** -/
theorem Decomposable.mutate {A : Matrix V V ℤ} (h : Decomposable A) (k : V) :
    Decomposable (matrixMutation id A k) := by
  obtain ⟨L, hL⟩ := h
  set F := L.filter (fun b => decide (k ∈ b.vert)) with hF
  set rest := L.filter (fun b => !decide (k ∈ b.vert))
  have hperm : L.Perm (F ++ rest) := (List.filter_append_perm _ L).symm
  have hrest : ∀ b ∈ rest, k ∉ b.vert := fun b hb => by
    simpa using (List.mem_filter.1 hb).2
  have hlen : F.length ≤ 2 := (length_filter_le_slotSum L k).trans (hL.slots_le k)
  have hmem : ∀ b ∈ F, k ∈ b.vert := fun b hb => by simpa using (List.mem_filter.1 hb).2
  match F, hperm, hlen, hmem with
  | [], hperm, _, _ =>
    refine ⟨_, hL.mutate_replace (old := []) (new := []) hperm hrest (by simp) (fun i j => ?_)
      (by simp [slotSum]) fun _ _ => le_rfl⟩
    simp [blockSum, matrixMutation]
  | [b], hperm, _, hmem =>
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (hmem b (by simp))
    have hbv := hL.valid b (hperm.symm.subset (by simp))
    have h := singleOK_eq_true b.kind
    simp only [singleOK, List.all_eq_true, List.mem_range] at h
    have := h p (hbv.1 ▸ hp)
    cases hnew : (singleTable b.kind).lookup p with
    | none => simp [hnew] at this
    | some new₀ => exact ⟨_, hL.mutate_single (by simpa using hperm) hp hrest hnew⟩
  | [b, c], hperm, _, hmem =>
    have hbv := hL.valid b (hperm.symm.subset (by simp))
    have hcv := hL.valid c (hperm.symm.subset (by simp))
    have hsl : ∀ x, b.slots x + c.slots x ≤ 2 := fun x => by
      have := hL.slots_le x
      rw [slotSum_perm hperm, slotSum_append] at this
      simp [slotSum] at this
      omega
    have hout : ∀ x ∈ b.vert, x ∈ c.vert →
        x ∈ b.vert.take b.kind.numOutlets ∧ x ∈ c.vert.take c.kind.numOutlets := fun x hb hc => by
      have := hsl x
      have := b.slots_pos hb
      have := c.slots_pos hc
      exact ⟨b.mem_take_of_slots_le_one hb (by omega), c.mem_take_of_slots_le_one hc (by omega)⟩
    obtain ⟨l, hl, u, hu, hpre, hlt, hmap⟩ := exists_mem_completions (o₁ := b.kind.numOutlets)
      (o₂ := c.kind.numOutlets) k c.vert 0 b.vert hbv.2 hcv.2 fun q x hq hx => by
        refine ⟨(hout x hx (List.mem_of_getElem? hq)).1, ?_⟩
        obtain ⟨q', hq', hq''⟩ :=
          List.getElem_of_mem (hout x hx (List.mem_of_getElem? hq)).2
        rw [List.getElem_take] at hq''
        obtain ⟨hq0, hqe⟩ := List.getElem?_eq_some_iff.1 hq
        rw [List.length_take] at hq'
        have := hcv.2.getElem_inj_iff.1 (hq''.trans hqe.symm)
        omega
    obtain ⟨p, hp, hpk⟩ :=
      List.getElem_of_mem (hout k (hmem b (by simp)) (hmem c (by simp))).1
    rw [List.getElem_take] at hpk
    rw [List.length_take] at hp
    have hpu : p < u.length := by have := hpre.length_le; omega
    have hφp : pick u k p = k := by
      rw [pick_eq _ _ hpu, ← hpre.getElem (i := p) (by omega), hpk]
    have hlmeet : l ∈ meetings b.kind p c.kind := by
      refine List.mem_filter.2 ⟨by rw [← hbv.1, ← hcv.1]; exact hl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨List.Nodup.of_map _ (hmap.symm ▸ hcv.2), ?_⟩
      obtain ⟨n, hn, hnk⟩ := List.mem_map.1 (hmap.symm ▸ hmem c (by simp))
      rw [pick_eq _ _ (hlt n hn)] at hnk
      rw [pick_eq _ _ hpu] at hφp
      rwa [← hu.getElem_inj_iff.1 (hnk.trans hφp.symm)]
    have h := pairOK_eq_true b.kind
    simp only [pairOK, List.all_eq_true, List.mem_range] at h
    have := h p (by omega) c.kind (mem_allKinds _) l hlmeet
    cases hnew : (pairTable b.kind).lookup (p, c.kind, l) with
    | none => simp [hnew] at this
    | some new₀ =>
      rw [hnew] at this
      obtain ⟨hb1, hb2, hb3⟩ := labelBound_spec l b.kind.card
      have hbl : b.kind.card ≤ u.length := hbv.1 ▸ hpre.length_le
      obtain ⟨h1, h2, h3, h4⟩ := exists_replace_of_checkOK hu (hb3 _ hbl hlt)
        (show p < labelBound b.kind.card l by have := hbv.1; omega)
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            singleBlock, List.mem_range]
          exact ⟨fun x hx => by omega, hb2⟩)
        (of_decide_eq_true this) k
      have hc : (⟨c.kind, l⟩ : Block ℕ).map (pick u k) = c := by
        simp [Block.map, hmap]
      simp only [List.map_cons, List.map_nil, singleBlock_map hbv u hpre, hc, hφp] at h2 h3 h4
      exact ⟨_, hL.mutate_replace hperm hrest h1 h2 h3 h4⟩
  | _ :: _ :: _ :: _, _, hlen, _ => simp at hlen

/-- Decomposability passes along reachability. -/
theorem Decomposable.of_reach {A B : Matrix V V ℤ} (h : Decomposable A) (hAB : Reach A B) :
    Decomposable B := by
  induction hAB with
  | refl => exact h
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    exact ih.mutate k

/-- The contribution of a block at two indices is at most its use of the first. -/
theorem Block.abs_entry_le_slots (b : Block V) (hb : b.Valid) (i j : V) :
    |b.entry i j| ≤ b.slots i := by
  by_cases hi : i ∈ b.vert
  · by_cases hj : j ∈ b.vert
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hj
      have h1 : 1 ≤ b.slots b.vert[a] := b.slots_pos hi
      set φ : ℕ → V := pick b.vert b.vert[a] with hφ
      have hmap := singleBlock_map hb b.vert List.prefix_rfl b.vert[a]
      have key : ∀ n, (hn : n < b.vert.length) →
          ∀ x ∈ (singleBlock b.kind).vert, φ x = φ n → x = n := by
        intro n hn x hx h
        simp only [singleBlock, List.mem_range] at hx
        rw [hφ, pick_eq _ _ (hb.1 ▸ hx), pick_eq _ _ hn] at h
        exact hb.2.getElem_inj_iff.1 h
      have he : b.entry b.vert[a] b.vert[c] = (singleBlock b.kind).entry a c := by
        have := (singleBlock b.kind).entry_map (key a ha) (key c hc)
        simpa [φ, hmap, pick_eq _ _ ha, pick_eq _ _ hc] using this
      have hsmall : ∀ t : BlockType, ∀ a < t.card, ∀ c < t.card,
          |(singleBlock t).entry a c| ≤ 1 := by
        intro t
        cases t <;> decide +kernel
      rw [he]
      exact (hsmall _ a (hb.1 ▸ ha) c (hb.1 ▸ hc)).trans (by exact_mod_cast h1)
    · simp [b.entry_eq_zero_right hj]
  · simp [b.entry_eq_zero_left hi]

/-- A decomposable matrix has entries of absolute value at most two. -/
theorem Decomposable.abs_le_two {A : Matrix V V ℤ} (h : Decomposable A) (i j : V) :
    |A i j| ≤ 2 := by
  obtain ⟨L, hL⟩ := h
  have key : ∀ M : List (Block V), (∀ b ∈ M, b.Valid) → |blockSum M i j| ≤ slotSum M i := by
    intro M hM
    induction M with
    | nil => simp [blockSum, slotSum]
    | cons b M ih =>
      have h1 := b.abs_entry_le_slots (hM b (by simp)) i j
      have h2 := ih fun c hc => hM c (by simp [hc])
      simp only [blockSum, slotSum, List.map_cons, List.sum_cons] at h2 ⊢
      push_cast at h2 ⊢
      exact (abs_add_le _ _).trans (by linarith)
  rw [hL.sum_eq]
  exact (key L hL.valid).trans (by exact_mod_cast hL.slots_le i)

/-- **The class of a decomposable matrix is bounded by two.** -/
theorem Decomposable.boundedTwo {A : Matrix V V ℤ} (h : Decomposable A) : BoundedTwo A :=
  fun _ hB => (h.of_reach hB).abs_le_two

/-- **Every decomposable matrix reaches a decomposition into arrows and oriented triangles.** -/
theorem Decomposable.exists_reach_simplyDecomposable {A : Matrix V V ℤ} (h : Decomposable A) :
    ∃ B, Reach A B ∧ SimplyDecomposable B := by
  obtain ⟨L, hL⟩ := h
  generalize hn : (L.map fun b => kindWeight b.kind).sum = n
  induction n using Nat.strong_induction_on generalizing A L with
  | _ n ih =>
    by_cases hall : ∀ b ∈ L, b.IsSimple
    · exact ⟨A, Reach.refl A, L, hL, hall⟩
    push Not at hall
    obtain ⟨b, hb, hns⟩ := hall
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    have hperm : (s ++ b :: t).Perm (b :: (s ++ t)) := List.perm_middle
    have hbv := hL.valid b hb
    have h := dropOK_eq_true b.kind
    have hw : kindWeight b.kind ≠ 0 := by
      intro h0
      apply hns
      obtain ⟨t', l'⟩ := b
      cases t' <;> simp_all [kindWeight, Block.IsSimple]
    simp only [dropOK, hw, decide_false, Bool.false_or, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp, hpo, h⟩ := h
    cases hnew : (singleTable b.kind).lookup p with
    | none => simp [hnew] at h
    | some new₀ =>
      rw [hnew] at h
      have hlt := of_decide_eq_true h
      have hp' : p < b.vert.length := hbv.1 ▸ hp
      have hsl : b.slots b.vert[p] = 2 := by
        have hnot : b.vert[p] ∉ b.vert.take b.kind.numOutlets := by
          intro hm
          obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hm
          rw [List.getElem_take] at hqe
          rw [List.length_take] at hq
          have := hbv.2.getElem_inj_iff.1 hqe
          omega
        simp [Block.slots, hnot, List.getElem_mem]
      have hrest : ∀ c ∈ s ++ t, b.vert[p] ∉ c.vert := by
        intro c hc hm
        have h2 := hL.slots_le b.vert[p]
        rw [slotSum_perm hperm, slotSum, List.map_cons, List.sum_cons, hsl] at h2
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Block V => e.slots b.vert[p]) hc)
        have := c.slots_pos hm
        omega
      have hL' := hL.mutate_single hperm hp' hrest hnew
      have hdec : (((labelBlocks new₀).map (Block.map (pick b.vert b.vert[p])) ++
          (s ++ t)).map fun c => kindWeight c.kind).sum < n := by
        rw [← hn]
        simp only [labelBlocks, List.map_append, List.map_map, List.sum_append, List.map_cons,
          List.sum_cons, Function.comp_def, Block.map]
        omega
      obtain ⟨B, hB, hS⟩ := ih _ hdec _ hL' rfl
      exact ⟨B, (Reach.step A _).trans hB, hS⟩

end Cluster.Quiv
