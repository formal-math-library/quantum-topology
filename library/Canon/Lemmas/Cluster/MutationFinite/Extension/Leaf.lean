import Canon.Lemmas.Cluster.MutationFinite.Extension.State
import Mathlib.Data.List.GetD

/-!
# The three ways in which a window is excluded at once

A window is excluded when a fixed part of it is a matrix with an entry of absolute value three or
a copy of `E₆` or `X₆` in its class, when mutations inside it give a vertex of smaller weight, or
when its known part has blocks that complete every decomposition of the rest to one of the whole
matrix.
-/

namespace Cluster.Quiv

universe u

open ClusterAlgebra (BlockType)

/-- An exceptional type for a forbidden pattern: `E₆` for `true`, `X₆` for `false`. -/
def patternType : Bool → ExceptionalType
  | true => .E₆
  | false => .X₆

/-- The entry of a small matrix given by a packed table of arrows. -/
def partEntry (P a b : ℕ) : ℤ := (nibbleAt P a b : ℤ) - nibbleAt P b a

/-- No critical matrix has the packed matrix of size `m` as a principal submatrix. -/
def NoCriticalPart (m P : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (δ : ℕ) (A : Matrix V V ℤ) (v : V),
    Critical δ A v → ∀ e : Fin m ↪ V,
      (∀ a b : Fin m, A (e a) (e b) = partEntry P a b) → False

/-- The check that, after the mutations `ks`, the packed matrix has an entry of absolute value at
least three, or carries the pattern at `π`. -/
def badPartOK (m P : ℕ) (ks : List ℕ) : Option (Bool × List ℕ) → Bool
  | none =>
    ks.all (fun k => decide (k < m)) &&
      let M := mutateRowsList m (tabulate m (partEntry P)) ks
      (List.range m).any fun a => (List.range m).any fun b =>
        decide (3 ≤ (entryAt M a b).natAbs)
  | some (t, π) =>
    ks.all (fun k => decide (k < m)) && decide π.Nodup && π.all (fun a => decide (a < m)) &&
      decide (π.length = (patternType t).rank) &&
      let M := mutateRowsList m (tabulate m (partEntry P)) ks
      (List.range π.length).all fun a => (List.range π.length).all fun b =>
        decide (entryAt M (π.getD a 0) (π.getD b 0) = entryAt (repRows (patternType t)) a b)

/-- The check that the vertices packed in `sub` are distinct, pairwise fixed and carry the packed
matrix. -/
noncomputable def State.matchOK (S : State) (m P sub : ℕ) : Bool :=
  allBelow m fun a => forceNat (nibble sub a) fun sa =>
    Nat.blt sa S.size && allBelow a fun b => forceNat (nibble sub b) fun sb =>
      !Nat.beq sa sb && S.fixedPair sa sb &&
        Nat.beq (Nat.add (S.arrows sa sb) (nibbleAt P b a))
          (Nat.add (S.arrows sb sa) (nibbleAt P a b))

/-- The entries of a matrix on numbers after a mutation. -/
def mutateEntries (M : ℕ → ℕ → ℤ) (k : ℕ) (i j : ℕ) : ℤ :=
  if i = k ∨ j = k then -M i j
  else M i j + (absInt (M i k) * M k j + M i k * absInt (M k j)) / 2

/-- The check that mutations at saturated vertices of the window give a saturated vertex of
weight below `δ`. -/
noncomputable def State.smallOK (δ : ℕ) (S : State) (ks : List ℕ) (x : ℕ) : Bool :=
  Nat.ble δ S.rowWeight && ks.all (fun k => Nat.blt k S.size && Nat.beq (S.capAt k) 0) &&
    Nat.blt x S.size && Nat.beq (S.capAt x) 0 &&
    Nat.blt (sumBelow S.size fun j => ((ks.foldl mutateEntries S.entry) x j).natAbs) δ

/-- The check that the blocks add up to the recorded entries and leave every vertex enough room
for the unknown blocks. -/
noncomputable def State.glueOK (δ : ℕ) (S : State) (new : List (BlockType × List ℕ)) : Bool :=
  Nat.ble δ S.rowWeight &&
    (labelBlocks new).all (fun b => decide b.Valid && b.vert.all fun i => Nat.blt i S.size) &&
    allBelow S.size (fun i => Nat.ble (Nat.add (slotSum (labelBlocks new) i) (S.capAt i)) 2) &&
    allBelow S.size fun i => allBelow i fun j =>
      decide (blockSum (labelBlocks new) i j = S.entry i j)

variable {V : Type u} [Fintype V] [DecidableEq V] {δ : ℕ} {S : State} {A : Matrix V V ℤ} {v : V}
  {φ : ℕ → V} {L : List (Block V)}

/-- A packed matrix with a large entry or a pattern in its class is no part of a critical
matrix. -/
theorem noCriticalPart_of_badPartOK {m P : ℕ} {ks : List ℕ} {k : Option (Bool × List ℕ)}
    (hok : badPartOK m P ks k = true) : NoCriticalPart.{u} m P := by
  intro V _ _ δ A v hA e he
  have he' : A.submatrix e e = ofRows m (tabulate m (partEntry P)) := by
    ext a b
    rw [ofRows_apply, entryAt_tabulate _ a.isLt b.isLt]
    exact he a b
  cases k with
  | none =>
    simp only [badPartOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.mem_range] at hok
    obtain ⟨hks, a, ha, b, hb, hbig⟩ := hok
    have hr := reach_ofRows_mutateRowsList (tabulate m (partEntry P)) ks hks
    rw [← he'] at hr
    have := hA.bounded.submatrix e _ hr ⟨a, ha⟩ ⟨b, hb⟩
    rw [ofRows_apply, ← Int.natCast_natAbs] at this
    dsimp only at this
    omega
  | some p =>
    obtain ⟨t, π⟩ := p
    simp only [badPartOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range] at hok
    obtain ⟨⟨⟨⟨hks, hπn⟩, hπlt⟩, hπlen⟩, heq⟩ := hok
    have hlt : ∀ a : Fin (patternType t).rank, (a : ℕ) < π.length := fun a => by
      have := a.isLt; omega
    let f : Fin (patternType t).rank ↪ Fin m :=
      ⟨fun a => ⟨π[(a : ℕ)]'(hlt a), hπlt _ (List.getElem_mem _)⟩, fun a b hab =>
        Fin.ext (hπn.getElem_inj_iff.1 (congrArg Fin.val hab))⟩
    have hc : Contains A (rep (patternType t)) := by
      have hr := reach_ofRows_mutateRowsList (tabulate m (partEntry P)) ks hks
      rw [← he'] at hr
      refine Contains.of_submatrix e ⟨_, f, hr, ?_⟩
      ext a b
      have := heq a (hlt a) b (hlt b)
      rw [List.getD_eq_getElem π 0 (hlt a), List.getD_eq_getElem π 0 (hlt b)] at this
      exact this
    cases t
    exacts [hA.noX6 hc, hA.noE6 hc]

/-- A window with a part that no critical matrix has is excluded. -/
theorem excluded_of_matchOK {m P sub : ℕ} (hP : NoCriticalPart.{u} m P)
    (hok : S.matchOK m P sub = true) : Excluded.{u} δ S := by
  intro V _ _ A v φ L hA h
  simp only [State.matchOK, forceNat_eq, allBelow_iff, Bool.and_eq_true, blt_iff, natBeq_iff,
    Bool.not_eq_true', ← Bool.not_eq_true] at hok
  have hne : ∀ a b : Fin m, (b : ℕ) < a → nibble sub a ≠ nibble sub b := fun a b hab =>
    ((hok a a.isLt).2 b hab).1.1
  refine hP V δ A v hA ⟨fun a => φ (nibble sub a), fun a b hab => ?_⟩ fun a b => ?_
  · have := h.inj _ (hok a a.isLt).1 _ (hok b b.isLt).1 hab
    by_contra hne'
    rcases lt_or_gt_of_ne (fun e => hne' (Fin.ext e)) with hlt | hlt
    exacts [hne b a hlt this.symm, hne a b hlt this]
  · change A (φ (nibble sub a)) (φ (nibble sub b)) = partEntry P a b
    have key : ∀ a b : Fin m, (b : ℕ) < a →
        A (φ (nibble sub a)) (φ (nibble sub b)) = partEntry P a b := by
      intro a b hab
      obtain ⟨⟨-, hfix⟩, heq⟩ := (hok a a.isLt).2 b hab
      rw [h.entry_eq (hok a a.isLt).1 (hok b b.isLt).1 hfix]
      simp only [State.entry, partEntry, Nat.add_eq] at heq ⊢
      omega
    rcases lt_trichotomy (a : ℕ) b with hab | hab | hab
    · rw [hA.skew (φ (nibble sub b)) (φ (nibble sub a)), key b a hab]
      simp [partEntry]
    · rw [hab, hA.skew.diag]
      simp [partEntry]
    · exact key a b hab

/-- A window in which some mutations lower the weight is excluded. -/
theorem excluded_of_smallOK {ks : List ℕ} {x : ℕ} (hok : S.smallOK δ ks x = true) :
    Excluded.{u} δ S := by
  intro V _ _ A v φ L hA h
  simp only [State.smallOK, Bool.and_eq_true, blt_iff, ble_iff, natBeq_iff,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hd, hks⟩, hx⟩, hxc⟩, hlow⟩ := hok
  let Known : (ℕ → ℕ → ℤ) → Matrix V V ℤ → Prop := fun M B => ∀ i < S.size, S.capAt i = 0 →
    (∀ j < S.size, B (φ i) (φ j) = M i j ∧ B (φ j) (φ i) = M j i) ∧
      ∀ y, ¬ InWindow φ S.size y → B (φ i) y = 0 ∧ B y (φ i) = 0
  have base : Known S.entry A := by
    intro i hi hc
    refine ⟨fun j hj => ?_, fun y hy => ?_⟩
    · have hij := h.entry_eq hi hj (by simp [State.fixedPair, hc])
      exact ⟨hij, by rw [hA.skew (φ i) (φ j), hij, S.entry_swap i j]⟩
    · have : A (φ i) y = 0 := by
        rcases eq_or_ne i 0 with rfl | hi0
        · rw [h.zero]
          exact h.row_outside hA hd hy
        · have hy0 : y ≠ v := fun e => hy ⟨0, h.pos, h.zero.trans e.symm⟩
          have hiv : φ i ≠ v := fun e => hi0 (h.inj i hi 0 h.pos (e.trans h.zero.symm))
          rw [h.outer _ _ hiv hy0 fun hh => hy hh.2,
            blockSum_eq_zero_left (h.not_mem hi hc)]
      exact ⟨this, by rw [hA.skew (φ i) y, this, neg_zero]⟩
  have step : ∀ (M : ℕ → ℕ → ℤ) (B : Matrix V V ℤ) (k i j : ℕ), k < S.size → i < S.size →
      j < S.size → B (φ i) (φ j) = M i j → B (φ i) (φ k) = M i k → B (φ k) (φ j) = M k j →
      matrixMutation id B (φ k) (φ i) (φ j) = mutateEntries M k i j := by
    intro M B k i j hk hi hj h1 h2 h3
    have hinj : ∀ a < S.size, (φ a = φ k ↔ a = k) := fun a ha =>
      ⟨h.inj a ha k hk, congrArg φ⟩
    simp [mutateEntries, matrixMutation, absInt, h1, h2, h3, hinj i hi, hinj j hj]
  have key : ∀ (ks : List ℕ) (M : ℕ → ℕ → ℤ) (B : Matrix V V ℤ),
      (∀ k ∈ ks, k < S.size ∧ S.capAt k = 0) → Known M B →
        ∃ B', Reach B B' ∧ Known (ks.foldl mutateEntries M) B' := by
    intro ks
    induction ks with
    | nil => exact fun M B _ hB => ⟨B, Reach.refl B, hB⟩
    | cons k ks ih =>
      intro M B hk hB
      obtain ⟨hkn, hkc⟩ := hk k (by simp)
      obtain ⟨B', hr, hK⟩ := ih (mutateEntries M k) (matrixMutation id B (φ k))
        (fun l hl => hk l (by simp [hl])) fun i hi hc => by
          obtain ⟨hrow, hout⟩ := hB i hi hc
          obtain ⟨krow, kout⟩ := hB k hkn hkc
          refine ⟨fun j hj => ⟨step M B k i j hkn hi hj (hrow j hj).1 (hrow k hkn).1
            (krow j hj).1, step M B k j i hkn hj hi (hrow j hj).2 (krow j hj).2
            (hrow k hkn).2⟩, fun y hy => ⟨?_, ?_⟩⟩
          · simp [matrixMutation, (hout y hy).1, (kout y hy).1]
          · simp [matrixMutation, (hout y hy).2, (kout y hy).2]
      exact ⟨B', (Reach.step B (φ k)).trans hr, hK⟩
  obtain ⟨B, hB, hK⟩ := key ks _ A hks base
  obtain ⟨hrow, hout⟩ := hK x hx hxc
  have hw : weight B (φ x) =
      sumBelow S.size fun j => ((ks.foldl mutateEntries S.entry) x j).natAbs := by
    rw [weight, ← Finset.sum_subset (Finset.subset_univ ((Finset.range S.size).image φ))
      fun y _ hy => by
        rw [(hout y (by simpa [InWindow] using hy)).1, Int.natAbs_zero]]
    rw [Finset.sum_image fun i hi j hj e =>
      h.inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e, sumBelow_eq]
    exact Finset.sum_congr rfl fun j hj => by rw [(hrow j (Finset.mem_range.1 hj)).1]
  have := hA.least B hB (φ x)
  omega

/-- A window that its own blocks complete to a decomposition is excluded. -/
theorem excluded_of_glueOK {new : List (BlockType × List ℕ)} (hok : S.glueOK δ new = true) :
    Excluded.{u} δ S := by
  intro V _ _ A v φ L hA h
  simp only [State.glueOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    allBelow_iff, blt_iff, ble_iff, Nat.add_eq] at hok
  obtain ⟨⟨⟨hd, hv⟩, hslots⟩, hsum⟩ := hok
  set N := labelBlocks new with hN
  have hkey : ∀ i < S.size, ∀ b ∈ N, ∀ x ∈ b.vert, φ x = φ i → x = i :=
    fun i hi b hb x hx e => h.inj x ((hv b hb).2 x hx) i hi e
  have hout : ∀ y, ¬ InWindow φ S.size y → ∀ b ∈ N.map (Block.map φ), y ∉ b.vert := by
    intro y hy b hb hyb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hyb
    exact hy ⟨x, (hv b₀ hb₀).2 x hx, rfl⟩
  refine hA.notDecomposable ⟨N.map (Block.map φ) ++ L, fun b hb => ?_, fun x => ?_, fun x y => ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      exact (hv b₀ hb₀).1.map fun a ha c hc e =>
        h.inj a ((hv b₀ hb₀).2 a ha) c ((hv b₀ hb₀).2 c hc) e
    · exact h.valid b hb
  · rw [slotSum_append]
    by_cases hx : InWindow φ S.size x
    · obtain ⟨i, hi, rfl⟩ := hx
      rw [slotSum_map _ (hkey i hi)]
      have := hslots i hi
      have := h.slots_window i hi
      omega
    · rw [slotSum_eq_zero (hout x hx)]
      simpa using h.slots_le x
  · rw [blockSum_append]
    by_cases hxy : InWindow φ S.size x ∧ InWindow φ S.size y
    · obtain ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩ := hxy
      rw [blockSum_map _ (hkey i hi) (hkey j hj), h.inner i hi j hj, add_left_inj]
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [blockSum_swap N j i, hsum j hj i hij, S.entry_swap i j, neg_neg]
      · have h1 := blockSum_swap N i i
        have h2 := S.entry_swap i i
        omega
      · exact (hsum i hi j hij).symm
    · have hz : blockSum (N.map (Block.map φ)) x y = 0 := by
        by_cases hx : InWindow φ S.size x
        · exact blockSum_eq_zero_right (hout y fun hy => hxy ⟨hx, hy⟩) _
        · exact blockSum_eq_zero_left (hout x hx) _
      rw [hz, zero_add]
      have hv0 : InWindow φ S.size v := ⟨0, h.pos, h.zero⟩
      by_cases hx : x = v
      · subst hx
        rw [h.row_outside hA hd fun hy => hxy ⟨hv0, hy⟩, blockSum_eq_zero_left h.avoid]
      · by_cases hy : y = v
        · subst hy
          rw [hA.skew y x, h.row_outside hA hd fun hx' => hxy ⟨hx', hv0⟩,
            blockSum_eq_zero_right h.avoid, neg_zero]
        · exact h.outer x y hx hy hxy

end Cluster.Quiv
