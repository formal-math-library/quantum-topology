import Canon.Lemmas.Cluster.MutationFinite.BlockMutation
import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.One
import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.Two
import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.Three
import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.Four
import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.Five
import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.Six

/-!
# Classes bounded by two without `E₆` and `X₆` are decomposable

A smallest matrix without a decomposition would have a decomposition off every vertex in every
matrix of its class. A vertex of least weight has weight at most six, since off some vertex the
class reaches arrows and oriented triangles. Choosing the blocks off such a vertex as simple as
possible gives a matrix that fits the starting window of the search, and the certificates exclude
that window for each of the seven weights.

Route: the reduction to minimal matrices without a decomposition follows Felikson, Shapiro and
Tumarkin; the case analysis of the neighbourhood of a vertex of least weight is a certificate of
our own, replayed by the kernel.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

universe u

variable {V : Type u} [DecidableEq V]

/-- The blocks avoid `v` and decompose the matrix away from `v`. -/
structure IsDecompositionOff (L : List (Block V)) (A : Matrix V V ℤ) (v : V) : Prop where
  valid : ∀ b ∈ L, b.Valid
  avoid : ∀ b ∈ L, v ∉ b.vert
  slots_le : ∀ x, slotSum L x ≤ 2
  sum_eq : ∀ i j, i ≠ v → j ≠ v → A i j = blockSum L i j

namespace IsDecompositionOff

variable {L : List (Block V)} {A : Matrix V V ℤ} {v : V}

/-- The blocks decompose the matrix of their own sums. -/
theorem isDecomposition (h : IsDecompositionOff L A v) :
    IsDecomposition L (Matrix.of (blockSum L)) :=
  ⟨h.valid, h.slots_le, fun _ _ => rfl⟩

/-- Blocks on the other indices give blocks that avoid `v`. -/
theorem of_subtype {L₀ : List (Block {x // x ≠ v})}
    (h : IsDecomposition L₀ (A.submatrix Subtype.val Subtype.val)) :
    IsDecompositionOff (L₀.map (Block.map Subtype.val)) A v := by
  have key : ∀ i : {x // x ≠ v}, ∀ b ∈ L₀, ∀ x ∈ b.vert, x.1 = i.1 → x = i :=
    fun i _ _ x _ e => Subtype.ext e
  have avoid : ∀ b ∈ L₀.map (Block.map Subtype.val), v ∉ b.vert := by
    intro b hb hv
    obtain ⟨b₀, -, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hv
    exact x.2 hx
  refine ⟨fun b hb => ?_, avoid, fun x => ?_, fun i j hi hj => ?_⟩
  · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    exact (h.valid b₀ hb₀).map fun x _ y _ e => Subtype.ext e
  · by_cases hx : x = v
    · rw [hx, slotSum_eq_zero avoid]
      exact Nat.zero_le _
    · rw [slotSum_map L₀ (f := Subtype.val) (key ⟨x, hx⟩)]
      exact h.slots_le _
  · have := h.sum_eq ⟨i, hi⟩ ⟨j, hj⟩
    rwa [← blockSum_map L₀ (f := Subtype.val) (key _) (key _)] at this

end IsDecompositionOff

/-- A mutation at a dead end has a replacement simpler than the block. -/
theorem kindWeight_singleTable_lt (t : BlockType) :
    ∀ p < t.card, t.numOutlets ≤ p → (((singleTable t).lookup p).any fun new =>
      decide ((new.map fun b => kindWeight b.1).sum < kindWeight t)) = true := by
  cases t <;> decide +kernel

/-- A mutation at a dead end that is not adjacent to `v` keeps the row of `v` and simplifies the
blocks away from `v`. -/
theorem IsDecompositionOff.exists_simpler {L : List (Block V)} {A : Matrix V V ℤ} {v : V}
    (h : IsDecompositionOff L A v) {b : Block V} (hb : b ∈ L) {x : V}
    (hx : b.slots x = 2) (hv : A v x = 0) :
    (∀ y, (matrixMutation id A x v y).natAbs = (A v y).natAbs) ∧
      ∃ L', IsDecompositionOff L' (matrixMutation id A x) v ∧
        (L'.map fun c => kindWeight c.kind).sum < (L.map fun c => kindWeight c.kind).sum := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
  have hperm : (s ++ b :: t).Perm (b :: (s ++ t)) := List.perm_middle
  have hbv := h.valid b hb
  have hxb : x ∈ b.vert := by
    by_contra hxb
    simp [b.slots_eq_zero hxb] at hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hxb
  have hvp : b.vert[p] ≠ v := fun e => h.avoid b hb (e ▸ List.getElem_mem hp)
  have hout : b.kind.numOutlets ≤ p := by
    by_contra hlt
    have hm : b.vert[p] ∈ b.vert.take b.kind.numOutlets :=
      List.mem_take_iff_getElem.2 ⟨p, by omega, rfl⟩
    simp [Block.slots, hm] at hx
  have hrest : ∀ c ∈ s ++ t, b.vert[p] ∉ c.vert := by
    intro c hc hm
    have h2 := h.slots_le b.vert[p]
    rw [slotSum_perm hperm, slotSum, List.map_cons, List.sum_cons, hx] at h2
    have := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun e : Block V => e.slots b.vert[p]) hc)
    have := c.slots_pos hm
    omega
  obtain ⟨new₀, hnew, hlt⟩ :=
    Option.any_eq_true _ _ |>.1 (kindWeight_singleTable_lt b.kind p (hbv.1 ▸ hp) hout)
  have hlt := of_decide_eq_true hlt
  have hdec := h.isDecomposition.mutate_single hperm hp hrest hnew
  refine ⟨fun y => ?_, _, ⟨hdec.valid, fun c hc => ?_, hdec.slots_le, fun i j hi hj => ?_⟩, ?_⟩
  · by_cases hy : y = b.vert[p]
    · rw [matrixMutation_of_eq id A _ v y (Or.inr hy), Int.natAbs_neg]
    · rw [matrixMutation_of_ne id A _ v y hvp.symm hy]
      simp [hv]
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
      intro hvc
      obtain ⟨n, -, hn⟩ := List.mem_map.1 hvc
      by_cases hn' : n < b.vert.length
      · rw [pick_eq _ _ hn'] at hn
        exact h.avoid b hb (hn ▸ List.getElem_mem hn')
      · rw [pick, List.getD_eq_default _ _ (Nat.le_of_not_lt hn')] at hn
        exact hvp hn
    · exact h.avoid c (hperm.symm.subset (List.mem_cons_of_mem _ hc))
  · rw [← hdec.sum_eq]
    by_cases hij : i = b.vert[p] ∨ j = b.vert[p]
    · rw [matrixMutation_of_eq id A _ i j hij, matrixMutation_of_eq id _ _ i j hij,
        Matrix.of_apply, h.sum_eq i j hi hj]
    · rw [not_or] at hij
      rw [matrixMutation_of_ne id A _ i j hij.1 hij.2,
        matrixMutation_of_ne id _ _ i j hij.1 hij.2]
      simp only [id, Matrix.of_apply, h.sum_eq i j hi hj, h.sum_eq i _ hi hvp,
        h.sum_eq _ j hvp hj]
  · simp only [labelBlocks, List.map_append, List.map_map, List.sum_append, List.map_cons,
      List.sum_cons, Function.comp_def, Block.map] at hlt ⊢
    omega

variable [Fintype V]

/-- An arrow or an oriented triangle puts on a vertex at most twice what it uses of it. -/
theorem Block.sum_natAbs_entry_le (b : Block V) (hb : b.Valid) (hs : b.IsSimple) (x : V) :
    ∑ y, (b.entry x y).natAbs ≤ 2 * b.slots x := by
  by_cases hx : x ∈ b.vert
  · have hdiag : b.entry x x = 0 := by
      have := b.entry_swap x x
      omega
    have hle : ∀ y, (b.entry x y).natAbs ≤ b.slots x := fun y => by
      have h1 := b.abs_entry_le_slots hb x y
      rw [← Int.natCast_natAbs] at h1
      exact_mod_cast h1
    have hcard : (b.vert.toFinset.erase x).card ≤ 2 := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hx), List.toFinset_card_of_nodup hb.2, hb.1]
      rcases hs with h | h <;> rw [h] <;> decide
    rw [← Finset.sum_subset (Finset.subset_univ (b.vert.toFinset.erase x)) fun y _ hy => ?_]
    · refine (Finset.sum_le_sum fun y _ => hle y).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
    · by_cases hyx : y = x
      · simp [hyx, hdiag]
      · rw [b.entry_eq_zero_right (j := y) (fun h => hy (by simp [hyx, h])) x, Int.natAbs_zero]
  · simp [b.entry_eq_zero_left hx]

/-- Arrows and oriented triangles give every vertex weight at most twice its use. -/
theorem sum_natAbs_blockSum_le {L : List (Block V)} (hv : ∀ b ∈ L, b.Valid)
    (hs : ∀ b ∈ L, b.IsSimple) (x : V) :
    ∑ y, (blockSum L x y).natAbs ≤ 2 * slotSum L x := by
  induction L with
  | nil => simp [blockSum, slotSum]
  | cons b L ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hv hs
    have h1 := b.sum_natAbs_entry_le hv.1 hs.1 x
    have h2 := ih hv.2 hs.2
    simp only [blockSum, slotSum, List.map_cons, List.sum_cons] at h2 ⊢
    refine (Finset.sum_le_sum fun y _ => Int.natAbs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    omega

/-- When a matrix of bounded class is decomposable away from a vertex, a matrix of its class has
a vertex of weight at most six. -/
theorem exists_reach_weight_le {A : Matrix V V ℤ} (hA : Skew A) (hb : BoundedTwo A) (v : V)
    (h : Decomposable (A.submatrix (Subtype.val : {x // x ≠ v} → V) Subtype.val)) :
    ∃ B x, Reach A B ∧ weight B x ≤ 6 := by
  by_cases hne : ∃ x, x ≠ v
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨C, hC, L₀, hL₀, hsimple⟩ := h.exists_reach_simplyDecomposable
    obtain ⟨B, hB, rfl⟩ := hC.lift (Function.Embedding.subtype (· ≠ v))
    have hL := IsDecompositionOff.of_subtype (A := B) (v := v) hL₀
    refine ⟨B, x, hB, ?_⟩
    have h2 := sum_natAbs_blockSum_le hL.valid (fun b hb => by
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      exact hsimple b₀ hb₀) x
    have h3 := hL.slots_le x
    have h4 : (B x v).natAbs ≤ 2 := by
      have := hb B hB x v
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    rw [weight, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h2
    have h5 : ∀ y ∈ Finset.univ.erase v, (B x y).natAbs = (blockSum _ x y).natAbs :=
      fun y hy => congrArg Int.natAbs (hL.sum_eq x y hx (Finset.mem_erase.1 hy).1)
    rw [Finset.sum_congr rfl h5]
    omega
  · push Not at hne
    refine ⟨A, v, Reach.refl A, ?_⟩
    rw [weight, Finset.sum_eq_zero fun y _ => by rw [hne y, hA.diag]; rfl]
    exact Nat.zero_le _

/-- No critical matrix fits the starting window, whatever the weight up to six. -/
theorem excluded_start_of_le_six {δ : ℕ} (h : δ ≤ 6) : Excluded.{u} δ State.start := by
  interval_cases δ
  · exact excluded_of_glueOK (new := []) (by decide +kernel)
  · exact Certificate.excluded_start1
  · exact Certificate.excluded_start2
  · exact Certificate.excluded_start3
  · exact Certificate.excluded_start4
  · exact Certificate.excluded_start5
  · exact Certificate.excluded_start6

/-- The induction step: no matrix without decomposition has all its maximal proper principal
submatrices in its class decomposable. -/
theorem decomposable_of_forall_submatrix [Nonempty V] {A : Matrix V V ℤ} (hs : Skew A)
    (hb : BoundedTwo A) (h6 : ¬ Contains A (rep .E₆)) (hX : ¬ Contains A (rep .X₆))
    (hsub : ∀ B, Reach A B → ∀ v : V,
      Decomposable (B.submatrix (Subtype.val : {x // x ≠ v} → V) Subtype.val)) :
    Decomposable A := by
  classical
  by_contra hnd
  have hweight : ∃ n, ∃ B x, Reach A B ∧ weight B x = n :=
    ⟨_, A, Classical.arbitrary V, Reach.refl A, rfl⟩
  obtain ⟨B₁, x₁, hB₁, hw₁⟩ :=
    exists_reach_weight_le hs hb (Classical.arbitrary V) (hsub A (Reach.refl A) _)
  set δ := Nat.find hweight with hδ
  have hδ6 : δ ≤ 6 := (Nat.find_min' hweight ⟨B₁, x₁, hB₁, rfl⟩).trans hw₁
  have hmin : ∃ n, ∃ B v L, Reach A B ∧ weight B v = δ ∧ IsDecompositionOff L B v ∧
      (L.map fun c => kindWeight c.kind).sum = n := by
    obtain ⟨B, x, hB, hw⟩ := Nat.find_spec hweight
    obtain ⟨L₀, hL₀⟩ := hsub B hB x
    exact ⟨_, B, x, _, hB, hw, .of_subtype hL₀, rfl⟩
  obtain ⟨B, v, L, hB, hw, hL, hn⟩ := Nat.find_spec hmin
  have hsB := hs.of_reach hB
  have hdead : ∀ b ∈ L, ∀ x, b.slots x = 2 → B v x ≠ 0 := by
    intro b hbL x hx hvx
    obtain ⟨hrow, L', hL', hlt⟩ := hL.exists_simpler hbL hx hvx
    refine Nat.find_min hmin (hn ▸ hlt)
      ⟨_, v, L', hB.trans (Reach.step B x), ?_, hL', rfl⟩
    rw [← hw, weight, weight]
    exact Finset.sum_congr rfl fun y _ => hrow y
  have hcrit : Critical δ B v :=
    { skew := hsB
      bounded := hb.of_reach hB
      noE6 := fun h => h6 (h.of_reach hB)
      noX6 := fun h => hX (h.of_reach hB)
      least := fun C hC x => Nat.find_min' hweight ⟨C, x, hB.trans hC, rfl⟩
      weight_eq := hw
      notDecomposable := fun h => hnd (h.of_reach hB.symm) }
  have hφ : ∀ i < State.start.size, slotSum L v ≤ State.start.capAt i := fun i _ => by
    rw [slotSum_eq_zero hL.avoid]
    exact Nat.zero_le _
  exact excluded_start_of_le_six hδ6 V B v (fun _ => v) L hcrit
    { pos := Nat.one_pos
      zero := rfl
      inj := fun i hi j hj _ => by
        simp only [State.start] at hi hj
        omega
      valid := hL.valid
      avoid := hL.avoid
      deadEnd := hdead
      slots_le := hL.slots_le
      slots_window := hφ
      inner := fun i _ j _ => by
        rw [blockSum_eq_zero_left hL.avoid, hsB.diag]
        simp [State.start, State.entry]
      outer := fun x y hx hy _ => hL.sum_eq x y hx hy
      apart := fun i j _ _ h => by simp [State.start] at h }

/-- **A skew-symmetric matrix whose class is bounded by two and contains neither `E₆` nor `X₆`
is decomposable into blocks.** -/
theorem decomposable_of_boundedTwo {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℤ}
    (hs : Skew A) (hb : BoundedTwo A) (h6 : ¬ Contains A (rep .E₆))
    (hX : ¬ Contains A (rep .X₆)) : Decomposable A := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    cases isEmpty_or_nonempty V with
    | inl hV =>
      exact ⟨[], by simp, fun v => isEmptyElim v, fun i => isEmptyElim i⟩
    | inr hV =>
      refine decomposable_of_forall_submatrix hs hb h6 hX fun B hB v => ?_
      let f : {x // x ≠ v} ↪ V := Function.Embedding.subtype _
      refine ih (Fintype.card {x // x ≠ v}) (hn ▸ Fintype.card_subtype_lt (x := v) (by simp))
        (A := B.submatrix f f) (fun i j => hs.of_reach hB (f i) (f j))
        ((hb.of_reach hB).submatrix f) (fun h => h6 ((h.of_submatrix f).of_reach hB))
        (fun h => hX ((h.of_submatrix f).of_reach hB)) rfl

end Cluster.Quiv
