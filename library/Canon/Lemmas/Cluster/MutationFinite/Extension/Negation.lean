import Canon.Lemmas.Cluster.MutationFinite.Extension.State
import Canon.Lemmas.Cluster.MutationFinite.BlockMutation

/-!
# Reversing all arrows

Reversing all arrows commutes with mutation, keeps block decompositions and keeps the classes of
`E₆` and `X₆`, so it sends critical matrices to critical matrices.
-/

namespace Cluster.Quiv

universe u

open ClusterAlgebra (BlockType)

/-- A block on the labels of its kind with all arrows reversed. -/
def reverseLabels : BlockType → Block ℕ
  | .one => ⟨.one, [1, 0]⟩
  | .two => ⟨.two, [0, 2, 1]⟩
  | .threeA => ⟨.threeB, [0, 1, 2]⟩
  | .threeB => ⟨.threeA, [0, 1, 2]⟩
  | .four => ⟨.four, [1, 0, 2, 3]⟩
  | .five => ⟨.five, [0, 3, 4, 1, 2]⟩

/-- The reversed blocks have the opposite entries and the same use of the labels. -/
theorem reverseLabels_spec (t : BlockType) :
    (reverseLabels t).Valid ∧ (∀ x ∈ (reverseLabels t).vert, x < t.card) ∧
      (∀ a < t.card, ∀ c < t.card,
        (reverseLabels t).entry a c = -(singleBlock t).entry a c) ∧
      ∀ a < t.card, (reverseLabels t).slots a = (singleBlock t).slots a := by
  cases t <;> decide +kernel

variable {V : Type u} [DecidableEq V]

/-- The block with all arrows reversed; `d` stands in for labels that do not occur. -/
def Block.reverse (d : V) (b : Block V) : Block V :=
  (reverseLabels b.kind).map (pick b.vert d)

/-- Reversal keeps validity, negates the entries and keeps the use of every vertex. -/
theorem Block.reverse_spec (d : V) {b : Block V} (hb : b.Valid) :
    (b.reverse d).Valid ∧ (∀ i j, (b.reverse d).entry i j = -b.entry i j) ∧
      (∀ i, (b.reverse d).slots i = b.slots i) ∧ ∀ i ∈ (b.reverse d).vert, i ∈ b.vert := by
  obtain ⟨hv, hlt, he, hs⟩ := reverseLabels_spec b.kind
  have hmap := singleBlock_map hb b.vert List.prefix_rfl d
  have hinj : ∀ x < b.kind.card, ∀ y < b.kind.card,
      pick b.vert d x = pick b.vert d y → x = y := by
    intro x hx y hy h
    rw [pick_eq _ _ (hb.1 ▸ hx), pick_eq _ _ (hb.1 ▸ hy)] at h
    exact hb.2.getElem_inj_iff.1 h
  have hsub : ∀ i ∈ (b.reverse d).vert, i ∈ b.vert := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    rw [pick_eq _ _ (hb.1 ▸ hlt x hx)]
    exact List.getElem_mem _
  have hkey : ∀ a < b.kind.card, ∀ x ∈ (singleBlock b.kind).vert,
      pick b.vert d x = pick b.vert d a → x = a := fun a ha x hx h => by
    simp only [singleBlock, List.mem_range] at hx
    exact hinj x hx a ha h
  have hkey' : ∀ a < b.kind.card, ∀ x ∈ (reverseLabels b.kind).vert,
      pick b.vert d x = pick b.vert d a → x = a := fun a ha x hx h => hinj x (hlt x hx) a ha h
  refine ⟨hv.map fun x hx y hy => hinj x (hlt x hx) y (hlt y hy), fun i j => ?_, fun i => ?_, hsub⟩
  · by_cases hi : i ∈ b.vert
    · by_cases hj : j ∈ b.vert
      · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hj
        rw [← pick_eq b.vert d ha, ← pick_eq b.vert d hc]
        have e1 := Block.entry_map (singleBlock b.kind) (hkey a (hb.1 ▸ ha)) (hkey c (hb.1 ▸ hc))
        rw [hmap] at e1
        rw [Block.reverse, Block.entry_map _ (hkey' a (hb.1 ▸ ha)) (hkey' c (hb.1 ▸ hc)),
          he a (hb.1 ▸ ha) c (hb.1 ▸ hc), e1]
      · rw [b.entry_eq_zero_right hj, Block.entry_eq_zero_right _ fun h => hj (hsub j h), neg_zero]
    · rw [b.entry_eq_zero_left hi, Block.entry_eq_zero_left _ fun h => hi (hsub i h), neg_zero]
  · by_cases hi : i ∈ b.vert
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
      rw [← pick_eq b.vert d ha]
      have e1 := Block.slots_map (singleBlock b.kind) (hkey a (hb.1 ▸ ha))
      rw [hmap] at e1
      rw [Block.reverse, Block.slots_map _ (hkey' a (hb.1 ▸ ha)), hs a (hb.1 ▸ ha), e1]
    · rw [b.slots_eq_zero hi, Block.slots_eq_zero _ fun h => hi (hsub i h)]

/-- Reversed valid blocks add up to the opposite sum with the same use of the vertices. -/
theorem reverse_list_spec (d : V) : ∀ {L : List (Block V)}, (∀ b ∈ L, b.Valid) →
    (∀ i j, blockSum (L.map (Block.reverse d)) i j = -blockSum L i j) ∧
      ∀ i, slotSum (L.map (Block.reverse d)) i = slotSum L i
  | [], _ => by simp [blockSum, slotSum]
  | b :: L, h => by
    obtain ⟨h1, h2⟩ := reverse_list_spec d (L := L) fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨-, he, hs, -⟩ := Block.reverse_spec d (h b (List.mem_cons_self ..))
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have := h1 i j
      simp only [blockSum, List.map_cons, List.sum_cons, he] at this ⊢
      omega
    · have := h2 i
      simp only [slotSum, List.map_cons, List.sum_cons, hs] at this ⊢
      omega

/-- Mutation commutes with the change of all signs. -/
theorem matrixMutation_neg (A : Matrix V V ℤ) (k : V) :
    matrixMutation id (-A) k = -matrixMutation id A k := by
  ext i j
  by_cases h : i = k ∨ j = k
  · rw [Matrix.neg_apply, matrixMutation_of_eq id (-A) k i j h,
      matrixMutation_of_eq id A k i j h, Matrix.neg_apply]
  · rw [not_or] at h
    rw [Matrix.neg_apply, matrixMutation_of_ne id (-A) k i j h.1 h.2,
      matrixMutation_of_ne id A k i j h.1 h.2]
    simp only [id, Matrix.neg_apply, neg_neg]
    have h1 := max_zero_sub_max_neg_zero (A i k)
    have h2 := max_zero_sub_max_neg_zero (A k j)
    linear_combination A k j * h1 - A i k * h2

/-- Reachability is kept by the change of all signs. -/
theorem Reach.neg {A B : Matrix V V ℤ} (h : Reach A B) : Reach (-A) (-B) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    rw [← matrixMutation_neg]
    exact ih.trans (Reach.step _ k)

/-- The rows of a representative with all arrows reversed. -/
def negRepRows (t : ExceptionalType) : List (List ℤ) :=
  tabulate t.rank fun i j => -entryAt (repRows t) i j

/-- One mutation and a relabelling turn the reversed `E₆` and `X₆` into the representatives. -/
theorem negRepRows_spec :
    (∀ i < 6, ∀ j < 6, entryAt (mutateRows 6 (negRepRows .E₆) 5) ([4, 3, 2, 1, 0, 5].getD i 0)
      ([4, 3, 2, 1, 0, 5].getD j 0) = entryAt (repRows .E₆) i j) ∧
    (∀ i < 6, ∀ j < 6, entryAt (mutateRows 6 (negRepRows .X₆) 5) ([0, 2, 1, 4, 3, 5].getD i 0)
      ([0, 2, 1, 4, 3, 5].getD j 0) = entryAt (repRows .X₆) i j) := by
  constructor <;> decide +kernel

/-- The class of a reversed representative contains the representative when one mutation and a
relabelling lead to it. -/
theorem contains_neg_rep {t : ExceptionalType} {k : ℕ} (hk : k < t.rank) {π : List ℕ}
    (hlen : π.length = t.rank) (hn : π.Nodup) (hlt : ∀ x ∈ π, x < t.rank)
    (h : ∀ i < t.rank, ∀ j < t.rank, entryAt (mutateRows t.rank (negRepRows t) k) (π.getD i 0)
      (π.getD j 0) = entryAt (repRows t) i j) : Contains (-rep t) (rep t) := by
  have hneg : -rep t = ofRows t.rank (negRepRows t) := by
    ext i j
    simp [negRepRows, ofRows_apply, entryAt_tabulate _ i.isLt j.isLt, rep]
  have hlt' : ∀ a : Fin t.rank, (a : ℕ) < π.length := fun a => by have := a.isLt; omega
  refine ⟨matrixMutation id (ofRows t.rank (negRepRows t)) ⟨k, hk⟩,
    ⟨fun a => ⟨π[(a : ℕ)]'(hlt' a), hlt _ (List.getElem_mem _)⟩, fun a b hab =>
      Fin.ext (hn.getElem_inj_iff.1 (congrArg Fin.val hab))⟩, hneg ▸ Reach.step _ _, ?_⟩
  rw [← ofRows_mutateRows]
  ext a b
  have := h a a.isLt b b.isLt
  rw [List.getD_eq_getElem π 0 (hlt' a), List.getD_eq_getElem π 0 (hlt' b)] at this
  exact this

/-- A matrix whose negative has such a representative in its class has it in its own class. -/
theorem Contains.of_neg {U : Type*} [DecidableEq U] {A : Matrix V V ℤ} {C : Matrix U U ℤ}
    (h : Contains (-A) C) (hC : Contains (-C) C) : Contains A C := by
  obtain ⟨B, f, hB, rfl⟩ := h
  have h1 : Reach A (-B) := by simpa using hB.neg
  refine Contains.trans ⟨-B, f, h1, rfl⟩ ?_
  exact hC

/-- The negative of a critical matrix is critical. -/
theorem Critical.neg [Fintype V] {δ : ℕ} {A : Matrix V V ℤ} {v : V} (h : Critical δ A v) :
    Critical δ (-A) v := by
  have hw : ∀ (B : Matrix V V ℤ) x, weight (-B) x = weight B x := fun B x => by
    simp [weight]
  have hback : ∀ B, Reach (-A) B → Reach A (-B) := fun B hB => by simpa using hB.neg
  refine ⟨fun i j => by simp [h.skew i j], fun B hB i j => ?_, fun hc => ?_, fun hc => ?_,
    fun B hB x => ?_, (hw A v).trans h.weight_eq, fun hd => ?_⟩
  · simpa using h.bounded _ (hback B hB) i j
  · exact h.noE6 (hc.of_neg (contains_neg_rep (k := 5) (π := [4, 3, 2, 1, 0, 5]) (by decide)
      rfl (by decide) (by decide) negRepRows_spec.1))
  · exact h.noX6 (hc.of_neg (contains_neg_rep (k := 5) (π := [0, 2, 1, 4, 3, 5]) (by decide)
      rfl (by decide) (by decide) negRepRows_spec.2))
  · rw [← hw B x]
    exact h.least _ (hback B hB) x
  · obtain ⟨L, hL⟩ := hd
    obtain ⟨hsum, hslot⟩ := reverse_list_spec v hL.valid
    refine h.notDecomposable ⟨L.map (Block.reverse v), fun b hb => ?_, fun x => ?_, fun i j => ?_⟩
    · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      exact (Block.reverse_spec v (hL.valid b₀ hb₀)).1
    · rw [hslot]
      exact hL.slots_le x
    · rw [hsum, ← hL.sum_eq, Matrix.neg_apply, neg_neg]

end Cluster.Quiv
