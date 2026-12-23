/-
The partitions with parts below k + β and the admissible sets of residues.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Alcove
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Mathlib.Data.Finset.Sort

/-!
# Partitions with parts below `k + β`

Modulo `M = k + β N` each admissible set of residues is the point of a partition with at most
`N = n + 1` parts, `μ_1 - μ_N ≤ k` and `μ_1 < k + β`.

## Main results

* `DAHA.TypeA.Window.exists_image_eq`: the partition.
-/

noncomputable section

open Finset

namespace DAHA.TypeA.Window

variable {n M β : ℕ}

/-- The numbers `μ_j + β (N - j)` of a partition. -/
def number (n β : ℕ) (μ : YoungDiagram) (j : Fin (n + 1)) : ℕ := μ.rowLen j + β * (n - j)

/-- The point of a partition is `β (N - 1)` minus its numbers. -/
theorem partitionPoint_eq (μ : YoungDiagram) (j : Fin (n + 1)) :
    partitionPoint n M β μ j = ((β * n : ℕ) : ZMod M) - (number n β μ j : ℕ) := by
  rw [partitionPoint, number, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub j.is_le]
  push_cast
  ring

/-- The reflected residues of an admissible point keep a distance of `β` modulo `M`. -/
theorem reflected_gap [NeZero M] {p : Fin (n + 1) → ZMod M} (hβ : 0 < β)
    (hp : IsAdmissiblePoint β p) (c : ZMod M) {a b : Fin (n + 1)}
    (h : (c - p a).val < (c - p b).val) :
    (c - p a).val + β ≤ (c - p b).val ∧ (c - p b).val + β ≤ (c - p a).val + M := by
  have hd : (p a - p b).val = (c - p b).val - (c - p a).val := by
    have hlt := ZMod.val_lt (c - p b)
    rw [← ZMod.val_natCast_of_lt (show (c - p b).val - (c - p a).val < M by omega),
      Nat.cast_sub h.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_sub_sub_cancel_left]
  have hne : a ≠ b := fun e => by simp [e] at h
  rcases lt_or_gt_of_ne hne with hab | hab
  · have h1 := hp a b hab
    have h0 : p b - p a ≠ 0 := fun e => by
      rw [e, ZMod.val_zero] at h1
      omega
    rw [← neg_sub, ZMod.neg_val, if_neg h0] at hd
    omega
  · have h1 := hp b a hab
    omega

/-- **Every admissible set is the set of residues of a partition** with at most `N` parts, `μ_1`
below `M - β (N - 1)` and at most `M - β N` above `μ_N`. -/
theorem exists_image_eq [NeZero M] (hβ : 0 < β) (hM : β * (n + 1) < M) {S : Finset (ZMod M)}
    (hS : S ∈ admissibleSets n M β) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 + β * (n + 1) ≤ μ.rowLen n + M ∧
      μ.rowLen 0 + β * n < M ∧ univ.image (partitionPoint n M β μ) = S := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hS
  replace hp := (mem_filter.1 hp).2
  set c : ZMod M := ((β * n : ℕ) : ZMod M)
  set T : Finset ℕ := univ.image fun a => (c - p a).val
  have hT : T.card = n + 1 := by
    rw [card_image_of_injective _ fun a b h =>
      hp.injective hβ (sub_right_injective (ZMod.val_injective _ h)), card_univ, Fintype.card_fin]
  set o : Fin (n + 1) → ℕ := ⇑(T.orderEmbOfFin hT)
  have ho : StrictMono o := (T.orderEmbOfFin hT).strictMono
  have hoT : ∀ i, ∃ a, (c - p a).val = o i := fun i => by
    obtain ⟨a, -, ha⟩ := mem_image.1 (orderEmbOfFin_mem T hT i)
    exact ⟨a, ha⟩
  have hgap : ∀ {i j}, i < j → o i + β ≤ o j ∧ o j + β ≤ o i + M := fun {i j} hij => by
    obtain ⟨a, ha⟩ := hoT i
    obtain ⟨b, hb⟩ := hoT j
    have h := ho hij
    rw [← ha, ← hb] at h ⊢
    exact reflected_gap hβ hp c h
  have hmono : Monotone fun i : Fin (n + 1) => (o i : ℤ) - (β * (i : ℕ) : ℕ) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    have := (hgap (Fin.castSucc_lt_succ (i := i))).1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.mul_succ]
    omega
  have hle : ∀ i : Fin (n + 1), β * (i : ℕ) ≤ o i := fun i => by
    have := hmono (Fin.zero_le i)
    simp only [Fin.val_zero, mul_zero, Nat.cast_zero, sub_zero] at this
    omega
  set f : ℕ → ℕ := fun j => o (Fin.rev ⟨min j n, by omega⟩) - β * (n - min j n)
  have hf : Antitone f := fun a b hab => by
    have h := hmono (Fin.rev_le_rev.2 (show (⟨min a n, by omega⟩ : Fin (n + 1)) ≤
      ⟨min b n, by omega⟩ from min_le_min_right n hab))
    have h1 := hle (Fin.rev (⟨min b n, by omega⟩ : Fin (n + 1)))
    simp only [Fin.val_rev, Nat.add_sub_add_right] at h h1
    simp only [f]
    omega
  set μ := YoungDiagram.ofRows (n + 1) f hf
  have hrow : ∀ j : Fin (n + 1), number n β μ j = o (Fin.rev j) := fun j => by
    have := hle (Fin.rev j)
    rw [number, YoungDiagram.rowLen_ofRows, if_pos j.2]
    simp only [Fin.val_rev, Nat.add_sub_add_right] at this
    simp only [f, min_eq_left j.is_le, Fin.eta]
    omega
  have h0 : μ.rowLen 0 + β * n = o (Fin.last n) := by simpa [number] using hrow 0
  have hn : μ.rowLen n = o 0 := by simpa [number] using hrow (Fin.last n)
  refine ⟨μ, colLen_le_of_rowLen_eq_zero (by rw [YoungDiagram.rowLen_ofRows, if_neg (lt_irrefl _)]),
    ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | h
    · omega
    · have := (hgap (show (0 : Fin (n + 1)) < Fin.last n from Fin.mk_lt_mk.2 h)).2
      rw [mul_add]
      omega
  · obtain ⟨a, ha⟩ := hoT (Fin.last n)
    rw [h0, ← ha]
    exact ZMod.val_lt _
  · have hn : univ.image (number n β μ) = T := by
      rw [show number n β μ = o ∘ Fin.rev from funext hrow, ← image_image,
        image_univ_of_surjective Fin.rev_surjective, image_orderEmbOfFin_univ]
    calc univ.image (partitionPoint n M β μ)
        = (univ.image (number n β μ)).image fun x : ℕ => c - x := by
          rw [image_image]
          exact image_congr fun j _ => partitionPoint_eq μ j
      _ = univ.image p := by
          rw [hn, image_image]
          exact image_congr fun a _ => by simp

end DAHA.TypeA.Window

end
