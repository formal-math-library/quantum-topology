/-
The partitions in a rectangle and the sets of residues at β = 1.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Alcove
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Mathlib.Data.Finset.Sort

/-!
# Partitions in a rectangle

For `β = 1` the points of the partitions with at most `N = n + 1` parts, none longer than `k`,
have each set of `N` residues modulo `k + N` exactly once.

## Main results

* `DAHA.TypeA.rectangle_points_bijective`: the partitions in the rectangle and the sets of
  residues.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n k : ℕ}

/-- The numbers `μ_j + N - j` of a partition. -/
def betaNumber (n : ℕ) (μ : YoungDiagram) (j : Fin (n + 1)) : ℕ := μ.rowLen j + (n - j)

/-- The point of a partition for `β = 1` is `N - 1` minus its numbers `μ_j + N - j`. -/
theorem partitionPoint_one (M : ℕ) (μ : YoungDiagram) (j : Fin (n + 1)) :
    partitionPoint n M 1 μ j = (n : ZMod M) - (betaNumber n μ j : ℕ) := by
  rw [partitionPoint, betaNumber, Nat.cast_add, Nat.cast_sub j.is_le]
  push_cast
  ring

/-- **The partitions in the rectangle give each set of residues exactly once.** -/
theorem rectangle_points_bijective [NeZero (k + 1 * (n + 1))] (hk : 0 < k)
    {B : Finset YoungDiagram} (hB : ∀ μ, μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k) :
    ∃ σ : B → Equiv.Perm (Fin (n + 1)),
      ∃ h : ∀ μ : B, IsAdmissiblePoint 1
          (partitionPoint n (k + 1 * (n + 1)) 1 (μ : YoungDiagram) ∘ σ μ),
        Function.Bijective fun μ : B =>
          (⟨univ.image (partitionPoint n (k + 1 * (n + 1)) 1 (μ : YoungDiagram) ∘ σ μ),
            image_mem_admissibleSets (h μ)⟩ :
              {S // S ∈ admissibleSets n (k + 1 * (n + 1)) 1}) := by
  classical
  set M := k + 1 * (n + 1) with hM
  choose σ hσ using fun μ : B => exists_perm_isAdmissiblePoint_partitionPoint (n := n) (M := M)
    (β := 1) (by omega) (μ := (μ : YoungDiagram)) (by
      have := ((hB _).1 μ.2).2
      omega)
  have himage : ∀ μ : B, univ.image (partitionPoint n M 1 (μ : YoungDiagram) ∘ σ μ) =
      (univ.image (betaNumber n (μ : YoungDiagram))).image fun x : ℕ => (n : ZMod M) - x :=
    fun μ => by
      rw [← image_image, image_univ_of_surjective (σ μ).surjective, image_image]
      exact image_congr fun j _ => partitionPoint_one M _ j
  refine ⟨σ, hσ, fun μ ν hμν => ?_, fun S => ?_⟩
  · have h := congrArg Subtype.val hμν
    simp only [← image_image, image_univ_of_surjective (σ _).surjective] at h
    have hμ := (hB _).1 μ.2
    have hν := (hB _).1 ν.2
    exact Subtype.ext (eq_of_image_partitionPoint_eq Nat.one_pos hμ.1 hν.1 (by omega) (by omega) h)
  · obtain ⟨p, hp, hpS⟩ := mem_image.1 S.2
    have hpinj := (mem_filter.1 hp).2.injective Nat.one_pos
    set T : Finset ℕ := univ.image fun a => ((n : ZMod M) - p a).val
    have hT : T.card = n + 1 := by
      rw [card_image_of_injective _ fun a b h => hpinj (sub_right_injective (ZMod.val_injective _ h)),
        card_univ, Fintype.card_fin]
    have hTlt : ∀ x ∈ T, x < M := fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact ZMod.val_lt _
    set o : Fin (n + 1) → ℕ := ⇑(T.orderEmbOfFin hT)
    have ho : StrictMono o := (T.orderEmbOfFin hT).strictMono
    have hgap : Monotone fun i : Fin (n + 1) => (o i : ℤ) - (i : ℕ) := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      have := ho (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      omega
    have hle : ∀ i : Fin (n + 1), (i : ℕ) ≤ o i := fun i => by
      have := hgap (Fin.zero_le i)
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at this
      omega
    set f : ℕ → ℕ := fun j => o (Fin.rev ⟨min j n, by omega⟩) - (n - min j n)
    have hf : Antitone f := fun a b hab => by
      have hmono : min a n ≤ min b n := min_le_min_right n hab
      have h := hgap (Fin.rev_le_rev.2 (show (⟨min a n, by omega⟩ : Fin (n + 1)) ≤
        ⟨min b n, by omega⟩ from hmono))
      have h1 := hle (Fin.rev (⟨min b n, by omega⟩ : Fin (n + 1)))
      simp only [Fin.val_rev] at h h1
      simp only [f]
      omega
    set μ := YoungDiagram.ofRows (n + 1) f hf
    have hrow : ∀ j : Fin (n + 1), μ.rowLen j = o (Fin.rev j) - (n - j) := fun j => by
      rw [YoungDiagram.rowLen_ofRows, if_pos j.2]
      simp only [f, min_eq_left j.is_le, Fin.eta]
    have hμ : μ ∈ B := (hB μ).2 ⟨colLen_le_of_rowLen_eq_zero
      (by rw [YoungDiagram.rowLen_ofRows, if_neg (lt_irrefl _)]), by
      have h0 : μ.rowLen 0 = o (Fin.rev 0) - n := by simpa using hrow 0
      have := hTlt _ (orderEmbOfFin_mem T hT (Fin.rev 0))
      rw [h0]
      simp only [o, hM] at this ⊢
      omega⟩
    refine ⟨⟨μ, hμ⟩, Subtype.ext ?_⟩
    refine (himage ⟨μ, hμ⟩).trans ?_
    have hnum : univ.image (betaNumber n μ) = T := by
      have : (betaNumber n μ) = o ∘ Fin.rev := funext fun j => by
        have := hle (Fin.rev j)
        simp only [Fin.val_rev] at this
        simp only [betaNumber, hrow, Function.comp_apply]
        omega
      rw [this, ← image_image, image_univ_of_surjective Fin.rev_surjective,
        image_orderEmbOfFin_univ]
    rw [hnum, ← hpS, image_image]
    exact image_congr fun a _ => by simp

end DAHA.TypeA

end
