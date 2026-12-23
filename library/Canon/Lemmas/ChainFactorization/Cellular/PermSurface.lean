/-
The chain of a surface whose items are reordered.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.OpenGlue
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots
import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence

/-!
# The chain of a surface whose items are reordered

Reordering the items of a surface multiplies its chain by the Koszul sign, which is stated here for
the exchange of two neighbouring blocks of items.

* `ChainFactorization.chainClass_block_swap`: exchanging two neighbouring blocks.
* `ChainFactorization.exists_chainClass_perm`: any reordering changes a chain by a sign only.
-/

universe w u

namespace ChainFactorization

variable {L : Type u} {α β : OpenClosedBoundary L} {K : Type w} [CommRing K] {d : ℤ}

/-- **Exchanging two neighbouring blocks of items** inside a list multiplies the chain by the
Koszul sign. -/
theorem chainClass_block_swap (pre X Y post : CellList α β) :
    chainClass K d (pre ++ (X ++ (Y ++ post))) =
      (((X.degree d * Y.degree d).negOnePow : ℤ) : K) •
        chainClass K d (pre ++ (Y ++ (X ++ post))) := by
  induction X generalizing pre with
  | nil => simp [CellList.degree, chains_one_smul]
  | cons x X ih =>
    have h := chainClass_move_item (K := K) (d := d) x pre Y (X ++ post)
    have h' := ih (pre ++ [x])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h h' ⊢
    rw [h', h, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 1
    simp only [CellList.degree, List.map_cons, List.sum_cons]
    ring_nf

/-- **Reordering items** changes a chain by a sign only. -/
theorem exists_chainClass_perm {l l' : CellList α β} (p : l.Perm l') (pre : CellList α β) :
    ∃ s : ℤˣ, chainClass K d (pre ++ l) = ((s : ℤ) : K) • chainClass K d (pre ++ l') := by
  induction p generalizing pre with
  | nil => exact ⟨1, by simp [chains_one_smul]⟩
  | cons x _ ih =>
    obtain ⟨s, hs⟩ := ih (pre ++ [x])
    exact ⟨s, by simpa [List.append_assoc] using hs⟩
  | swap x y l => exact ⟨_, chainClass_exchange pre l y x⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s, hs⟩ := ih₁ pre
    obtain ⟨t, ht⟩ := ih₂ pre
    exact ⟨s * t, by rw [hs, ht, chains_smul_smul, Units.val_mul, Int.cast_mul]⟩

/-- A reordering of a list with chain zero has chain zero. -/
theorem chainClass_eq_zero_of_perm {l l' : CellList α β} (p : l.Perm l')
    (h : chainClass K d l' = 0) : chainClass K d l = 0 := by
  obtain ⟨s, hs⟩ := exists_chainClass_perm (K := K) (d := d) p []
  rw [List.nil_append, List.nil_append, h, chains_smul_zero] at hs
  exact hs

end ChainFactorization
