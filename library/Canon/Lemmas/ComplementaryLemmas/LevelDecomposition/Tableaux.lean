/-
Wenzl's tableaux exist for every admissible diagram.
-/
import Canon.Lemmas.KazhdanWenzl.ShapeLemma
import Canon.Skein.Hecke.MarkovTrace

/-!
# Tableaux of admissible diagrams

Every diagram that is admissible at level `K > 0` is reached from the empty one by adding boxes one
after the other such that all shapes on the way are admissible. So the space on these tableaux, on
which the Hecke algebra acts, is not zero.

* `ComplementaryLemmas.LevelDecomposition.nonempty_wenzlTableau`: the theorem.
* `ComplementaryLemmas.LevelDecomposition.nontrivial_wenzlSpace`: the space is not zero.
-/

open YoungDiagram

namespace ComplementaryLemmas.LevelDecomposition

variable {N K : ℕ}

/-- The box at the end of the last of the longest rows of an admissible diagram can be removed. -/
theorem exists_wenzlAdmissible_le (hK : 0 < K) {μ : YoungDiagram} (hμ : μ ∈ wenzlAdmissible N K)
    (h0 : μ.cells.Nonempty) :
    ∃ ν ∈ wenzlAdmissible N K, ν ≤ μ ∧ μ.cells.card = ν.cells.card + 1 := by
  obtain ⟨x, hx⟩ := h0
  have hr : 0 < μ.rowLen 0 :=
    mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells x).1 hx))
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero
    (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (hr ▸ r.lt_succ_self))).ne'
  obtain ⟨ν, hν, hcard, hmem⟩ := IsRemovable.exists_erase (ν := μ) (c := (c, r))
    ⟨mem_iff_lt_colLen.2 (hc ▸ c.lt_succ_self),
      fun h => (hc ▸ mem_iff_lt_colLen.1 h).false, fun h =>
        (hr ▸ mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le _) le_rfl h)).false⟩
  have h1 : ν.rowLen 0 ≤ μ.rowLen 0 :=
    le_of_forall_lt fun j hj => mem_iff_lt_rowLen.1 (hν (mem_iff_lt_rowLen.2 hj))
  have h2 : ν.colLen 0 ≤ μ.colLen 0 :=
    le_of_forall_lt fun i hi => mem_iff_lt_colLen.1 (hν (mem_iff_lt_colLen.2 hi))
  refine ⟨ν, ⟨h2.trans hμ.1, not_lt.1 fun h => ?_⟩, hν, hcard⟩
  have h3 : (N - 1, ν.rowLen (N - 1)) ∈ μ := mem_iff_lt_rowLen.2 (by have := hμ.2; omega)
  have h4 : (N - 1, ν.rowLen (N - 1)) = (c, r) := by
    by_contra hne
    exact (mem_iff_lt_rowLen.1 ((hmem _).2 ⟨h3, hne⟩)).false
  have h5 : ν.rowLen (N - 1) = r := congrArg Prod.snd h4
  omega

/-- **Tableaux of admissible diagrams exist.** -/
theorem nonempty_wenzlTableau (hK : 0 < K) {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ wenzlAdmissible N K) (hn : μ.cells.card = n) : Nonempty (WenzlTableau N K μ n) := by
  induction n generalizing μ with
  | zero =>
    obtain rfl : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.1 hn)
    exact ⟨⟨fun _ => ⊥, rfl, rfl, fun j => j.elim0, fun _ => hμ⟩⟩
  | succ n ih =>
    obtain ⟨ν, h1, h2, h3⟩ :=
      exists_wenzlAdmissible_le hK hμ (Finset.card_pos.1 (hn ▸ n.succ_pos))
    obtain ⟨t⟩ := ih h1 (Nat.succ_injective (h3.symm.trans hn))
    exact ⟨t.extend ⟨h2, h3, hμ⟩⟩

/-- The space on the tableaux of an admissible diagram is not zero. -/
theorem nontrivial_wenzlSpace (hK : 0 < K) {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ wenzlAdmissible N K) (hn : μ.cells.card = n) :
    Nontrivial (HeckeAlgebra.wenzlSpace N K μ n) :=
  have := nonempty_wenzlTableau hK hμ hn
  inferInstance

end ComplementaryLemmas.LevelDecomposition
