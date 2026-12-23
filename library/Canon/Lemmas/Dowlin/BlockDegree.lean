/-
The degrees of the maps of the block algebra of a weighted grid.
-/
import Canon.Lemmas.Dowlin.BlockOps
import Canon.Lemmas.Dowlin.StateDegree

/-!
# Degrees in a block algebra

For homogeneous weights the rectangles of one kind at a lattice point shift the degrees by twice
the degree of the four cells, counted with the multiplicities of the kind, less two
(`Grid.isShifted_blockOp`).  Cutting down to sets of states keeps the shift
(`Grid.IsShifted.restrictStates`).

## Main results

* `Grid.blockDegree`, `Grid.isShifted_blockOp`, `Grid.IsShifted.restrictStates`.
-/

open Finset MvPolynomial

namespace Grid

variable {n : ℕ}

/-- The degree of the four cells at `c` counted with the multiplicities `m`. -/
def blockDegree (d : Fin n × Fin n → ℕ) (c : Fin n × Fin n) (m : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  d c * m.1 + d (predCircle c.1, predCircle c.2) * m.2.1 + d (predCircle c.1, c.2) * m.2.2.1 +
    d (c.1, predCircle c.2) * m.2.2.2

/-- The degree of a 2-chain is that of its cells outside the block and those in it. -/
theorem cellDegree_eq_add_blockDegree (hn : 2 ≤ n) (d : Fin n × Fin n → ℕ) (c : Fin n × Fin n)
    (C : Fin n × Fin n → ℤ) :
    cellDegree (fun p => (d p : ℤ)) C =
      cellDegree (fun p => ((if p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
          (c.1, predCircle c.2)} : Finset (Fin n × Fin n)) then 0 else d p : ℕ) : ℤ)) C +
        blockDegree d c (blockMult c C) := by
  have h1 := predCircle_ne hn c.1
  have h2 := predCircle_ne hn c.2
  obtain ⟨a, b⟩ := c
  have key : ∀ p, (d p : ℤ) * C p =
      ((if p ∈ ({(a, b), (predCircle a, predCircle b), (predCircle a, b),
        (a, predCircle b)} : Finset (Fin n × Fin n)) then 0 else d p : ℕ) : ℤ) * C p +
        ((if p = (a, b) then (d p : ℤ) * C p else 0) +
          (if p = (predCircle a, predCircle b) then (d p : ℤ) * C p else 0) +
          (if p = (predCircle a, b) then (d p : ℤ) * C p else 0) +
          if p = (a, predCircle b) then (d p : ℤ) * C p else 0) := by
    intro p
    simp only [mem_insert, mem_singleton]
    by_cases hp : p = (a, b) ∨ p = (predCircle a, predCircle b) ∨ p = (predCircle a, b) ∨
        p = (a, predCircle b)
    · rw [if_pos hp]
      rcases hp with rfl | rfl | rfl | rfl <;> simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · rw [if_neg hp]
      simp only [not_or] at hp
      simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  rw [cellDegree, sum_congr rfl fun p _ => key p, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_add_distrib]
  simp [blockDegree, blockMult, cellDegree]

variable {σ : Type} [Fintype σ]

/-- **The rectangles of one kind shift the degrees** by twice their degree in the block, less
two. -/
theorem isShifted_blockOp (hn : 2 ≤ n) (S : SignAssignment n) (c : Fin n × Fin n)
    {w : Fin n × Fin n → MvPolynomial σ ℚ} {d : Fin n × Fin n → ℕ}
    (hw : ∀ p, (w p).IsHomogeneous (d p)) {γ : Equiv.Perm (Fin n) → ℤ}
    (hγ : ∀ r : EmptyRectB n,
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    (m : ℤ × ℤ × ℤ × ℤ) :
    IsShifted γ γ (2 * blockDegree d c m - 2) (blockOp S w c m) := by
  have hw' : ∀ p, (offBlock w c p).IsHomogeneous
      (if p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n)) then 0 else d p) := fun p => by
    unfold offBlock
    split_ifs
    · exact isHomogeneous_one σ ℚ
    · exact hw p
  refine fun e v => rectCount_stateProj S _ (fun r => ?_) e v
  by_cases hm : blockMult c r.rect.chain = m
  · obtain ⟨k, hk, he⟩ := exists_isHomogeneous_cellWeight hw' r.rect.chain_nonneg
    refine Or.inr ⟨k, by rw [if_pos hm]; exact hk, ?_⟩
    rw [hγ r, cellDegree_eq_add_blockDegree hn d c, hm, he]
    ring
  · exact Or.inl (if_neg hm)

/-- Cutting down to sets of states keeps the shift. -/
theorem IsShifted.restrictStates {γ γ' : Equiv.Perm (Fin n) → ℤ} {δ : ℤ}
    {f : (Equiv.Perm (Fin n) →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ]
      (Equiv.Perm (Fin n) →₀ MvPolynomial σ ℚ)} (hf : IsShifted γ γ' δ f)
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q] :
    IsShifted (fun x : Subtype P => γ x) (fun x : Subtype Q => γ' x) δ
      (Grid.restrictStates P Q f) := by
  intro e v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | single x a =>
    rw [stateProj_single, ← Finsupp.smul_single_one x a,
      ← Finsupp.smul_single_one x (Dowlin.degreePart _ a), LinearMap.map_smul,
      LinearMap.map_smul]
    refine Finsupp.ext fun y => ?_
    have h := DFunLike.congr_fun (hf e (Finsupp.single x.1 a)) y.1
    rw [stateProj_single, ← Finsupp.smul_single_one x.1 a,
      ← Finsupp.smul_single_one x.1 (Dowlin.degreePart _ a), LinearMap.map_smul,
      LinearMap.map_smul] at h
    simpa [restrictStates_single_apply] using h

end Grid
