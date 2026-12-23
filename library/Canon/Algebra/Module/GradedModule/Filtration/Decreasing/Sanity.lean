import Canon.Algebra.Module.GradedModule.Filtration.Decreasing
import Mathlib.Data.ZMod.Basic

namespace GradedModule.Filtration.DecreasingSanity

open GradedModule

/-- The degree filtration of the `ℤ`-graded module with `ℤ` in every degree:
`F_p A_n = A_n` for `n ≤ p`, else `0`. -/
def degFiltration : Filtration ℤ (fun _ : ℤ => ℤ) where
  piece p n := if n ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The degree filtration is convergent: in degree `n` it is everything at `p = n` and zero at
`p = n - 1`. -/
theorem isConvergent_degFiltration : degFiltration.IsConvergent := fun n =>
  ⟨eq_top_iff.2 (le_iSup_of_le n (by simp [degFiltration])),
    eq_bot_iff.2 (iInf_le_of_le (n - 1) (by simp [degFiltration]))⟩

/-- A filtration of a `ℤ/4`-graded module: `F_p A_n = A_n` when the representative
`n ∈ {0, 1, 2, 3}` is at most `p`, else `0`. -/
def zmodFourFiltration : Filtration ℤ (fun _ : ZMod 4 => ℤ) where
  piece p n := if (n.val : ℤ) ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The `ℤ/4`-graded filtration is convergent. -/
theorem isConvergent_zmodFourFiltration : zmodFourFiltration.IsConvergent := fun n =>
  ⟨eq_top_iff.2 (le_iSup_of_le (n.val : ℤ) (by simp [zmodFourFiltration])),
    eq_bot_iff.2 (iInf_le_of_le ((n.val : ℤ) - 1) (by simp [zmodFourFiltration]))⟩

/-- The constant filtration `F_p A = A` is not convergent: the intersection is not `0`. -/
theorem not_isConvergent_top :
    ¬ (⟨fun _ _ => ⊤, monotone_const⟩ : Filtration ℤ (fun _ : ℤ => ℤ)).IsConvergent := by
  intro h
  have h0 := (h 0).2
  simp at h0

/-- The constant filtration `F_p A = 0` is not convergent: the union is not `A`. -/
theorem not_isConvergent_bot :
    ¬ (⟨fun _ _ => ⊥, monotone_const⟩ : Filtration ℤ (fun _ : ℤ => ℤ)).IsConvergent := by
  intro h
  have h0 := (h 0).1
  simp at h0

/-- A filtration that converges in degree `0` but is constant in the other degrees is not
convergent: the conditions are asked in every degree. -/
theorem not_isConvergent_oneDegree :
    ¬ (⟨fun p n => if n = 0 then (if 0 ≤ p then ⊤ else ⊥) else ⊤, fun p q h n => by
        dsimp only
        split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega⟩ :
      Filtration ℤ (fun _ : ℤ => ℤ)).IsConvergent := by
  intro h
  have h1 := (h 1).2
  simp at h1

section Elementwise

variable {R : Type*} [Ring R] {Γ : Type*} {A : Γ → Type*} [∀ n, AddCommGroup (A n)]
  [∀ n, Module R (A n)]

/-- Convergence read on elements: in each degree every element lies in some `F_p A`, and an
element lying in all `F_p A` is zero. So the supremum is the union of the chain, and the two
conditions are the union `A` and the intersection `0`. -/
theorem isConvergent_iff (F : Filtration R A) :
    F.IsConvergent ↔ ∀ n, (∀ a : A n, ∃ p, a ∈ F.piece p n) ∧
      ∀ a : A n, (∀ p, a ∈ F.piece p n) → a = 0 := by
  have hdir : ∀ n, Directed (· ≤ ·) fun p => F.piece p n := fun n =>
    Monotone.directed_le fun p q h => F.mono h n
  refine forall_congr' fun n => and_congr ?_ ?_
  · rw [eq_top_iff]
    constructor
    · intro h a
      exact (Submodule.mem_iSup_of_directed _ (hdir n)).1 (h Submodule.mem_top)
    · intro h a _
      exact (Submodule.mem_iSup_of_directed _ (hdir n)).2 (h a)
  · rw [eq_bot_iff]
    constructor
    · intro h a ha
      exact (Submodule.mem_bot R).1 (h ((Submodule.mem_iInf _).2 ha))
    · intro h a ha
      exact (Submodule.mem_bot R).2 (h a ((Submodule.mem_iInf _).1 ha))

end Elementwise

section Decreasing

/-- A decreasing filtration of the `ℤ`-graded module with `ℤ` in every degree:
`F^p A^n = A^n` for `p ≤ n`, else `0`. -/
def degDecreasing : DecreasingFiltration ℤ (fun _ : ℤ => ℤ) where
  piece p n := if p ≤ n then ⊤ else ⊥
  anti p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- In degree `0` the decreasing degree filtration drops from everything to zero between
`p = 0` and `p = 1`. -/
theorem degDecreasing_piece_zero :
    degDecreasing.piece 0 0 = ⊤ ∧ degDecreasing.piece 1 0 = ⊥ := by
  constructor <;> simp [degDecreasing]

/-- The decreasing degree filtration is convergent. -/
theorem isConvergent_degDecreasing : degDecreasing.IsConvergent := fun n =>
  ⟨eq_top_iff.2 (le_iSup_of_le n (by simp [degDecreasing])),
    eq_bot_iff.2 (iInf_le_of_le (n + 1) (by simp [degDecreasing]))⟩

/-- The source's form of the condition: `F^{p+1} A ⊆ F^p A` for every integer `p`. -/
theorem piece_succ_le {R : Type*} [Ring R] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (F : DecreasingFiltration R A) (p n : ℤ) :
    F.piece (p + 1) n ≤ F.piece p n :=
  F.anti (by omega) n

/-- An increasing sequence (`0` for `p < 0`, `ℤ` for `p ≥ 0`) is not a decreasing filtration. -/
theorem not_exists_decreasingFiltration_increasing :
    ¬ ∃ F : DecreasingFiltration ℤ (fun _ : ℤ => ℤ),
      ∀ p n, F.piece p n = if 0 ≤ p then ⊤ else ⊥ := by
  rintro ⟨F, hF⟩
  have h : F.piece 0 0 ≤ F.piece (-1) 0 := F.anti (by norm_num) 0
  rw [hF, hF] at h
  simp at h

/-- A decreasing filtration need not be strictly decreasing, and it need not converge: the
constant family `F^p A = A` is a decreasing filtration with `F^{p+1} A = F^p A` for every `p`,
and the intersection of its terms is not `0`. -/
theorem exists_decreasingFiltration_const_not_isConvergent :
    ∃ F : DecreasingFiltration ℤ (fun _ : ℤ => ℤ),
      (∀ p n, F.piece (p + 1) n = F.piece p n) ∧ ¬ F.IsConvergent := by
  refine ⟨⟨fun _ _ => ⊤, antitone_const⟩, fun _ _ => rfl, fun h => ?_⟩
  have h0 := (h 0).2
  simp at h0

/-- Nor need a decreasing filtration be exhaustive: for the constant family `F^p A = 0` the union
of the terms is not `A`. -/
theorem exists_decreasingFiltration_bot_not_isConvergent :
    ∃ F : DecreasingFiltration ℤ (fun _ : ℤ => ℤ),
      (∀ p n, F.piece p n = ⊥) ∧ ¬ F.IsConvergent := by
  refine ⟨⟨fun _ _ => ⊥, antitone_const⟩, fun _ _ => rfl, fun h => ?_⟩
  have h0 := (h 0).1
  simp at h0

end Decreasing

end GradedModule.Filtration.DecreasingSanity
