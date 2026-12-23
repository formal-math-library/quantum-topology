import Canon.Algebra.Module.GradedModule.Filtration.Defs
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Monotone.Basic

namespace GradedModule.Filtration.DefsSanity

open GradedModule

open scoped DirectSum

/-- A `ℤ/4`-graded module with a filtration: `ℤ` in each of the four degrees, and
`F_p A_n = A_n` when the representative `n ∈ {0, 1, 2, 3}` is at most `p`, else `0`. -/
def zmodFourFiltration : Filtration ℤ (fun _ : ZMod 4 => ℤ) where
  piece p n := if (n.val : ℤ) ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The `ℤ/4`-graded filtration jumps in degree `2` between `p = 1` and `p = 2`. -/
theorem zmodFourFiltration_piece_two :
    zmodFourFiltration.piece 1 2 = ⊥ ∧ zmodFourFiltration.piece 2 2 = ⊤ := by
  have h : (2 : ZMod 4).val = 2 := rfl
  constructor <;> simp only [zmodFourFiltration, h] <;> norm_num

/-- A decreasing sequence (`ℤ` for `p ≤ 0`, `0` for `p > 0`) is not a filtration. -/
theorem not_exists_filtration_decreasing :
    ¬ ∃ F : Filtration ℤ (fun _ : ℤ => ℤ), ∀ p n, F.piece p n = if p ≤ 0 then ⊤ else ⊥ := by
  rintro ⟨F, hF⟩
  have h : F.piece 0 0 ≤ F.piece 1 0 := F.mono (by norm_num) 0
  rw [hF, hF] at h
  simp at h

/-- A decreasing family on a `ℤ/4`-graded module is not a filtration either. -/
theorem not_exists_zmodFour_filtration_decreasing :
    ¬ ∃ F : Filtration ℤ (fun _ : ZMod 4 => ℤ), ∀ p n, F.piece p n = if p ≤ 0 then ⊤ else ⊥ := by
  rintro ⟨F, hF⟩
  have h : F.piece 0 0 ≤ F.piece 1 0 := F.mono (by norm_num) 0
  rw [hF, hF] at h
  simp at h

/-- A filtration need not be exhaustive: the zero filtration of `ℤ` is a filtration. -/
theorem exists_filtration_not_exhaustive :
    ∃ F : Filtration ℤ (fun _ : ℤ => ℤ), (⨆ p, F.piece p 0) ≠ ⊤ :=
  ⟨⟨fun _ _ => ⊥, monotone_const⟩, by simp⟩

/-- The ring need not be commutative: the ring of integer `2 × 2` matrices, as a module over
itself in every degree, has the filtration with `F_p = 0` for `p < 0` and `F_p = A` for
`p ≥ 0`. -/
theorem exists_filtration_matrix :
    ∃ F : Filtration (Matrix (Fin 2) (Fin 2) ℤ) (fun _ : ℤ => Matrix (Fin 2) (Fin 2) ℤ),
      F.piece (-1) 0 = ⊥ ∧ F.piece 0 0 = ⊤ := by
  refine ⟨⟨fun p _ => if 0 ≤ p then ⊤ else ⊥, fun p q h n => ?_⟩, by simp, by simp⟩
  dsimp only
  split_ifs <;> first | exact le_rfl | exact bot_le | omega

variable {R : Type*} [Ring R] {Γ : Type*} {A : Γ → Type*} [∀ n, AddCommGroup (A n)]
  [∀ n, Module R (A n)]

/-- The source's form of the condition: `F_p A ⊆ F_{p+1} A` for every integer `p`. -/
theorem piece_le_succ (F : Filtration R A) (p : ℤ) (n : Γ) :
    F.piece p n ≤ F.piece (p + 1) n :=
  F.mono (by omega) n

/-- The source's condition is enough: a family of graded submodules with `F_p A ⊆ F_{p+1} A`
for every integer `p` is a filtration. -/
theorem exists_of_le_succ (piece : ℤ → ∀ n, Submodule R (A n))
    (h : ∀ p n, piece p n ≤ piece (p + 1) n) : ∃ F : Filtration R A, F.piece = piece :=
  ⟨⟨piece, monotone_int_of_le_succ fun p n => h p n⟩, rfl⟩

/-- The term `F_p A` as a submodule of `A = ⨁ A n`: the elements all of whose homogeneous
components lie in the pieces `F_p A ∩ A_n`. -/
def term (F : Filtration R A) (p : ℤ) : Submodule R (⨁ n, A n) where
  carrier := {x | ∀ n, x n ∈ F.piece p n}
  add_mem' := fun hx hy n => by
    rw [DirectSum.add_apply]
    exact (F.piece p n).add_mem (hx n) (hy n)
  zero_mem' := fun n => by
    rw [DirectSum.zero_apply]
    exact zero_mem _
  smul_mem' := fun c x hx n => by
    rw [DirectSum.smul_apply]
    exact (F.piece p n).smul_mem c (hx n)

/-- The terms `F_p A ⊆ A` increase with `p`: `F_p A ⊆ F_{p+1} A`. -/
theorem term_le_succ (F : Filtration R A) (p : ℤ) : term F p ≤ term F (p + 1) :=
  fun _ hx n => F.mono (by omega) n (hx n)

/-- `F_p A ∩ A_n` is the piece: an element of degree `n` lies in `F_p A` exactly when it lies
in `piece p n`. -/
theorem lof_mem_term_iff [DecidableEq Γ] (F : Filtration R A) (p : ℤ) (n : Γ) (a : A n) :
    DirectSum.lof R Γ A n a ∈ term F p ↔ a ∈ F.piece p n := by
  constructor
  · intro h
    simpa [DirectSum.lof_eq_of] using h n
  · intro h m
    rcases eq_or_ne m n with rfl | hne
    · simpa [DirectSum.lof_eq_of] using h
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne]
      exact zero_mem _

/-- `F_p A` is a graded submodule: it is the sum `⨁ (F_p A ∩ A_n)` of its homogeneous parts. -/
theorem term_eq_iSup [DecidableEq Γ] (F : Filtration R A) (p : ℤ) :
    term F p = ⨆ n, (F.piece p n).map (DirectSum.lof R Γ A n) := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun n => ?_)
  · classical
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun n _ => ?_
    exact Submodule.mem_iSup_of_mem n ⟨x n, hx n, DirectSum.lof_eq_of R Γ A n (x n)⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (lof_mem_term_iff F p n a).2 ha

end GradedModule.Filtration.DefsSanity
