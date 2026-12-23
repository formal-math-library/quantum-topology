/-
The generators of Arnold's algebra.
-/
import Canon.Braid.Arnold
import Canon.Lemmas.Braid.Arnold.Family

/-!
# The generators of Arnold's algebra

The generators of `Braid.ArnoldAlgebra n` satisfy Arnold's relations and generate the algebra.
-/

noncomputable section

namespace Braid.ArnoldAlgebra

variable {n : ℕ}

/-- The element of a pair does not depend on the order. -/
theorem arnoldExterior_symm (i j : Fin n) : arnoldExterior i j = arnoldExterior j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  rw [arnoldExterior, arnoldExterior, dif_neg h, dif_neg h.symm]
  congr 2
  exact Subtype.ext Sym2.eq_swap

/-- The element of a point and itself is zero. -/
theorem arnoldExterior_diag (i : Fin n) : arnoldExterior i i = 0 :=
  dif_pos rfl

/-- The elements of pairs anticommute and square to zero. -/
theorem arnoldExterior_mul (i j a b : Fin n) :
    arnoldExterior i j * arnoldExterior a b + arnoldExterior a b * arnoldExterior i j = 0 ∧
      arnoldExterior i j * arnoldExterior i j = 0 := by
  simp only [arnoldExterior]
  split_ifs <;> simp [ExteriorAlgebra.ι_add_mul_swap]

/-- The generators satisfy the relations. -/
theorem gen_isArnoldFamily : BraidArnold.IsArnoldFamily (gen (n := n)) where
  symm a b := congrArg _ (arnoldExterior_symm a b)
  self a := by rw [gen, arnoldExterior_diag, map_zero]
  sq a b := by rw [gen, ← map_mul, (arnoldExterior_mul a b a b).2, map_zero]
  comm a b c d := by
    rw [gen, gen, ← map_mul, ← map_mul, ← map_add, (arnoldExterior_mul a b c d).1, map_zero]
  arnold a b c := by
    simp only [gen, ← map_mul, ← map_add]
    rcases eq_or_ne a b with rfl | hab
    · simp [arnoldExterior_diag, arnoldExterior_symm c a, (arnoldExterior_mul a c a c).2]
    rcases eq_or_ne b c with rfl | hbc
    · simp [arnoldExterior_diag, arnoldExterior_symm b a, (arnoldExterior_mul a b a b).2]
    rcases eq_or_ne c a with rfl | hca
    · simp [arnoldExterior_diag, arnoldExterior_symm b c, (arnoldExterior_mul c b c b).2]
    rw [RingQuot.mkAlgHom_rel ℤ (ArnoldRel.threeTerm a b c hab hbc hca), map_zero]

/-- The generators generate the algebra. -/
theorem adjoin_range_gen :
    Algebra.adjoin ℤ (Set.range fun p : Fin n × Fin n => gen p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (ArnoldRel n) y
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact algebraMap_mem _ r
  | ι v =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | single p c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
      refine Subalgebra.smul_mem _ ?_ c
      obtain ⟨⟨i, j⟩, hp⟩ := Sym2.mk_surjective p.1
      have h : i ≠ j := fun e => p.2 (hp ▸ Sym2.mk_isDiag_iff.2 e)
      refine Algebra.subset_adjoin ⟨(i, j), ?_⟩
      simp only [gen, arnoldExterior, dif_neg h]
      exact congrArg _ (congrArg _ (congrArg (Finsupp.single · 1) (Subtype.ext hp)))
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end Braid.ArnoldAlgebra
