import Canon.FoamCategories.Webster.Proofs.CapBox

/-!
# What is killed in the box of a cap, as a subspace

The diagrams of words whose reflections are killed in the box of a cap form a subspace that is a
right ideal and contains the violated diagrams.

## Main definitions

* `FloerLinks.Webster.CupFirst.boxSubmodule`: the subspace.

## Main statements

* `FloerLinks.Webster.CupFirst.mul_mem_boxSubmodule`: it is a right ideal.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open FloerLinks.Webster.Stendhal (boxLabels)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)]
  (hg : Finsupp.toMultiset g = capContent C w lamPlus j) (hQ : IsParameterPolynomials C Q)

variable (C Q D w lamPlus) in
/-- What is killed in the box, as a subspace. -/
def boxSubmodule : Submodule k (Canon.StendhalAlgebra hQ.toOther
    (boxLabels lamPlus j) g) where
  carrier := boxRelations C Q D w lamPlus j hg hQ
  zero_mem' := by
    simp only [boxRelations, Set.mem_ofPred_eq]
    rw [map_zero, map_zero, map_zero]
    exact zero_mem _
  add_mem' {a b} ha hb := by
    simp only [boxRelations, Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, map_add, map_add]
    exact add_mem ha hb
  smul_mem' c a ha := by
    simp only [boxRelations, Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, map_smul, map_smul, Algebra.smul_def]
    exact Submodule.smul_mem _ _ ha

omit [Fintype I] [DecidableEq I] in
/-- It has the elements of the relations of the box. -/
theorem coe_boxSubmodule :
    (boxSubmodule C Q D w lamPlus hg hQ : Set _) = boxRelations C Q D w lamPlus j hg hQ := rfl

omit [Fintype I] [DecidableEq I] in
/-- It is a right ideal. -/
theorem mul_mem_boxSubmodule {r} (hr : r ∈ boxSubmodule C Q D w lamPlus hg hQ)
    (b : Canon.StendhalAlgebra hQ.toOther (boxLabels lamPlus j) g) :
    r * b ∈ boxSubmodule C Q D w lamPlus hg hQ := by
  show r * b ∈ boxRelations C Q D w lamPlus j hg hQ
  change r ∈ boxRelations C Q D w lamPlus j hg hQ at hr
  simp only [boxRelations, Set.mem_ofPred_eq] at hr ⊢
  rw [map_mul, map_mul, TensorProductAlgebra.flip_mul]
  exact Submodule.smul_mem _ _ hr

omit [Fintype I] [DecidableEq I] in
/-- It contains what vanishes modulo violated diagrams. -/
theorem mem_boxSubmodule_of_ofStendhal_eq_zero {v}
    (h : Canon.TensorProductAlgebra.ofStendhal hQ.toOther (boxLabels lamPlus j) g v = 0) :
    v ∈ boxSubmodule C Q D w lamPlus hg hQ := by
  show v ∈ boxRelations C Q D w lamPlus j hg hQ
  simp only [boxRelations, Set.mem_ofPred_eq]
  rw [h, map_zero, map_zero]
  exact zero_mem _

end FloerLinks.Webster.CupFirst

end
