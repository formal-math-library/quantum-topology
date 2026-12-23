/-
Differential operators as additive and as linear maps.
-/
import Canon.Lemmas.ComplementaryLemmas.DifferentialOperator.BaseChange
import Canon.RepresentationTheory.GeometricLanglands.Foundations.DModuleComplex

/-!
# Differential operators as additive and as linear maps

The differential operators of a commutative algebra `A` over `k` are defined once as additive maps
that commute with the scalars of `k`, the ring `DiffOpCat.DiffOps k A`, and once as `k`-linear maps,
the algebra `Algebra.diffOp k A`.  These are the same operators.

* `ComplementaryLemmas.LinearOperators.equivDiffOp`: the isomorphism of algebras.
-/

noncomputable section

universe u

open Algebra CategoryTheory DiffOpCat Module

namespace ComplementaryLemmas.LinearOperators

variable {k : Type*} {A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The orders of a linear map agree. -/
theorem mem_diffOpOrderLT_iff {n : ℕ} : ∀ {P : End k A},
    P ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) ↔ P.toAddMonoidHom ∈ diffOpsOfOrder A A A n := by
  induction n with
  | zero =>
    intro P
    rw [mem_diffOpOrderLT_succ, mem_diffOpsOfOrder_zero]
    exact forall_congr' fun a ↦ ⟨fun h ↦ AddMonoidHom.ext (LinearMap.congr_fun h),
      fun h ↦ LinearMap.ext fun f ↦ DFunLike.congr_fun h f⟩
  | succ n ih =>
    intro P
    rw [mem_diffOpOrderLT_succ, mem_diffOpsOfOrder_succ]
    exact forall_congr' fun a ↦ ih

/-- A differential operator is linear. -/
theorem apply_smul (P : DiffOps k A) (c : k) (f : A) : P.1 (c • f) = c • P.1 f := by
  have h := DFunLike.congr_fun ((mem_diffOps.1 P.2).1 c) f
  change P.1 (algebraMap k A c • f) - algebraMap k A c • P.1 f = 0 at h
  rw [algebraMap_smul, algebraMap_smul] at h
  exact sub_eq_zero.1 h

variable (k A) in
/-- **The differential operators that are additive maps are those that are linear maps.** -/
def equivDiffOp : DiffOps k A ≃ₐ[k] diffOp k A where
  toFun P := ⟨{ toFun := P.1, map_add' := map_add P.1, map_smul' := apply_smul P },
    (mem_diffOps.1 P.2).2.elim fun _ hn ↦ DiffOpBaseChange.mem_diffOp (mem_diffOpOrderLT_iff.2 hn)⟩
  invFun P := ⟨P.1.toAddMonoidHom, mem_diffOps.2 ⟨fun c ↦ AddMonoidHom.ext fun f ↦ by
    change P.1 (algebraMap k A c • f) - algebraMap k A c • P.1 f = 0
    rw [algebraMap_smul, algebraMap_smul, map_smul, sub_self], by
    obtain ⟨n, hn⟩ := DiffOpBaseChange.exists_mem_diffOpOrderLT P
    exact ⟨n, mem_diffOpOrderLT_iff.1 (DiffOpBaseChange.diffOpOrderLT_mono n.le_succ hn)⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' c := Subtype.ext (LinearMap.ext fun f ↦ algebraMap_smul A c f)

/-- The operators have the same values. -/
theorem equivDiffOp_apply (P : DiffOps k A) (f : A) : (equivDiffOp k A P).1 f = P.1 f :=
  rfl

end ComplementaryLemmas.LinearOperators
