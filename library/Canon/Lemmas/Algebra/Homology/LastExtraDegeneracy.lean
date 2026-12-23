/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/ExtraDegeneracy.lean
  Copyright (c) 2022 Joël Riou. Authors: Joël Riou
-/
/-
Contractibility from an extra degeneracy at the last vertex.
-/
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Module.BigOperators

/-!
# Extra degeneracies at the last vertex

An augmented simplicial object with an extra degeneracy that is a section of the last face, as
that of the nerve of a category with a terminal object, has an alternating face map complex that
is homotopy equivalent to its point.  Mathlib's `SimplicialObject.Augmented.ExtraDegeneracy` is
the same at the first vertex.

## Main definitions

* `CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy`: the extra degeneracy.
* `CategoryTheory.SimplicialObject.Augmented.LastExtraDegeneracy.homotopyEquiv`: the equivalence.
-/

open CategoryTheory Category Limits Simplicial Opposite AlgebraicTopology

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type*} [Category* C] (X : SimplicialObject.Augmented C)

/-- An extra degeneracy at the last vertex of an augmented simplicial object. -/
structure LastExtraDegeneracy where
  /-- The section of the augmentation. -/
  s' : point.obj X ⟶ (drop.obj X) _⦋0⦌
  /-- The extra degeneracies. -/
  s : ∀ n : ℕ, (drop.obj X) _⦋n⦌ ⟶ (drop.obj X) _⦋n + 1⦌
  s'_comp_ε : s' ≫ X.hom.app (op ⦋0⦌) = 𝟙 _
  s₀_comp_δ₀ : s 0 ≫ (drop.obj X).δ 0 = X.hom.app (op ⦋0⦌) ≫ s'
  s_comp_δ_last : ∀ n : ℕ, s n ≫ (drop.obj X).δ (Fin.last (n + 1)) = 𝟙 _
  s_comp_δ_castSucc : ∀ (n : ℕ) (i : Fin (n + 2)),
    s (n + 1) ≫ (drop.obj X).δ i.castSucc = (drop.obj X).δ i ≫ s n

namespace LastExtraDegeneracy

variable {X} [Preadditive C] [HasZeroObject C]

attribute [local simp] s'_comp_ε s_comp_δ_last s_comp_δ_castSucc s₀_comp_δ₀

/-- With an extra degeneracy at the last vertex the alternating face map complex is homotopy
equivalent to the point. -/
noncomputable def homotopyEquiv (ed : LastExtraDegeneracy X) :
    HomotopyEquiv (AlternatingFaceMapComplex.obj (drop.obj X))
      ((ChainComplex.single₀ C).obj (point.obj X)) where
  hom := AlternatingFaceMapComplex.ε.app X
  inv := (ChainComplex.fromSingle₀Equiv _ _).symm (by exact ed.s')
  homotopyInvHomId := Homotopy.ofEq (by
    ext
    simp [dsimp% ChainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := AlternatingFaceMapComplex.obj X.left)])
  homotopyHomInvId :=
    { hom i := Pi.single (i + 1) (((-1 : ℤ) ^ i) • ed.s i)
      zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
      comm i := by
        cases i with
        | zero =>
          rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
          have h₁ : ed.s 0 ≫ X.left.δ 1 = 𝟙 _ := ed.s_comp_δ_last 0
          have h₀ : ed.s 0 ≫ X.left.δ 0 = X.hom.app (op ⦋0⦌) ≫ ed.s' := ed.s₀_comp_δ₀
          simp [dsimp% ChainComplex.fromSingle₀Equiv_symm_apply_f_zero
            (C := AlternatingFaceMapComplex.obj X.left), h₀, h₁]
        | succ i =>
          rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
          have h₁ : ed.s (i + 1) ≫ X.left.δ (Fin.last (i + 2)) = 𝟙 _ := ed.s_comp_δ_last (i + 1)
          have h₂ : ∀ j : Fin (i + 2),
              ed.s (i + 1) ≫ X.left.δ j.castSucc = X.left.δ j ≫ ed.s i := ed.s_comp_δ_castSucc i
          simp [Fin.sum_univ_castSucc (n := i + 2), Preadditive.sum_comp,
            Preadditive.comp_sum, pow_succ, smul_smul, Finset.smul_sum, mul_comm, h₁, h₂, ← pow_add] }

end LastExtraDegeneracy

end CategoryTheory.SimplicialObject.Augmented
