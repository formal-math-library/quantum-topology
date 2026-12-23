import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sums over colourings of a forest and duality

The S-matrix of a ribbon fusion category over the complex numbers at the dual of one colour is the
complex conjugate.  A forest has a colouring of its vertices by two colours, so a sum over
colourings of products of entries of the S-matrix over the edges, with weights that are the same on
dual colours, is the sum with the conjugate entries.

## Main results

* `Canon.sum_prod_conj_sMatrix`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C]

open GrothendieckRing (dualClass)

/-- The S-matrix at a dual class is the complex conjugate. -/
theorem conj_sMatrix [Finite (SimpleClass C)] (X Y : SimpleClass C) :
    conj (sMatrix ℂ C X Y) = sMatrix ℂ C X (dualClass ℂ Y) :=
  map_sMatrix_conj (RingHom.id ℂ) (RingHom.id ℂ) (sMatrix ℂ C) (fun _ _ => rfl) X Y

open Classical in
/-- **Conjugating the S-matrix on a forest.** -/
theorem sum_prod_conj_sMatrix [Fintype (SimpleClass C)] {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsAcyclic) (a : Fin m → SimpleClass C → ℂ) (ha : ∀ i s, a i (dualClass ℂ s) = a i s) :
    ∑ f : Fin m → SimpleClass C, (∏ i, a i (f i)) *
        ∏ i, ∏ j, (if i < j ∧ T.Adj i j then conj (sMatrix ℂ C (f i) (f j)) else 1) =
      ∑ f : Fin m → SimpleClass C, (∏ i, a i (f i)) *
        ∏ i, ∏ j, if i < j ∧ T.Adj i j then sMatrix ℂ C (f i) (f j) else 1 := by
  let κ := hT.coloringTwo
  let D : Equiv.Perm (SimpleClass C) :=
    Function.Involutive.toPerm (dualClass ℂ) (GrothendieckRing.dualClass_dualClass ℂ)
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => if κ i = 0 then D else Equiv.refl _) _ _
    fun f => ?_
  change Fin m → SimpleClass C at f
  have hf : ∀ i, (if κ i = 0 then D else Equiv.refl _) (f i) =
      if κ i = 0 then dualClass ℂ (f i) else f i := fun i => by split_ifs <;> rfl
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, hf]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
  · split_ifs
    exacts [(ha i _).symm, rfl]
  · by_cases h : i < j ∧ T.Adj i j
    · have hκ : κ i ≠ κ j := κ.valid h.2
      rw [if_pos h, if_pos h]
      by_cases hi : κ i = 0
      · rw [if_pos hi, if_neg (hi ▸ hκ.symm), sMatrix_comm, conj_sMatrix, sMatrix_comm]
      · rw [if_neg hi, if_pos (by omega), conj_sMatrix]
    · rw [if_neg h, if_neg h]

end Canon

end
