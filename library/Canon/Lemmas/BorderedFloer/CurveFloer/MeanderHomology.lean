/-
The homology of a meander differential.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.SquareZero
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

/-!
# The homology of a meander differential

A differential that is determined by a noncrossing matching and squares to zero is contracted by
the chains of the matching to its unmatched points.  If there is at most one of them, the homology
has the dimension of their number.

## Main results

* `BorderedFloer.CurveFloer.finrank_ker_eq_of_matching`
-/

open Matrix Module

namespace BorderedFloer.CurveFloer

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- An arc has two feet. -/
theorem IsMatching.card_eq {k : Type*} [CommRing k] {a b u : Finset ι} {R : Matrix ι ι k}
    (h : IsMatching a b u R) : a.card = b.card := by
  induction h with
  | empty => rfl
  | point i => rfl
  | @wrap a b R l r h hlr hin ih =>
    rw [Finset.card_insert_of_notMem fun hl => (hin l (Finset.mem_union_left _ hl)).1.false,
      Finset.card_insert_of_notMem fun hr => (hin r (Finset.mem_union_right _ hr)).2.false, ih]
  | @append a b u a' b' u' R R' h h' hlt ih ih' =>
    simp only [Finset.mem_union] at hlt
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, ih, ih'] <;>
      exact Finset.disjoint_left.2 fun x hx hx' =>
        (hlt x (by tauto) x (by tauto)).false

/-- If `D` squares to zero, its parts above the diagonal are those of the side matrix of a matching
and at most one point is unmatched, the homology of `D` has as dimension the number of unmatched
points. -/
theorem finrank_ker_eq_of_matching {a b u : Finset ι} {R D : Matrix ι ι (ZMod 2)}
    (hR : IsMatching a b u R) (hs : a ∪ b ∪ u = Finset.univ) (hu : u.card ≤ 1)
    (hdiag : ∀ x, D x x = 0) (hD : upperPart D = upperPart (sideMatrix R (lowerPart D)))
    (hsq : D * D = 0) :
    finrank (ZMod 2) (LinearMap.ker D.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range D.vecMulLinear) + u.card := by
  classical
  set X := lowerPart D
  set K := chainSum Rᵀ X
  have hd : meanderMatrix R X = D := by
    rw [meanderMatrix, ← hD, upperPart_add_lowerPart hdiag]
  have hs1 : (proj (a ∪ b ∪ u) : Matrix ι ι (ZMod 2)) = 1 := by
    rw [hs]; ext i j; simp [proj, Matrix.diagonal, Matrix.one_apply]
  have hp := (hR.perturbation X (isLower_lowerPart D) (by rw [hs1, one_mul])
    (by rw [hs1, mul_one])).2
  rw [hd, hsq, lowerPart_zero, mul_zero, zero_mul, add_zero, hs1] at hp
  have hE : D * K + K * D = 1 + (1 + K * X) * proj u * (1 + X * K) := by
    rw [hp]
    noncomm_ring
  set A := 1 + K * X
  set B := 1 + X * K
  set S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) (u.image fun p => B p)
  have hS : finrank (ZMod 2) S ≤ u.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hker : LinearMap.ker D.vecMulLinear ≤ LinearMap.range D.vecMulLinear ⊔ S := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hx
    have h := congrArg (fun M => x ᵥ* M) hE
    simp only [vecMul_add, vecMul_one, ← vecMul_vecMul, hx, zero_vecMul, zero_add] at h
    have hsum : x ᵥ* A ᵥ* proj u ᵥ* B = ∑ p ∈ u, (x ᵥ* A) p • B p := by
      ext j
      simp [Matrix.vecMul, dotProduct, proj, Matrix.diagonal, Finset.sum_ite_mem,
        Finset.sum_apply, smul_eq_mul]
    rw [Submodule.mem_sup]
    refine ⟨x ᵥ* K ᵥ* D, ⟨x ᵥ* K, rfl⟩, x ᵥ* A ᵥ* proj u ᵥ* B, ?_, ?_⟩
    · rw [hsum]
      exact Submodule.sum_mem _ fun p hp =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hp))
    · rw [h, add_assoc, ZModModule.add_self, add_zero]
  have hle : LinearMap.range D.vecMulLinear ≤ LinearMap.ker D.vecMulLinear := by
    rintro _ ⟨x, rfl⟩
    simp [vecMul_vecMul, hsq]
  have h1 := (Submodule.finrank_mono hker).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_add_finrank_ker D.vecMulLinear
  rw [Module.finrank_fintype_fun_eq_card] at h3
  obtain ⟨hab, hau, hbu⟩ := hR.disjoint
  have hcard : Fintype.card ι = 2 * a.card + u.card := by
    rw [← Finset.card_univ, ← hs, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨hau, hbu⟩), Finset.card_union_of_disjoint hab, ← hR.card_eq,
      two_mul]
  omega

end BorderedFloer.CurveFloer
