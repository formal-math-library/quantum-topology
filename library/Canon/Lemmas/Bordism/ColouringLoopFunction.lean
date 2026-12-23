/-
The loop functions of the colouring theory.
-/
import Canon.Bordism.CircleForm
import Canon.Lemmas.Bordism.ColouringSurfaceTheory
import Canon.Lemmas.Bordism.LoopSurface
import Canon.Lemmas.Bordism.PureTensor
import Canon.Lemmas.Bordism.TorusSum

/-!
# The loop functions of the colouring theory

In the colouring theory with `n` colours (`BordismB.UnitarySurfaceTheory.colouring n`) the
vectors `x_i` of the basis of the space of the circle indexed by the colours are fixed by the
involution of that space, and the partition function of the connected surfaces of genus `g` with
`m` boundary circles is the sum over the colours `i` of `x_i ⊗ ⋯ ⊗ x_i`, whatever the genus: a
connected surface has only constant colourings.
-/

open CategoryTheory MonoidalCategory

open scoped TensorProduct ComplexConjugate

noncomputable section

namespace BordismB

open ClosedOrientedManifold Colouring

namespace UnitarySurfaceTheory

open ColouringSurface

/-- The basis of the colours is real: its vectors are fixed by the involution of the space of
the circle. -/
theorem colouring_circleStar_basis (n : ℕ) (i : Fin n) :
    (colouring n).circleStar (colouringBasis n i) = colouringBasis n i := by
  classical
  have hc : ConnectedSpace circle.carrier := connectedSpace_circle
  unfold circleStar
  rw [LinearIsometryEquiv.symm_apply_eq, colouringBasis_apply]
  refine WithLp.ofLp_injective 2 (funext fun c => ?_)
  obtain ⟨a, rfl⟩ := (constEquivOfConnected (Fin n) circle).surjective c
  change conj (basisVector n circle (LocallyConstant.const circle.carrier i)
      (LocallyConstant.const circle.carrier a)) =
    basisVector n circle (LocallyConstant.const circle.carrier i)
      (LocallyConstant.const circle.carrier a)
  by_cases h : (LocallyConstant.const circle.carrier a : LocallyConstant circle.carrier (Fin n)) =
      LocallyConstant.const circle.carrier i
  · rw [h, basisVector_apply_self, map_one]
  · rw [basisVector_apply_of_ne circle h, map_zero]

/-- In the colouring theory the pure tensor of `m` copies of the vector of the colour `i` is the
basis vector of the constant colouring of colour `i` of the `m` circles. -/
theorem colouring_pureTensor_basis (n : ℕ) (i : Fin n) : ∀ m : ℕ,
    (colouring n).pureTensor (fun _ : Fin m => colouringBasis n i) =
      basisVector n (BraidRep.tensorPow circle m)
        (LocallyConstant.const (BraidRep.tensorPow circle m).carrier i)
  | 0 => by
    refine WithLp.ofLp_injective 2 (funext fun c => ?_)
    have hc : c = LocallyConstant.const (BraidRep.tensorPow circle 0).carrier i :=
      (eq_emptyColouring c).trans (eq_emptyColouring _).symm
    rw [hc]
    exact (basisVector_apply_self (BraidRep.tensorPow circle 0) _).symm
  | m + 1 => by
    classical
    rw [pureTensor_succ]
    have h := colouring_pureTensor_basis n i m
    change (colouring n).tensor circle (BraidRep.tensorPow circle m)
      (colouringBasis n i ⊗ₜ[ℂ] (colouring n).pureTensor fun _ : Fin m => colouringBasis n i) = _
    rw [h, colouringBasis_apply]
    refine WithLp.ofLp_injective 2 (funext fun C => ?_)
    refine (tensorEquiv_tmul circle (BraidRep.tensorPow circle m) _ _ C).trans ?_
    have hconst : sumEquiv (Fin n) circle (BraidRep.tensorPow circle m)
        (LocallyConstant.const (BraidRep.tensorPow circle (m + 1)).carrier i) =
        (LocallyConstant.const circle.carrier i,
          LocallyConstant.const (BraidRep.tensorPow circle m).carrier i) :=
      (Equiv.symm_apply_eq _).1 (sumEquiv_symm_const circle (BraidRep.tensorPow circle m) i)
    by_cases hC : C = LocallyConstant.const (BraidRep.tensorPow circle (m + 1)).carrier i
    · rw [hC, hconst]
      exact (congrArg₂ (· * ·) (basisVector_apply_self circle _)
        (basisVector_apply_self (BraidRep.tensorPow circle m) _)).trans
          ((mul_one 1).trans (basisVector_apply_self (BraidRep.tensorPow circle (m + 1)) _).symm)
    · refine Eq.trans ?_ (basisVector_apply_of_ne (BraidRep.tensorPow circle (m + 1)) hC).symm
      by_cases h1 : (sumEquiv (Fin n) circle (BraidRep.tensorPow circle m) C).1 =
          LocallyConstant.const circle.carrier i
      · by_cases h2 : (sumEquiv (Fin n) circle (BraidRep.tensorPow circle m) C).2 =
            LocallyConstant.const (BraidRep.tensorPow circle m).carrier i
        · exact absurd ((Equiv.injective _) ((Prod.ext h1 h2).trans hconst.symm)) hC
        · rw [basisVector_apply_of_ne (BraidRep.tensorPow circle m) h2, mul_zero]
      · rw [basisVector_apply_of_ne circle h1, zero_mul]

/-- In the colouring theory with `n` colours the partition function of the connected surfaces of
genus `g` with `m` boundary circles is the sum over the colours `i` of the pure tensors
`x_i ⊗ ⋯ ⊗ x_i` of the vector of the colour `i`: a connected surface has only constant
colourings. -/
theorem colouring_loopFunction (n g m : ℕ) :
    (colouring n).loopFunction g m =
      ∑ i, (colouring n).pureTensor (fun _ : Fin m => colouringBasis n i) := by
  obtain ⟨S, hS⟩ := Hom.exists_rep (loopSurface g m)
  have hc : ConnectedSpace S.carrier :=
    connectedSpace_of_compCount_mk S (by rw [hS]; exact compCount_loopSurface g m)
  unfold loopFunction
  rw [← hS]
  exact (vector_mk_of_connectedSpace S).trans
    (Finset.sum_congr rfl fun i _ => (colouring_pureTensor_basis n i m).symm)

end UnitarySurfaceTheory

end BordismB
