/-
Tensor products of families of topological vector spaces over a supermanifold.
-/
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal

/-!
# Tensor products of families over a supermanifold

The functions are the unit of the tensor product of families, two tensor products of the same
families are isomorphic in one way, and a tensor product kills nothing that some balanced bilinear
map keeps.

## Main results

* `Checks.TensorFamilies.isTensor_smulBilinear`: the functions are the unit.
* `Checks.TensorFamilies.exists_inverse_of_isTensor`: uniqueness.
* `Checks.TensorFamilies.eq_zero_of_isTensor`: what a tensor product kills.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Checks.TensorFamilies

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W W' : ModuleSheaf S}

/-- The action of functions on the sections of a family. -/
def smulBilinear (V : ModuleSheaf S) : Bilinear (functionsSheaf S) V V where
  app U := (Algebra.lsmul ℝ ℝ (V.sections U) :
    S.functions U →ₐ[ℝ] Module.End ℝ (V.sections U)).toLinearMap
  continuous U := V.continuous_smul U
  natural {_ U'} h x y := (V.restrict_smul h (show S.functions U' from x) y).symm
  app_smul_left U a x y := mul_smul a (show S.functions U from x) y
  app_smul_right U a x y := by
    suffices ∀ x : S.functions U, x • a • y =
        evenPart a • x • y + oddComponent a • (S.functions U).parity x • y from this x
    intro x
    rw [← mul_smul, mul_eq_evenPart_mul_add x a, add_smul, mul_smul, mul_smul]
  app_parity U x y := V.parity_smul U (show S.functions U from x) y

/-- **The functions are the unit of the tensor product**: their action exhibits a family as its
tensor product with the functions. -/
theorem isTensor_smulBilinear (V : ModuleSheaf S) : (smulBilinear V).IsTensor := by
  intro W b
  have hlin : ∀ U (a : S.functions U) y,
      b.app U (1 : S.functions U) (a • y) = a • b.app U (1 : S.functions U) y := fun U a y => by
    refine (b.app_smul_right U a (1 : S.functions U) y).trans ?_
    rw [show (functionsSheaf S).parity U (1 : S.functions U) = (1 : S.functions U) from
      map_one (S.functions U).parity, ← add_smul, evenPart_add_oddComponent]
  let L : Operator V W :=
    { app := fun U => b.app U (1 : S.functions U)
      continuous := fun U => (b.continuous U).comp (continuous_const.prodMk continuous_id)
      natural := fun {U U'} h y => by
        have e := b.natural h (1 : S.functions U') y
        rwa [show (functionsSheaf S).restrict h (1 : S.functions U') = (1 : S.functions U) from
          map_one (S.restrict h).toAlgHom] at e
      map_smul := hlin
      map_parity := fun U y => by
        have e := b.app_parity U (1 : S.functions U) y
        rw [show (functionsSheaf S).parity U (1 : S.functions U) = (1 : S.functions U) from
          map_one (S.functions U).parity] at e
        exact e.symm }
  refine ⟨L, fun U x y => ?_, fun L' hL' => Operator.ext (funext fun U =>
    LinearMap.ext fun y => ?_)⟩
  · refine (hlin U x y).trans ((b.app_smul_left U x (1 : S.functions U) y).symm.trans ?_)
    exact congrArg (fun z => b.app U z y) (mul_one (show S.functions U from x))
  · exact (congrArg (L'.app U) (one_smul (S.functions U) y).symm).trans
      (hL' U (1 : S.functions U) y)

/-- **Tensor products are unique**: between two tensor products of the same families there is an
isomorphism which takes one bilinear map to the other. -/
theorem exists_inverse_of_isTensor {m : Bilinear V V' W} {m' : Bilinear V V' W'} (h : m.IsTensor)
    (h' : m'.IsTensor) : ∃ (L : Operator W W') (L' : Operator W' W), L'.comp L = Operator.id W ∧
      L.comp L' = Operator.id W' ∧ ∀ U x y, L.app U (m.app U x y) = m'.app U x y := by
  obtain ⟨L, e, -⟩ := h W' m'
  obtain ⟨L', e', -⟩ := h' W m
  refine ⟨L, L', ?_, ?_, e⟩
  · exact (h W m).unique (fun U x y => by simp [Operator.comp, e, e']) fun U x y => rfl
  · exact (h' W' m').unique (fun U x y => by simp [Operator.comp, e, e']) fun U x y => rfl

/-- **A tensor product kills nothing that a bilinear map keeps.** -/
theorem eq_zero_of_isTensor {m : Bilinear V V' W} (h : m.IsTensor) (b : Bilinear V V' W')
    {U : Opens S.space} {x : V.sections U} {y : V'.sections U} (hxy : m.app U x y = 0) :
    b.app U x y = 0 := by
  obtain ⟨L, e, -⟩ := h W' b
  rw [← e, hxy, map_zero]

/-- No bilinear map to a family without a global section other than zero exhibits it as the tensor
product of the functions with a family that has one. -/
theorem not_isTensor_of_eq_zero {m : Bilinear (functionsSheaf S) V W}
    (hW : ∀ z : W.sections ⊤, z = 0) {y : V.sections ⊤} (hy : y ≠ 0) : ¬ m.IsTensor := fun h =>
  hy ((one_smul (S.functions ⊤) y).symm.trans
    (eq_zero_of_isTensor h (smulBilinear V) (x := (1 : S.functions ⊤)) (hW _)))

end Checks.TensorFamilies
