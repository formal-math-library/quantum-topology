import Canon.Geometry.Manifold.FlatConnection.DeRham
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

open Bundle MulOpposite
open scoped Manifold

namespace PrincipalBundle.Widening

/-- Width of the adjoint bundle in its base: the trivial principal `ℂˣ`-bundle over the real line,
with the right action `(x, g)·h = (x, gh)`, has the constant map `p ↦ 1` (a nonzero point, since
the fibre over `0` is not empty) in its adjoint fibre `(ad P)_0`; and its base, the line, is not
compact, so it is not the closed surface over which the source takes `P_φ`.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
theorem adjointFiber_trivial_line :
    (letI : MulAction ℂˣᵐᵒᵖ (TotalSpace ℂˣ (Trivial ℝ ℂˣ)) :=
      { smul := fun h p ↦ TotalSpace.mk p.proj ((p.snd : ℂˣ) * unop h)
        one_smul := fun p ↦ congrArg (TotalSpace.mk p.proj) (mul_one (p.snd : ℂˣ))
        mul_smul := fun a b p ↦
          congrArg (TotalSpace.mk p.proj) (mul_assoc (p.snd : ℂˣ) (unop b) (unop a)).symm }
    letI P : PrincipalBundle.{0} ℂˣ ℝ :=
      { E := TotalSpace ℂˣ (Trivial ℝ ℂˣ)
        continuousSMul := ⟨(Trivial.homeomorphProd ℝ ℂˣ).symm.continuous.comp <|
          ((Trivial.homeomorphProd ℝ ℂˣ).continuous.comp continuous_snd).fst.prodMk <|
            ((Trivial.homeomorphProd ℝ ℂˣ).continuous.comp continuous_snd).snd.mul
              (continuous_unop.comp continuous_fst)⟩
        proj := TotalSpace.proj
        proj_smul := fun _ _ ↦ rfl
        exists_trivialization := fun b ↦
          ⟨Trivial.trivialization ℝ ℂˣ, Set.mem_univ b, fun _ _ _ ↦ rfl⟩ }
    (fun _ ↦ (1 : ℂ) : P.proj ⁻¹' {(0 : ℝ)} → GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) ∈
      P.adjointFiber 𝓘(ℝ, ℂ) (0 : ℝ)) ∧ ¬ CompactSpace ℝ := by
  have hAd : ∀ (h : ℂˣ) (a : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ),
      LieGroup.adjoint 𝓘(ℝ, ℂ) ℂˣ h a = a := by
    intro h a
    have hc : (fun k : ℂˣ ↦ h * k * h⁻¹) = id := funext fun k ↦ by
      rw [mul_comm h k, mul_assoc, mul_inv_cancel, mul_one, id]
    unfold LieGroup.adjoint
    rw [hc, mfderiv_id]
    rfl
  refine ⟨?_, not_compactSpace_iff.2 inferInstance⟩
  intro g p
  exact (hAd g⁻¹ _).symm

end PrincipalBundle.Widening
