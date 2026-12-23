import Canon.LanglandsStatement.RankOne.Poincare.Laws
import Canon.LanglandsStatement.RankOne.Transform

/-!
# Transforms whose kernel has the laws of a Poincaré bundle

This is the Fourier transform in rank one for maps to the Picard stack of which only the values are
known.

## Main definitions

* `LanglandsStatement.HasPoincareKernel L a m F`: `F` is the integral transform of a sheaf with the
  laws of a Poincaré bundle.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k}

/-- A map `F` from `QCoh(LS)` to `QCoh(Pic_dR)`, both tensored over `QCoh(pt)`, that is the functor
`M ↦ p_*(q^* M ⊗ P)` of a sheaf `P` on `LS × Pic_dR` with the laws of a Poincaré bundle for `L`, `a`
and `m`.  If `P` is a Poincaré bundle and `Z` is `pt/𝔾_m`, it is a Fourier transform,
`IsFourierTransform L a m F`. -/
def HasPoincareKernel (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham) : Prop :=
  let LS := localSystems X Z
  let D := (picardPrestack X).deRham
  let qE := associativeMonoidal (Prestack.qcohProj (Prestack.prod LS D))
  ∃ (Φ : (deltaUnderlying 1 qE : SSet.{u + 1}) ⟶
      cocontinuousLinearFunctors.{u} (associativeMonoidal (Prestack.pointMonoidal k)) _ _)
    (K : (deltaUnderlying 1 qE : SSet.{u + 1}) _⦋0⦌),
    IsIntegralTransform.{u} (associativeMonoidal (Prestack.pointMonoidal k))
        (associativeMonoidal (Prestack.qcohProj LS))
        (Prestack.monoidalPullback (Prestack.toPoint LS))
        (Prestack.monoidalPullback (Prestack.toPoint D))
        (Prestack.monoidalPullback (Prestack.prod.fst LS D))
        (Prestack.monoidalPullback (Prestack.prod.snd LS D))
        (Prestack.monoidalPullback_proj (Prestack.prod.snd LS D)) Φ ∧
      HasPoincareLaws L a m ((associativeUnderlying _).app _ K) ∧
      F = (homVertexEquiv _ _).symm (Φ.app _ K).1

end LanglandsStatement

end
