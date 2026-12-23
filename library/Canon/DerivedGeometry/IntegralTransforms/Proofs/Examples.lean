import Canon.DerivedGeometry.IntegralTransforms.Proofs.LinearFunctors
import Canon.DerivedGeometry.SimplicialPerfectStack.Proofs.Examples
import Canon.InfinityCat.EnvelopingAlgebra.Commutative.Proofs.Examples

/-!
# An integral transform on `Spec k`

The theorem on integral kernels makes the sheaves on `Spec k ×_k Spec k` the linear endofunctors
of the modules over `k`.  The proof rests on the theorem, so this file is kept apart from the
tests.

## Main results

* `IntegralKernelExamples.exists_isKernelTransform_point`
* `IntegralKernelExamples.not_subsingleton_linearQC_point`
-/

namespace IntegralKernelExamples

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

variable (k : Type u) [CommRing k]

/-- **An example.**  Over any commutative ring the integral transform from sheaves on
`Spec k ×_k Spec k` to the linear endofunctors of the modules over `k` exists and is an
equivalence. -/
theorem exists_isKernelTransform_point :
    ∃ Φ, IsKernelTransform (toPoint (point k)) (toPoint (point k)) Φ ∧
      InfinityCat.IsEquivalence Φ := by
  have hX : IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
    ⟨point.isDerivedStack k, DerivedGeometry.FurtherTheory.isPerfectQC_point k⟩
  obtain ⟨-, ⟨Φ, hΦ⟩, h⟩ :=
    qc_fibreProduct_linearFunctors_proved hX hX hX (toPoint (point k)) (toPoint (point k))
  exact ⟨Φ, hΦ, (h Φ hΦ).1⟩

/-- Over a nonzero ring there are two linear endofunctors of the modules at least: the transforms
of the unit and of zero are not isomorphic. -/
theorem not_subsingleton_linearQC_point [Nontrivial k] :
    ¬ Subsingleton ((linearQC (toPoint (point k))
      (pathReplacement.proj (toPoint (point k))) : SSet.{u + 1}) _⦋0⦌) := by
  intro hs
  obtain ⟨Φ, -, he⟩ := exists_isKernelTransform_point k
  obtain ⟨v, hv, -⟩ := point.exists_evaluation_trivialFibration_at k
  let s : point k ⟶ fibreProduct (toPoint (point k)) (toPoint (point k)) :=
    fibreProduct.lift (𝟙 _) (𝟙 _) rfl
  obtain ⟨a, b, hab⟩ := FurtherTheory.CommEnvelopingAlgebraExamples.exists_not_iso
    (fibreProduct (toPoint (point k)) (toPoint (point k))) ((simplicialPointsMap s).app _ v) (by
      rw [← hv, ← NatTrans.comp_app_apply, simplicialPointsMap_algebra])
  have := InfinityCat.isEquivalence_hoFunctor_map he
  exact hab ⟨(hoFunctor.map Φ).toFunctor.preimageIso
    (eqToIso (congrArg hoObj (hs.elim (Φ.app _ b) (Φ.app _ a))))⟩

end IntegralKernelExamples
