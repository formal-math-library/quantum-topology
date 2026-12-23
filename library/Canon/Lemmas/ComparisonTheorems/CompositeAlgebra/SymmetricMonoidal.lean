import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.CompatibleTensor
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.KanExtension
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.GoodOfCompatible

/-!
# Cellular Kan extensions in symmetric monoidal categories

In a symmetric monoidal category with small colimits that its tensor product preserves in each
variable, an algebra over `Δⁿ_{/I}` is the operadic left Kan extension of its restriction to the
cellular objects if and only if it is composite.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isCellularKanExtension_iff_isComposite`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- The vertices of the slice of the cellular objects with an active morphism to `ξ` form a small
type. -/
theorem small_cellularSlice (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    Small.{0} ((cellularSlice ξ : SSet.{u}) _⦋0⦌) := by
  obtain ⟨e, -⟩ := exists_sliceIso ξ
  have : Small.{0} (DeltaN.{u} n) := small_of_injective ULift.down_injective
  have : Small.{0} (DeltaN.ActCell ξ) := inferInstanceAs (Small.{0} (Subtype _))
  exact small_of_injective (Opposite.unop_injective.comp
    (nerveEquiv.injective.comp (e.app (op ⦋0⦌)).toEquiv.injective))

/-- **Cellular Kan extensions in symmetric monoidal categories.**  If a symmetric monoidal category
is compatible with small colimits, then an algebra over `Δⁿ_{/I}` is the operadic left Kan extension
of its restriction to the cellular objects if and only if it is composite. -/
theorem isCellularKanExtension_iff_isComposite {E : Type u} [Category.{0} E] {P : E ⥤ FinPtd.{u}}
    {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} (hp : IsDeltaOfSymmetric (nerveMap P) p)
    (hP : IsSymmetricMonoidal (nerveMap P))
    (hcol : ∀ K : SSet.{u}, Small.{0} (K _⦋0⦌) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) (nerveMap P))
    {M : NDelta.over.{u} I ⟶ C} (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    IsCellularKanExtension p I M ↔ DeltaAlg.IsComposite p I M := by
  have hp' : IsDeltaMonoidal n p := hp.elim fun _ sq => isDeltaMonoidal_of_isPullback_cut sq hP
  have : Small.{0} (DeltaN.{u} 1) := small_of_injective ULift.down_injective
  refine (isComposite_iff_of_preservesColimitsOfShape hp' (fun k D r hr => ?_)
    (fun k D r t Y T sq hT ξ => ?_) hM).symm
  · obtain ⟨_, sq'⟩ := hp.of_isUnderlyingMonoidal hr
    exact hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq' hP
      (hcol _ (small_of_injective (Opposite.unop_injective.comp nerveEquiv.injective)))
  · obtain ⟨_, sq'⟩ := hp.of_isUnderlyingMonoidal ⟨hp', t, sq⟩
    exact preservesColimitsOfShape_of_isBinaryTensor sq'
      (fun _ he => isCoCartesianEdge_app_of_isPullback P sq' hP.isCoCartesianFibration he)
      (hcol _ (small_cellularSlice ξ)) hT

end ComparisonTheorems.CompositeAlgebra
