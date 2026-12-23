/-
Pairs on a four-manifold whose almost complex structures are joined off a finite set.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Curves

/-!
# Pairs joined off a finite set

A finite set of a compact four-manifold may be used in place of an embedded one-manifold to show
that two pairs are homologous.

## Main results

* `FloerAnalysis.AlmostComplexPair.homologous_of_finite`: pairs joined off a finite set.
-/

open scoped Manifold ContDiff
open Set

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

theorem LiesOnSmoothCurves.of_finite {K : Set X} (hK : K.Finite) :
    LiesOnSmoothCurves (𝓡∂ 4) K :=
  ⟨K, hK.countable.to_subtype, fun x _ => x, fun _ => univ,
    fun _ => ⟨isOpen_univ, contMDiffOn_const⟩,
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_univ _, rfl⟩⟩

/-- **Pairs joined off a finite set** are homologous. -/
theorem AlmostComplexPair.homologous_of_finite [IsManifold (𝓡∂ 4) ∞ X] [CompactSpace X] [T2Space X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {S S' : AlmostComplexPair oX} {K : Set X} (hK : K.Finite)
    (hP : (S.punctures : Set X) ∪ S'.punctures ⊆ K)
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX Kᶜ H) (h01 : ∀ x ∉ K, H 0 x = S.J x ∧ H 1 x = S'.J x) :
    S.Homologous S' :=
  homologous_of_liesOnSmoothCurves hK.isClosed (.of_finite hK) hP hH h01

end FloerAnalysis
