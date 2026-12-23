import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibrePullback

/-!
# The singularities of a stack over a point, read on classes of one chart

Let `cl` be classes of degree two on an affine smooth over a prestack that separate the
functionals at its points. A point of the singularities of the prestack over a dg point through
that affine is then given by its values at `cl`, and inverse images apply the map of values to
them. For the classes of the coordinates of a derived fibre of a smooth algebra these values are
the vectors annihilating the tangent map of the equations
(`DerivedGeometry.DerivedFibrePresentation.exists_coordinateFunctionals`).

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.3 and 8.2.

## Main results

* `DerivedGeometry.Prestack.injective_singularityFibre_values`
* `DerivedGeometry.Prestack.exists_singularityFibre_values_iff`
* `DerivedGeometry.Prestack.isPullbackFunctional_iff_values`
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
  (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
  {ι : Type*} (c : SmoothChartAt Y w)
  (cl : ι → DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1)
include hT hft hqs

/-- A point of the singularities is determined by its values at separating classes of one chart. -/
theorem injective_singularityFibre_values
    (hinj : Function.Injective fun (Λ : DG.singularityFunctionals (c.eval ev)) i => Λ.1 (cl i)) :
    Function.Injective fun (A : chartFunctionals Y w ev) i => (A.1 c).1 (cl i) :=
  hinj.comp (bijective_singularityFibre_chart hT hft hqs ev c).1

/-- The values at classes of one chart of the points of the singularities are those of the
functionals on that chart. -/
theorem exists_singularityFibre_values_iff (lam : ι → K) :
    (∃ A : chartFunctionals Y w ev, ∀ i, (A.1 c).1 (cl i) = lam i) ↔
      ∃ Λ : DG.singularityFunctionals (c.eval ev), ∀ i, Λ.1 (cl i) = lam i :=
  ((bijective_singularityFibre_chart hT hft hqs ev c).2.exists
    (p := fun Λ : DG.singularityFunctionals (c.eval ev) => ∀ i, Λ.1 (cl i) = lam i)).symm

/-- **Inverse images in the values at classes of one chart.** -/
theorem isPullbackFunctional_iff_values {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {g : Edge w w'}
    {d : Edge c.chart.1 w'}
    {ψ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1}
    (hψ : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ d.edge)
    (hd : Nonempty (Edge.CompStruct c.edge g d)) {K' : Type u} [CommRing K']
    {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'} {γ : K →+* K'}
    (hev : ∀ χ, (algebraEdge χ).edge = (dgPoints.algebra Y).app _ g.edge →
      ∀ x, γ (ev x) = ev' (zeroHomologyMap χ x))
    (hinj : Function.Injective fun (Λ : DG.singularityFunctionals
        ((⟨c.chart, d, ψ, hψ⟩ : SmoothChartAt Y w').eval ev')) i => Λ.1 (cl i))
    (A : chartFunctionals Y w ev) (A' : chartFunctionals Y w' ev') :
    IsChartPullback g γ A A' ↔
      ∀ i, (A'.1 ⟨c.chart, d, ψ, hψ⟩).1 (cl i) = γ ((A.1 c).1 (cl i)) := by
  refine ⟨fun hA i => hA.2 c d ψ hψ hd _, fun hA => ?_⟩
  obtain ⟨Λ, hΛ⟩ := exists_pushFunctional hev hψ hd A
  have e : A'.1 ⟨c.chart, d, ψ, hψ⟩ = Λ :=
    hinj (funext fun i => (hA i).trans (hΛ (cl i)).symm)
  exact ⟨hev, apply_push_eq_of_push hT hft hqs hev A A' (c₀ := c) (hφ₀ := hψ) hd
    fun ξ => (congrArg (fun L => L.1 ξ) e).trans (hΛ ξ)⟩

end DerivedGeometry.Prestack

end
