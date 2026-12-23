import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Chart
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GluingClasses

/-!
# Trivialised torsors are determined in a chart

As a chart and the complement of the graphs cover `X × Spec R`, a torsor trivialised on the
complement is the same as one on the chart trivialised outside the graphs.  So the admissible
lattices in a chart are the trivialised torsors.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.restrict_bijective`
* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.existsUnique_lattice_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian (IsOpenPair isPullback_of_preimage)

namespace AlgebraicGeometry.BeilinsonDrinfeld.Chart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] {R : Type u} [CommRing R] [Algebra k R] {𝒲 : ChartFamily X}
  {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I} (C : Chart 𝒲 x)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- **Restriction to a chart is bijective** on isomorphism classes of trivialised torsors. -/
theorem restrict_bijective : Function.Bijective (C.restrict (H := H)) := by
  have : Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom := by
    show Flat (Spec.map (CommRingCat.ofHom (algebraMap k H)))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  have := C.isPointChart.isOpenImmersion
  have hK : IsOpenImmersion (algHomEquivSpec (IsScalarTower.toAlgHom k C.S C.K)).left := by
    rw [algHomEquivSpec_left]
    exact IsOpenImmersion.of_isLocalization C.eqn
  have hO : IsOpenImmersion (openInclusion (offGraphs x)).left :=
    inferInstanceAs (IsOpenImmersion (offGraphs x).ι)
  refine BeilinsonDrinfeldGrassmannian.pullback_bijective
    (isPullback_of_preimage C.offChartMap_comp_inclusion.symm fun z p hp => ?_)
    ⟨C.isPointChart.isOpenImmersion, hO, fun p => ?_⟩
  · have hz : (chartMap R (𝒲.w C.h) C.a).left z ∈ offGraphs x := hp ▸ p.2
    exact (Set.ext_iff.1 (C.isPointChart.range_algebraMap_eq_preimage (K := C.K)
      C.isGraphChart_coordinate fun _ => C.mem_sections) z).2 hz
  · exact (C.isPointChart.mem_range_or_mem_offGraphs p).imp id fun h => ⟨⟨p, h⟩, rfl⟩

/-- **Every admissible lattice in a chart is the lattice of exactly one trivialised torsor.** -/
theorem existsUnique_lattice_eq (𝔐 : HopfAlgebra.MatrixModel k H)
    {Λ : Submodule C.S (Fin 𝔐.n → C.K)} (hΛ : HopfAlgebra.IsFrameLattice Λ)
    (hadm : HopfAlgebra.IsAdmissible k 𝔐.c Λ) :
    ∃! cls, C.lattice 𝔐 cls = Λ :=
  (Function.Bijective.existsUnique_iff C.restrict_bijective).1
    (𝔐.existsUnique_classLattice_eq hΛ hadm)

end AlgebraicGeometry.BeilinsonDrinfeld.Chart
