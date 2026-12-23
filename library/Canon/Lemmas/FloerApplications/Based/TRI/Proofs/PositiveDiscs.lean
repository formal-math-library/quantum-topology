/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.PositiveDiscs

/-!
# Discs seen at test points that meet every region, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.PositiveDiscs`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j : Fin N}

include Δ in
/-- Where `D₀` meets every region of a pair the discs with any end are seen at `D₀`. -/
theorem hasPositiveDiscsAt_of_meetsEveryRegion (hij : i ≠ j) {D₀ : Set D.Surface}
    (hreg : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) D₀) (p : D.Generator i j) :
    D.HasPositiveDiscsAt D₀ p := by
  rintro p p' e - w hw hne
  have hc : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  by_contra hno
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨J₁, hJ₁⟩ := Δ.exists_isNearlySymmetric
  have hpath := Δ.isNearlySymmetricPathFor_complexStructurePath
  obtain ⟨C, hC⟩ := exists_energy_le_mul (a := range ∘ D.curve i) (b := range ∘ D.curve j) G
    (hc i) (hc j)
    (isChartNull_iUnion fun k => (isChartNull_range (D.curve_isSmoothEmbedding i k).contMDiff).union
      (isChartNull_range (D.curve_isSmoothEmbedding j k).contMDiff))
    (Δ.pairData i j hij).meetsEveryRegion (hJ₁ i j).1.2.2 hpath
  have hfin : energy G (ball 0 1) (diskExtension w) ≠ ⊤ :=
    energy_ne_top_of_mem_moduliSpace (D := D.pair i j hij) G (Δ.pairData i j hij) hpath
      (x := ⟨p.1, p.2⟩) (y := ⟨p'.1, p'.2⟩) (φ := e) hw
  have hoff : ∀ z ∈ Δ.marked, z ∉ ⋃ k, range (D.curve i k) ∪ range (D.curve j k) := fun z hz h =>
    Δ.marked_finite_and_off.2 z hz (by
      obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
      exacts [mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, hk⟩⟩, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, hk⟩⟩])
  have hle : ∀ z ∈ Δ.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) z e n → n ≤ ((0 : ℕ) : ℤ) := fun z hz n hn =>
    hasClassMultiplicity_le (hc i) (hc j) hreg
      (fun q hq m hm => not_lt.1 fun hm0 => hno ⟨q, hq, m, hm0, hm⟩) (hoff z hz) hn
  have h0 : energy G (ball 0 1) (diskExtension w) = 0 :=
    le_antisymm ((hC p.1 p'.1 e w hw hfin 0 hle).trans (by simp)) zero_le
  have hconst := eq_of_mem_moduliSpace_of_energy_eq_zero G hw h0
  obtain ⟨z, z', hz⟩ := hne
  exact hz ((hconst z).trans (hconst z').symm)

end MultiAnalyticData

end FarFloer.Based

end
