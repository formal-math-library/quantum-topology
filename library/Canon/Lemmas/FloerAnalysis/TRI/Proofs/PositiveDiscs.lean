/-
Discs at test points that meet every region of their pair.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.Convergence

/-!
# Discs seen at test points that meet every region

A disc of `Sym^d(j)` with no positive multiplicity at points that meet every region of its two
families has none at the marked points, so its energy is zero and it is constant.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasPositiveDiscsAt_of_meetsEveryRegion`: such discs are seen.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j : Fin N}

include Δ in
/-- Where `D₀` meets every region of a pair the discs with any end are seen at `D₀`. -/
theorem hasPositiveDiscsAt_of_meetsEveryRegion (hij : i ≠ j) {D₀ : Set D.Surface}
    (hreg : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) D₀) (p : D.Generator i j) :
    D.HasPositiveDiscsAt D₀ p := fun _ _ _ _ _ hw hne =>
  FurtherNotions.UnbrokenTriangles.exists_pos_multiplicity Δ hij
    Δ.isNearlySymmetricPathFor_complexStructurePath hreg hw hne

end FloerAnalysis.MultiAnalyticData
