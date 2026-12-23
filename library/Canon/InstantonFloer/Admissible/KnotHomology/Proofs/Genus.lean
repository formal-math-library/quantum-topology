/-
Instanton knot homology detects the genus of a knot: the proof.
-/
import Canon.InstantonFloer.Admissible.KnotHomology.Statements
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Proofs.KnotData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.TopSummand

/-!
# Instanton knot homology detects the genus: the proof

## Main results

* `InstantonFloer.Admissible.KnotData.khi_genus_proved`
-/

open scoped Manifold
open Module FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible.KnotData

-- the instance that the file of the statement finds
attribute [local instance 10] GaugeAnalysis.isManifold_sphere_three in
/-- **Instanton knot homology detects the Seifert genus.**

Route: the argument of Kronheimer and Mrowka by excision and a hierarchy.  Excision, which they take
from Floer, is `FurtherProofs.InstantonKnot.Excision.multiplies`, and the homology does not depend
on the closure by `FurtherProofs.InstantonKnot.hasSameSummands_ofKnotData`.  Departures: Muñoz'
eigenvalues for a surface times a circle come from surgery triangles and from the surfaces of genus
one and two (`FurtherProofs.InstantonKnot.ValueLaws.laws`), not from moduli spaces of bundles.  In
place of Gabai's sutured hierarchies and Juhász' decompositions stands a hierarchy of the exterior
of a Seifert surface whose pieces are doubled
(`FurtherProofs.PropertyP.IsInductive.closedAngle`,
`FurtherProofs.InstantonKnot.IsSurfaceTheory.isVisibility`).  It shows at once that the summand in
the degree of the genus is not zero (`FurtherProofs.InstantonKnot.exists_khi_ne_bot`); that this
summand is the homology of the exterior cut along the surface is not used. -/
theorem khi_genus_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (KnotData K) ∧
      (∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i))) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧
          ∀ i : ℤ, (Knot.genus K : ℤ) < i ∨ i < -(Knot.genus K : ℤ) → D.khi i = ⊥ :=
  have hI := hasSameSummands_ofKnotData allLaws (K := K)
  have h := khi_genus_of_hasSameSummands allLaws hI
  ⟨h.1, fun D D' => nonempty_khi_equiv (hI D D').1, h.2⟩

end InstantonFloer.Admissible.KnotData
