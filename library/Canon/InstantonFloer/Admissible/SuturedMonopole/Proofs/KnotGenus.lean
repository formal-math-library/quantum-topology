/-
Instanton and monopole knot homology detect the genus of a knot: proof.
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole.Statements
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.KnotHomologies

/-!
# Instanton and monopole knot homology detect the genus

## Main result

* `InstantonFloer.Admissible.khi_khm_genus_proved`
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace InstantonFloer.Admissible

open FurtherProofs

attribute [local instance 10] GaugeAnalysis.isManifold_sphere_three in
/-- **Instanton and monopole knot homology detect the genus.**

Route: the source recalls this from Kronheimer and Mrowka's paper on sutures. In the instanton half
the eigenvalues that they take from Muñoz are `FurtherProofs.InstantonKnot.ValueLaws.hasValues`
(departure: by excision from surfaces of genus one and two, in place of his ring of the product of a
surface with the circle), so the summands above the genus vanish,
`FurtherProofs.InstantonKnot.khi_eq_bot`; the non-vanishing theorem is
`FurtherProofs.InstantonKnot.exists_khi_ne_bot` (departure: it is proved on the closure of the
knot itself, so the top summand is not identified with the homology of the exterior cut along the
surface), excision is `FurtherProofs.InstantonKnot.Excision.multiplies`, and together they give
the genus as the highest degree, `FurtherProofs.InstantonKnot.khi_genus_of_hasSameSummands`. In
the monopole half the adjunction inequality is
`FurtherProofs.MonopoleKnot.Values.subsingleton_of_lt_abs` and excision is
`FurtherProofs.MonopoleKnot.Values.excision`. Departure: in place of Gabai's foliations and their
non-vanishing theorem a hierarchy shows that the top summand is not zero
(`FurtherProofs.MonopoleKnot.Laws.khm_genus`). -/
theorem khi_khm_genus_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (Nonempty (KnotData K) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥(D.orientations.suturedHomology D.geometry.closure) ∧
          iSupIndep D.khi ∧
          (⨆ i, D.khi i) = D.orientations.suturedHomology D.geometry.closure ∧
          D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧ ∀ i : ℤ, (Knot.genus K : ℤ) < |i| → D.khi i = ⊥) ∧
      (∃ C : Sutured.KnotClosure K, 2 ≤ C.closure.genus) ∧
      ∀ C : Sutured.KnotClosure K, 2 ≤ C.closure.genus →
        (∀ s ∈ C.closure.spincStructures, ∃! i : ℤ, s ∈ C.summandStructures i) ∧
        ∀ i : ℤ, (∃ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V) ∧
          ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V →
            (i = (Knot.genus K : ℤ) → Nontrivial (ℂ ⊗[ℤ] V)) ∧
              ((Knot.genus K : ℤ) < |i| → Subsingleton (ℂ ⊗[ℤ] V)) :=
  MonopoleKnot.khi_khm_genus_of_laws InstantonKnot.allLaws MonopoleKnot.allLaws K

end InstantonFloer.Admissible
