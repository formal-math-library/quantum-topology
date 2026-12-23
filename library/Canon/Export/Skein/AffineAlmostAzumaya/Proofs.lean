/-
Skein algebras of closed surfaces at roots of unity are affine almost Azumaya: proof.
-/
import Canon.Export.Skein.AffineAlmostAzumaya.Statements
import Canon.Bridge.Proofs.Export.Skein.ClosedSurfaceType
import Canon.Skein.UnicityB.Proofs
import Canon.Skein.UnicityB.Proofs.DomainCenter

/-!
# Skein algebras of closed surfaces at roots of unity: proof

Finite generation, absence of zero divisors and finiteness over the centre, put together.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: the three clauses of Frohman–Kania-Bartoszyńska–Lê are the library's proofs
`Skein.SkeinAlgebra.finiteType_complex_proved` (Bullock's generators) and
`Skein.SkeinAlgebra.isDomain_and_finite_center_proved` (no zero divisors, so prime, and finite
over the centre).  Departure: the older
theorem `Canon.ClosedOrientedManifold.isAffineAlmostAzumaya_skeinAlgebra` is not carried over;
only its classification of closed surfaces is used, in `Export.exists_isOfType_of_compactSpace`. -/
theorem isAffineAlmostAzumaya_skeinAlgebra_proved {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    IsAffineAlmostAzumaya ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_compactSpace o
  obtain ⟨hd, hfin⟩ := Skein.SkeinAlgebra.isDomain_and_finite_center_proved o hg ζ hζ
  refine ⟨Skein.SkeinAlgebra.finiteType_complex_proved o hg ζ, ⟨inferInstance, fun a b h => ?_⟩,
    hfin⟩
  simpa using h 1

end Export
