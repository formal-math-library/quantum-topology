/-
The graph-like bases of the integral lattices of surfaces with coloured banded points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarProduct
import Canon.Lemmas.WRT.PointStateSpace.ConnectedLattice
import Canon.FurtherTheorems.GraphLikeBasis.Proofs
import Canon.FurtherNotions.GilmerMasbaum.PointBasis.Statements

/-!
# The graph-like basis of a surface with coloured points

## Main results

* `FurtherNotions.GilmerMasbaum.exists_pointBasis_proved`
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace FurtherTheorems.GraphLikeBasis

namespace FurtherNotions.GilmerMasbaum

/-- **The graph-like basis of the integral lattice of a surface with coloured points.**

Route: by induction on the number of the points, from surfaces without points, instead of the
source's dual basis, lollipop lemma for coloured points and count of indices
(`FurtherTheorems.GraphLikeBasis.exists_graphLikeBasis_proved`).  The lattice of a connected surface is
spanned by the connected 3-manifolds, and the product round the graph is a handlebody. -/
theorem exists_pointBasis_proved (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ) (_hg : 1 ≤ g)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsLollipopTree G loop)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsPlanarProduct g G o point P H κ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A) (lattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsBasisVector G loop o point H κ σ v ↔ v = b σ := by
  have hH := hκ.nonempty_homeomorph_handlebody
  have : ConnectedSpace S.surface.carrier :=
    (isOfType_of_handlebody H.toBordismB hH).connectedSpace
  obtain ⟨b, hb⟩ := exists_graphLikeBasis_proved p hp hp₅ A hA g F o G loop (.inl hG) S E P hP hs H
    hH κ point hκ
  have hL : connectedLattice p A P = lattice p A P := (lattice_eq_span_connected p A P).symm
  refine ⟨b.map (.ofEq _ _ hL), fun σ v => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, ← hb]
  refine ⟨fun h => ?_, fun h => ⟨hκ, ?_⟩⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := (hb σ _).2 rfl
    constructor <;> first | exact h.2 | assumption
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    assumption

end FurtherNotions.GilmerMasbaum
