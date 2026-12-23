/-
The parity of the charges of a nonsingular vector field on a surgery presentation.
-/
import Canon.Export.Surgery.FieldCharge
import Canon.Knot.IntFramed

/-!
# Parity of charges
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- Let `L` be a framed link in `ℝ³` and let the connected smooth oriented 3-manifold `M` be
presented as the result of integral surgery on `L`: the parallels of the tube `Tb` have linking
number with the components equal to the framings, and `φ` is the map of the 3-sphere to `M`.  If
the integers `k` are the charges of a nowhere-vanishing vector field `u` on `M`, then for each
component `i` the integer `k i + 1 + ∑_{j ≠ i} lk(L i, L j)` is even.

Catalogue: qt-thm-w-export-spatialframedlink-two-dvd-of-hascharge
Convention: the link is carried to the 3-sphere by inverse stereographic projection and the tubes lie there; charges are Turaev's, `Export.HasCharges`, whose Chern class on the exterior is the class with exponents `k`; vector fields are continuous. -/
theorem spatialFramedLink_two_dvd_of_hasCharge {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (Tb : Knot.Tube L.toLink.toSphere)
    (hT : ∀ i, ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, P 0 t = L.toLink.toSphere i t) ∧ (∀ t, P 1 t = Tb i (t, 1)) ∧
        P.sphereLinkingNumber 0 1 = L.framing i)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (k : Fin n → ℤ) (hk : HasCharges o Tb φ u k) (i : Fin n) :
    (2 : ℤ) ∣ k i + 1 + ∑ j ∈ Finset.univ.erase i, L.toLink.linkingNumber i j :=
  sorry

end Export
