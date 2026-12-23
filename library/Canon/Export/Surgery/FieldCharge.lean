/-
The charges of a vector field with respect to a surgery presentation of a 3-manifold.
-/
import Canon.EulerStructure.Charge

/-!
# Charges of a nonsingular vector field on a surgery presentation

Turaev attaches integers to an Euler structure of the exterior of an oriented link, one for each
component: the exponents of its Chern class in the meridians.  That these exponents satisfy the
congruence defining a charge is his claim (i) of §1.6, a theorem, proved here in
`Export.spatialFramedLink_two_dvd_of_hasCharge`.  Gluing the distinguished structures of the new
solid tori turns them into Euler structures of the surgered manifold.  The relation below is this
assignment, stated before the congruence is known; `Manifold3.IsChargeStructure` is the same
relation with the congruence among its conditions.

## Main definition

* `Export.HasCharges o Tb φ u k`: the integers `k` are charges of the field `u` on the surgery
  presentation given by the tube `Tb` and the map `φ`.
-/

open scoped Manifold ContDiff
open Metric SmoothEulerStructure Manifold3.IsChargeStructure

noncomputable section

namespace Export

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The integers `k` are the **charges** of the vector field `u` on the oriented 3-manifold
`(M, o)`, presented as the surgery on the link `L` of the 3-sphere framed by the tube `Tb`, with
the map `φ` of the sphere to `M`: the Euler structure of `u` is the structure `e_k^M` of the
presentation.  The field is continuous and vanishes nowhere, and it is homologous to a field `G`
glued from two pieces.  On the image of the exterior of `L`, the first piece is carried by `φ`
from a field whose Chern class is `∏ t_j ^ (k j)`, where `t_j` is the class of the meridian with
linking number `+1` of the `j`-th component.  On the new solid tori, directed by these meridians,
the second piece represents their distinguished Euler structures, with Chern class the inverse of
the class of the core.

See more: turaev-surgery-formula-torsions-sw p.7
See more: turaev-surgery-formula-torsions-sw p.8
See more: bcgp-non-semisimple-tqft p.53
Convention: the source's relation `[u] = e_k^M` between a field and integers, where `e_k` is the structure of the exterior with these exponents in its Chern class; their parity, which is part of the source's word charge, is not asked, being a theorem about the exponents (claim (i) of §1.6), and with it the relation is `Manifold3.IsChargeStructure` for the Euler structure of the field; the surgery is along the parallels of the tube. -/
def HasCharges (o : Manifold.Orientation (𝓡 3) M) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (k : Fin n → ℤ) : Prop :=
  Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ ∧
    ∃ hu : IsRelativeVectorField (𝓡 3) u,
      ∃ (v : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
        (K : Knot.Link (𝓡 3) M n) (Tb' : Knot.Tube K)
        (u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
        IsChargeField Tb k v ∧ IsDirectedTube Tb φ Tb' ∧
          (∀ y ∈ Tb.exterior, u₀ (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (v y)) ∧
          (∀ j, IsDistinguishedField Tb' j u₁) ∧
          IsGluedField Tb' u₀ u₁ G ∧
          SmoothEulerStructure.mk G hG = SmoothEulerStructure.mk u hu

end Export
