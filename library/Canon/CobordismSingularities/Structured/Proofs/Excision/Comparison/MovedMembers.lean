import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedWalls

/-!
# Families of structured configurations along moves of their strata

Let the strata of the members of a family of configurations be moved in the coordinates of their
doubles, injectively, with linear maps of vectors, and within a width of each band as products
with the radial line over the moves of the deeper stratum.  Members whose points are the moved
folded points with all stand-ins and signs carry the moved values: the frames are kept, the
vectors are moved and the walls are composed with the moves.

## Main definitions

* `CobordismSingularities.Structured.Excision.strataSet v j`: the folded points of codimension `j`.
* `CobordismSingularities.Structured.Excision.IsProductMove`: products with the radial line.
* `CobordismSingularities.Structured.Excision.IsConfigMove`: the conditions on moves.
* `CobordismSingularities.Structured.Excision.movedMember`: the members with the moved values.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart liftVector IsStandIn timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]

/-- The folded points of codimension `j` of a family of members. -/
def strataSet (v : Q → ConfigMember X m K) (j : ℕ) : Set (Ambient n × Q) :=
  {p | ∃ β, ∃ u : ConfigValue X, (p.1, u) ∈ memberStrata (v p.2) β ∧ codim u = j}

/-- At the point `x` of the stratum `j` on the hyperplane of the radial coordinate of codimension
`i + 1` the move lies over that of the deeper stratum, keeps the radial coordinate, and within the
width `ε` is a product with the radial line. -/
structure IsProductMove (i : Fin k) (ψ : ℕ → Ambient n → Ambient n)
    (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (ε : ℝ) (j : ℕ) (x : Ambient n) : Prop where
  radial : (ψ j x).1 (radialCoord k i) = 0
  below : belowPoint n k ((i : ℕ) + 1) (ψ j x) =
    ψ ((i : ℕ) + 1) (belowPoint n k ((i : ℕ) + 1) x)
  below_map : ∀ w, belowPoint n k ((i : ℕ) + 1) (D j x w) =
    D ((i : ℕ) + 1) (belowPoint n k ((i : ℕ) + 1) x) (belowPoint n k ((i : ℕ) + 1) w)
  radial_map : ∀ w, (D j x w).1 (radialCoord k i) = w.1 (radialCoord k i)
  map_radial : D j x (Pi.single (radialCoord k i) 1, 0) = (Pi.single (radialCoord k i) 1, 0)
  move_add : ∀ a : ℝ, 0 ≤ a → a < ε → ψ j (Pi.single (radialCoord k i) a + x.1, x.2) =
    (Pi.single (radialCoord k i) a + (ψ j x).1, (ψ j x).2)
  map_add : ∀ a : ℝ, 0 ≤ a → a < ε → D j (Pi.single (radialCoord k i) a + x.1, x.2) = D j x

/-- The conditions on moves of the strata of a family of configurations and on members with feet
in it for the moved values to form a family of configurations. -/
structure IsConfigMove (v : Q → ConfigMember X m K) (b : Q → FamilyMember n m K)
    (foot : Ambient n → Q → Ambient n) (ψ : Q → ℕ → Ambient n → Ambient n)
    (D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) : Prop where
  /-- The members form a family. -/
  family : IsMemberFamily n b
  /-- The foot is in the same part. -/
  foot_mem : ∀ β q, ∀ e ∈ (b q).part β, foot e q ∈ (v q).base.part β
  /-- A point has the stand-in of its foot, and its folded point is that of the foot moved. -/
  foot_spec : ∀ β q, ∀ e ∈ (b q).part β, ∀ u : ConfigValue X, (v q).value (foot e q) = some u →
    IsStandIn n (codim u) e.1 ∧
      (foldedCoord e.1 u, e.2) = ψ q (codim u) (foldedCoord (foot e q).1 u, (foot e q).2)
  /-- The foot is continuous. -/
  continuous_foot : Continuous fun p : totalSet b ↦ foot p.1.1 p.1.2
  /-- Moved folded points are in the members, with all stand-ins and signs. -/
  mem_part : ∀ β q, ∀ z ∈ memberStrata (v q) β, ∀ y : ℕ → ℝ, IsStandIn n (codim z.2) y →
    foldedCoord y z.2 = (ψ q (codim z.2) z.1).1 →
      (y, (ψ q (codim z.2) z.1).2) ∈ (b q).part β
  /-- The moves are injective on each stratum. -/
  inj : ∀ β q, ∀ z ∈ memberStrata (v q) β, ∀ z' ∈ memberStrata (v q) β, codim z.2 = codim z'.2 →
    ψ q (codim z.2) z.1 = ψ q (codim z'.2) z'.1 → z.1 = z'.1
  /-- Moved points and vectors use only the coordinates of their stratum. -/
  support : ∀ β q, ∀ z ∈ memberStrata (v q) β, ∀ p ∉ stratumCoords k (codim z.2),
    (ψ q (codim z.2) z.1).1 p = 0 ∧ ∀ w, (D q (codim z.2) z.1 w).1 p = 0
  /-- Moved folded points are folded. -/
  nonneg : ∀ β q, ∀ z ∈ memberStrata (v q) β, ∀ p < k - codim z.2,
    0 ≤ (ψ q (codim z.2) z.1).1 p
  /-- The moves are continuous. -/
  continuousOn_move : ∀ j, ContinuousOn (fun p : Ambient n × Q ↦ ψ p.2 j p.1) (strataSet v j)
  /-- The linear maps are continuous. -/
  continuousOn_map : ∀ j, ContinuousOn (fun p : (Ambient n × Q) × Ambient n ↦
    D p.1.2 j p.1.1 p.2) (strataSet v j ×ˢ univ)
  /-- Over a time and parameter the moves of points are smooth, with the linear maps as
  derivatives, and continuous in the time and parameter. -/
  smooth : ∀ (j : ℕ) (q₀ : (Fin n → ℝ) × Q), q₀.1 ∈ timeBox (v q₀.2).base →
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧
      ∃ (M M' : ℕ) (Φ : (Fin n → ℝ) × Q → (Fin M → ℝ) → (Fin M' → ℝ)), IsSmoothFamily O Φ ∧
        ∀ p ∈ strataSet v j, (p.1.2, p.2) ∈ O →
          p.1.1 = extendZero M (fun r ↦ p.1.1 r) ∧
          (ψ p.2 j p.1).1 = extendZero M' (Φ (p.1.2, p.2) fun r ↦ p.1.1 r) ∧
          ∀ w : ℕ → ℝ, (D p.2 j p.1 (w, 0)).1 = extendZero M'
            (fderiv ℝ (Φ (p.1.2, p.2)) (fun r ↦ p.1.1 r) fun r ↦ w r)
  /-- The moved vectors of a frame are independent. -/
  linearIndependent : ∀ β q, ∀ z ∈ memberStrata (v q) β, ∀ j r, z.2 = mkValue j r →
    LinearIndependent ℝ fun d : Fin (n - j) ↦ D q j z.1 (r.vec (d.castLE (Nat.sub_le _ _)))
  /-- At points in the orthant the moved vectors of a frame are tangent. -/
  tangent : ∀ β q, ∀ e ∈ (b q).part β, ∀ (j : Fin (k + 1)) r,
    (v q).value (foot e q) = some (mkValue j r) →
    (∀ p < k - (j : ℕ), 0 ≤ coordPart n e.1 p) → ∀ d : Fin n,
      liftVector (D q j (foldedCoord (foot e q).1 (mkValue j r), (foot e q).2) (r.vec d)) ∈
        Submodule.span ℝ (tangentConeAt ℝ (b q).union e)
  /-- Near each time and parameter the moves are products in the bands and keep their outside. -/
  band : ∀ β (i : Fin k) (q₀ : (Fin n → ℝ) × Q), q₀.1 ∈ timeBox (v q₀.2).base →
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q₀, ∀ z ∈ memberStrata (v q'.2) β, z.1.2 = q'.1 → codim z.2 ≤ i →
      (∀ a ≤ ε, a ≤ z.1.1 (radialCoord k i) →
        a ≤ (ψ q'.2 (codim z.2) z.1).1 (radialCoord k i)) ∧
      (z.1.1 (radialCoord k i) = 0 → IsProductMove i (ψ q'.2) (D q'.2) ε (codim z.2) z.1)
  /-- Moved points near a time and parameter of the box come from a compact set of the box. -/
  time : ∀ (q₀ : (Fin n → ℝ) × Q), q₀.1 ∈ timeBox (b q₀.2) →
    ∃ O T, IsOpen O ∧ q₀ ∈ O ∧ IsCompact T ∧ (∀ q' ∈ T, q'.1 ∈ timeBox (v q'.2).base) ∧
      ∀ β q, ∀ z ∈ memberStrata (v q) β,
        ((ψ q (codim z.2) z.1).2, q) ∈ O → (z.1.2, q) ∈ T

open Classical in
/-- The members with the moved values of their feet. -/
def movedMember (v : Q → ConfigMember X m K) (b : Q → FamilyMember n m K)
    (foot : Ambient n → Q → Ambient n) (ψ : Q → ℕ → Ambient n → Ambient n)
    (D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (q : Q) : ConfigMember X m K :=
  ⟨b q, fun e ↦ if e ∈ (b q).union then ((v q).value (foot e q)).map
    fun u ↦ moveValue (ψ q) (D q) (foldedCoord (foot e q).1 u, (foot e q).2) u else none⟩

end CobordismSingularities.Structured.Excision
