import Canon.Homfly.FramedPolynomial
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Map
import Canon.Lemmas.Homfly.Writhe.Projection

/-!
# The framed Homfly polynomial of a diagram

Aiston and Morton (page 3) define the framed Homfly polynomial of a link `L` as
`(x v⁻¹) ^ ω(D) P(L)`.  Here `D` is any diagram whose blackboard parallel is the framing of `L`,
`ω(D)` is the sum of the signs of its crossings, and `P` is the Homfly polynomial with the value
`1` on the empty link.  The linear form `Homfly.IsFramedHomflyPolynomial` has these values.

## Main result

* `Checks.HomflyPlane.apply_eq_writhe_smul_homfly`
-/

open Homfly
open Diagram (PlaneDiagram)
open scoped Manifold

namespace Checks.HomflyPlane

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}
  {X : ClosedSkein (Set.univ : Set ℂ) x v z →ₗ[R] R}

/-- **The formula of the page.**  Let `L` be a framed link that is isotopic to the curves `c` with
the vertical field, and let `D` be a diagram with these curves above it.  The framed Homfly
polynomial of `L` is `(x v⁻¹) ^ ω(D)` times the Homfly polynomial of the link, which is
`(v⁻¹ - v) z⁻¹` on the unknot. -/
theorem apply_eq_writhe_smul_homfly (hX : IsFramedHomflyPolynomial x v z X) (hz : IsUnit z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) {k : ℕ} {c : Fin (k + 1) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsSurfaceTangle (Set.univ : Set ℂ) ∅ ∅
      ⟨0, k + 1, Fin.elim0, fun j => (c j, fun _ => vertical)⟩)
    {D : PlaneDiagram (k + 1)} (hD : D.IsProjectionOf hc.link) {L : ClosedLink (Set.univ : Set ℂ)}
    (hL : FramedCurves.Isotopic _ L ⟨_, hc⟩) :
    X (ClosedSkein.mk x v z L) = (((x * v⁻¹) ^ D.writhe : Rˣ) : R) *
      (P k hc.link.toSphere * (((v⁻¹ : Rˣ) - (v : R)) * (hz.unit⁻¹ : Rˣ))) := by
  have h : ClosedSkein.mk x v z L = ClosedSkein.mk x v z ⟨_, hc⟩ := by
    rw [ClosedSkein.mk, ClosedSkein.mk, Quot.sound hL]
  have hw : FramedCurves.writhe
      ⟨0, k + 1, Fin.elim0, fun j => (c j, fun _ => vertical)⟩ = D.writhe :=
    Writhe.writhe_vertical_eq hc.isFramed hD
  have hX' := congrArg (planeValue x v hz) (hX.2 (ClosedSkein.mk x v z L))
  rw [map_smul, planeValue_empty, smul_eq_mul, mul_one] at hX'
  rw [hX', h, planeValue_mk, planeInvariant, hw, ← linkValue_eq_mul_homfly v hz hP]

end Checks.HomflyPlane
