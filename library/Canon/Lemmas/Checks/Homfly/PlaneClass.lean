/-
The class of a framed link in the Homfly skein of the plane.
-/
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Map
import Canon.Lemmas.Homfly.PlaneValue.Span

/-!
# Links in the Homfly skein of the plane

A framed oriented link represents in the skein of the plane the multiple `X(L)` of the empty
diagram, where `X(L)` is the Homfly polynomial of the link, normalised to `1` on the empty link,
times `x v⁻¹` to the power of the writhe: aiston-morton-idempotents-hecke, pp. 3 and 4.

## Main result

* `Checks.HomflyPlane.mk_eq_smul_empty_iff`
-/

open Homfly
open scoped Manifold

namespace Checks.HomflyPlane

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R}

/-- **The class of a link in the skein of the plane is its framed Homfly polynomial**: if `P` is
the Homfly polynomial that is `1` on the unknot, the class of a link `L` of `k + 1` components and
writhe `w` is the multiple `(x v⁻¹) ^ w P(L) (v⁻¹ - v) z⁻¹` of the empty diagram, and no other. -/
theorem mk_eq_smul_empty_iff (hz : IsUnit z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) (L : ClosedLink (Set.univ : Set ℂ)) {k : ℕ}
    (hk : L.1.2.1 = k.succ) (c : R) :
    ClosedSkein.mk x v z L = c • ClosedSkein.mk x v z (ClosedLink.empty Set.univ) ↔
      c * z = ((x * v⁻¹) ^ L.1.writhe : Rˣ) * P k (hk ▸ L.2.link).toSphere * (↑v⁻¹ - v) := by
  have h1 : planeInvariant x v hz L * z =
      ((x * v⁻¹) ^ L.1.writhe : Rˣ) * P k (hk ▸ L.2.link).toSphere * (↑v⁻¹ - v) := by
    rw [planeInvariant, linkValue_eq_of_equivalent v hz hk (.refl _),
      linkValue_eq_mul_homfly v hz hP]
    linear_combination ((x * v⁻¹) ^ L.1.writhe : Rˣ) * P k (hk ▸ L.2.link).toSphere *
      (↑v⁻¹ - v) * hz.val_inv_mul
  obtain ⟨d, hd⟩ := exists_mk_eq_smul_empty x v z hz.val_inv_mul L
  have h2 : planeInvariant x v hz L = d := by
    rw [← planeValue_mk, hd, map_smul, planeValue_empty, smul_eq_mul, mul_one]
  rw [← h1, h2, hz.mul_left_inj, hd]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h3 := congrArg (planeValue x v hz) h
  rwa [map_smul, map_smul, planeValue_empty, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    eq_comm] at h3

end Checks.HomflyPlane
