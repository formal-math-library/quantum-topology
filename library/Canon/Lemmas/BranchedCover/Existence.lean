/-
Every link of the 3-sphere has a double branched covering.
-/
import Canon.Lemmas.BranchedCover.SphereStrands
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Stereographic

/-!
# Every link of the 3-sphere has a double branched covering

The inverse stereographic projection carries the vertical axis of `ℝ³` to the great circle
`z₁ = 0` of the 3-sphere, and a point at the angle `θ` around the axis, at radius `r > 0` and
height `h`, to the point whose first complex coordinate has the direction `e^{iθ}` and whose
second complex coordinate depends on `(r, h)` only (`BranchedCover.sphereCoord`).  So a link
that winds around the axis along strands, in particular the closed braid of a word, goes to a
closed braid around that great circle in the sense of
`Canon/Lemmas/BranchedCover/SphereStrands.lean`, and the sphere has a double covering branched
along it.  Every link of the 3-sphere is carried to a closed braid by a homeomorphism of the
sphere (Alexander's theorem and the extension of isotopies), which gives the general case.

## Main results

* `BranchedCover.image_stereoInv_strands`: the image in the sphere of strands around the axis.
* `BranchedCover.exists_isDoubleBranchedCover_of_strands`: a link that winds around the axis
  has a double branched covering.
* `Braid.IsClosedBraid.exists_isDoubleBranchedCover`: so does the closed braid of a word.
* `Knot.Link.exists_isDoubleBranchedCover`: so does every link of the 3-sphere.
-/

open Set Topology Manifold3 Knot.OpenBook Metric
open scoped Manifold

noncomputable section

namespace BranchedCover

open Braid.ClosedBraid

/-- The squared distance to the origin of the point at radius `p.1` and height `p.2`. -/
theorem norm_cyl_sq (p : ℝ × ℝ) (θ : ℝ) : ‖cyl p θ‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three, cyl_apply_zero, cyl_apply_one, cyl_apply_two]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The second complex coordinate, on the 3-sphere, of the points of `ℝ³` at distance `p.1` from
the vertical axis and at height `p.2`. -/
def sphereCoord (p : ℝ × ℝ) : ℂ :=
  ((2 * p.2 / (p.1 ^ 2 + p.2 ^ 2 + 1) : ℝ) : ℂ) +
    ((p.1 ^ 2 + p.2 ^ 2 - 1) / (p.1 ^ 2 + p.2 ^ 2 + 1) : ℝ) * Complex.I

/-- On the 3-sphere, the first complex coordinate of the point of `ℝ³` at the angle `θ` around
the vertical axis has the direction `e^{iθ}`. -/
theorem z₁_stereoInv_cyl (p : ℝ × ℝ) (θ : ℝ) :
    z₁ (Knot.stereoInv (cyl p θ) : R4) =
      ((2 * p.1 / (p.1 ^ 2 + p.2 ^ 2 + 1) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [Knot.stereoInv_apply, norm_cyl_sq, cyl_apply_zero, cyl_apply_one, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h : ∀ a b c d : ℝ, z₁ (!₂[a, b, c, d] : R4) = (a : ℂ) + (b : ℂ) * Complex.I :=
    fun a b c d => by simp [z₁]
  rw [h]
  push_cast
  ring

/-- On the 3-sphere, the second complex coordinate of the point of `ℝ³` at the angle `θ` around
the vertical axis depends only on its radius and height. -/
theorem z₂_stereoInv_cyl (p : ℝ × ℝ) (θ : ℝ) :
    z₂ (Knot.stereoInv (cyl p θ) : R4) = sphereCoord p := by
  rw [Knot.stereoInv_apply, norm_cyl_sq]
  apply Complex.ext <;> simp [z₂, cyl, sphereCoord]

/-- The modulus of the first complex coordinate of a point of `ℝ³` off the vertical axis. -/
theorem norm_z₁_stereoInv_cyl {p : ℝ × ℝ} (hp : 0 < p.1) (θ : ℝ) :
    ‖z₁ (Knot.stereoInv (cyl p θ) : R4)‖ = 2 * p.1 / (p.1 ^ 2 + p.2 ^ 2 + 1) := by
  rw [z₁_stereoInv_cyl, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- A point of `ℝ³` off the vertical axis, at the angle `θ` around it, goes to a point of the
3-sphere whose first complex coordinate has the direction `e^{iθ}`. -/
theorem z₁_stereoInv_cyl_eq_norm_mul {p : ℝ × ℝ} (hp : 0 < p.1) (θ : ℝ) :
    z₁ (Knot.stereoInv (cyl p θ) : R4) =
      (‖z₁ (Knot.stereoInv (cyl p θ) : R4)‖ : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [norm_z₁_stereoInv_cyl hp, z₁_stereoInv_cyl]

/-- The second complex coordinate of a point of `ℝ³` off the vertical axis lies in the open unit
disc. -/
theorem norm_sphereCoord_lt_one {p : ℝ × ℝ} (hp : 0 < p.1) : ‖sphereCoord p‖ < 1 := by
  have h := sq_add_sq_of_mem_sphere (Knot.stereoInv (cyl p 0))
  rw [z₂_stereoInv_cyl, norm_z₁_stereoInv_cyl hp] at h
  have h1 : 0 < 2 * p.1 / (p.1 ^ 2 + p.2 ^ 2 + 1) := by positivity
  nlinarith [norm_nonneg (sphereCoord p)]

/-- Two points of the 3-sphere with the same second complex coordinate whose first complex
coordinates have the same direction are equal. -/
theorem eq_of_direction_eq {x y : S3} {θ : ℝ}
    (hx : z₁ (x : R4) = (‖z₁ (x : R4)‖ : ℂ) * Complex.exp (θ * Complex.I))
    (hy : z₁ (y : R4) = (‖z₁ (y : R4)‖ : ℂ) * Complex.exp (θ * Complex.I))
    (h : z₂ (x : R4) = z₂ (y : R4)) : x = y := by
  have h1 := sq_add_sq_of_mem_sphere x
  have h2 := sq_add_sq_of_mem_sphere y
  rw [h] at h1
  have hn : ‖z₁ (x : R4)‖ = ‖z₁ (y : R4)‖ := by
    nlinarith [norm_nonneg (z₁ (x : R4)), norm_nonneg (z₁ (y : R4))]
  apply Subtype.ext
  rw [← pt_z₁_z₂ (x : R4), ← pt_z₁_z₂ (y : R4), h, hx, hy, hn]

/-- The second complex coordinate determines the radius and the height of a point of `ℝ³` off
the vertical axis. -/
theorem sphereCoord_injOn {p p' : ℝ × ℝ} (hp : 0 < p.1) (hp' : 0 < p'.1)
    (h : sphereCoord p = sphereCoord p') : p = p' := by
  have hxy : Knot.stereoInv (cyl p 0) = Knot.stereoInv (cyl p' 0) :=
    eq_of_direction_eq (z₁_stereoInv_cyl_eq_norm_mul hp 0) (z₁_stereoInv_cyl_eq_norm_mul hp' 0)
      (by rw [z₂_stereoInv_cyl, z₂_stereoInv_cyl, h])
  exact (cyl_eq_cyl hp hp' (Knot.stereoInv_injective hxy)).1

variable {n : ℕ}

/-- The inverse stereographic projection carries the points of `ℝ³` that lie on strands winding
around the vertical axis, given in cylindrical coordinates by their radius and height `P k θ` at
the angle `θ`, to the set swept in the 3-sphere by the strands with the second complex coordinate
`sphereCoord (P k θ)`. -/
theorem image_stereoInv_strands (P : Fin n → ℝ → ℝ × ℝ) (hpos : ∀ k θ, 0 < (P k θ).1) :
    Knot.stereoInv '' {x | ∃ (k : Fin n) (θ : ℝ), x = cyl (P k θ) θ} =
      strandSet fun k θ => sphereCoord (P k θ) := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, θ, rfl⟩, rfl⟩
    exact ⟨k, θ, z₁_stereoInv_cyl_eq_norm_mul (hpos k θ) θ, z₂_stereoInv_cyl _ _⟩
  · rintro ⟨k, θ, hθ, hk⟩
    refine ⟨cyl (P k θ) θ, ⟨k, θ, rfl⟩, ?_⟩
    exact eq_of_direction_eq (z₁_stereoInv_cyl_eq_norm_mul (hpos k θ) θ) hθ
      (by rw [z₂_stereoInv_cyl, hk])

/-- The second complex coordinate on the 3-sphere depends continuously on the radius and the
height. -/
theorem continuous_sphereCoord : Continuous sphereCoord := by
  unfold sphereCoord
  have h : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 + 1 ≠ 0 := fun p => by positivity
  fun_prop (disch := exact h _)

/-- **A link that winds around an axis has a double branched covering.**  Let `L` be a link of
`ℝ³` that winds around the vertical axis along strands given in cylindrical coordinates by
their radius and height `P k θ` at the angle `θ`: the strands are continuous, pairwise distinct
at every angle, off the axis, and permuted by `ρ` after a full turn.  Then the 3-sphere has a
double covering branched along the image of `L`. -/
theorem exists_isDoubleBranchedCover_of_strands (ρ : Equiv.Perm (Fin n))
    (P : Fin n → ℝ → ℝ × ℝ) (hP : ∀ k, Continuous (P k))
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => P k θ) (hpos : ∀ k θ, 0 < (P k θ).1) {m : ℕ}
    {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (p : M → S3),
      IsDoubleBranchedCover p (Knot.stereoInv '' L.carrier) := by
  rw [carrier_eq_of_strands ρ P hρ hf L hL, image_stereoInv_strands P hpos]
  exact exists_isDoubleBranchedCover_strandSet (σ := ρ)
    (fun k => continuous_sphereCoord.comp (hP k)) (fun k θ => by rw [hρ])
    (fun θ k k' h => hinj θ (sphereCoord_injOn (hpos k θ) (hpos k' θ) h))
    fun k θ => norm_sphereCoord_lt_one (hpos k θ)

end BranchedCover

namespace Braid

open BranchedCover ClosedBraid

/-- **A closed braid has a double branched covering.**  The 3-sphere has a double covering
branched along the image of the closed braid of a word. -/
theorem IsClosedBraid.exists_isDoubleBranchedCover {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDoubleBranchedCover p (Knot.stereoInv '' L.carrier) := by
  obtain ⟨f, hf, hLf⟩ := hL
  exact exists_isDoubleBranchedCover_of_strands (strandPerm w) (strandPos w)
    (fun k => (contDiff_strandPos w k).continuous) (strandPos_add_two_pi w)
    (strandPos_injective w)
    (fun k θ => lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)) hf L hLf

end Braid

namespace Knot.Link

open BranchedCover

universe u

/-- **Every link of the 3-sphere has a double branched covering**, in every universe.  By
Alexander's theorem the link is isotopic to a closed braid, an isotopy extends to a homeomorphism
of the sphere, and a closed braid is the zero set of a continuous complex function, whose square
roots form the covering space. -/
theorem exists_isDoubleBranchedCover {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type u) (_ : TopologicalSpace M)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDoubleBranchedCover p K.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, hKk⟩ := K.exists_isotopic_toSphere
  obtain ⟨L₁, h01, hbr⟩ := k.exists_isotopic_braided
  obtain ⟨N, β, w, C, -, hC, hiso⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hCK : C.toSphere.IsotopicB K :=
    ((hiso.trans h01.symm).toSphere).trans hKk.symm
  obtain ⟨Φ, hΦ⟩ := hCK.exists_homeomorph_sphere
  obtain ⟨M, _, p, hp⟩ := hC.exists_isDoubleBranchedCover
  refine ⟨ULift.{u} M, inferInstance, (Φ ∘ p) ∘ Homeomorph.ulift, ?_⟩
  rw [← Knot.Link.image_carrier_eq_of_forall hΦ, Knot.Link.carrier_toSphere]
  exact isDoubleBranchedCover_comp_homeomorph (isDoubleBranchedCover_homeomorph_comp hp Φ)
    Homeomorph.ulift

end Knot.Link
