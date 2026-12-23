/-
The torus as a double covering of the sphere with four marked points.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.Quotient
import Canon.Bridge.Proofs.Surface.OfType

/-!
# The torus over the sphere with four marked points

The inverse of the torus, a group, has four fixed points, and its orbit space is a sphere.  So the
torus is the double covering of the sphere branched at four points.

## Main result

* `FurtherTheorems.CurveGraphDiameter.exists_torus_cover`
-/

open Function Set Surface Topology
open Surface.BirmanHilden

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

/-- The points of the torus that are their own inverses. -/
theorem ncard_fixedPoints_inv :
    (fixedPoints (Homeomorph.inv (Circle × Circle))).ncard = 4 := by
  have hinv : ∀ u : Circle, u⁻¹ = u ↔ u = 1 ∨ u = -1 := fun u => by
    refine ⟨fun hu => ?_, by rintro (rfl | rfl) <;> simp⟩
    have h : (u : ℂ) * u = 1 := by
      rw [← Circle.coe_mul]
      nth_rw 1 [← hu]
      rw [inv_mul_cancel, Circle.coe_one]
    exact (mul_self_eq_one_iff.1 h).imp (fun h => Circle.ext h) fun h => Circle.ext (by simp [h])
  have h : fixedPoints (Homeomorph.inv (Circle × Circle)) =
      ({1, -1} : Set Circle) ×ˢ ({1, -1} : Set Circle) := by
    ext a
    exact Prod.ext_iff.trans (and_congr (hinv _) (hinv _))
  have hne : (1 : Circle) ≠ -1 := fun h1 => by
    have h2 := congrArg (fun u : Circle => (u : ℂ)) h1
    norm_num at h2
  rw [h, ncard_prod, ncard_pair hne]

/-- **The torus covers the sphere with four marked points**, the fibres being the pairs of inverse
elements. -/
theorem exists_torus_cover : ∃ q : Circle × Circle → OnePoint ℂ, IsBranchedOver 3 q ∧
    ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹ := by
  have hT := isOfType_torus.isSurfaceOfType
  let σ := Homeomorph.inv (Circle × Circle)
  have hcard : (fixedPoints σ).ncard = 4 := ncard_fixedPoints_inv
  have := hT.compactSpace
  have := hT.connectedSpace
  obtain ⟨Q, _, π, hQ, hQint, hπ, hfib, hcov, hfix⟩ :=
    Canon.PlaneInvolution.exists_orbit_surface hT.orientable
      (eq_univ_of_forall hT.mem_manifoldInterior) σ inv_involutive
      (finite_of_ncard_ne_zero (by omega)) (nonempty_of_ncard_ne_zero (by omega))
  obtain ⟨e⟩ := Canon.PlaneInvolution.nonempty_homeomorph_sphere hT hQ hQint inv_involutive hcard hπ
    hfib hcov
  let e' : Q ≃ₜ OnePoint ℂ :=
    e.trans (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).symm
  obtain ⟨M, hM⟩ := exists_homeomorph_image_branchSet
    (B := e' '' (π '' fixedPoints σ)) (n := 3) (by
      rw [ncard_image_of_injective _ e'.injective, InjOn.ncard_image, hcard]
      intro a ha b _ h
      rcases (hfib a b).1 h with h1 | h1
      · exact h1.symm
      · rw [h1]; exact ha.symm)
  refine ⟨M ∘ e' ∘ π, ?_, fun x y => ?_⟩
  · have h1 := BranchedCover.isDoubleBranchedCover_homeomorph_comp
      (isDoubleBranchedCover_prodMap hπ hfib hcov hfix)
      ((e'.trans M).prodCongr (Homeomorph.refl ℝ))
    rw [Homeomorph.coe_prodCongr, prodMap_image_prod, image_univ,
      (Homeomorph.refl ℝ).surjective.range_eq,
      show ((e'.trans M : Q ≃ₜ OnePoint ℂ) : Q → OnePoint ℂ) = M ∘ e' from rfl, image_comp, hM]
      at h1
    exact h1
  · simp only [comp_apply, M.injective.eq_iff, e'.injective.eq_iff, hfib]
    rfl

end FurtherTheorems.CurveGraphDiameter
