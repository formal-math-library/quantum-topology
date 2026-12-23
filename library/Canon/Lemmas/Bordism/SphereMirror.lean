/-
The unit sphere of `ℝ³` in coordinates, and its reflection in the equatorial plane.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.HalfBallMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Skein.CubeChart

/-!
# The sphere in coordinates

The three coordinates make the sphere `BordismB.sphere 1` a smooth domain of `ℝ × ℝ × ℝ`, and
the change of sign of the last one is an orientation-reversing diffeomorphism of the sphere.

## Main definitions

* `BordismB.SphereMirror.crd`: the coordinates of a point of the sphere.
* `BordismB.SphereMirror.flip`: the reflection of the sphere in the equatorial plane.
-/

open scoped Manifold ContDiff
open Set Module BordismB.HalfBall

noncomputable section

namespace BordismB.SphereMirror

/-- The unit sphere of Euclidean 3-space. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The identity of the sphere between its charts over the plane and over the half-plane. -/
def chg : S2 ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ (sphere 1).carrier :=
  Manifold.OverHalfSpace.diffeomorph 2 S2 ∞

/-- The coordinates of a point of the sphere. -/
def crd (s : (sphere 1).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 ((chg.symm s : S2) : EuclideanSpace ℝ (Fin 3))

theorem crd_chg (x : S2) : crd (chg x) = Knot.coords3 (x : EuclideanSpace ℝ (Fin 3)) := by
  rw [crd, chg.symm_apply_apply]

theorem normSq_crd (s : (sphere 1).carrier) : normSq (crd s) = 1 := by
  have h : ‖((chg.symm s : S2) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

theorem injective_crd : Function.Injective crd :=
  fun _ _ h => chg.symm.injective (Subtype.ext (Knot.coords3_injective h))

theorem exists_crd {y : ℝ × ℝ × ℝ} (h : normSq y = 1) : ∃ s, crd s = y := by
  have hn : ‖Skein.ofCoords3 y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Skein.ofCoords3_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    exact h
  have hs : Skein.ofCoords3 y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (Skein.ofCoords3 y)]
  exact ⟨chg ⟨_, hs⟩, by rw [crd_chg]; exact Skein.coords3_ofCoords3 y⟩

/-- The coordinates make the sphere a smooth domain of `ℝ × ℝ × ℝ`. -/
theorem isSmoothDomain_crd : Manifold.IsSmoothDomain (𝓡∂ (1 + 1)) crd where
  injective := injective_crd
  contMDiff :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 2
    Knot.coords3.contMDiff.comp (contMDiff_coe_sphere.comp chg.symm.contMDiff)
  lift := by
    intro E' _ _ H' _ J X _ _ f x hf
    set g := fun z => ((chg.symm (f z) : S2) : EuclideanSpace ℝ (Fin 3)) with hg
    have hgs : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g x := by
      refine ((Skein.ofCoords3.contMDiff (n := ∞)).contMDiffAt.comp x hf).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => ?_)
      exact (Skein.ofCoords3_coords3 _).symm
    have h1 : ‖g x‖ = 1 := norm_eq_of_mem_sphere (chg.symm (f x))
    have h0 : g x ≠ 0 := fun e => by simp [e] at h1
    refine (chg.contMDiff.contMDiffAt.comp x
      ((Manifold.contMDiffAt_sphereRetraction h0).comp x hgs)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => ?_)
    show f z = chg (Schoenflies.sphereRetraction 2 (g z))
    rw [← chg.apply_symm_apply (f z)]
    congr 1
    apply Subtype.ext
    have hz : ‖g z‖ = 1 := norm_eq_of_mem_sphere (chg.symm (f z))
    rw [Schoenflies.coe_sphereRetraction (fun e => by simp [e] at hz), hz, inv_one, one_smul]

/-- The linear reflection of Euclidean 3-space in the equatorial plane. -/
def lastReflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection

theorem coords3_lastReflection (x : EuclideanSpace ℝ (Fin 3)) :
    Knot.coords3 (lastReflection x) = mirror (Knot.coords3 x) := by
  have h : lastReflection x = x - (2 * x 2) • EuclideanSpace.single 2 1 := by
    unfold lastReflection
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [EuclideanSpace.inner_single_left, two_mul, sub_eq_add_neg, add_smul]
    abel
  simp [h, mirror, Knot.coords3_apply]
  ring

theorem det_lastReflection : LinearMap.det (lastReflection.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
  exact h1

/-- The reflection of the sphere in the equatorial plane. -/
def flip : (sphere 1).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ (sphere 1).carrier :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 2
  chg.symm.trans ((({
    toEquiv := Manifold.sphereEquiv lastReflection
    contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) lastReflection).of_le le_top
    contMDiff_invFun :=
      (Manifold.contMDiff_sphereEquiv (n := 2) lastReflection.symm).of_le le_top } :
    S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2)).trans chg)

theorem crd_flip (s : (sphere 1).carrier) : crd (flip s) = mirror (crd s) := by
  show crd (chg (Manifold.sphereEquiv lastReflection (chg.symm s))) = _
  rw [crd_chg]
  exact coords3_lastReflection _

theorem flip_flip (s : (sphere 1).carrier) : flip (flip s) = s :=
  injective_crd (by simp [crd_flip, mirror])

theorem reverses_flip : (sphere 1).orientation.Reverses (sphere 1).orientation flip := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have h : (Manifold.sphereOrientation 2).Reverses (Manifold.sphereOrientation 2)
      (Manifold.sphereEquiv lastReflection) := by
    rw [Manifold.reverses_sphereEquiv_iff, det_lastReflection]
    norm_num
  have hA : ContMDiff (𝓡 2) (𝓡 2) ∞ (Manifold.sphereEquiv lastReflection) :=
    (Manifold.contMDiff_sphereEquiv (n := 2) lastReflection).of_le le_top
  intro s
  have h1 : (Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2)).Preserves
      (Manifold.sphereOrientation 2) chg.symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ _
  have h2 : (Manifold.sphereOrientation 2).Reverses
      (Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2))
      fun x => chg (Manifold.sphereEquiv lastReflection x) :=
    (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      (hA.mdifferentiable (by simp))).2 h
  exact Manifold.Orientation.PreservesAt.comp
    (g := fun x => chg (Manifold.sphereEquiv lastReflection x)) (f := chg.symm) (h2 _) (h1 s)
    ((chg.contMDiff.comp hA).mdifferentiable (by simp) _)
    (chg.symm.mdifferentiable (by simp) _)

end BordismB.SphereMirror
