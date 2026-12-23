/-
The plane as an oriented piecewise-linear surface.
-/
import Canon.BordismPresentation.StringNet.Orientation
import Canon.Lemmas.PL.AffineGerm
import Canon.PL.Map.Witnesses.HalfSpace

/-!
# The plane as an oriented surface

The plane `ℂ` with its one chart is an oriented piecewise-linear surface. Its discs contain the
images of the square under affine maps of positive determinant.
-/

namespace BordismPresentation.StringNet

open Set Filter Topology
open scoped Manifold Complex ComplexConjugate

/-- The plane is a piecewise-linear surface. -/
instance hasGroupoid_plane : HasGroupoid ℂ (PL.plGroupoid 𝓘(ℝ, ℂ)) :=
  inferInstance

/-- The standard orientation of the plane, by the identity chart. -/
def planeOrientation : SurfaceOrientation ℂ where
  charts := {OpenPartialHomeomorph.refl ℂ}
  subset_maximalAtlas := by
    rintro e rfl
    exact StructureGroupoid.subset_maximalAtlas _ (by simp [chartedSpaceSelf_atlas])
  exists_chart x := ⟨_, rfl, mem_univ x⟩
  compatible := by
    rintro e rfl e' rfl x -
    refine ⟨univ, univ_mem, {AffineMap.id ℝ ℂ}, fun a ha => ?_, fun y _ =>
      ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
    rw [Finset.mem_singleton] at ha
    subst ha
    simp

/-- An affine map of positive determinant is positive everywhere in the plane. -/
theorem isPositiveAt_affine (a : ℂ →ᵃ[ℝ] ℂ) (ha : 0 < LinearMap.det a.linear) (z : ℂ) :
    planeOrientation.IsPositiveAt a z := by
  rintro e rfl -
  refine ⟨univ, univ_mem, {a}, fun b hb => ?_, fun y _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩
  rw [Finset.mem_singleton] at hb
  subst hb
  simpa using ha

/-- An affine map of positive determinant that maps the square into `U` gives a disc of `U`. -/
theorem isEmbeddedDisc_affine {U : Set ℂ} (a : ℂ →ᵃ[ℝ] ℂ) (ha : 0 < LinearMap.det a.linear)
    (hU : MapsTo a unitSquare U) : IsEmbeddedDisc planeOrientation U a where
  isPLMap := by
    refine PL.isPLMap_model_iff.2 ⟨?_, fun p => ?_⟩
    · exact (AffineMap.continuous_of_finiteDimensional a).comp continuous_subtype_val
    · exact PL.isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun _ => rfl)
  injOn := by
    have hinj : Function.Injective a := by
      rw [← AffineMap.linear_injective_iff a]
      exact LinearMap.equivOfDetNeZero a.linear ha.ne' |>.injective
    exact hinj.injOn
  mapsTo := hU
  positive z _ := isPositiveAt_affine a ha z

/-- Where a map of the plane agrees with an affine map it is positive only if the affine map has
positive determinant. -/
theorem det_pos_of_isPositiveAt {h : ℂ → ℂ} {z : ℂ} (a : ℂ →ᵃ[ℝ] ℂ)
    (hz : planeOrientation.IsPositiveAt h z) (ha : h =ᶠ[𝓝 z] a) :
    0 < LinearMap.det a.linear := by
  obtain ⟨u, hu, A, hA, hsel⟩ := hz _ rfl (mem_univ (h z))
  have hW : (interior (u ∩ {y | h y = a y})).Nonempty :=
    ⟨z, mem_interior_iff_mem_nhds.2 (inter_mem hu ha)⟩
  have hmem : a ∈ A := by
    refine PL.affineMap_mem_of_forall_exists_eq a A hW fun y hy => ?_
    obtain ⟨b, hb, hb'⟩ := hsel y hy.1
    exact ⟨b, hb, by simpa using hy.2.symm.trans hb'⟩
  simpa using hA a hmem

end BordismPresentation.StringNet
