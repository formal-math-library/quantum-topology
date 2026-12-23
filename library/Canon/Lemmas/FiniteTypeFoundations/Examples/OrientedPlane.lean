/-
The coordinate plane in space with the standard orientations.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The oriented coordinate plane in space

## Main definitions

* `FiniteTypeFoundations.OrientedPlane.planeMap`: `(a, b) ↦ (0, a, b)`.
* `FiniteTypeFoundations.OrientedPlane.euclideanOrientation n`: the orientation of the standard
  basis of `ℝⁿ`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FiniteTypeFoundations.OrientedPlane

/-- The coordinate plane as a map into space: `(a, b) ↦ (0, a, b)`. -/
def planeMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![0, x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- The standard basis, numbered by the dimension. -/
def euclideanBasis (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The standard orientation of `ℝⁿ`. -/
def euclideanOrientation (n : ℕ) : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  .ofModel (𝓡 n) (euclideanBasis n).orientation

/-- The determinant of a vector followed by the images of two vectors of the plane. -/
theorem euclideanBasis_det_three
    (c : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3))
    (b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ i, c (Fin.cast h i.succ) = planeMap (b i)) :
    (euclideanBasis 3).det c = (c (Fin.cast h 0)) 0 * (euclideanBasis 2).det b := by
  have h1 := hb (Fin.cast finrank_euclideanSpace_fin.symm 0)
  have h2 := hb (Fin.cast finrank_euclideanSpace_fin.symm 1)
  rw [euclideanBasis, euclideanBasis, Basis.det_reindex, Basis.det_reindex, Basis.det_apply,
    Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Function.comp_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, finCongr_apply]
  rw [show Fin.cast finrank_euclideanSpace_fin.symm (1 : Fin 3) =
      Fin.cast h (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 2)).succ from Fin.ext rfl, h1,
    show Fin.cast finrank_euclideanSpace_fin.symm (2 : Fin 3) =
      Fin.cast h (Fin.cast finrank_euclideanSpace_fin.symm (1 : Fin 2)).succ from Fin.ext rfl, h2,
    show Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3) = Fin.cast h 0 from Fin.ext rfl]
  simp [planeMap]
  ring

/-- A basis has the standard orientation exactly when its determinant is positive. -/
theorem orientation_eq_standard_iff {n : ℕ}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n))) :
    b.orientation = (euclideanBasis n).orientation ↔ 0 < (euclideanBasis n).det b := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos]

/-- The map of the plane is injective. -/
theorem planeMap_injective : Function.Injective planeMap := fun x y hxy => by
  ext i
  fin_cases i
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hxy
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hxy

open Filter Topology

/-- The differential of the map of the plane is the map itself. -/
theorem mfderiv_planeMap (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 3) planeMap x = planeMap := by
  rw [mfderiv_eq_fderiv]
  exact planeMap.fderiv

/-- The first coordinate of the velocity of a path through the plane. -/
theorem hasDerivAt_coordinate {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0) (hv : v = mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ)) :
    HasDerivAt (fun t => γ t 0) (v 0) 0 := by
  subst hv
  refine (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivAt 0 ?_
  rw [mfderiv_eq_fderiv]
  exact hγ.differentiableAt.hasDerivAt

/-- A velocity outside the plane has nonzero first coordinate. -/
theorem coordinate_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (h : ∀ w, planeMap w ≠ v) : v 0 ≠ 0 :=
  fun h' => h (WithLp.toLp 2 ![v 1, v 2]) (by
    refine PiLp.ext fun i => ?_
    change (![0, v 1, v 2] : Fin 3 → ℝ) i = v i
    fin_cases i <;> simp [h'])

/-- A path that is at positive height after time zero leaves the plane upwards. -/
theorem coordinate_nonneg {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (hd : HasDerivAt (fun t => γ t 0) d 0) (h0 : γ 0 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ γ t 0 ≤ 0) : 0 ≤ d := by
  refine ge_of_tendsto (b := (0 : ℝ)) (x := 𝓝[>] (0 : ℝ)) (hd.tendsto_slope.mono_left
    (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg (not_le.1 ht).le (le_of_lt htpos)

/-- A vector outside the plane, followed by the standard basis of the plane, is a basis whose
determinant is its first coordinate. -/
theorem exists_basis_cons {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      c (Fin.cast h 0) = v ∧ (∀ i, c (Fin.cast h i.succ) = planeMap (euclideanBasis 2 i)) ∧
        (c.orientation = (euclideanBasis 3).orientation ↔ 0 < v 0) := by
  set w := Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin 3)) v
    fun i => planeMap (euclideanBasis 2 i) with hw
  have hdet : (euclideanBasis 3).det (w ∘ Fin.cast h.symm) = v 0 := by
    rw [euclideanBasis_det_three _ (euclideanBasis 2) h (fun i => by simp [w])]
    simp [w, Basis.det_self]
  obtain ⟨hli, hsp⟩ := ((euclideanBasis 3).is_basis_iff_det).2 (hdet ▸ hv.isUnit)
  refine ⟨Basis.mk hli hsp.ge, ?_, fun i => ?_, ?_⟩
  · simp only [Basis.coe_mk, Function.comp_apply, w]
    exact Fin.cons_zero (α := fun _ => EuclideanSpace ℝ (Fin 3)) _ _
  · simp only [Basis.coe_mk, Function.comp_apply, w]
    exact Fin.cons_succ (α := fun _ => EuclideanSpace ℝ (Fin 3)) _ _ i
  · rw [orientation_eq_standard_iff, Basis.coe_mk, hdet]

/-- An orientation is not its negative. -/
theorem orientation_ne_neg (n : ℕ) :
    (euclideanBasis n).orientation ≠ -(euclideanBasis n).orientation :=
  Module.Ray.ne_neg_self _

end FiniteTypeFoundations.OrientedPlane

end
