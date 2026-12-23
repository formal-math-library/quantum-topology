import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Models.Annulus.Manifold

open Set Filter Topology Module Manifold Canon.Models.Annulus
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

/-- The orientation of the circle `ℝ/ℤ` of the model `Canon.Models.Annulus.Manifold`: every chart
positive (its transitions are translations).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def oddRowCircOrientation : HQFT.ManifoldOrientation (𝓡 1) Circ where
  sign _ := 1
  eventually_coherent _ := Eventually.of_forall fun x => by
    rw [det_tangentCoordChange_circ]
    norm_num

/-- The circle `ℝ/ℤ` as a pointed closed oriented `1`-manifold of HQFT, every chart positive, base
point `0`. The end of the object at odd `n`; it is not empty.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def oddRowCircle : HQFT.PointedClosedManifold.{0} 1 where
  M := Circ
  orientation := oddRowCircOrientation
  basepoints := {0}
  existsUnique_basepoint m := ⟨0, ⟨rfl, isPreconnected_univ_circ.subset_connectedComponent
      (mem_univ m) (mem_univ 0)⟩, fun _ h ↦ h.1⟩

/-- The orientation of the annulus `ℝ/ℤ × [0, 1]` over HQFT's model `𝓡∂ 2`: every chart positive
(all transitions are `w ↦ ±w + c`, of determinant `1`). A piece of the object at odd `n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def oddRowAnnOrientation : HQFT.ManifoldOrientation (𝓡∂ 2) Ann where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [det_tangentCoordChange_ann x] with y hy
    rw [hy]
    norm_num

/-- HQFT's boundary determinant in dimension `2`: minus the second coordinate of the image of the
unit tangent vector. Used for the boundary orientations of the object at odd `n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem oddRow_boundaryOrientationDet_eq
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    HQFT.boundaryOrientationDet A = -(A (EuclideanSpace.single 0 1)) 1 := by
  simp [HQFT.boundaryOrientationDet, Matrix.det_fin_two]

/-- The circle `ℝ/ℤ × 0` of the annulus carries the opposite of HQFT's induced orientation
(outward normal first): its boundary determinant is negative.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem oddRow_incl_orientation₀ (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt false)) θ) < 0 := by
  rw [(incl_affine false θ).2, oddRow_boundaryOrientationDet_eq]
  simp [vec, fl]

/-- The circle `ℝ/ℤ × 1` of the annulus carries HQFT's induced orientation (outward normal
first): its boundary determinant is positive.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem oddRow_incl_orientation₁ (θ : Circ) :
    0 < HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt true)) θ) := by
  rw [(incl_affine true θ).2, oddRow_boundaryOrientationDet_eq]
  simp [vec, fl]

/-- The object at odd `n`: the annulus
`ℝ/ℤ × [0, 1]` as an HQFT cobordism at `n = 1`, from the circle `ℝ/ℤ × 0` to the circle
`ℝ/ℤ × 1`, every chart of the total space and of both ends positive. Every field is proved;
nothing is assumed. Both ends are the non-empty circle `oddRowCircle`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def oddRowAnnulus : HQFT.Cobordism.{0} 1 where
  W := Ann
  chartedSpace := annCharted
  isManifold := annManifold
  orientation := oddRowAnnOrientation
  base₀ := oddRowCircle
  base₁ := oddRowCircle
  incl₀ := incl (endpt false)
  incl₁ := incl (endpt true)
  isClosedEmbedding₀ := (continuous_id.prodMk continuous_const).isClosedEmbedding
    fun _ _ h ↦ congrArg Prod.fst h
  isClosedEmbedding₁ := (continuous_id.prodMk continuous_const).isClosedEmbedding
    fun _ _ h ↦ congrArg Prod.fst h
  contMDiff₀ θ := (incl_affine false θ).1
  contMDiff₁ θ := (incl_affine true θ).1
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
    exact endpt_ne θ θ' h.symm
  range_union := boundary_ann_eq.symm
  orientation₀ m := by
    show (((1 * 1 : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet
      (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt false)) m) < 0
    simpa using oddRow_incl_orientation₀ m
  orientation₁ m := by
    show 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet
      (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt true)) m)
    simpa using oddRow_incl_orientation₁ m

/-- On a closed oriented manifold `Y` with a point `y`, the reversed orientation `Y.orientation.neg`
is not `Y.orientation`: at `y` an orientation of the tangent space is never its own negative.
Hypothesis: the point `y` (so `Y` is not empty; on the empty manifold the two are equal).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem oddRow_neg_orientation_ne {n : ℕ} (Y : ClosedOrientedManifold.{u} n) (y : Y) :
    Y.orientation.neg ≠ Y.orientation := by
  intro h
  have h' := congrArg (fun o : TangentOrientation (𝓡 n) Y n => o.toFun y) h
  exact Module.Ray.ne_neg_self (Y.orientation.toFun y) h'.symm

/-- At odd `n`: there is an HQFT cobordism at `n = 1` (the annulus
`oddRowAnnulus`, every chart positive, both ends the circle) whose outgoing end, as `forget`
gives it under any `hW`; none is proved here (`forget_snd_fst`: the end is `forgetEnd W.base₁`),
carries the
REVERSED orientation of its base with base points forgotten, and the two orientations DIFFER
there: the sign between the two carriers at `n = 1` is `-1`, not `+1`. The end is non-empty, so
the `≠` is not empty talk.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetEnd_neg_at_one :
    ∃ W : HQFT.Cobordism.{0} 1,
      (forgetEnd W.base₁).orientation = (forgetBasepoints W.base₁).orientation.neg ∧
        (forgetEnd W.base₁).orientation ≠ (forgetBasepoints W.base₁).orientation :=
  ⟨oddRowAnnulus, forgetEnd_orientation_of_odd _ odd_one, by
    rw [forgetEnd_orientation_of_odd _ odd_one]
    exact oddRow_neg_orientation_ne (forgetBasepoints oddRowAnnulus.base₁) (0 : Circ)⟩

end Bordism.HQFTBridge
