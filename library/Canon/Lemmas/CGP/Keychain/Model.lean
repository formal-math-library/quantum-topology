/-
The decorated spheres and the closed manifold of the keychain example.
-/
import Canon.CGP.StandardSphere
import Canon.CGP.Sphere
import Canon.Lemmas.CGP.SphereReflection
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Surface.Torus

/-!
# The keychain: two spheres and `S² × S¹`

For an odd level `r` and an integer `k ≠ 0` the mirror of the decorated sphere `Ŝ_k` in the plane
`x = 0` is the standard sphere of the sequence `((V_0, +), (σ^k, -), (V_0, -))`; all degrees are
zero.  The cylinder over `Ŝ_k`, bent to the outgoing side, ends on the disjoint union of the
mirror and `Ŝ_k`; bent the other way it starts there.  The two bent cylinders glue to
`S² × S¹` with the three circles over the marked points.

For `k = 0` the definitions below are not those of a mirror: they keep the marked point coloured by
the trivial module `σ^0`, which `Ŝ_0` does not have.

## Main definitions

* `CGP.Keychain.mirrorSphere`, `CGP.Keychain.surface`: the mirror and the disjoint union, for
  `k ≠ 0`.
* `CGP.Keychain.mirror`: the reflection of the sphere in the plane `x = 0`.
* `CGP.Keychain.Space`, `CGP.Keychain.mk`, `CGP.Keychain.orientation`: `S² × S¹` over the
  half-space with its product orientation.
* `CGP.Keychain.winding`: the projection to the circle, whose angle is the winding.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup.UnrolledSl2 Manifold

noncomputable section

namespace CGP

namespace Keychain

variable {r : ℕ} [NeZero r]

/-- For odd `r` the module `V_0` has degree `0`. -/
theorem hasDegree_typicalModule_zero (hr : Odd r) :
    WeightModuleB.hasDegree r 0 (typicalModule r 0) := by
  have h : (((0 : ℂ) + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := by
    obtain ⟨j, rfl⟩ := hr
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨j, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  exact h ▸ hasDegree_highestWeightRep _ le_rfl

/-- The module `σ^k` has degree `0`. -/
theorem hasDegree_sigmaModule_zero (k : ℤ) : WeightModuleB.hasDegree r 0 (sigmaModule r k) :=
  sphereTopMark_degree r k ▸ (sphereTopMark r k).hasDegree

/-- The three terms of the mirror of `Ŝ_k`, for `k ≠ 0`.  For `k = 0` the second one is still there,
though `Ŝ_0` has no point coloured by `σ^0`. -/
def mirrorTerms (r : ℕ) [NeZero r] (k : ℤ) : List (WeightModuleB r × Bool) :=
  [(typicalModule r 0, true), (sigmaModule r k, false), (typicalModule r 0, false)]

/-- The mirror of the decorated sphere `Ŝ_k`, for odd `r` and `k ≠ 0`.  For `k = 0` it has one marked
point too many (`CGP.Keychain.exists_mem_marks_mirrorSphere_zero`). -/
def mirrorSphere (hr : Odd r) (k : ℤ) : DecoratedSurface r :=
  DecoratedSurface.standardSphere (mirrorTerms r k) (fun _ => 0)
    (fun j => by
      fin_cases j
      exacts [hasDegree_typicalModule_zero hr, hasDegree_sigmaModule_zero k,
        hasDegree_typicalModule_zero hr])
    (by simp)

/-- The disjoint union of `CGP.Keychain.mirrorSphere` and `Ŝ_k`: for `k ≠ 0` the common boundary of
the two bent cylinders. -/
def surface (hr : Odd r) (k : ℤ) : DecoratedSurface r :=
  (mirrorSphere hr k).sum (sphere r k)

/-- The reflection of the sphere in the plane `x = 0`. -/
abbrev mirror : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereIsometry (axisReflection 0)

/-- The distribution of the coordinates of `S² × S¹`: the circle first. -/
def coord : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
  (Equiv.sumComm (Fin 2) (Fin 1)).trans finSumFinEquiv

/-- The coordinate of the circle is the coordinate `0`. -/
theorem coord_inr_zero : coord (Sum.inr 0) = 0 := rfl

/-- The product `S² × S¹`, charted over the half-space of dimension `3`. -/
abbrev Space : Type :=
  EuclideanProdOverHalfSpace coord coord_inr_zero
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × OverHalfSpace 1 Circle)

/-- The identity map from `S² × S¹` onto `Keychain.Space`, a diffeomorphism. -/
def ofProd :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡∂ 3⟯
      Space :=
  ((Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
      (OverHalfSpace.diffeomorph 1 Circle ∞)).trans
    (EuclideanProdOverHalfSpace.diffeomorph coord coord_inr_zero
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × OverHalfSpace 1 Circle) ∞)

/-- The orientation of `S² × S¹`: the product of the orientation of the sphere and the
counterclockwise orientation of the circle, the sphere first. -/
def orientation : Manifold.Orientation (𝓡∂ 3) Space :=
  EuclideanProdOverHalfSpace.orientation coord coord_inr_zero
    ((Manifold.sphereOrientation 2).prod
      (OverHalfSpace.orientation 1 Surface.circleOrientation))

/-- The projection of `S² × S¹` to the circle. -/
def winding : C(Space, Circle) where
  toFun p := (ofProd.symm p).2
  continuous_toFun := continuous_snd.comp ofProd.symm.continuous

end Keychain

end CGP
