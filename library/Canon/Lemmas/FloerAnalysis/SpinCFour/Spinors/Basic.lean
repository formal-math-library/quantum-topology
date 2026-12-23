/-
`Spin^c` structures of four-manifolds in the traditional sense, as lifts of orthonormal frames.
-/
import Canon.FloerAnalysis.SpinCFour
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# `Spin^c` structures as lifts of frames

In the traditional sense a `Spin^c` structure of an oriented Riemannian four-manifold is a lift of
its positive orthonormal frames to the group `Spin^c(4)`.  In a frame the tangent vectors are
quaternions, and so are the spinors of both kinds.  The complex numbers act on spinors from the
left, and Clifford multiplication by a vector `v` is `ψ ↦ ψ v`.  An element of `Spin^c(4)` is a
rotation of the vectors with two unitary maps of the spinors of both kinds that respect Clifford
multiplication.  The first of these maps determines the second one.

A spinor field without zeros turns Clifford multiplication into an isomorphism of the tangent spaces
with the negative spinors, and so it gives an almost complex structure.

## Main definitions

* `FloerAnalysis.IsQuaternionFrame g oX U A`: positive orthonormal frames.
* `FloerAnalysis.IsSpinCMap A B P`: lifts of the change between two frames to `Spin^c(4)`.
* `FloerAnalysis.SpinCLift g oX`: the `Spin^c` structures.
* `FloerAnalysis.SpinCLift.IsEquivalent T T'`: equivalent ones.
* `FloerAnalysis.SpinCLift.IsSpinorField T U ψ`: spinor fields without zeros.
* `FloerAnalysis.SpinCLift.IsSpinorOn T U J ψ`: the spinor field `ψ` gives `J` over `U`.
* `FloerAnalysis.SpinCLift.HasPair T S`: the pair `S` comes from a spinor field.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The standard basis of the quaternions. -/
def quaternionUnit : Fin 4 → ℍ[ℝ] :=
  ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The maps `A x` of the quaternions to the tangent spaces are a **positive orthonormal frame**
over `U`: they are isometries that depend continuously on `x`, and `1, i, j, k` go to a basis that
induces the orientation. -/
structure IsQuaternionFrame
    (g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡∂ 4) x))
    (oX : Manifold.Orientation (𝓡∂ 4) X) (U : Set X)
    (A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x) : Prop where
  /-- The frame is continuous. -/
  continuousOn : ContinuousOn
    (fun p : X × ℍ[ℝ] => (⟨p.1, A p.1 p.2⟩ : TangentBundle (𝓡∂ 4) X)) (U ×ˢ univ)
  /-- The frame is orthonormal. -/
  inner_apply : ∀ x ∈ U, ∀ v w, g.inner x (A x v) (A x w) = ⟪v, w⟫
  /-- The frame is positive. -/
  positive : ∀ x ∈ U, ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x),
    (∀ l, b l = A x (quaternionUnit l)) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x

/-- The map `P` of the positive spinors is a **lift to `Spin^c(4)`** of the change from the frame
`B` to the frame `A`: it is unitary, and with a complex linear map of the negative spinors it
respects Clifford multiplication. -/
structure IsSpinCMap {V : Type*} (A B : ℍ[ℝ] → V) (P : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  /-- The map is complex linear. -/
  map_mul : ∀ (z : ℂ) (q : ℍ[ℝ]), P (z * q) = z * P q
  /-- The map preserves the length. -/
  norm_apply : ∀ q, ‖P q‖ = ‖q‖
  /-- A map of the negative spinors respects Clifford multiplication with it. -/
  exists_minus : ∃ M : ℍ[ℝ] →L[ℝ] ℍ[ℝ], (∀ (z : ℂ) (q : ℍ[ℝ]), M (z * q) = z * M q) ∧
    ∀ v w, A v = B w → ∀ q, M (q * w) = P q * v

/-- A **`Spin^c` structure in the traditional sense** of the four-manifold `X` with the Riemannian
metric `g` and the orientation `oX`: positive orthonormal frames over the sets of an open cover, and
lifts of their changes to `Spin^c(4)` that satisfy the cocycle law. -/
structure SpinCLift
    (g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡∂ 4) x))
    (oX : Manifold.Orientation (𝓡∂ 4) X) where
  /-- The indices of the cover. -/
  Index : Type
  /-- The sets of the cover. -/
  baseSet : Index → Set X
  /-- They are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- They cover `X`. -/
  exists_mem_baseSet : ∀ x, ∃ i, x ∈ baseSet i
  /-- The frames. -/
  frame : Index → ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x
  /-- They are positive and orthonormal. -/
  isQuaternionFrame : ∀ i, IsQuaternionFrame g oX (baseSet i) (frame i)
  /-- The changes of positive spinors: from coordinates in the frame `j` to those in the frame
  `i`. -/
  plus : Index → Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]
  /-- They are continuous. -/
  continuousOn_plus : ∀ i j, ContinuousOn (plus i j) (baseSet i ∩ baseSet j)
  /-- They are lifts of the changes of frames. -/
  isSpinCMap : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j,
    IsSpinCMap (frame i x) (frame j x) (plus i j x)
  /-- The cocycle law. -/
  plus_plus : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k, ∀ q,
    plus i j x (plus j k x q) = plus i k x q

namespace SpinCLift

variable {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The maps `P k i` are an **isomorphism** over `U` from the structure `T` to the structure `T'`:
lifts of the changes from the frames of `T` to those of `T'` that respect the changes of spinors
within both structures. -/
structure IsIsoOn (T T' : SpinCLift g oX) (U : Set X)
    (P : T'.Index → T.Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  /-- The maps are continuous. -/
  continuousOn : ∀ k i, ContinuousOn (P k i) (T'.baseSet k ∩ T.baseSet i ∩ U)
  /-- They are lifts of the changes of frames. -/
  isSpinCMap : ∀ k i, ∀ x ∈ T'.baseSet k ∩ T.baseSet i ∩ U,
    IsSpinCMap (T'.frame k x) (T.frame i x) (P k i x)
  /-- They respect the changes of spinors in `T`. -/
  apply_plus : ∀ k i j, ∀ x ∈ T'.baseSet k ∩ T.baseSet i ∩ U, x ∈ T.baseSet j → ∀ q,
    P k i x (T.plus i j x q) = P k j x q
  /-- They respect the changes of spinors in `T'`. -/
  plus_apply : ∀ k l i, ∀ x ∈ T'.baseSet l ∩ T.baseSet i ∩ U, x ∈ T'.baseSet k → ∀ q,
    T'.plus k l x (P l i x q) = P k i x q

/-- Two `Spin^c` structures are **equivalent** when they are isomorphic over the whole manifold. -/
def IsEquivalent (T T' : SpinCLift g oX) : Prop :=
  ∃ P, IsIsoOn T T' univ P

/-- The family `ψ` of coordinates in the frames is a **spinor field without zeros** over `U`: a
continuous section of the bundle of positive spinors. -/
structure IsSpinorField (T : SpinCLift g oX) (U : Set X) (ψ : T.Index → X → ℍ[ℝ]) : Prop where
  /-- The field is continuous. -/
  continuousOn : ∀ i, ContinuousOn (ψ i) (T.baseSet i ∩ U)
  /-- Its coordinates belong together. -/
  plus_apply : ∀ i j, ∀ x ∈ T.baseSet i ∩ T.baseSet j ∩ U, T.plus i j x (ψ j x) = ψ i x
  /-- It has no zeros. -/
  ne_zero : ∀ i, ∀ x ∈ T.baseSet i ∩ U, ψ i x ≠ 0

/-- The spinor field `ψ` without zeros over `U` **gives the almost complex structure** `J` there:
the vector `J v` acts on `ψ` as `i` times the vector `v`. -/
structure IsSpinorOn (T : SpinCLift g oX) (U : Set X)
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (ψ : T.Index → X → ℍ[ℝ]) : Prop extends T.IsSpinorField U ψ where
  /-- The almost complex structure is the one of Clifford multiplication. -/
  mul_eq : ∀ i, ∀ x ∈ T.baseSet i ∩ U, ∀ v w, J x (T.frame i x v) = T.frame i x w →
    ψ i x * w = (Complex.I : ℍ[ℝ]) * (ψ i x * v)

/-- The pair `S = (J, P)` **comes from a spinor field** of the `Spin^c` structure `T`, which has no
zeros off `P`. -/
def HasPair (T : SpinCLift g oX) (S : AlmostComplexPair oX) : Prop :=
  ∃ ψ, T.IsSpinorOn (S.punctures : Set X)ᶜ S.J ψ

end SpinCLift

end FloerAnalysis
