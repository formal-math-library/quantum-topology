/-
Faces of simplices in affine coordinates.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Faces in affine coordinates

A map `f` of vertices gives an affine map between the coordinate spaces of two standard simplices,
which reads `stdSimplex.map f` in the coordinates of `Manifold.affineSimplex`.

## Main definitions

* `CircleLevel.affMap f`: the affine map of a map of vertices.
* `CircleLevel.affLin f`: its linear part.
* `CircleLevel.vertexPoint j`: the point of the vertex `j`.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace CircleLevel

variable {m k n : ℕ}

/-- The barycentric coordinates of a point in affine coordinates. -/
def bary (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (1 - ∑ j, x j) x

/-- The barycentric coordinates of a point have sum one. -/
theorem sum_bary (x : Fin m → ℝ) : ∑ i, bary x i = 1 := by
  simp [bary, Fin.sum_univ_succ]

/-- The affine coordinates of a point of sum one determine it. -/
theorem bary_tail {y : Fin (m + 1) → ℝ} (h : ∑ i, y i = 1) : bary (Fin.tail y) = y := by
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at h
    simp only [bary, Fin.cons_zero, Fin.tail]
    linarith
  | succ j => simp [bary, Fin.tail]

/-- The affine map of coordinate spaces that a map of vertices induces. -/
def affMap (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ℝ) : Fin k → ℝ :=
  Fin.tail (FunOnFinite.linearMap ℝ ℝ f (bary x))

/-- The sum of coordinates is kept by a map of vertices. -/
theorem sum_linearMap (f : Fin (m + 1) → Fin (k + 1)) (y : Fin (m + 1) → ℝ) :
    ∑ i, FunOnFinite.linearMap ℝ ℝ f y i = ∑ i, y i := by
  simp only [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_fiberwise Finset.univ f y

/-- The barycentric coordinates of the image under an affine map of vertices. -/
theorem bary_affMap (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ℝ) :
    bary (affMap f x) = FunOnFinite.linearMap ℝ ℝ f (bary x) :=
  bary_tail ((sum_linearMap f _).trans (sum_bary x))

/-- Affine maps of vertex maps compose. -/
theorem affMap_affMap (g : Fin (k + 1) → Fin (n + 1)) (f : Fin (m + 1) → Fin (k + 1))
    (x : Fin m → ℝ) : affMap g (affMap f x) = affMap (g ∘ f) x := by
  show Fin.tail (FunOnFinite.linearMap ℝ ℝ g (bary (affMap f x))) = _
  rw [bary_affMap, affMap, FunOnFinite.linearMap_comp]
  rfl

/-- The point of a vertex in affine coordinates. -/
def vertexPoint (j : Fin (m + 1)) : Fin m → ℝ :=
  Fin.tail (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ)

/-- An affine map carries vertices to vertices. -/
theorem affMap_vertexPoint (f : Fin (m + 1) → Fin (k + 1)) (j : Fin (m + 1)) :
    affMap f (vertexPoint j) = vertexPoint (f j) := by
  rw [affMap, vertexPoint, bary_tail (by simp), FunOnFinite.linearMap_piSingle]
  rfl

/-- The vertex `0` is the origin. -/
theorem vertexPoint_zero : vertexPoint (0 : Fin (m + 1)) = 0 := by
  funext l
  simp [vertexPoint, Fin.tail]

/-- The other vertices are the coordinate unit vectors. -/
theorem vertexPoint_succ (j : Fin m) : vertexPoint j.succ = Pi.single j 1 := by
  funext l
  simp [vertexPoint, Fin.tail, Pi.single_apply]

/-- The linear part of `bary`. -/
def baryLin : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun v := Fin.cons (-∑ j, v j) v
  map_add' v w := by
    funext i
    induction i using Fin.cases with
    | zero => simp [Finset.sum_add_distrib, add_comm]
    | succ j => simp
  map_smul' c v := by
    funext i
    induction i using Fin.cases with
    | zero => simp [Finset.mul_sum]
    | succ j => simp

/-- `bary` is affine. -/
theorem bary_eq (x : Fin m → ℝ) : bary x = bary 0 + baryLin x := by
  funext i
  induction i using Fin.cases with
  | zero => simp [bary, baryLin, sub_eq_add_neg]
  | succ j => simp [bary, baryLin]

/-- The linear part of the affine map of a map of vertices. -/
def affLin (f : Fin (m + 1) → Fin (k + 1)) : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.funLeft ℝ ℝ Fin.succ ∘ₗ FunOnFinite.linearMap ℝ ℝ f ∘ₗ baryLin)

/-- An affine map is its linear part up to a translation. -/
theorem affMap_eq (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ℝ) :
    affMap f x = affMap f 0 + affLin f x := by
  rw [affMap, bary_eq, map_add]
  rfl

/-- The linear part on a coordinate unit vector. -/
theorem affLin_single (f : Fin (m + 1) → Fin (k + 1)) (j : Fin m) :
    affLin f (Pi.single j 1) = vertexPoint (f j.succ) - vertexPoint (f 0) := by
  rw [← affMap_vertexPoint f j.succ, ← affMap_vertexPoint f 0, vertexPoint_zero, vertexPoint_succ,
    affMap_eq f (Pi.single j 1), add_sub_cancel_left]

/-- An affine map of vertices has its linear part as derivative. -/
theorem hasFDerivAt_affMap (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ℝ) :
    HasFDerivAt (affMap f) (affLin f) x := by
  rw [show affMap f = fun x => affMap f 0 + affLin f x from funext (affMap_eq f)]
  exact (affLin f).hasFDerivAt.const_add _

/-- An affine map of vertices is smooth. -/
theorem contDiff_affMap (f : Fin (m + 1) → Fin (k + 1)) : ContDiff ℝ ∞ (affMap f) := by
  rw [show affMap f = fun x => affMap f 0 + affLin f x from funext (affMap_eq f)]
  exact contDiff_const.add (affLin f).contDiff

/-- An affine map of vertices keeps the simplices. -/
theorem affMap_mem (f : Fin (m + 1) → Fin (k + 1)) {x : Fin m → ℝ} (hx : x ∈ affineSimplex m) :
    affMap f x ∈ affineSimplex k := by
  have h := (stdSimplex.map f (affineSimplex.toStdSimplex ⟨x, hx⟩)).2
  have hb : bary (affMap f x) ∈ stdSimplex ℝ (Fin (k + 1)) := by rw [bary_affMap]; exact h
  refine ⟨fun j => ?_, ?_⟩
  · simpa [bary] using hb.1 j.succ
  · simpa [bary] using hb.1 0

/-- An affine map of vertices reads the map of standard simplices. -/
theorem toStdSimplex_affMap (f : Fin (m + 1) → Fin (k + 1)) {x : Fin m → ℝ}
    (hx : x ∈ affineSimplex m) :
    affineSimplex.toStdSimplex ⟨affMap f x, affMap_mem f hx⟩ =
      stdSimplex.map f (affineSimplex.toStdSimplex ⟨x, hx⟩) :=
  Subtype.ext (bary_affMap f x)

/-- The affine coordinates of a point of the standard simplex lie in the affine simplex. -/
theorem tail_mem (y : stdSimplex ℝ (Fin (m + 1))) : Fin.tail y.1 ∈ affineSimplex m := by
  have h : bary (Fin.tail y.1) = y.1 := bary_tail y.2.2
  refine ⟨fun j => y.2.1 j.succ, ?_⟩
  have h0 := y.2.1 0
  rw [← h] at h0
  simpa [bary] using h0

end CircleLevel
