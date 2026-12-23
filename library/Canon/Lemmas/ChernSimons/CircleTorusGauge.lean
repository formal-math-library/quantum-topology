/-
Gauge transformations of the circle bundle on the torus and its variations.
-/
import Canon.Lemmas.ChernSimons.CircleTorus

/-!
# The gauge action on the variations of the circle bundle

Translations of connections, read as one-forms on the torus, are unchanged by gauge
transformations, for the circle is abelian and gauge transformations keep the fibres.

## Main results

* `ChernSimons.CircleTorus.scalarForm_pullback`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace ChernSimons.CircleTorus

attribute [local instance] torusAction

/-- The one-form of the difference of two pulled back connections is the one-form of the
difference of the connections. -/
theorem scalarForm_pullback (φ : torusBundle.Gauge) {a a' : torusBundle.Variation}
    {A B A' B' : torusBundle.Connection} (hA : torusBundle.IsPullback φ A' A)
    (hB : torusBundle.IsPullback φ B' B) (ha : B.1 = A.1 + a.1) (ha' : B'.1 = A'.1 + a'.1)
    (x : FlatTorus 2) (v : EuclideanSpace ℝ (Fin 2)) :
    scalarForm a' x v = scalarForm a x v := by
  let q : torusBundle.bundle.E := ((x, 1) : FlatTorus 2 × Circle)
  let u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (v, 0)
  let w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv torusBundle.IQ torusBundle.IQ φ.toDiffeomorph q u
  have h1 : a'.1 q u = a.1 (φ.toDiffeomorph q) w := by
    have eA : A'.1 q u = A.1 (φ.toDiffeomorph q) w := congrArg (fun L => L u) (congrFun hA q)
    have eB : B'.1 q u = B.1 (φ.toDiffeomorph q) w := congrArg (fun L => L u) (congrFun hB q)
    rw [ha', ha] at eB
    have e : @id (EuclideanSpace ℝ (Fin 1)) (A'.1 q u) + @id (EuclideanSpace ℝ (Fin 1)) (a'.1 q u) =
        @id (EuclideanSpace ℝ (Fin 1)) (A.1 (φ.toDiffeomorph q) w) +
          @id (EuclideanSpace ℝ (Fin 1)) (a.1 (φ.toDiffeomorph q) w) := eB
    rw [show @id (EuclideanSpace ℝ (Fin 1)) (A'.1 q u) =
      @id (EuclideanSpace ℝ (Fin 1)) (A.1 (φ.toDiffeomorph q) w) from eA] at e
    exact (add_left_cancel e :)
  have hp : (φ.toDiffeomorph q).1 = x := φ.proj_apply q
  have hw : w.1 = v := by
    have h := mfderiv_comp_apply_of_eq (g := (Prod.fst : FlatTorus 2 × Circle → FlatTorus 2))
      (f := φ.toDiffeomorph) q mdifferentiableAt_fst
      (φ.toDiffeomorph.mdifferentiable (by simp) q) rfl u
    rw [show ((Prod.fst : FlatTorus 2 × Circle → FlatTorus 2) ∘ φ.toDiffeomorph) = Prod.fst from
      funext φ.proj_apply, mfderiv_fst] at h
    erw [mfderiv_fst] at h
    exact h.symm
  have e1 := scalarForm_spec a' q u
  have e2 := scalarForm_spec a (φ.toDiffeomorph q) w
  rw [h1, e2, hw, hp] at e1
  exact e1.symm

end ChernSimons.CircleTorus
