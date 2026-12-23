/-
Closed oriented manifolds are fully dualizable in the bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Bridge.Proofs.Bord2.Assembly.OrientedPoints
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.DualPair
import Canon.Lemmas.HandleCalculus.Dualizable.Transport
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# Full dualizability of closed manifolds in the bordism bicategory

The positive point is fully dualizable among the bordisms of points.  Its dual pair times a closed
oriented manifold `b` of dimension `k` makes `b` fully dualizable among the bordisms of dimensions
`k`, `k + 1` and `k + 2`.

## Main results

* `HandleCalculus.isFullyDualizableObject_closedManifold`: the full dualizability.
* `HandleCalculus.dualIf_obj_closedManifold`: the duals of the images of `b` under symmetric
  monoidal homomorphisms.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory CategoryTheory.Bicategory Set Function
open Oriented Oriented.CobBicat BordismB

universe w v u

noncomputable section

namespace HandleCalculus

open ClosedFactor

set_option maxHeartbeats 4000000 in
-- comparing the two presentations of the bordism bicategory unfolds the constraints
/-- The positive point is fully dualizable in the bordism bicategory of points. -/
theorem isFullyDualizableObject_point :
    (BordismBicat 0).monoidal.IsFullyDualizableObject (CobBicat.of BordismB.point) := by
  obtain ⟨Q, hQ, he, hc⟩ :=
    Canon.Bridge.Oriented.calabiYau_classification_cobBicat.{0, 0, 0}.1
  refine ⟨⟨Q.left, Q.right, Q.ev, Q.coev,
    by with_unfolding_all exact Q.cuspLeft, by with_unfolding_all exact Q.cuspRight⟩, hQ, ?_, ?_⟩
  · with_unfolding_all exact he
  · with_unfolding_all exact hc

/-- The positive point times `S` is `S`, by the projection. -/
theorem nonempty_pointTight {k : ℕ} (S : ClosedOrientedManifold k) :
    Nonempty (Tight (timesObj S (CobBicat.of BordismB.point)) (CobBicat.of S)) := by
  have : Subsingleton BordismB.point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  let e : (BordismB.point.carrier × S.carrier) ≃ₘ^∞⟮(𝓡 0).prod (𝓡 k), 𝓡 k⟯ S.carrier :=
    { toFun := Prod.snd
      invFun := fun s => ((0 : EuclideanSpace ℝ (Fin 0)), s)
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_snd
      contMDiff_invFun := contMDiff_const.prodMk contMDiff_id }
  have he : (BordismB.point.orientation.prod S.orientation).Preserves S.orientation e :=
    fun p => Manifold.Orientation.preservesAt_snd_of_unique _ _ _
      (Manifold.Orientation.euclidean_zero_toFun _)
  exact ⟨⟨(objDiffeo BordismB.point S).trans e,
    (preserves_objDiffeo BordismB.point S).diffeomorph_trans he⟩⟩

/-- **A closed oriented manifold is fully dualizable** in the bordism bicategory of its dimension
and the two following ones. -/
theorem isFullyDualizableObject_closedManifold {k : ℕ} (b : ClosedOrientedManifold k) :
    (BordismBicat k).monoidal.IsFullyDualizableObject (CobBicat.of b) := by
  obtain ⟨P, hP, he, hc⟩ := isFullyDualizableObject_point
  obtain ⟨φ⟩ : Nonempty (Tight (timesObj b P.left) (CobBicat.of b)) := hP ▸ nonempty_pointTight b
  obtain ⟨Q, hQ, -, he', hc'⟩ :=
    exists_dualPair (S := b) P he hc φ (Tight.refl (timesObj b P.right))
  exact ⟨Q, hQ, he', hc'⟩

/-- The value at a closed oriented manifold of a symmetric monoidal homomorphism out of the
bordism bicategory has a dual with an adjointable coevaluation. -/
theorem dualIf_obj_closedManifold {k : ℕ} {C : SymMonBicat.{w, v, u}}
    (E : SymmetricMonoidalHomomorphism (BordismBicat k) C) (b : ClosedOrientedManifold k) :
    DualIf C (E.toPseudofunctor.obj (CobBicat.of b)) :=
  dualIf_obj E (isFullyDualizableObject_closedManifold b)

end HandleCalculus
