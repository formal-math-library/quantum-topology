/-
Surgery on the closure of a braid word.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Every braid word presents a closed oriented 3-manifold

The closure of a braid word, with its blackboard framing, has a result of surgery.

## Main results

* `Disproofs.exists_isClosureSurgery_of_word`
-/

namespace Disproofs

open scoped Manifold ContDiff

/-- Every braid word presents a closed connected oriented 3-manifold: the result of surgery along
its closure with the blackboard framing. -/
theorem exists_isClosureSurgery_of_word {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ Braid.IsClosureSurgery w M o := by
  obtain ⟨L₀, f, hf⟩ := Braid.ClosedBraid.exists_isClosedBraid w
  let e := fun c => ReshetikhinTuraev.Component.mk w (f c)
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ :=
    ⟨L₀.toSphere, fun c => ReshetikhinTuraev.linkingMatrix w (e c) (e c)⟩
  have hL : Braid.IsFramedClosure w L e :=
    ⟨f, L₀, hf, Knot.Link.IsotopicB.refl _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT
    (p := fun _ => 0) (q := fun _ => 1) (r := fun _ => -1) (s := fun _ => 0) fun _ => by norm_num
  obtain ⟨h, g, h1, h2, h3⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  have hsur : Kirby.IsSurgery L _ o := ⟨inferInstance, T, hlk, h, g, h1, h2, h3⟩
  exact ⟨_, inferInstance, inferInstance, inferInstance, o, hs.1, hsur.compactSpace,
    hsur.connectedSpace, _, L, e, hL, hsur⟩

/-- The product `S¹ × S²`, charted over the Euclidean space, is obtained by surgery along the
closure of the word without letters on one strand. -/
theorem exists_circle_prod_sphere_isClosureSurgery :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N),
      Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Braid.IsClosureSurgery ([] : List (Fin (1 - 1) × Bool)) N o := by
  let c : Fin 1 ⊕ Fin 2 ≃ Fin 3 := (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv
  have hc : c (Sum.inr 0) = 0 := rfl
  let P : Type := Manifold.EuclideanProdOverHalfSpace c hc
    (Circle × Manifold.OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  let φ : Manifold.OverEuclidean 3 P ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
      Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (((Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞)
      (Manifold.OverHalfSpace.diffeomorph 2 _ ∞)).trans
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph c hc _ ∞)).trans
      (Manifold.OverEuclidean.diffeomorph 3 P ∞)).symm
  let o := Surface.circleOrientation.prod (Manifold.sphereOrientation 2)
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) o φ.symm
  exact ⟨_, inferInstance, inferInstance, inferInstance, o', ⟨φ⟩,
    (Braid.isClosureSurgery_nil_circle_prod_sphere o).of_diffeomorphic ⟨φ.symm, ho'⟩⟩

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
