/-
Smooth frames of closed oriented three-manifolds.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmallOrientedModel
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Frames of closed three-manifolds

A closed oriented three-manifold, connected or not, has a smooth frame of its tangent bundle: the
frames of its components.

## Main result

* `FloerAnalysis.SpinClass.exists_isLocalFrameOn_univ`
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace

noncomputable section

namespace FloerAnalysis.SpinClass

/-- The frames of the components, in the lowest universe. -/
private theorem exists_isLocalFrameOn_type_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have h1 (c : ConnectedComponents M) : ∃ (U : Opens M)
      (e : Fin 3 → (x : U) → TangentSpace (𝓡 3) x),
      (∀ x : M, x ∈ U ↔ ConnectedComponents.mk x = c) ∧
      IsLocalFrameOn (V := fun x : U => TangentSpace (𝓡 3) x) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e
        univ := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    obtain ⟨e, he⟩ := exists_isLocalFrameOn (o.restrictOpens U)
    exact ⟨U, e, fun y => ConnectedComponents.coe_eq_coe'.symm, he⟩
  choose U e hU he using h1
  refine ⟨fun i x => e x i ⟨x, (hU x x).2 rfl⟩, fun {x} _ => (he x).linearIndependent (mem_univ _),
    fun {x} _ => (he x).generating (mem_univ _), fun i x _ => ?_⟩
  have h2 : (fun y : U x => (⟨y, e (y : M) i ⟨y, (hU y y).2 rfl⟩⟩ : TangentBundle (𝓡 3) M)) =
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U x → M) ∘ fun y => ⟨y, e x i y⟩ := by
    funext ⟨y, hy⟩
    have h3 (c : ConnectedComponents M) (hc : ConnectedComponents.mk y = c) (hy : y ∈ U c) :
        (e y i ⟨y, (hU y y).2 rfl⟩ : EuclideanSpace ℝ (Fin 3)) = e c i ⟨y, hy⟩ := by
      subst hc
      rfl
    rw [Function.comp_apply, tangentMap, Manifold.mfderiv_opens_subtype_val]
    exact congrArg (fun v => (⟨y, v⟩ : TangentBundle (𝓡 3) M)) (h3 x ((hU x y).1 hy) hy)
  refine (contMDiffAt_subtype_iff (U := U x) (x := ⟨x, (hU x x).2 rfl⟩) (f := fun y =>
    (⟨y, e y i ⟨y, (hU y y).2 rfl⟩⟩ : TangentBundle (𝓡 3) M)) (n := ∞) (I := 𝓡 3)
    (I' := (𝓡 3).tangent)).1 ?_ |>.contMDiffWithinAt
  rw [h2]
  exact ((contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap (m := ∞)
    (by simp)).contMDiffAt.comp _ (((he x).contMDiffOn i).contMDiffAt Filter.univ_mem)

/-- **Closed oriented three-manifolds have frames.** -/
theorem exists_isLocalFrameOn_univ {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
  obtain ⟨N, _, _, _, oN, Φ, -⟩ := Manifold.exists_type_zero_diffeomorph o
  have : T2Space N := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace N := Φ.symm.toHomeomorph.compactSpace
  obtain ⟨e, he⟩ := exists_isLocalFrameOn_type_zero oN
  let A (x : M) := Φ.symm.mfderivToContinuousLinearEquiv (by simp) x
  have h1 (i x) : VectorField.mpullback (𝓡 3) (𝓡 3) Φ.symm (e i) x =
      (A x).symm (e i (Φ.symm x)) :=
    congrArg (· (e i (Φ.symm x))) (ContinuousLinearMap.inverse_equiv (A x))
  refine ⟨fun i x => VectorField.mpullback (𝓡 3) (𝓡 3) Φ.symm (e i) x, fun {x} _ => ?_,
    fun {x} _ => ?_, fun i x _ => ?_⟩
  · simp only [h1]
    exact (he.linearIndependent (mem_univ (Φ.symm x))).map' (A x).symm.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
  · simp only [h1]
    rw [show range (fun i => (A x).symm (e i (Φ.symm x))) =
      (A x).symm.toLinearEquiv.toLinearMap '' range fun i => e i (Φ.symm x) from range_comp _ _,
      Submodule.span_image, top_le_iff.1 (he.generating (mem_univ (Φ.symm x))), Submodule.map_top,
      LinearEquiv.range]
  · exact (ContMDiffAt.mpullback_vectorField_preimage
      ((he.contMDiffOn i).contMDiffAt Filter.univ_mem) Φ.symm.contMDiff.contMDiffAt ⟨A x, rfl⟩
      le_rfl).contMDiffWithinAt

end FloerAnalysis.SpinClass
