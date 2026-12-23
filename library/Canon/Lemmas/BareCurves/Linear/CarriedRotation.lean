/-
Data along a curve with boundary, carried to another curve.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryDirections
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Rotations, frames and volume forms on another curve

Two curves are parametrised by diffeomorphic surfaces, and linear maps carry the tangent spaces of
the ambient manifold along the first curve to those along the second one.  They carry normal
rotations, adapted frames and real volume forms, too.

## Main results

* `BareCurves.IsCommonPart.isNormalRotation`: rotations of the normal planes.
* `BareCurves.IsCommonPart.isAdapted`: rotations that are adapted to frames along the boundary.
* `BareCurves.IsCommonPart.isRealVolume`: volume forms that are real on the threefold.
* `BareCurves.IsCommonPart.isTotallyReal`: the threefold is totally real along the other boundary.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {S S' : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S']

namespace IsCommonPart

variable {J J' : EndoField E X} {u : S → X} {u' : S' → X} {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'}
  {T T' I : S → E →L[ℝ] E} {I' : S' → E →L[ℝ] E}
  (h : IsCommonPart J J' i u u' univ φ φ.symm T T' I I')
include h

/-- Fields along a curve are carried to the other curve. -/
theorem isSmoothAlong {w : S → E} (hw : IsSmoothAlong u w) :
    IsSmoothAlong u' fun q => T (φ.symm q) (w (φ.symm q)) := fun q => by
  have h1 := (h.contMDiffAt (φ.symm q) trivial w (hw _)).comp q φ.symm.contMDiff.contMDiffAt
  refine h1.congr_of_eventuallyEq (.of_forall fun q' => ?_)
  exact congrArg (fun x => (⟨u' x, T (φ.symm q') (w (φ.symm q'))⟩ : TangentBundle 𝓘(ℝ, E) X))
    (φ.apply_symm_apply q').symm

/-- Fields along the other curve are carried back. -/
theorem isSmoothAlong_symm {w : S' → E} (hw : IsSmoothAlong u' w) :
    IsSmoothAlong u fun p => T' p (w (φ p)) := fun p =>
  h.contMDiffAt_symm p trivial (w ∘ φ) ((hw (φ p)).comp p φ.contMDiff.contMDiffAt)

/-- The maps back are complex. -/
theorem symm_structure (p : S) (e : E) :
    T' p (structureAt J' (u' (φ p)) e) = structureAt J (u p) (T' p e) := by
  rw [← (h.symm_apply p trivial (structureAt J (u p) (T' p e))).1, h.map_structure p trivial,
    (h.symm_apply p trivial e).2]

/-- The rotation along the other curve. -/
theorem turn_eq (q : S') (e : E) :
    I' q e = T (φ.symm q) (I (φ.symm q) (T' (φ.symm q) e)) := by
  rw [← h.turn_map _ trivial, (h.symm_apply _ trivial _).2, φ.apply_symm_apply]

/-- A rotation of the normal planes is carried to the other curve. -/
theorem isNormalRotation (hi : ∀ p, Injective (curveDeriv (E := E) u p))
    (hi' : ∀ p, Injective (curveDeriv (E := E) u' p)) (hI : IsNormalRotation J u I) :
    IsNormalRotation J' u' I' := by
  refine ⟨fun w hw => ?_, fun q e => ?_⟩
  · simpa only [h.turn_eq, φ.apply_symm_apply] using
      h.isSmoothAlong (hI.1 _ (h.isSmoothAlong_symm hw))
  · obtain ⟨p, rfl⟩ : ∃ p : S, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
    obtain ⟨e, rfl⟩ : ∃ e', T p e' = e := ⟨_, (h.symm_apply p trivial e).2⟩
    have h1 (e) : I' (φ p) (T p e) = T p (I p e) := h.turn_map p trivial e
    have h2 := h.injective (p := p) trivial
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, ← map_zero (T p), h2.eq_iff, (hI.2 p e).1]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := h.map_curveDeriv p trivial a
        exact ⟨b, hb.symm⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := h.exists_curveDeriv hi hi' (p := p) trivial b
        exact ⟨a, h2 (ha.trans hb)⟩
    · rw [h1, h1, h1, (hI.2 p e).2.1, map_neg]
    · rw [h1, ← h.map_structure p trivial, h1, (hI.2 p e).2.2, h.map_structure p trivial]

/-- Volume forms that are real on the threefold are carried to the other curve. -/
theorem isRealVolume (hu : IsBorderedCurve J i u)
    {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u Ω) :
    IsRealVolume J' i u' fun q => (Ω (φ.symm q)).compContinuousLinearMap (T' (φ.symm q)) where
  contMDiff a ha := by
    have h1 := (hΩ.contMDiff (fun k p => T' p (a k (φ p))) fun k =>
      h.isSmoothAlong_symm (ha k)).comp φ.symm.contMDiff
    simpa [Function.comp_def] using h1
  map_structure q a := by
    obtain ⟨p, rfl⟩ : ∃ p : S, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
    rw [φ.symm_apply_apply]
    refine Eq.trans ?_ (hΩ.map_structure p (T' p ∘ a))
    exact congrArg (Ω p) ((comp_update (T' p) a 0 _).trans (congrArg _ (h.symm_structure p _)))
  ne_zero q h0 := hΩ.ne_zero (φ.symm q) <| ContinuousAlternatingMap.ext fun a => by
    have h1 := congrArg (fun β : E [⋀^Fin 3]→L[ℝ] ℂ => β fun k => T (φ.symm q) (a k)) h0
    refine Eq.trans (congrArg (Ω (φ.symm q)) (funext fun k => ?_)) h1
    exact (h.symm_apply _ trivial (a k)).1.symm
  im_eq_zero q hq m hm a := by
    obtain ⟨p, rfl⟩ : ∃ p : S, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
    have hp := (h.mem_boundary_iff p trivial).1 hq
    obtain ⟨m₁, hm₁⟩ := hu.mapsTo hp
    choose b hb using fun k => h.exists_threefoldDeriv hu trivial hp hm₁ hm (a k)
    rw [φ.symm_apply_apply, ← hΩ.im_eq_zero p hp m₁ hm₁ b]
    refine congrArg (fun a => (Ω p a).im) (funext fun k => ?_)
    exact (congrArg (T' p) (hb k).symm).trans (h.symm_apply p trivial _).1

/-- Along the boundary of the other curve the threefold is totally real. -/
theorem isTotallyReal (hu : IsBorderedCurve J i u) {q : S'}
    (hq : q ∈ (𝓡∂ 2).boundary S') {m : M} (hm : i m = u' q) {a b : EuclideanSpace ℝ (Fin 3)}
    (hab : threefoldDeriv (E := E) i m a = structureAt J' (i m) (threefoldDeriv i m b)) :
    a = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p : S, φ p = q := ⟨φ.symm q, φ.apply_symm_apply q⟩
  have hp := (h.mem_boundary_iff p trivial).1 hq
  obtain ⟨m₁, hm₁⟩ := hu.mapsTo hp
  obtain ⟨a', ha'⟩ := h.exists_threefoldDeriv hu trivial hp hm₁ hm a
  obtain ⟨b', hb'⟩ := h.exists_threefoldDeriv hu trivial hp hm₁ hm b
  rw [← ha', ← hb', hm, ← h.map_structure p trivial, (h.injective (p := p) trivial).eq_iff,
    ← hm₁] at hab
  refine hu.isTotallyReal m a 0 ?_
  rw [← ha', hu.isTotallyReal m₁ _ _ hab]
  simp

variable [BorderedRiemannSurface S] [BorderedRiemannSurface S'] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Adapted rotations are carried to adapted rotations. -/
theorem isAdapted {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hA : IsAdapted J u i I f)
    {f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hf : ∀ p k, frameVector (E := E) i (f' p) k = T p (frameVector i (f p) k)) :
    IsAdapted J' u' i I' (f'.comp (boundaryMap φ.symm)) := by
  obtain ⟨h1, h2, ξ, hξ, h3, h4⟩ := hA
  have h5 (p e) : T p (I p e) = I' (φ p) (T p e) := (h.turn_map p trivial e).symm
  have h6 (p e) : T p (structureAt J (u p) e) = structureAt J' (u' (φ p)) (T p e) :=
    h.map_structure p trivial e
  refine ⟨fun q hq e => ?_, fun q => ?_, fun q => T (φ.symm q) (ξ (φ.symm q)), h.isSmoothAlong hξ,
    fun q => ⟨?_, ?_⟩, fun q => ?_⟩
  · have h7 := h1 (φ.symm q) (disjoint_left.2 fun p hp hb => disjoint_left.1 hq ?_
      ((BorderedRiemannSurface.apply_mem_boundary_iff φ p).2 hb)) (T' (φ.symm q) e)
    · have h8 := congrArg (T (φ.symm q)) h7
      rwa [map_neg, h5, h5, h5, h6, φ.apply_symm_apply, (h.symm_apply _ trivial e).2] at h8
    · have h8 := φ.continuous.image_connectedComponent_subset (φ.symm q) (mem_image_of_mem _ hp)
      rwa [φ.apply_symm_apply] at h8
  · have h7 := congrArg (T (φ.symm q)) (h2 (boundaryMap φ.symm q))
    change T (φ.symm q) (I (φ.symm q) _) = T (φ.symm q) (-I (φ.symm q) (I (φ.symm q) _)) at h7
    rw [map_neg, h5, h5, h5, φ.apply_symm_apply] at h7
    rw [ContinuousMap.comp_apply, hf, hf]
    exact h7
  · rw [← map_zero (T (φ.symm q)), (h.injective (p := φ.symm q) trivial).ne_iff]
    exact (h3 _).1
  · have h7 := congrArg (T (φ.symm q)) (h3 (φ.symm q)).2
    rwa [h5, h6, φ.apply_symm_apply] at h7
  · have h7 := congrArg (T (φ.symm q)) (h4 (boundaryMap φ.symm q))
    change T (φ.symm q) (ξ (φ.symm q)) = T (φ.symm q) (-I (φ.symm q) (I (φ.symm q) (_ -
      structureAt J (u (φ.symm q)) _))) at h7
    rw [map_neg, h5, h5, map_sub, h6, φ.apply_symm_apply] at h7
    rw [ContinuousMap.comp_apply, hf, hf]
    exact h7

end IsCommonPart

end BareCurves

end
