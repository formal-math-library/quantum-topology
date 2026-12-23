/-
Surfaces with complex tangent planes are holomorphic curves.
-/
import Canon.Lemmas.BareCurves.ChangedSurface
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.Surfaces
import Canon.Lemmas.RiemannSurface.ComponentInterior
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Surfaces with complex tangent planes

A compact surface with complex tangent planes that is holomorphic near its boundary is a holomorphic
curve, for the complex structure that it inherits from the target.

## Main result

* `BareCurves.exists_bareMap_of_hasComplexPlaneAt`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]

/-- **Surfaces with complex tangent planes** that are holomorphic near the boundary are curves. -/
theorem exists_bareMap_of_hasComplexPlaneAt {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    {L : Set X} {w : S → X} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w)
    (h : ∀ p, HasComplexPlaneAt J w p) (hb : MapsTo w ((𝓡∂ 2).boundary S) L)
    (hh : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ v,
      curveDeriv (E := E) w p (turn v) = structureAt J (w p) (curveDeriv w p v)) :
    ∃ (v : BareMap L) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J) ∧
      v.toFun ∘ e = w := by
  -- the complex structure of the surface
  choose Λ hΛ using fun p => (curveDeriv (E := E) w p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h p).1)
  have hΛ' (p v) : Λ p (curveDeriv w p v) = v := DFunLike.congr_fun (hΛ p) v
  let j (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Λ p).toContinuousLinearMap.comp ((structureAt J (w p)).comp (curveDeriv w p))
  have hj (p v) : curveDeriv (E := E) w p (j p v) = structureAt J (w p) (curveDeriv w p v) := by
    obtain ⟨v', hv'⟩ : ∃ v', structureAt J (w p) (curveDeriv (E := E) w p v) =
        curveDeriv w p v' := by
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, by simp⟩
      · obtain ⟨v', hv', -⟩ := (h p).2 v hv
        exact ⟨v', hv'⟩
    change curveDeriv w p (Λ p (structureAt J (w p) (curveDeriv w p v))) = _
    rw [hv', hΛ']
  have hJJ (x : X) (e : E) : structureAt J x (structureAt J x e) = -e :=
    congrArg (fun T : E →L[ℝ] E => T e) (hJ.comp_self x)
  have hj' (p v) : j p (j p v) = -v := (h p).1 (by rw [hj, hj, hJJ, map_neg])
  have hjs : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨v.1, j v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S) := fun v => by
    refine contMDiffAt_of_curveDeriv (y := fun _ : ℝ => w) (e := fun _ => 0)
      (p := fun v : TangentBundle (𝓡∂ 2) S => v.1) (hw.contMDiffAt.comp _ contMDiffAt_snd) (h _).1
        contMDiffAt_const (Bundle.contMDiff_proj _ v) ?_
    have h1 := (hJ.contMDiff.comp (hw.comp (Bundle.contMDiff_proj (TangentSpace (𝓡∂ 2)
      (M := S))))).clm_bundle_apply (b := fun v : TangentBundle (𝓡∂ 2) S => w v.1)
        (v := fun v => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w v.1 v.2)
        (hw.contMDiff_tangentMap (m := ∞) (by simp))
    exact (h1 v).congr_of_eventuallyEq (.of_forall fun v =>
      congrArg (fun e : E => (⟨w v.1, e⟩ : TangentBundle 𝓘(ℝ, E) X)) (hj v.1 v.2))
  obtain ⟨T, _, _, _, θ, hθ⟩ := exists_changedSurface hjs hj' (hh.mono fun p hp =>
    ContinuousLinearMap.ext fun v => (h p).1 ((hj p v).trans (hp v).symm))
  have : CompactSpace T := θ.toHomeomorph.compactSpace
  have hwθ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w ∘ θ.symm) := hw.comp θ.symm.contMDiff
  let D (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) θ p
  have hd (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := E) (w ∘ θ.symm) (θ p) (D p v) = curveDeriv w p v := by
    have h1 := mfderiv_comp p (hwθ.mdifferentiable (by simp) (θ p)) (θ.mdifferentiable (by simp) p)
    have h2 : (w ∘ θ.symm) ∘ θ = w := funext fun p => congrArg w (θ.symm_apply_apply p)
    rw [h2] at h1
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) h1).symm
  have hbare (q : T) : ∃ r ∈ connectedComponent q, (w ∘ θ.symm) r ≠ (w ∘ θ.symm) q := by
    obtain ⟨p, rfl⟩ := θ.surjective q
    by_contra! h1
    have h2 : w ∘ θ.symm =ᶠ[𝓝 (θ p)] fun _ => (w ∘ θ.symm) (θ p) := by
      filter_upwards [(BorderedRiemannSurface.isOpen_connectedComponent (θ p)).mem_nhds
        mem_connectedComponent] with r hr using h1 r hr
    have h3 : curveDeriv (E := E) (w ∘ θ.symm) (θ p) = 0 := h2.mfderiv_eq.trans mfderiv_const
    have h4 := hd p (EuclideanSpace.single 0 1)
    rw [h3] at h4
    have h5 := (h p).1 (h4.symm.trans (map_zero (curveDeriv (E := E) w p)).symm)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h5
  have hhol (q : T) : curveDeriv (E := E) (w ∘ θ.symm) q (EuclideanSpace.single 0 1) =
      structureAt J ((w ∘ θ.symm) q) (curveDeriv (w ∘ θ.symm) q (EuclideanSpace.single 1 1)) := by
    obtain ⟨p, rfl⟩ := θ.surjective q
    obtain ⟨v, hv⟩ : ∃ v, D p v = EuclideanSpace.single 1 (1 : ℝ) :=
      (θ.mfderivToContinuousLinearEquiv (by simp) p).surjective _
    have h1 : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [turn]
    have h2 := (hd p (j p v)).trans ((hj p v).trans (congrArg (structureAt J (w p)) (hd p v).symm))
    rwa [show D p (j p v) = turn (D p v) from hθ p v, hv, h1,
      ← congrArg w (θ.symm_apply_apply p)] at h2
  exact ⟨{ carrier := T
           toFun := w ∘ θ.symm
           continuous_toFun := hwθ.continuous
           mapsTo_boundary := fun q hq => hb
             ((BorderedRiemannSurface.apply_mem_boundary_iff θ.symm q).2 hq)
           isBare := hbare }, θ, ⟨hwθ, hhol⟩, funext fun p => congrArg w (θ.symm_apply_apply p)⟩

end BareCurves
