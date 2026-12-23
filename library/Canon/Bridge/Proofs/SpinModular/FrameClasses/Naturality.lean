import Canon.Bridge.Proofs.SpinModular.FrameClasses.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.SpinPullback

/-!
# Classes of frames of a surgery under diffeomorphisms

An orientation-preserving diffeomorphism carries a surgery gluing to one of its target, and the
classes of frames pulled back along it have on the meridians the values that the classes have in
the target.

## Main definitions

* `SpinModular.pullbackClass f hf s`: the class `s` pulled back along the diffeomorphism `f`.

## Main results

* `SpinModular.bijective_pullbackClass`
* `SpinModular.isSurgeryGluing_map`
* `SpinModular.hasSurgeryValues_pullbackClass_iff`
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff Real

namespace SpinModular

open Canon
open Canon.Skein.FrameParity (E3)
open Canon.SpatialFramedLink

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {G : Type*} [AddCommGroup G] {c : G}

/-- A class of positive frames pulled back along an orientation-preserving diffeomorphism. -/
def pullbackClass (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : IsOrientationPreserving o o' f)
    (s : singularHomology 1 (PositiveFrames o' 3) →+ G) :
    singularHomology 1 (PositiveFrames o 3) →+ G :=
  s.comp (singularHomologyMap 1 (PositiveFrames.push hf (f.contMDiff.of_le (by simp))))

/-- The pulled back class has the value `c` on turns. -/
theorem pullbackClass_planeTurn (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : IsOrientationPreserving o o' f)
    {s : singularHomology 1 (PositiveFrames o' 3) →+ G}
    (hs : ∀ γ : C(Circle, PositiveFrames o' 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    (γ : C(Circle, PositiveFrames o 3)) (hγ : IsPlaneTurn γ) :
    pullbackClass f hf s (closedCurveClass γ) = c := by
  rw [pullbackClass, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  exact hs _ (hγ.push hf _)

/-- Two diffeomorphisms, one inverse to the other, pull classes back and forth. -/
theorem pullbackClass_pullbackClass (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : IsOrientationPreserving o o' f)
    (f' : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hf' : IsOrientationPreserving o' o f') (h : ∀ x, f' (f x) = x)
    (s : singularHomology 1 (PositiveFrames o 3) →+ G) :
    pullbackClass f hf (pullbackClass f' hf' s) = s := by
  refine AddMonoidHom.ext fun z => ?_
  simp only [pullbackClass, AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
  refine congrArg s ?_
  rw [show (PositiveFrames.push hf' (f'.contMDiff.of_le (by simp))).comp
    (PositiveFrames.push hf (f.contMDiff.of_le (by simp))) =
      ContinuousMap.id (PositiveFrames o 3) from ?_]
  · exact singularHomologyMap_id z
  refine ContinuousMap.ext fun e => Subtype.ext (funext fun i => ?_)
  show tangentMap (𝓡 3) (𝓡 3) f' (tangentMap (𝓡 3) (𝓡 3) f (e.1 i)) = e.1 i
  rw [← tangentMap_comp_at _ (f'.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _),
    show (⇑f' ∘ ⇑f) = id from funext h, tangentMap_id]
  rfl

/-- Pulling back along an orientation-preserving diffeomorphism is a bijection of classes. -/
theorem bijective_pullbackClass (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : IsOrientationPreserving o o' f)
    (hf' : IsOrientationPreserving o' o f.symm) :
    Function.Bijective (pullbackClass (G := G) f hf) :=
  bijective_iff_has_inverse.2 ⟨pullbackClass f.symm hf',
    pullbackClass_pullbackClass f.symm hf' f hf f.apply_symm_apply,
    pullbackClass_pullbackClass f hf f.symm hf' f.symm_apply_apply⟩

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- An orientation-preserving diffeomorphism carries a surgery gluing to one of its target. -/
theorem isSurgeryGluing_map (g : F.toLink.IsSurgeryGluing o τ ψ σ) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hf : IsOrientationPreserving o o' f) :
    F.toLink.IsSurgeryGluing o' τ (f ∘ ψ) (fun i => f ∘ σ i) where
  tubes := g.tubes
  exterior_localDiffeomorph q hq :=
    (g.exterior_localDiffeomorph q hq).comp _ _ (f.isLocalDiffeomorph _)
  exterior_injective := f.injective.comp_injOn g.exterior_injective
  exterior_oriented x hx := by
    obtain ⟨h3, hpos⟩ := hf (ψ (toSphereThree x))
    have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) x :=
      (g.isLocalDiffeomorphAt_exterior hx).mdifferentiableAt (by simp)
    have hcomp : ∀ v, differential 𝓘(ℝ, E3) (𝓡 3) ((f ∘ ψ) ∘ toSphereThree) x v =
        differential (𝓡 3) (𝓡 3) f (ψ (toSphereThree x))
          (differential 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) x v) := fun v =>
      DFunLike.congr_fun (mfderiv_comp x (f.mdifferentiable (by simp) _) hd) v
    simp only [hcomp]
    exact (hpos _).1 (g.exterior_oriented x hx)
  solid_localDiffeomorph i p :=
    (g.solid_localDiffeomorph i p).comp _ _ (f.isLocalDiffeomorph _)
  solid_periodic i t z := congrArg f (g.solid_periodic i t z)
  gluing i t u r hr := congrArg f (g.gluing i t u r hr)
  core_eq_imp i j s t e := g.core_eq_imp i j s t (f.injective e)
  core_notMem := fun i t ⟨q, hq, e⟩ => g.core_notMem i t ⟨q, hq, f.injective e⟩
  cover y := by
    obtain ⟨z, rfl⟩ := f.surjective y
    rcases g.cover z with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    exacts [.inl ⟨q, hq, rfl⟩, .inr ⟨i, t, rfl⟩]

/-- The coordinate frame of the exterior of the carried gluing is the carried one. -/
theorem push_exteriorFrame (g : F.toLink.IsSurgeryGluing o τ ψ σ) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hf : IsOrientationPreserving o o' f) :
    (PositiveFrames.push hf (f.contMDiff.of_le (by simp))).comp g.exteriorFrame =
      (isSurgeryGluing_map g f hf).exteriorFrame := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
  exact (tangentMap_comp_at ⟨x.1, EuclideanSpace.single i 1⟩ (f.mdifferentiable (by simp) _)
    ((g.isLocalDiffeomorphAt_exterior x.2).mdifferentiableAt (by simp))).symm

/-- The pulled back class has on the meridians of a gluing the values that the class has on those
of the carried gluing. -/
theorem hasSurgeryValues_pullbackClass_iff (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : IsOrientationPreserving o o' f) (hc : c + c = 0)
    {s : singularHomology 1 (PositiveFrames o' 3) →+ G}
    (hs : ∀ γ : C(Circle, PositiveFrames o' 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    (v : Fin F.numComponents → G) :
    HasSurgeryValues F ψ c (pullbackClass f hf s) v ↔ HasSurgeryValues F (f ∘ ψ) c s v := by
  rw [hasSurgeryValues_iff hc (pullbackClass_planeTurn f hf hs) g,
    hasSurgeryValues_iff hc hs (isSurgeryGluing_map g f hf)]
  refine iff_of_eq (congrArg (fun α => HasLinkingValues F.toLink α v) ?_)
  refine AddMonoidHom.ext fun z => ?_
  simp only [pullbackClass, AddMonoidHom.comp_apply, ← singularHomologyMap_comp,
    push_exteriorFrame g f hf]

end SpinModular

end
