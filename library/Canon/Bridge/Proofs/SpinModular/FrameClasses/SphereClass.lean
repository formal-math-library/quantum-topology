import Canon.Bridge.Proofs.SpinModular.FrameClasses.Naturality
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink

/-!
# Values of classes of frames relative to the class of the three-sphere

The three-sphere has exactly one class of frames with a given value `c` on the turns, and it is
kept by the diffeomorphisms that preserve orientation.  On a curve of frames carried to a surgery
by the map of the exterior, a class with the value `c` on turns exceeds the class of the sphere by
the combination of its values on the meridians by the linking numbers of the curve of feet.

## Main results

* `SpinModular.existsUnique_sphereClass`
* `SpinModular.pullbackClass_sphereClass`
* `SpinModular.apply_tangentMap_eq_sphereClass_add`
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff Real

namespace SpinModular

open Canon
open Canon.SpinBall (PosMatrix matrixParity)
open Canon.Skein.FrameParity (E3)
open Canon.SpatialFramedLink

variable {G : Type*} [AddCommGroup G] {c : G}

private instance : IsEmpty (Fin (flatUnlink 0).numComponents) := by
  rw [show (flatUnlink 0).numComponents = 0 from rfl]
  infer_instance

private theorem hasTubeFramings_flatUnlink_zero :
    (flatUnlink 0).toLink.HasTubeFramings isEmptyElim (flatUnlink 0).framingNumber :=
  ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero rfl _, fun i => isEmptyElim i⟩

/-- There is exactly one class on the positive frames of the three-sphere with the value `c` on
the turns. -/
theorem existsUnique_sphereClass (hc : c + c = 0) :
    ∃! s : singularHomology 1 (PositiveFrames (ManifoldOrientation.sphere 3) 3) →+ G,
      ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = c := by
  have g : (flatUnlink 0).toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3) isEmptyElim id
      isEmptyElim :=
    Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _
  obtain ⟨s, ⟨hs, -⟩, huniq⟩ := existsUnique_class_surgeryValues hc
    hasTubeFramings_flatUnlink_zero g (v := isEmptyElim) fun i => isEmptyElim i
  refine ⟨s, hs, fun t ht => huniq t ⟨ht, ?_⟩⟩
  obtain ⟨v, ⟨hv, -⟩, -⟩ := existsUnique_surgeryValues hc ht hasTubeFramings_flatUnlink_zero g
  rwa [Subsingleton.elim v isEmptyElim] at hv

/-- The class of the three-sphere is kept by the diffeomorphisms that preserve orientation. -/
theorem pullbackClass_sphereClass (hc : c + c = 0) (Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hΘ : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Θ)
    {s : singularHomology 1 (PositiveFrames (ManifoldOrientation.sphere 3) 3) →+ G}
    (hs : ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = c) :
    pullbackClass Θ hΘ s = s :=
  (existsUnique_sphereClass hc).unique (pullbackClass_planeTurn Θ hΘ hs) hs

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {v : Fin F.numComponents → G}
  {s : singularHomology 1 (PositiveFrames o 3) →+ G}

/-- A curve of frames carried by the map of the exterior of a surgery has, under a class with the
value `c` on turns, the value of the class of the sphere plus that of the linking coefficients on
the curve of feet. -/
theorem apply_tangentMap_eq_sphereClass_add (hc : c + c = 0)
    (hs : ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {s₀ : singularHomology 1 (PositiveFrames (ManifoldOrientation.sphere 3) 3) →+ G}
    (hs₀ : ∀ γ, IsPlaneTurn γ → s₀ (closedCurveClass γ) = c)
    (γ : C(Circle, PositiveFrames (ManifoldOrientation.sphere 3) 3))
    (γ' : C(Circle, PositiveFrames o 3))
    (hγ : ∀ z k, (γ' z).1 k = tangentMap (𝓡 3) (𝓡 3) ψ ((γ z).1 k))
    (d : C(Circle, ↥F.toLink.complement))
    (hd : ∀ z, PositiveFrames.foot (ManifoldOrientation.sphere 3) 3 (γ z) =
      toSphereThree (d z).1) :
    s (closedCurveClass γ') = s₀ (closedCurveClass γ) +
      s (closedCurveClass (g.exteriorFrame.comp d)) := by
  have g₀ : (flatUnlink 0).toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3) isEmptyElim id
      isEmptyElim :=
    Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _
  have himage : (flatUnlink 0).toLink.image = ∅ := iUnion_of_empty _
  let d₀ : C(Circle, ↥(flatUnlink 0).toLink.complement) :=
    ⟨fun z => ⟨(d z).1, fun hm => notMem_empty (α := E3) (d z).1 (himage ▸ hm)⟩, by fun_prop⟩
  have hfoot : ∀ z, PositiveFrames.foot (ManifoldOrientation.sphere 3) 3
      ((g₀.exteriorFrame.comp d₀) z) =
        PositiveFrames.foot (ManifoldOrientation.sphere 3) 3 (γ z) := fun z => (hd z).symm
  set A := PositiveFrames.ratioMap (g₀.exteriorFrame.comp d₀) γ hfoot
  have hA : γ = PositiveFrames.combineMap A (g₀.exteriorFrame.comp d₀) :=
    ContinuousMap.ext fun z => (PositiveFrames.combine_ratio _ _ (hfoot z)).symm
  -- the same matrices give the carried curve over the exterior frame
  have hA' : γ' = PositiveFrames.combineMap A (g.exteriorFrame.comp d) := by
    refine ContinuousMap.ext fun z => Subtype.ext (funext fun k => ?_)
    have h0 := congrArg (fun f => (f.1 k)) (DFunLike.congr_fun hA z)
    refine (hγ z k).trans ((congrArg (tangentMap (𝓡 3) (𝓡 3) ψ) h0).trans ?_)
    refine (congrArg (tangentMap (𝓡 3) (𝓡 3) ψ) (g₀.combine_exteriorFrame (A z) (d₀ z) k)).trans
      ((?_ : _ = _).trans (g.combine_exteriorFrame (A z) (d z) k).symm)
    exact (tangentMap_comp_at _ ((g.exterior_localDiffeomorph _
      (by
        intro hm
        obtain ⟨x, hx, he⟩ := hm
        have e : x = (d z).1 := toSphereThree_injective he
        exact (d z).2 (e ▸ hx))).mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))).symm
  rw [hA', hA, apply_combineMap hc hs, apply_combineMap hc hs₀]
  have h0 : s₀.comp (singularHomologyMap 1 g₀.exteriorFrame) = 0 :=
    eq_zero_of_apply_discCircle g₀.tubes fun j => isEmptyElim j
  have h1 := DFunLike.congr_fun h0 (closedCurveClass d₀)
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, AddMonoidHom.zero_apply] at h1
  rw [h1, add_zero]

end SpinModular

end
