/-
Product spin structures on cylinders and maps of cylinders.
-/
import Canon.Lemmas.Bordism.SpinTheory.MappingCylinder
import Canon.Lemmas.Supplements.SpinP1.GluingUnit

/-!
# Product spin structures and maps of cylinders

A map of cylinders that is the product of the segment and a map of closed surfaces pulls product
spin structures back to product spin structures.

## Main results

* `BordismB.IsProductSpin.comap`: the pull-back is a product spin structure.
* `BordismB.IsProductSpin.isPullback`: product spin structures pull back to each other.
-/

open Set Manifold Manifold.OrientedFrameBundle Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- **Product spin structures pull back to product spin structures** along the products of the
segment and a map that pulls the spin structures of the surfaces back to each other. -/
theorem IsProductSpin.comap {m : ℕ} {M N : ClosedOrientedManifold m} {f : M.carrier → N.carrier}
    (hf : M.orientation.Preserves N.orientation f) (hfc : ContMDiff (𝓡 m) (𝓡 m) 1 f)
    {F : (cylinder M).carrier → (cylinder N).carrier}
    (hF : (cylinder M).orientation.Preserves (cylinder N).orientation F)
    (hFc : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 F)
    (h : ∀ w, cylinderDiffeomorph N (F w) =
      ((cylinderDiffeomorph M w).1, f (cylinderDiffeomorph M w).2))
    {σ : RigidSpinStructure M.orientation} {τ : RigidSpinStructure N.orientation}
    (hσ : σ.IsPullback f τ univ) {q : RigidSpinStructure (cylinder N).orientation}
    (hq : IsProductSpin τ q) : IsProductSpin σ (RigidSpinStructure.comap hF hFc q) := by
  have hh : MDifferentiable (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) fun w => ((cylinderDiffeomorph N w).1 : ℝ) :=
    (contMDiff_subtypeVal_Icc.comp (cylinderDiffeomorph N).contMDiff.fst).mdifferentiable (by simp)
  have hp : ∀ L : ClosedOrientedManifold m,
      MDifferentiable (𝓡∂ (m + 1)) (𝓡 m) fun w => (cylinderDiffeomorph L w).2 := fun L =>
    (cylinderDiffeomorph L).contMDiff.snd.mdifferentiable (by simp)
  have key₁ : ∀ v : TangentBundle (𝓡∂ (m + 1)) (cylinder M).carrier,
      tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph N w).1 : ℝ))
        (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) F v) =
      tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) v := fun v =>
    (tangentMap_comp_at (g := fun w => ((cylinderDiffeomorph N w).1 : ℝ)) (f := F) v (hh _)
      (hFc.mdifferentiable one_ne_zero _)).symm.trans
      (congrArg (fun g => tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g v)
        (funext fun w => congrArg (fun z => (z.1 : ℝ)) (h w)))
  have key₂ : ∀ v : TangentBundle (𝓡∂ (m + 1)) (cylinder M).carrier,
      tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph N w).2)
        (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) F v) =
      tangentMap (𝓡 m) (𝓡 m) f
        (tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) v) := fun v =>
    (tangentMap_comp_at (g := fun w => (cylinderDiffeomorph N w).2) (f := F) v (hp N _)
      (hFc.mdifferentiable one_ne_zero _)).symm.trans
      ((congrArg (fun g => tangentMap (𝓡∂ (m + 1)) (𝓡 m) g v)
        (funext fun w => congrArg Prod.snd (h w))).trans
      (tangentMap_comp_at (g := f) (f := fun w => (cylinderDiffeomorph M w).2) v
        (hfc.mdifferentiable one_ne_zero _) (hp M _)))
  intro p₁' p₂' γ' p₁ p₂ γ hγ
  refine (hq _ _ (γ'.map (push hF hFc).continuous) _ _ (γ.map (push hf hfc).continuous)
    fun t => ?_).trans (FurtherTheory.SpinWeight.toFun_map_push hf hfc hσ γ)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hγ t
  refine ⟨(congrArg Prod.snd (h _)).trans (congrArg f h₁),
    (congrArg (fun v => v.2) (key₁ _)).trans h₂, ?_, fun i =>
      ⟨(congrArg (fun v => v.2) (key₁ _)).trans (h₄ i).1, (key₂ _).trans
        (congrArg (tangentMap (𝓡 m) (𝓡 m) f) (h₄ i).2)⟩⟩
  exact (congrArg (fun v : TangentBundle (𝓡 m) N.carrier => (v.2 : EuclideanSpace ℝ (Fin m)))
    (key₂ _)).trans ((congrArg (mfderiv (𝓡 m) (𝓡 m) f _) h₃).trans (map_zero _))

/-- The product of the segment and a map that pulls the spin structures of two closed surfaces back
to each other does so for product spin structures, relative to the frames of the ends. -/
theorem IsProductSpin.isPullback {M N : ClosedOrientedManifold 2} {f : M.carrier → N.carrier}
    (hf : M.orientation.Preserves N.orientation f) (hfc : ContMDiff (𝓡 2) (𝓡 2) 1 f)
    {F : (cylinder M).carrier → (cylinder N).carrier}
    (hF : (cylinder M).orientation.Preserves (cylinder N).orientation F)
    (hFc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 F)
    (h : ∀ w, cylinderDiffeomorph N (F w) =
      ((cylinderDiffeomorph M w).1, f (cylinderDiffeomorph M w).2))
    {σ : RigidSpinStructure M.orientation} {τ : RigidSpinStructure N.orientation}
    (hσ : σ.IsPullback f τ univ) {p : RigidSpinStructure (cylinder M).orientation}
    (hp : IsProductSpin σ p) {q : RigidSpinStructure (cylinder N).orientation}
    (hq : IsProductSpin τ q) : p.IsPullback F q (cylinder M).endFrames :=
  (Supplements.SpinP1.isPullback_id_of_isProductSpin hp
    (hq.comap hf hfc hF hFc h hσ)).comp (Orientation.Preserves.id _) hF hF contMDiff_id hFc
    (RigidSpinStructure.isPullback_comap hF hFc q) fun _ _ => trivial

end BordismB
