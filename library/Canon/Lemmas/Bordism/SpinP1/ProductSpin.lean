/-
Product structures on cylinders and maps of surfaces.
-/
import Canon.Lemmas.Bordism.P1.CylinderSum
import Canon.Lemmas.Bordism.SpinP1.Sum
import Canon.Lemmas.Supplements.SpinP1.DisjointUnion

/-!
# Product structures on cylinders and maps of surfaces

A map `g` of surfaces gives a map of the cylinders that keeps the height.  If `g` pulls both
structures of a surface back to those of another, then this map does so with the product structures.
So the disjoint union of two product cylinders is the product cylinder over the disjoint union.

## Main results

* `BordismB.IsProductP1.isPullback_slices`, `BordismB.IsProductSpin.isPullback_slices`: pull-backs
  of product structures.
* `BordismB.SpinP1Bordism.equiv_cylinder_of_isSum`: disjoint unions of product cylinders.
-/

open Set Function Manifold Manifold.OrientedFrameBundle BordismB.P1Cylinder
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

section Slices

variable {M N : ClosedOrientedManifold 2} {g : M.carrier → N.carrier}
  {F : (cylinder M).carrier → (cylinder N).carrier} (hc : ContMDiff (𝓡 2) (𝓡 2) 1 g)
  (hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 F) (e : ∀ w, cylinderDiffeomorph N (F w) =
    ((cylinderDiffeomorph M w).1, g (cylinderDiffeomorph M w).2))
include hc hd e

/-- The differential of a map of cylinders that keeps the height and is `g` on the slices. -/
theorem tangentMap_slices (v : TangentBundle (𝓡∂ 3) (cylinder M).carrier) :
    tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) (height N) (tangentMap (𝓡∂ 3) (𝓡∂ 3) F v) =
        tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) (height M) v ∧
      tangentMap (𝓡∂ 3) (𝓡 2) (proj N) (tangentMap (𝓡∂ 3) (𝓡∂ 3) F v) =
        tangentMap (𝓡 2) (𝓡 2) g (tangentMap (𝓡∂ 3) (𝓡 2) (proj M) v) := by
  have hF := hd.mdifferentiable one_ne_zero v.proj
  refine ⟨(tangentMap_comp_at v ((contMDiff_height N).mdifferentiableAt (by simp)) hF).symm.trans
      (congrArg (fun f : (cylinder M).carrier → ℝ => tangentMap (𝓡∂ 3) 𝓘(ℝ, ℝ) f v)
        (funext fun w => congrArg (fun z => (z.1 : ℝ)) (e w))),
    (tangentMap_comp_at v ((contMDiff_proj N).mdifferentiableAt (by simp)) hF).symm.trans
      ((congrArg (fun f : (cylinder M).carrier → N.carrier => tangentMap (𝓡∂ 3) (𝓡 2) f v)
        (funext fun w => congrArg Prod.snd (e w))).trans
        (tangentMap_comp_at v (hc.mdifferentiable one_ne_zero _)
          ((contMDiff_proj M).mdifferentiableAt (by simp))))⟩

/-- **Product `p₁`-structures pull back.** -/
theorem IsProductP1.isPullback_slices {α : P1Lift M.orientation 1} {α' : P1Lift N.orientation 1}
    {β : P1Lift (cylinder M).orientation 0} {β' : P1Lift (cylinder N).orientation 0}
    (h : IsProductP1 α β) (h' : IsProductP1 α' β') (hα : α.IsPullback g α') :
    β.IsPullback F β' := fun w u => by
  obtain ⟨h₁, h₂⟩ := tangentMap_slices hc hd e ⟨w, u.2⟩
  exact (h w u).trans ((hα _ _).trans ((h' (F w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) F w u.2)).trans
    (congrArg₂ (fun (a : TangentBundle 𝓘(ℝ, ℝ) ℝ) (v : TangentBundle (𝓡 2) N.carrier) =>
      α'.toFun v.proj (fun _ => (a.2 : ℝ), v.2)) h₁ h₂)).symm)

/-- **Product spin structures pull back**, relative to the frames of the ends. -/
theorem IsProductSpin.isPullback_slices (hg : M.orientation.Preserves N.orientation g)
    (hF : (cylinder M).orientation.Preserves (cylinder N).orientation F)
    {σ : RigidSpinStructure M.orientation} {σ' : RigidSpinStructure N.orientation}
    {q : RigidSpinStructure (cylinder M).orientation}
    {q' : RigidSpinStructure (cylinder N).orientation} (h : IsProductSpin σ q)
    (h' : IsProductSpin σ' q') (hσ : σ.IsPullback g σ' univ) :
    q.IsPullback F q' (cylinder M).endFrames := by
  have k : IsProductSpin (.comap hg hc σ') (.comap hF hd q') := by
    intro p₁' p₂' γ' p₁ p₂ γ hγ
    refine h' _ _ (γ'.map (push hF hd).continuous) _ _ (γ.map (push hg hc).continuous) fun t => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hγ t
    have ht := tangentMap_slices hc hd e
    exact ⟨(congrArg Prod.snd (e _)).trans (congrArg g h₁),
      (congrArg (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ => (v.2 : ℝ)) (ht _).1).trans h₂,
      (congrArg (fun v : TangentBundle (𝓡 2) N.carrier => (v.2 : EuclideanSpace ℝ (Fin 2)))
        (ht _).2).trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) g _) h₃).trans (map_zero _)),
      fun i => ⟨(congrArg (fun v : TangentBundle 𝓘(ℝ, ℝ) ℝ => (v.2 : ℝ)) (ht _).1).trans (h₄ i).1,
        (ht _).2.trans (congrArg (tangentMap (𝓡 2) (𝓡 2) g) (h₄ i).2)⟩⟩
  rw [hσ.comap_eq hg hc] at k
  exact (RigidSpinStructure.isPullback_comap_iff (f := id) (Orientation.Preserves.id _) hF
    contMDiff_id hd).1 (Supplements.SpinP1.isPullback_id_of_isProductSpin h k)

end Slices

/-- **The disjoint union of two product cylinders is the product cylinder over the disjoint
union.** -/
theorem SpinP1Bordism.equiv_cylinder_of_isSum {S S' : SpinP1Surface}
    {X : SpinP1Bordism (S.sum S') (S.sum S')} (h : (cylinder S).IsSum (cylinder S') X) :
    X.Equiv (cylinder (S.sum S')) := by
  let M := S.manifold
  let M' := S'.manifold
  let e : ((BordismB.cylinder M).sum (BordismB.cylinder M')).carrier ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × (M.sum M').carrier) :=
    (Diffeomorph.sumCongrModel (cylinderDiffeomorph M) (cylinderDiffeomorph M')).trans
      (Diffeomorph.prodSumDistrib (𝓡 2) (𝓡∂ 1) M.carrier M'.carrier (Icc (0 : ℝ) 1) ∞).symm
  let ψ := e.trans (cylinderDiffeomorph (M.sum M')).symm
  have hψ : ∀ x, cylinderDiffeomorph (M.sum M') (ψ x) = e x := fun x =>
    (cylinderDiffeomorph (M.sum M')).apply_symm_apply (e x)
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hin : ∀ p, e (((BordismB.cylinder M).sum (BordismB.cylinder M')).inCollar p) =
      cylinderInCollar (M.sum M').carrier p := by rintro ⟨t, x | x⟩ <;> rfl
  have hout : ∀ p, e (((BordismB.cylinder M).sum (BordismB.cylinder M')).outCollar p) =
      cylinderOutCollar (M.sum M').carrier p := by rintro ⟨t, x | x⟩ <;> rfl
  have ho : ((BordismB.cylinder M).sum (BordismB.cylinder M')).orientation.Preserves
      (BordismB.cylinder (M.sum M')).orientation ψ :=
    (preserves_of_cylinderInCollar _ e hin).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm (M.sum M'))
  have hl := Orientation.preserves_inl (BordismB.cylinder M).orientation
    (BordismB.cylinder M').orientation
  have hr := Orientation.preserves_inr (BordismB.cylinder M).orientation
    (BordismB.cylinder M').orientation
  have k := S.isSum_sum S'
  obtain ⟨β, q, h₀, h₁, h₂, h₃, ⟨hβ, hβ'⟩, ⟨hq, hq'⟩, rfl⟩ := h
  obtain rfl := hβ.eq_sum hβ'
  refine ⟨ψ, ho, ⟨1, one_pos, fun p _ => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩,
    Supplements.SpinP1.isPullback_of_summands (cylinder S).toSpinBordism
      (cylinder S').toSpinBordism (Y := BordismB.cylinder (M.sum M')) ho hc hq hq' ?_ ?_, _,
      P1Lift.homotopic_equivalence.refl _, Supplements.SpinP1.isPullback_sum ?_ ?_⟩
  · exact congrArg (cylinderDiffeomorph (M.sum M')).symm (hin p)
  · exact congrArg (cylinderDiffeomorph (M.sum M')).symm (hout p)
  · exact IsProductSpin.isPullback_slices ContMDiff.inl (hc.comp ContMDiff.inl) (fun w => hψ _)
      (Orientation.preserves_inl _ _) (ho.comp hl (hc.mdifferentiable one_ne_zero)
        (ContMDiff.inl.mdifferentiable one_ne_zero)) (exists_isProductSpin S.spin).choose_spec
      (exists_isProductSpin (S.sum S').spin).choose_spec k.1.1
  · exact IsProductSpin.isPullback_slices ContMDiff.inr (hc.comp ContMDiff.inr) (fun w => hψ _)
      (Orientation.preserves_inr _ _) (ho.comp hr (hc.mdifferentiable one_ne_zero)
        (ContMDiff.inr.mdifferentiable one_ne_zero)) (exists_isProductSpin S'.spin).choose_spec
      (exists_isProductSpin (S.sum S').spin).choose_spec k.1.2
  · exact IsProductP1.isPullback_slices ContMDiff.inl (hc.comp ContMDiff.inl) (fun w => hψ _)
      (fun _ _ => rfl) (fun _ _ => rfl) k.2.1
  · exact IsProductP1.isPullback_slices ContMDiff.inr (hc.comp ContMDiff.inr) (fun w => hψ _)
      (fun _ _ => rfl) (fun _ _ => rfl) k.2.2

end BordismB
