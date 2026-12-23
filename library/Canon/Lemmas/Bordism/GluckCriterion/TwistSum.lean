/-
The mapping cylinder of the Gluck twist and the cylinder have a common sum with a projective plane.
-/
import Canon.Bordism.GluckTwist
import Canon.Bordism.OfDiffeo
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluckCriterion.ClosedModels
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.GluckCriterion.TwistGluing
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.ProdHalfSpace

/-!
# The twisted cylinder after one blow-up

The sum of the mapping cylinder of the Gluck twist with a projective plane is, by the second gluing
of `Canon.Lemmas.Bordism.GluckCriterion.TwistGluing`, also a sum of the cylinder with that plane,
with the ends named in the same way.

## Main results

* `Kirby.ProjectivePlane.IsCentreGluing.isSumData`: a gluing gives sum data.
* `BordismB.exists_isProjectivePlaneSum_gluckTwist`: the common sum.
-/

open Set Function Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby.ProjectivePlane.IsCentreGluing

open BordismB

/-- A gluing whose two maps preserve orientation and carry the ends gives sum data. -/
theorem isSumData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {oM : Manifold.Orientation I M}
    {i : EuclideanSpace ℝ (Fin 4) → M}
    {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {oS : Manifold.Orientation (𝓡 4) ProjectivePlane}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {u₁ : M → W'.carrier} {u₂ : ProjectivePlane → W'.carrier} (h : IsCentreGluing I i u₁ u₂)
    (φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, I⟯ M) (hφ : W.orientation.Preserves oM φ)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ : S.orientation.Preserves oS ψ)
    (hi : IsLocalDiffeomorph (𝓡 4) I ∞ i) (hii : Injective i)
    (hp : (Manifold.Orientation.ofModel (𝓡 4) o).Preserves oM i)
    (hr : (Manifold.Orientation.ofModel (𝓡 4) o).Reverses oS (chartInv 2))
    (h₁ : ∀ p, p ≠ i 0 → oM.PreservesAt W'.orientation u₁ p)
    (h₂ : ∀ q, q ≠ chartInv 2 0 → oS.PreservesAt W'.orientation u₂ q)
    (hin : ∀ a, u₁ (φ (W.inEnd a)) = W'.inEnd a)
    (hout : ∀ b, u₁ (φ (W.outEnd b)) = W'.outEnd b) :
    IsSumData o S W W' (φ.symm ∘ i) (ψ.symm ∘ chartInv 2) (u₁ ∘ φ) (u₂ ∘ ψ) := by
  have hne₁ : ∀ {x}, x ≠ φ.symm (i 0) → φ x ≠ i 0 := fun hx e =>
    hx (by rw [← e, φ.symm_apply_apply])
  have hne₂ : ∀ {y}, y ≠ ψ.symm (chartInv 2 0) → ψ y ≠ chartInv 2 0 := fun hy e =>
    hy (by rw [← e, ψ.symm_apply_apply])
  have hc := isLocalDiffeomorph_chartInv 2
  exact
    { left := fun v => IsLocalDiffeomorphAt.comp _ _ (hi v) (φ.symm.isLocalDiffeomorph _)
      left_inj := φ.symm.injective.comp hii
      right := fun v => IsLocalDiffeomorphAt.comp _ _ (hc v) (ψ.symm.isLocalDiffeomorph _)
      right_inj := ψ.symm.injective.comp (LeftInverse.injective (chartFun_chartInv 2))
      preserves := fun v => Manifold.Orientation.PreservesAt.comp (hφ.diffeomorph_symm _) (hp v)
        (φ.symm.contMDiff.mdifferentiableAt (by simp))
        ((hi v).contMDiffAt.mdifferentiableAt (by simp))
      reverses := fun v => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm _) (hr v)
        (ψ.symm.contMDiff.mdifferentiableAt (by simp))
        ((hc v).contMDiffAt.mdifferentiableAt (by simp))
      smooth₁ := fun x => IsLocalDiffeomorphAt.comp _ _ (φ.isLocalDiffeomorph _)
        (h.smooth₁ _ (hne₁ x.2))
      injOn₁ := fun x hx y hy e => φ.injective (h.injOn₁ (hne₁ hx) (hne₁ hy) e)
      smooth₂ := fun y => IsLocalDiffeomorphAt.comp _ _ (ψ.isLocalDiffeomorph _)
        (h.smooth₂ _ (hne₂ y.2))
      injOn₂ := fun x hx y hy e => ψ.injective (h.injOn₂ (hne₂ hx) (hne₂ hy) e)
      preserves₁ := fun x hx => Manifold.Orientation.PreservesAt.comp (h₁ _ (hne₁ hx)) (hφ x)
        ((h.smooth₁ _ (hne₁ hx)).contMDiffAt.mdifferentiableAt (by simp))
        (φ.contMDiff.mdifferentiableAt (by simp))
      preserves₂ := fun y hy => Manifold.Orientation.PreservesAt.comp (h₂ _ (hne₂ hy)) (hψ y)
        ((h.smooth₂ _ (hne₂ hy)).contMDiffAt.mdifferentiableAt (by simp))
        (ψ.contMDiff.mdifferentiableAt (by simp))
      cover := by
        refine eq_univ_of_forall fun x => ?_
        rcases h.cover x with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · exact Or.inl ⟨φ.symm a, fun e => ha (φ.symm.injective e), by simp⟩
        · exact Or.inr ⟨ψ.symm b, fun e => hb (ψ.symm.injective e), by simp⟩
      inter := by
        refine Subset.antisymm ?_ ?_
        · rintro z ⟨⟨x, hx, rfl⟩, y, hy, e⟩
          obtain ⟨w, hw, hxw, -⟩ := h.eq_iff _ _ (hne₁ hx) (hne₂ hy) e.symm
          exact ⟨φ.symm (i w), ⟨w, hw, rfl⟩, by simp [hxw]⟩
        · rintro z ⟨x, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨⟨_, fun e => hw (hii (φ.symm.injective e)), rfl⟩,
            ψ.symm (chartInv 2 (EuclideanGeometry.inversion 0 1 w)), fun e => hw ?_, ?_⟩
          · exact (EuclideanGeometry.inversion_eq_center one_ne_zero).1
              (LeftInverse.injective (chartFun_chartInv 2) (ψ.symm.injective e))
          · simp [h.glue w hw]
      glue := fun w hw => by simp [h.glue w hw]
      map_inEnd := hin
      map_outEnd := hout }

end Kirby.ProjectivePlane.IsCentreGluing

namespace BordismB

open Kirby Kirby.ProjectivePlane Manifold.TwistFamily

/-- For one of the two orientations of the plane the mapping cylinder of the Gluck twist and the
cylinder have a common sum with it. -/
theorem exists_isProjectivePlaneSum_gluckTwist (Y : ClosedOrientedManifold 3)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier) (hτ : Y.orientation.Preserves Y.orientation τ)
    (hg : ∀ y, e (τ y) = gluckTwist (e y)) :
    ∃ (oS : Manifold.Orientation (𝓡 4) ProjectivePlane) (V : BordismB Y Y),
      (oS = ProjectivePlane.orientation ∨ oS = -ProjectivePlane.orientation) ∧
        IsProjectivePlaneSum oS (ofDiffeo τ hτ) V ∧ IsProjectivePlaneSum oS (cylinder Y) V := by
  let L : (cylinder Y).carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))⟯
      Icc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
    (cylinderDiffeomorph Y).trans
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) e)
  have hL : (cylinder Y).orientation.Preserves ((Manifold.Orientation.icc 0 1).prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)) L :=
    (preserves_cylinderDiffeomorph Y).diffeomorph_trans
      (Manifold.Orientation.Preserves.prodMap
        (fun x => Manifold.Orientation.preservesAt_id _ x) he mdifferentiable_id
        (e.mdifferentiable (by simp)))
  have hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (L.symm ∘ southBall) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_southBall v) (L.symm.isLocalDiffeomorph _)
  obtain ⟨oE, hoE'⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hi
    (cylinder Y).orientation
  have hoE : (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves ((Manifold.Orientation.icc 0 1).prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)) southBall := fun v =>
    (Manifold.Orientation.PreservesAt.comp (hL _) (hoE' v)
      (L.contMDiff.mdifferentiableAt (by simp))
      ((hi v).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => L.apply_symm_apply _)
  obtain ⟨oS, hoS, hrev⟩ : ∃ oS : Manifold.Orientation (𝓡 4) ProjectivePlane,
      (oS = ProjectivePlane.orientation ∨ oS = -ProjectivePlane.orientation) ∧
        (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oS (chartInv 2) := by
    obtain ⟨oC, hoC⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
      (isLocalDiffeomorph_chartInv 2) ProjectivePlane.orientation
    rcases _root_.Orientation.eq_or_eq_neg oE oC (by simp) with rfl | rfl
    · exact ⟨_, Or.inr rfl, fun v => by
        show Manifold.Orientation.PreservesAt _ (- -ProjectivePlane.orientation) _ _
        rw [Manifold.Orientation.neg_neg]
        exact hoC v⟩
    · refine ⟨_, Or.inl rfl, fun v => ?_⟩
      rw [← Manifold.Orientation.neg_ofModel]
      exact Manifold.Orientation.preserves_neg_neg_iff.2 hoC v
  let ψ := projectivePlaneModelDiffeo oS
  have hψ : (projectivePlaneModel oS).orientation.Preserves oS ψ :=
    preserves_projectivePlaneModelDiffeo oS
  -- the sum with the mapping cylinder
  obtain ⟨V, j₁, j₂, hV⟩ := exists_isSumData (o := oE) (W := ofDiffeo τ hτ)
    (S := projectivePlaneModel oS) (i₁ := L.symm ∘ southBall) (i₂ := ψ.symm ∘ chartInv 2)
    hi (L.symm.injective.comp injective_southBall)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv 2 v)
      (ψ.symm.isLocalDiffeomorph _))
    (ψ.symm.injective.comp (LeftInverse.injective (chartFun_chartInv 2)))
    hoE'
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm _) (hrev v)
      (ψ.symm.contMDiff.mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt (by simp)))
  have hu := IsSumData.isCentreGluing (W := ofDiffeo τ hτ) L ψ hV
  have ho : ∀ m, m ≠ southBall 0 → ((Manifold.Orientation.icc 0 1).prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)).PreservesAt V.orientation
        (j₁ ∘ L.symm) m := fun m hm =>
    Manifold.Orientation.PreservesAt.comp
      (hV.preserves₁ _ fun e' => hm (L.symm.injective e')) (hL.diffeomorph_symm m)
      ((hV.smooth₁ ⟨_, fun e' => hm (L.symm.injective e')⟩).contMDiffAt.mdifferentiableAt
        (by simp))
      (L.symm.contMDiff.mdifferentiableAt (by simp))
  -- its second reading
  have hV' := (hu.turned).isSumData (W := cylinder Y) (o := oE) L hL ψ hψ
    isLocalDiffeomorph_northBall injective_northBall ?_ hrev (hu.preservesAt_turnedLeft hoE ho)
    (hu.preservesAt_turnedRight hoE ho hrev) ?_ ?_
  · exact ⟨oS, V, hoS, isProjectivePlaneSum_of_isInteriorSum hV.isInteriorSum,
      isProjectivePlaneSum_of_isInteriorSum hV'.isInteriorSum⟩
  · exact preserves_northBall hoE
  · intro a
    have hL0 : L ((cylinder Y).inEnd a) = (⟨0, by simp⟩, e a) :=
      congrArg (Prod.map id e) (cylinderDiffeomorph_inCollar_zero a)
    have hs : scale (base (⟨0, by simp⟩, e a)) = 1 := scale_zero rfl _
    rw [hL0, ← hV.map_inEnd a]
    unfold turnedLeft
    rw [if_neg (by rw [hs]; exact one_ne_zero)]
    show j₁ (L.symm _) = j₁ ((cylinder Y).inEnd a)
    refine congrArg j₁ (L.injective ?_)
    refine (L.apply_symm_apply _).trans (Eq.trans ?_ hL0.symm)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show fibreScale _ (e a).1 = (e a).1
    rw [hs]
    exact (congrArg (fun c => fibreScale c (e a).1) inv_one).trans (fibreScale_one _)
  · intro b
    have hL1 : L ((cylinder Y).outEnd b) = (⟨1, by simp⟩, e b) :=
      congrArg (Prod.map id e) (cylinderDiffeomorph_outCollar_zero b)
    have hs : scale (base (⟨1, by simp⟩, e b)) = ((e b).2 : ℂ) := scale_one rfl _
    rw [hL1, ← hV.map_outEnd b]
    unfold turnedLeft
    rw [if_neg (by rw [hs]; exact Circle.coe_ne_zero _)]
    show j₁ (L.symm _) = j₁ ((cylinder Y).outEnd (τ.symm b))
    refine congrArg j₁ (L.injective ?_)
    refine (L.apply_symm_apply _).trans (Eq.trans ?_
      (congrArg (Prod.map id e) (cylinderDiffeomorph_outCollar_zero (τ.symm b))).symm)
    have hb : e b = gluckTwist (e (τ.symm b)) := by rw [← hg, τ.apply_symm_apply]
    have h2 : (e b).2 = (e (τ.symm b)).2 := by rw [hb]; rfl
    refine Prod.ext rfl (Prod.ext ?_ h2)
    show fibreScale _ (e b).1 = (e (τ.symm b)).1
    rw [hs, h2, show (e b).1 = _ from congrArg Prod.fst hb, ← fibreScale_coe_circle,
      fibreScale_fibreScale (inv_ne_zero (Circle.coe_ne_zero _)) (Circle.coe_ne_zero _),
      inv_mul_cancel₀ (Circle.coe_ne_zero _), fibreScale_one]

end BordismB
