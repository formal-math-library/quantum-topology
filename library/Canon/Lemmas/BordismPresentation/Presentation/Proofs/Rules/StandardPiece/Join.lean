/-
The standard cell of two components joined as a handle of index one.
-/
import Canon.Lemmas.BordismPresentation.EmptyValues
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.JoinBelt
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Patterns
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Neck

/-!
# The class of two components joined

In the model of an input of the circle the class of the standard cell which joins the first two
components is that of a handle of index one with a foot in each of them, whose belt is isotopic to
the neck of the joined component; the cell which splits a component is the class of the reversed
bordism.

## Main results

* `BordismPresentation.StandardPiece.exists_joinHandle`: the handle and its belt.
-/

open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

variable {J : BuildInput}

/-- Two components opened at the seam: the points of the two discs there keep their components,
and the rows and the other components keep their points. -/
theorem exists_joinSourceCylinder
    {h : BordismB (ClosedOrientedManifold.empty 1) circle} {Ta : BordismB circle circle}
    {r : CollarDiffeo h (glue J.unit Ta)}
    {σ : @Iso ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj) _ h (J.data.unit ≫ Ta)}
    (hσ : IsCylinderOf σ r) (Tb : BordismB circle circle)
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    ∃ p : CollarDiffeo
        (glue (glue J.unit (glue Ta (BordismB.reverse J.unit)))
          (glue (glue J.unit (glue Tb (BordismB.reverse J.unit))) C))
        (glue (glue h (glue (BordismB.reverse J.unit) J.unit))
          (glue (glue Tb (BordismB.reverse J.unit)) C)),
      IsCylinderOf (joinSource (D := J.data) σ Tb C) p ∧
      (∀ z, p (glueL _ _ (glueR J.unit _ (glueL Ta (BordismB.reverse J.unit) z))) =
        glueL _ _ (glueL h (glue (BordismB.reverse J.unit) J.unit)
          (r.symm (glueR J.unit Ta z)))) ∧
      (∀ x, p (glueR _ _ (glueL _ C (glueR J.unit (glue Tb (BordismB.reverse J.unit)) x))) =
        glueR _ _ (glueL _ C x)) ∧
      (∀ c, p (glueR _ _ (glueR (glue J.unit (glue Tb (BordismB.reverse J.unit))) C c)) =
        glueR _ _ (glueR _ C c)) ∧
      (∀ v, ∃ w, p.symm (glueL _ (glue (glue Tb (BordismB.reverse J.unit)) C)
          (glueR h _ (glueL (BordismB.reverse J.unit) J.unit v))) = glueL _ _ w) ∧
      ∀ v, ∃ w, p.symm (glueL _ (glue (glue Tb (BordismB.reverse J.unit)) C)
          (glueR h _ (glueR (BordismB.reverse J.unit) J.unit v))) =
        glueR _ _ (glueL (glue J.unit (glue Tb (BordismB.reverse J.unit))) C w) := by
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := J.unit
  let E : BordismB circle (ClosedOrientedManifold.empty 1) := BordismB.reverse J.unit
  let K := glue (glue U (glue Tb E)) C
  let L := glue (glue Tb E) C
  let k := (assocDiffeo U Ta E).symm.trans (glueDiffeo r.symm (CollarDiffeo.refl E))
  let i := (glueDiffeo (CollarDiffeo.refl E) (assocDiffeo U (glue Tb E) C)).trans
    (assocDiffeo E U L).symm
  let p := (glueDiffeo k (CollarDiffeo.refl K)).trans ((assocDiffeo h E K).trans
    ((glueDiffeo (CollarDiffeo.refl h) i).trans (assocDiffeo h (glue E U) L).symm))
  have hi : ∀ z, (assocDiffeo h (glue E U) L).symm (glueR h _ (glueL (glue E U) L z)) =
      glueL _ L (glueR h (glue E U) z) := fun z => by
    rw [← assocDiffeo_middle h (glue E U) L z, CollarDiffeo.symm_apply_apply]
  have hb : ∀ l, (assocDiffeo h (glue E U) L).symm (glueR h _ (glueR (glue E U) L l)) =
      glueR _ L l := fun l => by
    rw [← assocDiffeo_right h (glue E U) L l, CollarDiffeo.symm_apply_apply]
  have hk : ∀ l, (assocDiffeo E U L).symm (glueR E _ (glueR U L l)) = glueR _ L l := fun l => by
    rw [← assocDiffeo_right E U L l, CollarDiffeo.symm_apply_apply]
  refine ⟨p, ?_, fun z => ?_, fun x => ?_, fun c => ?_, fun v => ?_, fun v => ?_⟩
  rotate_left
  · show p (glueL (glue U (glue Ta E)) K (glueR U (glue Ta E) (glueL Ta E z))) =
      glueL _ L (glueL h (glue E U) (r.symm (glueR U Ta z)))
    have h1 : k (glueR U (glue Ta E) (glueL Ta E z)) = glueL h E (r.symm (glueR U Ta z)) := by
      simp only [k, CollarDiffeo.trans_apply]
      rw [← assocDiffeo_middle U Ta E z, CollarDiffeo.symm_apply_apply, glueDiffeo_glueL]
    simp only [p, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueL, h1, assocDiffeo_left, glueDiffeo_glueL]
    refine (congrArg (assocDiffeo h (glue E U) L).symm (assocDiffeo_left h _ L _).symm).trans ?_
    exact CollarDiffeo.symm_apply_apply _ _
  · show p (glueR (glue U (glue Ta E)) K
      (glueL (glue U (glue Tb E)) C (glueR U (glue Tb E) x))) =
        glueR _ L (glueL (glue Tb E) C x)
    simp only [p, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueR]
    show (assocDiffeo h (glue E U) L).symm (glueDiffeo (CollarDiffeo.refl h) i
      (assocDiffeo h E K (glueR (glue h E) K _))) = _
    rw [assocDiffeo_right, glueDiffeo_glueR]
    simp only [i, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueR]
    refine (congrArg (fun z => (assocDiffeo h (glue E U) L).symm
      (glueR h _ ((assocDiffeo E U L).symm (glueR E _ z))))
        (assocDiffeo_middle U (glue Tb E) C x)).trans ?_
    rw [hk, hb]
  · show p (glueR (glue U (glue Ta E)) K (glueR (glue U (glue Tb E)) C c)) =
        glueR _ L (glueR (glue Tb E) C c)
    simp only [p, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueR]
    show (assocDiffeo h (glue E U) L).symm (glueDiffeo (CollarDiffeo.refl h) i
      (assocDiffeo h E K (glueR (glue h E) K _))) = _
    rw [assocDiffeo_right, glueDiffeo_glueR]
    simp only [i, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueR]
    refine (congrArg (fun z => (assocDiffeo h (glue E U) L).symm
      (glueR h _ ((assocDiffeo E U L).symm (glueR E _ z))))
        (assocDiffeo_right U (glue Tb E) C c)).trans ?_
    rw [hk, hb]
  rotate_left 2
  · exact (((isCylinderOf_associator _ _ _).symm.trans
      (hσ.symm.whiskerRight _)).whiskerRight _).trans
      ((isCylinderOf_associator _ _ _).trans
        (((((isCylinderOf_associator _ _ _).whiskerLeft _).trans
          (isCylinderOf_associator _ _ _).symm).whiskerLeft _).trans
            (isCylinderOf_associator _ _ _).symm))
  · refine ⟨k.symm (glueR h E v), p.toDiffeomorph.injective ?_⟩
    refine (CollarDiffeo.apply_symm_apply p _).trans ?_
    show _ = p (glueL (glue U (glue Ta E)) K (k.symm (glueR h E v)))
    simp only [p, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueL, CollarDiffeo.apply_symm_apply]
    refine Eq.symm ((congrArg (fun z => (assocDiffeo h (glue E U) L).symm
      (glueDiffeo (CollarDiffeo.refl h) i z)) (assocDiffeo_middle h E K v)).trans ?_)
    refine (congrArg (assocDiffeo h (glue E U) L).symm
      (glueDiffeo_glueR (CollarDiffeo.refl h) i (glueL E K v))).trans ?_
    have e : i (glueL E K v) = glueL (glue E U) L (glueL E U v) := by
      refine (congrArg (assocDiffeo E U L).symm
        (glueDiffeo_glueL (CollarDiffeo.refl E) (assocDiffeo U (glue Tb E) C) v)).trans ?_
      refine (congrArg (assocDiffeo E U L).symm (assocDiffeo_left E U L v).symm).trans ?_
      exact CollarDiffeo.symm_apply_apply _ _
    rw [e, hi]
    rfl
  · refine ⟨glueL U (glue Tb E) v, p.toDiffeomorph.injective ?_⟩
    refine (CollarDiffeo.apply_symm_apply p _).trans ?_
    show _ = p (glueR (glue U (glue Ta E)) K (glueL (glue U (glue Tb E)) C (glueL U (glue Tb E) v)))
    simp only [p, CollarDiffeo.trans_apply]
    rw [glueDiffeo_glueR]
    show _ = (assocDiffeo h (glue E U) L).symm (glueDiffeo (CollarDiffeo.refl h) i
      (assocDiffeo h E K (glueR (glue h E) K _)))
    rw [assocDiffeo_right, glueDiffeo_glueR]
    have e : i (glueR E K (glueL (glue U (glue Tb E)) C (glueL U (glue Tb E) v))) =
        glueL (glue E U) L (glueR E U v) := by
      refine (congrArg (assocDiffeo E U L).symm (glueDiffeo_glueR (CollarDiffeo.refl E)
        (assocDiffeo U (glue Tb E) C) _)).trans ?_
      refine (congrArg (fun z => (assocDiffeo E U L).symm (glueR E _ z))
        (assocDiffeo_left U (glue Tb E) C v)).trans ?_
      refine (congrArg (assocDiffeo E U L).symm (assocDiffeo_middle E U L v).symm).trans ?_
      exact CollarDiffeo.symm_apply_apply _ _
    refine Eq.symm
      ((congrArg (fun z => (assocDiffeo h (glue E U) L).symm (glueR h _ z)) e).trans ?_)
    rw [hi]
    rfl

/-- The seam inside the joined component: the points after it keep their places, and the points
before it are moved by the row cylinder. -/
theorem exists_joinTargetCylinder
    {h : BordismB (ClosedOrientedManifold.empty 1) circle} {Tb Tc : BordismB circle circle}
    {r : CollarDiffeo (glue h Tb) (glue J.unit Tc)}
    {s : @Iso ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj) _ (glue h Tb)
      (J.data.unit ≫ Tc)}
    (hs : IsCylinderOf s r) {j : Tb.carrier → Tc.carrier}
    (hr : ∀ x, r (glueR h Tb x) = glueR J.unit Tc (j x))
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    ∃ q : CollarDiffeo (glue h (glue (glue Tb (BordismB.reverse J.unit)) C))
        (glue (glue J.unit (glue Tc (BordismB.reverse J.unit))) C),
      IsCylinderOf (joinTarget (D := J.data) s C) q ∧
      (∀ c, q (glueR h _ (glueR (glue Tb (BordismB.reverse J.unit)) C c)) = glueR _ C c) ∧
      (∀ v, q (glueL h _ v) = glueL _ C (assocDiffeo J.unit Tc (BordismB.reverse J.unit)
        (glueL _ (BordismB.reverse J.unit) (r (glueL h Tb v))))) ∧
      ∀ x, q (glueR h _ (glueL _ C (glueL Tb (BordismB.reverse J.unit) x))) =
        glueL _ C (glueR J.unit _ (glueL Tc (BordismB.reverse J.unit) (j x))) := by
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := J.unit
  let E : BordismB circle (ClosedOrientedManifold.empty 1) := BordismB.reverse J.unit
  let q := (assocDiffeo h (glue Tb E) C).symm.trans
    (glueDiffeo ((assocDiffeo h Tb E).symm.trans
      ((glueDiffeo r (CollarDiffeo.refl E)).trans (assocDiffeo U Tc E))) (CollarDiffeo.refl C))
  refine ⟨q, ?_, fun c => ?_, fun v => ?_, fun x => ?_⟩
  · exact (isCylinderOf_associator _ _ _).symm.trans
      (((isCylinderOf_associator _ _ _).symm.trans
        ((hs.whiskerRight _).trans (isCylinderOf_associator _ _ _))).whiskerRight _)
  · show q (glueR h (glue (glue Tb E) C) (glueR (glue Tb E) C c)) = glueR _ C c
    simp only [q, CollarDiffeo.trans_apply]
    rw [← assocDiffeo_right h (glue Tb E) C c, CollarDiffeo.symm_apply_apply, glueDiffeo_glueR]
    rfl
  · show q (glueL h (glue (glue Tb E) C) v) =
      glueL _ C (assocDiffeo U Tc E (glueL _ E (r (glueL h Tb v))))
    simp only [q, CollarDiffeo.trans_apply]
    rw [← assocDiffeo_left h (glue Tb E) C v, CollarDiffeo.symm_apply_apply, glueDiffeo_glueL]
    simp only [CollarDiffeo.trans_apply]
    rw [← assocDiffeo_left h Tb E v, CollarDiffeo.symm_apply_apply, glueDiffeo_glueL]
  · show q (glueR h (glue (glue Tb E) C) (glueL (glue Tb E) C (glueL Tb E x))) =
      glueL (glue U (glue Tc E)) C (glueR U (glue Tc E) (glueL Tc E (j x)))
    have h1 : (assocDiffeo h (glue Tb E) C).symm
        (glueR h _ (glueL (glue Tb E) C (glueL Tb E x))) =
        glueL _ C (glueR h _ (glueL Tb E x)) := by
      rw [← assocDiffeo_middle h (glue Tb E) C, CollarDiffeo.symm_apply_apply]
    have h2 : (assocDiffeo h Tb E).symm (glueR h _ (glueL Tb E x)) = glueL _ E (glueR h Tb x) := by
      rw [← assocDiffeo_middle h Tb E x, CollarDiffeo.symm_apply_apply]
    simp only [q, CollarDiffeo.trans_apply]
    rw [h1, glueDiffeo_glueL]
    simp only [CollarDiffeo.trans_apply]
    rw [h2, glueDiffeo_glueL, hr]
    exact congrArg _ (assocDiffeo_middle U Tc E (j x))

/-- The handle of `μ` between two components of any rows, with its belt. -/
theorem exists_joinHandle_of_row (hI : J.IsCircleInput)
    {h : BordismB (ClosedOrientedManifold.empty 1) circle} {Ta Tb Tc : BordismB circle circle}
    {r₁ : CollarDiffeo h (glue J.unit Ta)}
    {σ : @Iso ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj) _ h (J.data.unit ≫ Ta)}
    (hσ : IsCylinderOf σ r₁) {r₂ : CollarDiffeo (glue h Tb) (glue J.unit Tc)}
    {s : @Iso ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj) _ (glue h Tb)
      (J.data.unit ≫ Tc)}
    (hs : IsCylinderOf s r₂) {j : Tb.carrier → Tc.carrier}
    (hr : ∀ x, r₂ (glueR h Tb x) = glueR J.unit Tc (j x))
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    ∃ (W : BordismB (toSurface (glue (glue J.unit (glue Ta (BordismB.reverse J.unit)))
          (glue (glue J.unit (glue Tb (BordismB.reverse J.unit))) C)))
        (toSurface (glue (glue J.unit (glue Tc (BordismB.reverse J.unit))) C)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) →
        (toSurface (glue (glue J.unit (glue Ta (BordismB.reverse J.unit)))
          (glue (glue J.unit (glue Tb (BordismB.reverse J.unit))) C))).carrier)
      (γ : C(Circle,
        (toSurface (glue (glue J.unit (glue Tc (BordismB.reverse J.unit))) C)).carrier)),
      toClass (Hom.mk W) = Class.vcomp (joinSource (D := J.data) σ Tb C).hom
        (Class.vcomp (Class.hglue (Class.hglue (Class.id h) J.mu)
            (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C)))
          (Class.vcomp (Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos))
              (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C)))
            (joinTarget (D := J.data) s C).hom)) ∧
      toClass (Hom.reverse (Hom.mk W)) = Class.vcomp (Class.vcomp (joinTarget (D := J.data) s C).inv
          (Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos).symm)
            (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C))))
        (Class.vcomp (Class.hglue (Class.hglue (Class.id h) (classTimeReverse J.mu))
            (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C)))
          (joinSource (D := J.data) σ Tb C).inv) ∧
      Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
      (∃ v, d false 0 = surfaceEquiv _ (glueL (glue J.unit (glue Ta (BordismB.reverse J.unit)))
        (glue (glue J.unit (glue Tb (BordismB.reverse J.unit))) C) v)) ∧
      (∃ v, d true 0 = surfaceEquiv _ (glueR (glue J.unit (glue Ta (BordismB.reverse J.unit)))
        (glue (glue J.unit (glue Tb (BordismB.reverse J.unit))) C)
          (glueL (glue J.unit (glue Tb (BordismB.reverse J.unit))) C v))) ∧
      Surface.IsotopicWithCompactSupport (range γ)
        (surfaceEquiv _ '' (glueL (glue J.unit (glue Tc (BordismB.reverse J.unit))) C ''
          range fun w : Circle => glueR J.unit (glue Tc (BordismB.reverse J.unit))
            (glueL Tc (BordismB.reverse J.unit) (j (Tb.inCollar (halfLineMk 0, w)))))) := by
  let L : BordismB circle (ClosedOrientedManifold.empty 1) :=
    glue (glue Tb (BordismB.reverse J.unit)) C
  obtain ⟨p, hp, -, -, -, hpa, hpb⟩ := exists_joinSourceCylinder hσ Tb C
  obtain ⟨q₂, hq₂, -, -, hq⟩ := exists_joinTargetCylinder hs hr C
  let u := glueDiffeo (rightUnitDiffeo h 1 one_pos) (CollarDiffeo.refl L)
  obtain ⟨d, hd, hdl, hdi, ⟨va, hva⟩, vb, hvb⟩ := hasMarkedCell_mu hI h L
  have hu : Class.ofDiffeo u =
      Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos)) (Class.id L) :=
    (Class.hglue_ofDiffeo _ _).symm.trans
      (congrArg (Class.hglue _) (Class.ofDiffeo_refl L))
  have hu' : Class.ofDiffeo u.symm =
      Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos).symm) (Class.id L) := by
    rw [show u.symm = glueDiffeo (rightUnitDiffeo h 1 one_pos).symm (CollarDiffeo.refl L).symm from
      glueDiffeo_symm _ _]
    exact (Class.hglue_ofDiffeo _ _).symm.trans
      (congrArg (Class.hglue _) (Class.ofDiffeo_refl L))
  obtain ⟨W, γ, h1, h2, hγ, hγe, hγr⟩ :=
    exists_handle_of_markedCell p (u.trans q₂) (classTimeReverse_whiskered h L J.mu) hd hdl hdi
      rfl rfl
  refine ⟨W, _, γ, h1.trans ?_, h2.trans ?_, hγ, hγe, ?_, ?_, ?_⟩
  · exact congrArg₂ Class.vcomp (Eq.symm hp) (congrArg (Class.vcomp _)
      ((Class.vcomp_ofDiffeo u q₂).symm.trans (congrArg₂ Class.vcomp hu (Eq.symm hq₂))))
  · exact congrArg₂ Class.vcomp
      ((Class.vcomp_ofDiffeo q₂.symm u.symm).symm.trans
        (congrArg₂ Class.vcomp hq₂.inv_eq.symm hu'))
      (congrArg (Class.vcomp _) hp.inv_eq.symm)
  · obtain ⟨w, hw⟩ := hpa va
    exact ⟨w, congrArg (surfaceEquiv _) ((congrArg (fun z => p.symm z) hva).trans hw)⟩
  · obtain ⟨w, hw⟩ := hpb vb
    exact ⟨w, congrArg (surfaceEquiv _) ((congrArg (fun z => p.symm z) hvb).trans hw)⟩
  · let ψ := ((surfaceEquiv (glue h L)).symm.toHomeomorph.trans
      q₂.toDiffeomorph.toHomeomorph).trans (surfaceEquiv _).toHomeomorph
    have hψ : ∀ A : Set (glue h L).carrier,
        ψ '' (surfaceEquiv (glue h L) '' A) = surfaceEquiv _ '' ((fun v => q₂ v) '' A) :=
      fun A => by
      rw [image_image, image_image]
      refine image_congr fun x _ => ?_
      exact congrArg (fun z => surfaceEquiv _ (q₂ z)) ((surfaceEquiv _).symm_apply_apply x)
    have hlev := (isotopicWithCompactSupport_seamLevels h L IsOpenEmbedding.id
      (turnHeight_nonneg (u := 1 / 2) (by norm_num)) (le_refl (0 : ℝ))).image_of_isOpenEmbedding
        ψ.isOpenEmbedding
    simp only [id_eq] at hlev
    rw [hψ, hψ, ← image_middleCircle_rightUnit h L] at hlev
    have hrange : range γ = surfaceEquiv _ '' ((fun v => q₂ v) '' ((fun v => u v) ''
        (glueL _ L '' (glueR h (BordismB.cylinder circle) '' middleCircle)))) :=
      hγr.trans (congrArg _ (image_comp q₂.toDiffeomorph u.toDiffeomorph _))
    refine (congrArg (fun A => Surface.IsotopicWithCompactSupport A _) hrange).mpr ?_
    have hneck : (glueL (glue J.unit (glue Tc (BordismB.reverse J.unit))) C ''
        range fun w : Circle => glueR J.unit (glue Tc (BordismB.reverse J.unit))
          (glueL Tc (BordismB.reverse J.unit) (j (Tb.inCollar (halfLineMk 0, w))))) =
        (fun v => q₂ v) '' range fun w : Circle =>
          glueL h L (h.outCollar (halfLineMk 0, w)) := by
      refine (range_comp _ _).symm.trans (Eq.trans ?_ (range_comp _ _))
      refine congrArg range (funext fun w => ?_)
      have e : glueL h L (h.outCollar (halfLineMk 0, w)) =
          glueR h L (glueL _ C (glueL Tb (BordismB.reverse J.unit)
            (Tb.inCollar (halfLineMk 0, w)))) :=
        ((isGluing_glueL_glueR h L).eq_iff _ _).2 ⟨w, rfl, rfl⟩
      exact ((congrArg (fun z => q₂ z) e).trans (hq _)).symm
    exact (congrArg (fun A => Surface.IsotopicWithCompactSupport _ (surfaceEquiv _ '' A))
      hneck).mpr hlev

/-- The handle of `μ` between components given up to equality. -/
theorem exists_joinHandle_of_eq (hI : J.IsCircleInput)
    {h : BordismB (ClosedOrientedManifold.empty 1) circle} {Ta Tb Tc : BordismB circle circle}
    {r₁ : CollarDiffeo h (glue J.unit Ta)}
    {σ : @Iso ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj) _ h (J.data.unit ≫ Ta)}
    (hσ : IsCylinderOf σ r₁) {r₂ : CollarDiffeo (glue h Tb) (glue J.unit Tc)}
    {s : @Iso ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ J.data.obj) _ (glue h Tb)
      (J.data.unit ≫ Tc)}
    (hs : IsCylinderOf s r₂) {j : Tb.carrier → Tc.carrier}
    (hr : ∀ x, r₂ (glueR h Tb x) = glueR J.unit Tc (j x))
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    {Pa Pb Pc : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    (hPa : Pa = glue J.unit (glue Ta (BordismB.reverse J.unit)))
    (hPb : Pb = glue J.unit (glue Tb (BordismB.reverse J.unit)))
    (hPc : Pc = glue J.unit (glue Tc (BordismB.reverse J.unit)))
    {y : Class (glue Pa (glue Pb C)) (glue Pc C)} {y' : Class (glue Pc C) (glue Pa (glue Pb C))}
    (hy : HEq y (Class.vcomp (joinSource (D := J.data) σ Tb C).hom
      (Class.vcomp (Class.hglue (Class.hglue (Class.id h) J.mu)
          (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C)))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos))
            (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C)))
          (joinTarget (D := J.data) s C).hom))))
    (hy' : HEq y' (Class.vcomp (Class.vcomp (joinTarget (D := J.data) s C).inv
        (Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos).symm)
          (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C))))
      (Class.vcomp (Class.hglue (Class.hglue (Class.id h) (classTimeReverse J.mu))
          (Class.id (glue (glue Tb (BordismB.reverse J.unit)) C)))
        (joinSource (D := J.data) σ Tb C).inv)))
    {N : Set Pc.carrier}
    (hN : HEq N (range fun w : Circle => glueR J.unit (glue Tc (BordismB.reverse J.unit))
      (glueL Tc (BordismB.reverse J.unit) (j (Tb.inCollar (halfLineMk 0, w)))))) :
    ∃ (W : BordismB (toSurface (glue Pa (glue Pb C))) (toSurface (glue Pc C)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) → (toSurface (glue Pa (glue Pb C))).carrier)
      (γ : C(Circle, (toSurface (glue Pc C)).carrier)),
      toClass (Hom.mk W) = y ∧ toClass (Hom.reverse (Hom.mk W)) = y' ∧
      Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
      (∃ v, d false 0 = surfaceEquiv _ (glueL Pa (glue Pb C) v)) ∧
      (∃ v, d true 0 = surfaceEquiv _ (glueR Pa (glue Pb C) (glueL Pb C v))) ∧
      Surface.IsotopicWithCompactSupport (range γ) (surfaceEquiv _ '' (glueL Pc C '' N)) := by
  subst hPa hPb hPc
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hy'
  obtain rfl := eq_of_heq hN
  exact exists_joinHandle_of_row hI hσ hs hr C

/-- A row moved before a seam is a mapping cylinder. -/
theorem exists_prefixCylinder : ∀ (S : BinarySentence RibbonGen₁.{0} .unit RibbonGen₁.A) (k : ℕ),
    ∃ p : CollarDiffeo (valueBordism (fun _ => J.data.obj) (dataHom J.data) (shift S k))
      (glue (valueBordism (fun _ => J.data.obj) (dataHom J.data) S) (handlesValue J k)),
      IsCylinderOf (prefixIso J.data S k) p
  | _, 0 => ⟨_, (isCylinderOf_rightUnitor _).symm⟩
  | S, k + 1 =>
    let ⟨_, hp⟩ := exists_prefixCylinder ((RibbonGen₁.m.comp RibbonGen₁.Δ).comp S) k
    ⟨_, hp.trans (isCylinderOf_associator _ _ _)⟩

/-- **Two components joined.**  The standard cell which joins the first two components has the
class of a handle of index one with one foot in each, whose belt is isotopic to the neck of the
joined component, and the cell which splits the component has the class of that handle
reversed. -/
theorem exists_joinHandle (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree) (a b : ℕ)
    (hs : List ℕ) :
    ∃ (W : BordismB (standardSurface (builtModel hA) (a :: b :: hs))
        (standardSurface (builtModel hA) ((b + a) :: hs)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) →
        (standardSurface (builtModel hA) (a :: b :: hs)).carrier)
      (γ : C(Circle, (standardSurface (builtModel hA) ((b + a) :: hs)).carrier)),
      toClass (Hom.mk W) = (builtModel hA).paragraph (joinPara a b hs) ∧
      toClass (Hom.reverse (Hom.mk W)) = (builtModel hA).paragraph (splitPara a b hs) ∧
      Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
      (∃ v, d false 0 = surfaceEquiv _ (glueL (valueBordism (builtModel hA).obj
          (builtModel hA).hom (closedComponentSentence a))
        (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard (b :: hs))) v)) ∧
      (∃ v, d true 0 = surfaceEquiv _ (glueR (valueBordism (builtModel hA).obj
          (builtModel hA).hom (closedComponentSentence a))
        (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard (b :: hs)))
          (glueL (valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence b))
            (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) v))) ∧
      Surface.IsotopicWithCompactSupport (range γ) (surfaceEquiv _ ''
        (glueL (valueBordism (builtModel hA).obj (builtModel hA).hom
            (closedComponentSentence (b + a)))
          (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) ''
            componentNeck J a b)) := by
  obtain ⟨r₁, hσ⟩ := exists_prefixCylinder (J := J) RibbonGen₁.u a
  obtain ⟨r₂, hs', hr⟩ := exists_shiftCylinder (J := J) RibbonGen₁.u a b
  obtain ⟨hv, hv'⟩ := dataValue_joinPara J.data a b hs
  exact exists_joinHandle_of_eq hI (Ta := handlesValue J a) (Tb := handlesValue J b)
    (Tc := handlesValue J (b + a)) hσ hs' hr
    (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
    (Pa := valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence a))
    (Pb := valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence b))
    (Pc := valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence (b + a)))
    rfl rfl rfl (y := (builtModel hA).paragraph (joinPara a b hs))
    (y' := (builtModel hA).paragraph (splitPara a b hs)) (heq_of_eq hv) (heq_of_eq hv')
    (N := componentNeck J a b) HEq.rfl

end BordismPresentation.StandardPiece
