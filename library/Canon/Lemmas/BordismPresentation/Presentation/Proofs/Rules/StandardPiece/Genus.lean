/-
The standard cell of a handle inserted as a handle of index one.
-/
import Canon.Lemmas.BordismPresentation.EmptyValues
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.GenusBelt
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Patterns
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.ChainCurves
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Belts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs

/-!
# The class of a handle inserted

In the model of an input of the circle the class of the standard cell which inserts a handle is
that of a handle of index one with both feet in the first component, whose belt is the longitude
of the new handle; the reversed cell is the class of the reversed bordism.

## Main results

* `BordismPresentation.StandardPiece.exists_genusHandle`: the handle and its belt.
-/

open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

variable {J : BuildInput}

/-- The isomorphisms around `ε†` are mapping cylinders; the one after it keeps the points of the
new handle, and both keep those of the old handles and of the other components. -/
theorem exists_genusCylinders
    (T : BordismB circle circle)
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    ∃ (p : CollarDiffeo (glue (glue J.unit (glue T (BordismB.reverse J.unit))) C)
        (glue (glue J.unit (BordismB.cylinder circle))
          (glue (glue T (BordismB.reverse J.unit)) C)))
      (q : CollarDiffeo (glue (glue J.unit (handleBordism J))
          (glue (glue T (BordismB.reverse J.unit)) C))
        (glue (glue J.unit (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))) C)),
      IsCylinderOf (genusSource (D := J.data) T C) p ∧
      IsCylinderOf (genusTarget (D := J.data) T C) q ∧
      (∀ v, ∃ w, p.symm (glueL _ (glue (glue T (BordismB.reverse J.unit)) C)
        (glueR J.unit (BordismB.cylinder circle) v)) = glueL _ C w) ∧
      (∀ x, q (glueL _ (glue (glue T (BordismB.reverse J.unit)) C)
          (glueR J.unit (handleBordism J) x)) =
        glueL (glue J.unit (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))) C
          (glueR J.unit _ (glueL _ (BordismB.reverse J.unit) (glueL (handleBordism J) T x)))) ∧
      (∀ z, p (glueL _ C (glueR J.unit _ (glueL T (BordismB.reverse J.unit) z))) =
          glueR _ _ (glueL _ C (glueL T (BordismB.reverse J.unit) z)) ∧
        q (glueR (glue J.unit (handleBordism J)) _
            (glueL _ C (glueL T (BordismB.reverse J.unit) z))) =
          glueL _ C (glueR J.unit _ (glueL _ (BordismB.reverse J.unit)
            (glueR (handleBordism J) T z)))) ∧
      ∀ c, p (glueR (glue J.unit (glue T (BordismB.reverse J.unit))) C c) =
          glueR _ _ (glueR _ C c) ∧
        q (glueR (glue J.unit (handleBordism J)) _
            (glueR (glue T (BordismB.reverse J.unit)) C c)) = glueR _ C c := by
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := J.unit
  let E : BordismB circle (ClosedOrientedManifold.empty 1) := BordismB.reverse J.unit
  let H : BordismB circle circle := handleBordism J
  let p := (assocDiffeo U (glue T E) C).trans
    (glueDiffeo (rightUnitDiffeo U 1 one_pos).symm (CollarDiffeo.refl (glue (glue T E) C)))
  let q := (assocDiffeo U H (glue (glue T E) C)).trans
    ((glueDiffeo (CollarDiffeo.refl U) (assocDiffeo H (glue T E) C).symm).trans
      ((assocDiffeo U (glue H (glue T E)) C).symm.trans
        (glueDiffeo (glueDiffeo (CollarDiffeo.refl U) (assocDiffeo H T E).symm)
          (CollarDiffeo.refl C))))
  refine ⟨p, q, ?_, ?_, fun v => ?_, fun x => ?_, fun z => ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩⟩
  · exact (isCylinderOf_associator _ _ _).trans
      ((isCylinderOf_rightUnitor J.data.unit).symm.whiskerRight _)
  · exact (isCylinderOf_associator _ _ _).trans
      (((isCylinderOf_associator _ _ _).symm.whiskerLeft J.data.unit).trans
        ((isCylinderOf_associator _ _ _).symm.trans
          (((isCylinderOf_associator _ _ _).symm.whiskerLeft J.data.unit).whiskerRight _)))
  · let z := rightUnitDiffeo U 1 one_pos (glueR U (BordismB.cylinder circle) v)
    refine ⟨glueL U (glue T E) z, p.toDiffeomorph.injective ?_⟩
    refine (CollarDiffeo.apply_symm_apply _ _).trans ?_
    show _ = glueDiffeo (rightUnitDiffeo U 1 one_pos).symm (CollarDiffeo.refl _)
      (assocDiffeo U (glue T E) C (glueL _ C (glueL U (glue T E) z)))
    rw [assocDiffeo_left, glueDiffeo_glueL, CollarDiffeo.symm_apply_apply]
    rfl
  · show q (glueL (glue U H) (glue (glue T E) C) (glueR U H x)) =
      glueL (glue U (glue (glue H T) E)) C
        (glueR U (glue (glue H T) E) (glueL (glue H T) E (glueL H T x)))
    simp only [q, CollarDiffeo.trans_apply]
    have h2 : (assocDiffeo H (glue T E) C).symm (glueL H (glue (glue T E) C) x) =
        glueL _ C (glueL H (glue T E) x) := by
      rw [← assocDiffeo_left H (glue T E) C x, CollarDiffeo.symm_apply_apply]
    have h3 : (assocDiffeo U (glue H (glue T E)) C).symm
        (glueR U _ (glueL (glue H (glue T E)) C (glueL H (glue T E) x))) =
          glueL _ C (glueR U _ (glueL H (glue T E) x)) := by
      rw [← assocDiffeo_middle U (glue H (glue T E)) C, CollarDiffeo.symm_apply_apply]
    have h4 : (assocDiffeo H T E).symm (glueL H (glue T E) x) = glueL _ E (glueL H T x) := by
      rw [← assocDiffeo_left H T E x, CollarDiffeo.symm_apply_apply]
    rw [assocDiffeo_middle, glueDiffeo_glueR, h2, h3, glueDiffeo_glueL, glueDiffeo_glueR, h4]
  · show glueDiffeo (rightUnitDiffeo U 1 one_pos).symm (CollarDiffeo.refl _)
      (assocDiffeo U (glue T E) C (glueL _ C (glueR U (glue T E) (glueL T E z)))) = _
    rw [assocDiffeo_middle, glueDiffeo_glueR]
    rfl
  · show q (glueR (glue U H) _ (glueL (glue T E) C (glueL T E z))) =
      glueL (glue U (glue (glue H T) E)) C
        (glueR U (glue (glue H T) E) (glueL (glue H T) E (glueR H T z)))
    simp only [q, CollarDiffeo.trans_apply]
    have h2 : (assocDiffeo H (glue T E) C).symm (glueR H _ (glueL (glue T E) C (glueL T E z))) =
        glueL _ C (glueR H (glue T E) (glueL T E z)) := by
      rw [← assocDiffeo_middle H (glue T E) C, CollarDiffeo.symm_apply_apply]
    have h3 : (assocDiffeo U (glue H (glue T E)) C).symm
        (glueR U _ (glueL (glue H (glue T E)) C (glueR H (glue T E) (glueL T E z)))) =
          glueL _ C (glueR U _ (glueR H (glue T E) (glueL T E z))) := by
      rw [← assocDiffeo_middle U (glue H (glue T E)) C, CollarDiffeo.symm_apply_apply]
    have h4 : (assocDiffeo H T E).symm (glueR H (glue T E) (glueL T E z)) =
        glueL _ E (glueR H T z) := by
      rw [← assocDiffeo_middle H T E z, CollarDiffeo.symm_apply_apply]
    rw [assocDiffeo_right, glueDiffeo_glueR, h2, h3, glueDiffeo_glueL, glueDiffeo_glueR, h4]
  · show glueDiffeo (rightUnitDiffeo U 1 one_pos).symm (CollarDiffeo.refl _)
      (assocDiffeo U (glue T E) C (glueR (glue U (glue T E)) C c)) = _
    rw [assocDiffeo_right, glueDiffeo_glueR]
    rfl
  · show q (glueR (glue U H) _ (glueR (glue T E) C c)) = glueR (glue U (glue (glue H T) E)) C c
    simp only [q, CollarDiffeo.trans_apply]
    have h2 : (assocDiffeo H (glue T E) C).symm (glueR H _ (glueR (glue T E) C c)) =
        glueR (glue H (glue T E)) C c := by
      rw [← assocDiffeo_right H (glue T E) C, CollarDiffeo.symm_apply_apply]
    have h3 : (assocDiffeo U (glue H (glue T E)) C).symm
        (glueR U _ (glueR (glue H (glue T E)) C c)) = glueR _ C c := by
      rw [← assocDiffeo_right U (glue H (glue T E)) C, CollarDiffeo.symm_apply_apply]
    rw [assocDiffeo_right, glueDiffeo_glueR, h2, h3, glueDiffeo_glueR]
    rfl

/-- The handle of `ε†` whiskered into a component of any row, with its belt. -/
theorem exists_genusHandle_of_row (hI : J.IsCircleInput) {ι : J.mul.carrier → ℂ}
    (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
    (T : BordismB circle circle)
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    ∃ (W : BordismB (toSurface (glue (glue J.unit (glue T (BordismB.reverse J.unit))) C))
        (toSurface (glue (glue J.unit
          (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))) C)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) →
        (toSurface (glue (glue J.unit (glue T (BordismB.reverse J.unit))) C)).carrier)
      (γ : C(Circle, (toSurface (glue (glue J.unit
        (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))) C)).carrier)),
      toClass (Hom.mk W) = Class.vcomp (genusSource (D := J.data) T C).hom
        (Class.vcomp (Class.hglue (Class.hglue (Class.id J.unit) (classTimeReverse J.epsilon))
            (Class.id (glue (glue T (BordismB.reverse J.unit)) C)))
          (genusTarget (D := J.data) T C).hom) ∧
      toClass (Hom.reverse (Hom.mk W)) = Class.vcomp (genusTarget (D := J.data) T C).inv
        (Class.vcomp (Class.hglue (Class.hglue (Class.id J.unit) J.epsilon)
            (Class.id (glue (glue T (BordismB.reverse J.unit)) C)))
          (genusSource (D := J.data) T C).inv) ∧
      Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
      (∀ i, ∃ v, d i 0 = surfaceEquiv _ (glueL (glue J.unit (glue T (BordismB.reverse J.unit))) C
        v)) ∧
      range γ = surfaceEquiv _ '' (glueL (glue J.unit
          (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))) C ''
        ((fun x => glueR J.unit (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))
          (glueL (glue (handleBordism J) T) (BordismB.reverse J.unit)
            (glueL (handleBordism J) T x))) '' handleLongitude J.mul ι)) := by
  obtain ⟨p, q, hp, hq, hpf, hqh, -⟩ := exists_genusCylinders (J := J) T C
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := J.unit
  let L : BordismB circle (ClosedOrientedManifold.empty 1) :=
    glue (glue T (BordismB.reverse J.unit)) C
  obtain ⟨d, hd, hdl, hdi, hdv⟩ := hasMarkedCell_epsilonDagger hI hι U L
  have hrev : classTimeReverse (Class.hglue (Class.hglue (Class.id U) (classTimeReverse J.epsilon))
      (Class.id L)) = Class.hglue (Class.hglue (Class.id U) J.epsilon) (Class.id L) :=
    (classTimeReverse_whiskered U L _).trans
      (congrArg (fun z => Class.hglue (Class.hglue (Class.id U) z) (Class.id L))
        (classTimeReverse_classTimeReverse J.epsilon))
  obtain ⟨W, γ, h1, h2, hγ, hγe, hγr⟩ :=
    exists_handle_of_markedCell p q hrev hd hdl hdi rfl rfl
  refine ⟨W, _, γ, h1.trans (congrArg₂ Class.vcomp hp (congrArg (Class.vcomp _) hq)).symm,
    h2.trans (congrArg₂ Class.vcomp hq.inv_eq (congrArg (Class.vcomp _) hp.inv_eq)).symm,
    hγ, hγe, fun i => ?_, hγr.trans ?_⟩
  · obtain ⟨v, hv⟩ := hdv i
    obtain ⟨w, hw⟩ := hpf v
    exact ⟨w, congrArg (surfaceEquiv _) ((congrArg (fun z => p.symm z) hv).trans hw)⟩
  · refine congrArg _ ?_
    exact (image_image _ _ _).trans ((image_image _ _ _).trans
      ((image_congr fun x _ => hqh x).trans (image_image _ _ _).symm))

/-- The handle of `ε†` whiskered into components given up to equality. -/
theorem exists_genusHandle_of_eq (hI : J.IsCircleInput) {ι : J.mul.carrier → ℂ}
    (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
    (T : BordismB circle circle)
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    {P P' : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    (hP : P = glue J.unit (glue T (BordismB.reverse J.unit)))
    (hP' : P' = glue J.unit (glue (glue (handleBordism J) T) (BordismB.reverse J.unit)))
    {y : Class (glue P C) (glue P' C)} {y' : Class (glue P' C) (glue P C)}
    (hy : HEq y (Class.vcomp (genusSource (D := J.data) T C).hom
      (Class.vcomp (Class.hglue (Class.hglue (Class.id J.unit) (classTimeReverse J.epsilon))
          (Class.id (glue (glue T (BordismB.reverse J.unit)) C)))
        (genusTarget (D := J.data) T C).hom)))
    (hy' : HEq y' (Class.vcomp (genusTarget (D := J.data) T C).inv
      (Class.vcomp (Class.hglue (Class.hglue (Class.id J.unit) J.epsilon)
          (Class.id (glue (glue T (BordismB.reverse J.unit)) C)))
        (genusSource (D := J.data) T C).inv)))
    {f : (handleBordism J).carrier → P'.carrier}
    (hf : HEq f (fun x => glueR J.unit (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))
      (glueL (glue (handleBordism J) T) (BordismB.reverse J.unit)
        (glueL (handleBordism J) T x)))) :
    ∃ (W : BordismB (toSurface (glue P C)) (toSurface (glue P' C)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) → (toSurface (glue P C)).carrier)
      (γ : C(Circle, (toSurface (glue P' C)).carrier)),
      toClass (Hom.mk W) = y ∧ toClass (Hom.reverse (Hom.mk W)) = y' ∧
      Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
      (∀ i, ∃ v, d i 0 = surfaceEquiv _ (glueL P C v)) ∧
      range γ = surfaceEquiv _ '' (glueL P' C '' (f '' handleLongitude J.mul ι)) := by
  subst hP hP'
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hy'
  obtain rfl := eq_of_heq hf
  exact exists_genusHandle_of_row hI hι T C

/-- **A handle inserted.**  The standard cell of a handle inserted has the class of a handle of
index one with feet in the first component and the longitude of the new handle as belt, and the
cell of a handle removed has the class of that handle reversed. -/
theorem exists_genusHandle (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree)
    {ι : J.mul.carrier → ℂ}
    (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι) (a : ℕ) (hs : List ℕ) :
    ∃ (W : BordismB (standardSurface (builtModel hA) (a :: hs))
        (standardSurface (builtModel hA) ((a + 1) :: hs)))
      (d : Bool → EuclideanSpace ℝ (Fin 2) →
        (standardSurface (builtModel hA) (a :: hs)).carrier)
      (γ : C(Circle, (standardSurface (builtModel hA) ((a + 1) :: hs)).carrier)),
      toClass (Hom.mk W) = (builtModel hA).paragraph (genusPara a hs) ∧
      toClass (Hom.reverse (Hom.mk W)) = (builtModel hA).paragraph (lowerPara a hs) ∧
      Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
      (∀ i, ∃ v, d i 0 = surfaceEquiv _ (glueL (valueBordism (builtModel hA).obj
          (builtModel hA).hom (closedComponentSentence a))
        (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) v)) ∧
      range γ = surfaceEquiv _ '' (glueL (valueBordism (builtModel hA).obj (builtModel hA).hom
          (closedComponentSentence (a + 1)))
        (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs)) ''
          componentLongitude ι (a + 1) 0) := by
  obtain ⟨hv, hv'⟩ := dataValue_genusPara J.data a hs
  obtain ⟨W, d, γ, h1, h2, hγ, hγe, hd, hr⟩ := exists_genusHandle_of_eq hI hι (row J.data a)
    (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
    (P := valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence a))
    (P' := valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence (a + 1)))
    rfl rfl (y := (builtModel hA).paragraph (genusPara a hs))
    (y' := (builtModel hA).paragraph (lowerPara a hs)) (heq_of_eq hv) (heq_of_eq hv')
    (f := componentHandle J (a + 1) ⟨0, Nat.succ_pos a⟩) HEq.rfl
  refine ⟨W, d, γ, h1, h2, hγ, hγe, hd, hr.trans (congrArg (fun X => surfaceEquiv _ ''
    (glueL _ _ '' X)) (Subset.antisymm ?_ (iUnion_subset fun _ => Subset.rfl)))⟩
  exact subset_iUnion (fun hi : 0 < a + 1 =>
    componentHandle J (a + 1) ⟨0, hi⟩ '' handleLongitude J.mul ι) (Nat.succ_pos a)

end BordismPresentation.StandardPiece
