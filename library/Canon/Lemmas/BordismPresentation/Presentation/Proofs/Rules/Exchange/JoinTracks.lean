/-
What the cells of two components joined or split track.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.GenusTracks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.RowTracks

/-!
# Tracks of two components joined

In the model of an input of the circle the standard cell which joins the first two components
tracks the handles and necks of the first by those at the same places, the necks of the second by
those `a` places further, and the other components by themselves.

## Main results

* `BordismPresentation.StandardPiece.tracks_joinPara_fst`, `tracks_joinPara_fst_neck`: the first
  component.
* `BordismPresentation.StandardPiece.tracks_joinPara_snd_neck`: the necks of the second.
* `BordismPresentation.StandardPiece.tracks_joinPara_rest`: the others.
* `BordismPresentation.StandardPiece.tracks_genusPara_neck`: the necks when a handle is inserted.
-/

open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

variable {J : BuildInput}

/-- The whiskered `μ` with its isomorphisms tracks what the seam cylinders move, and reversed it
is the whiskered reverse with the inverse isomorphisms. -/
theorem tracks_join_of_row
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
    {ua : Ta.carrier → Pa.carrier} {ub : Tb.carrier → Pb.carrier} {uc : Tc.carrier → Pc.carrier}
    (hua : HEq ua (fun z => glueR J.unit (glue Ta (BordismB.reverse J.unit))
      (glueL Ta (BordismB.reverse J.unit) z)))
    (hub : HEq ub (fun z => glueR J.unit (glue Tb (BordismB.reverse J.unit))
      (glueL Tb (BordismB.reverse J.unit) z)))
    (huc : HEq uc (fun z => glueR J.unit (glue Tc (BordismB.reverse J.unit))
      (glueL Tc (BordismB.reverse J.unit) z))) :
    classTimeReverse y = y' ∧
      (∀ {X : Type} [TopologicalSpace X] {f : X → Ta.carrier} {g : X → Tc.carrier},
        Continuous f →
        (∃ G : X × unitInterval → (glue J.unit Tc).carrier, Continuous G ∧ ∀ x,
          G (x, 0) = r₂ (glueL h Tb (r₁.symm (glueR J.unit Ta (f x)))) ∧
          G (x, 1) = glueR J.unit Tc (g x)) →
        Tracks y (fun x => glueL Pa (glue Pb C) (ua (f x))) fun x => glueL Pc C (uc (g x))) ∧
      Tracks y (fun z => glueR Pa (glue Pb C) (glueL Pb C (ub z)))
        (fun z => glueL Pc C (uc (j z))) ∧
      Tracks y (fun c => glueR Pa (glue Pb C) (glueR Pb C c)) fun c => glueR Pc C c := by
  subst hPa hPb hPc
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hy'
  obtain rfl := eq_of_heq hua
  obtain rfl := eq_of_heq hub
  obtain rfl := eq_of_heq huc
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := J.unit
  let E : BordismB circle (ClosedOrientedManifold.empty 1) := BordismB.reverse J.unit
  let L : BordismB circle (ClosedOrientedManifold.empty 1) := glue (glue Tb E) C
  obtain ⟨p, hp, hpa, hpb, hpc, -, -⟩ := exists_joinSourceCylinder hσ Tb C
  obtain ⟨q, hq, hqc, hqh, hqb⟩ := exists_joinTargetCylinder hs hr C
  let u := glueDiffeo (rightUnitDiffeo h 1 one_pos) (CollarDiffeo.refl L)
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
  let y₀ := Class.hglue (Class.hglue (Class.id h) J.mu) (Class.id L)
  have e : Class.vcomp (joinSource (D := J.data) σ Tb C).hom (Class.vcomp y₀
      (Class.vcomp (Class.hglue (Class.ofDiffeo (rightUnitDiffeo h 1 one_pos)) (Class.id L))
        (joinTarget (D := J.data) s C).hom)) =
      Class.vcomp (Class.ofDiffeo p) (Class.vcomp y₀ (Class.ofDiffeo (u.trans q))) :=
    congrArg₂ Class.vcomp hp (congrArg (Class.vcomp _)
      ((congrArg₂ Class.vcomp hu.symm hq).trans (Class.vcomp_ofDiffeo u q)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (congrArg classTimeReverse e).trans
      ((classTimeReverse_between p (u.trans q) _).trans ?_)
    refine congrArg₂ Class.vcomp ?_
      (congrArg₂ Class.vcomp (classTimeReverse_whiskered h L J.mu) hp.inv_eq.symm)
    exact (Class.vcomp_ofDiffeo q.symm u.symm).symm.trans
      (congrArg₂ Class.vcomp hq.inv_eq.symm hu')
  · intro X _ f g hf ⟨G, hG, hG'⟩
    refine (congrArg (fun z => Tracks z _ _) e).mpr (Tracks.ofDiffeo_vcomp ?_)
    let f' : X → h.carrier := fun x => r₁.symm.toDiffeomorph (glueR U Ta (f x))
    have hf' : Continuous f' := r₁.symm.toDiffeomorph.continuous.comp
      ((isGluing_glueL_glueR U Ta).continuous_right.comp hf)
    have t := (((tracks_id hf').hglue_left J.mu).hglue_left (Class.id L)).vcomp_ofDiffeo (u.trans q)
    obtain ⟨H, hH, hH₀, hH₁⟩ := exists_homotopy_rightUnit h one_pos
    have hc₁ := q.toDiffeomorph.continuous.comp (isGluing_glueL_glueR h L).continuous_left
    have hc₂ := (isGluing_glueL_glueR (glue U (glue Tc E)) C).continuous_left.comp
      ((assocDiffeo U Tc E).toDiffeomorph.continuous.comp
        (isGluing_glueL_glueR (glue U Tc) E).continuous_left)
    let K : X × unitInterval → (glue (glue U (glue Tc E)) C).carrier := fun r =>
      q (glueL h L (H (f' r.1, unitInterval.symm r.2)))
    have hK : Continuous K := hc₁.comp (hH.comp ((hf'.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)))
    have hK₀ : ∀ x, K (x, 0) =
        (u.trans q) (glueL _ L (glueL h (BordismB.cylinder circle) (f' x))) :=
      fun x => by
      show q (glueL h L (H (f' x, unitInterval.symm 0))) = _
      rw [unitInterval.symm_zero, hH₁]
      exact (congrArg (fun z => q z) (glueDiffeo_glueL _ _ _).symm).trans
        (CollarDiffeo.trans_apply u q _).symm
    have hK₁ : ∀ x, K (x, 1) = glueL _ C (assocDiffeo U Tc E (glueL _ E (G (x, 0)))) := fun x => by
      show q (glueL h L (H (f' x, unitInterval.symm 1))) = _
      rw [unitInterval.symm_one, hH₀, (hG' x).1]
      exact hqh _
    refine (((t.homotopy_target hK hK₀).homotopy_target (hc₂.comp hG)
      fun x => (hK₁ x).symm).congr (fun x => hpa _) fun x => ?_)
    show _ = glueL _ C (assocDiffeo U Tc E (glueL _ E (G (x, 1))))
    rw [(hG' x).2]
    exact congrArg _ (assocDiffeo_middle U Tc E (g x)).symm
  · refine (congrArg (fun z => Tracks z _ _) e).mpr (Tracks.ofDiffeo_vcomp ?_)
    refine (((tracks_id (S := L) (f := fun z => glueL _ C (glueL Tb E z))
      ((isGluing_glueL_glueR (glue Tb E) C).continuous_left.comp
        (isGluing_glueL_glueR Tb E).continuous_left)).hglue_right _).vcomp_ofDiffeo
          (u.trans q)).congr (fun z => hpb _) fun z => ?_
    refine Eq.symm ((CollarDiffeo.trans_apply u q _).trans ?_)
    exact (congrArg (fun w => q w) (glueDiffeo_glueR _ _ _)).trans (hqb z)
  · refine (congrArg (fun z => Tracks z _ _) e).mpr (Tracks.ofDiffeo_vcomp ?_)
    refine (((tracks_id (S := L) (f := fun c => glueR _ C c)
      (isGluing_glueL_glueR (glue Tb E) C).continuous_right).hglue_right _).vcomp_ofDiffeo
        (u.trans q)).congr (fun c => hpc c) fun c => ?_
    refine Eq.symm ((CollarDiffeo.trans_apply u q _).trans ?_)
    exact (congrArg (fun w => q w) (glueDiffeo_glueR _ _ _)).trans (hqc c)

variable (hA : J.data.IsAnomalyFree) (a b : ℕ) (hs : List ℕ)

/-- What the cell of two components joined tracks, by the cylinders of the seam. -/
theorem exists_joinPara_cylinders :
    classTimeReverse ((builtModel hA).paragraph (joinPara a b hs)) =
        (builtModel hA).paragraph (splitPara a b hs) ∧
      (∀ i : Fin a, Tracks ((builtModel hA).paragraph (joinPara a b hs))
        (fun w => glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
          (componentHandle J a i w))
        fun w => glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
          (componentHandle J (b + a) ⟨i, by omega⟩ w)) ∧
      (∀ j : Fin (a + 1), Tracks ((builtModel hA).paragraph (joinPara a b hs))
        (fun w => glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
          (componentNeckLoop J a j w))
        fun w => glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
          (componentNeckLoop J (b + a) ⟨j, by omega⟩ w)) ∧
      Tracks ((builtModel hA).paragraph (joinPara a b hs))
        (fun z => glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
          (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs)
            (glueR J.unit _ (glueL (handlesValue J b) (BordismB.reverse J.unit) z))))
        (fun z => glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
          (glueR J.unit _ (glueL (handlesValue J (b + a)) (BordismB.reverse J.unit)
            (suffixPiece J a b z)))) ∧
      Tracks ((builtModel hA).paragraph (joinPara a b hs))
        (fun c => glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
          (glueR (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs) c))
        fun c => glueR (componentValue (builtModel hA) (b + a))
          (closedValue (builtModel hA) hs) c := by
  obtain ⟨r₁, r₂, hσ, hs', hr, -, hh, hn⟩ := exists_rowCylinders (J := J) RibbonGen₁.u a b
  obtain ⟨hv, hv'⟩ := dataValue_joinPara J.data a b hs
  obtain ⟨h₁, h₂, h₃, h₄⟩ := tracks_join_of_row (Ta := handlesValue J a) (Tb := handlesValue J b)
    (Tc := handlesValue J (b + a)) hσ hs' hr (closedValue (builtModel hA) hs)
    (Pa := componentValue (builtModel hA) a) (Pb := componentValue (builtModel hA) b)
    (Pc := componentValue (builtModel hA) (b + a)) rfl rfl rfl
    (y := (builtModel hA).paragraph (joinPara a b hs))
    (y' := (builtModel hA).paragraph (splitPara a b hs)) (heq_of_eq hv) (heq_of_eq hv')
    HEq.rfl HEq.rfl HEq.rfl
  exact ⟨h₁, fun i => h₂ (isInteriorPiece_handlesPiece a i).continuous (hh i),
    fun j => h₂ (continuous_rowNeck a j) (hn j), h₃, h₄⟩

/-- **The handles of the first component keep their places.** -/
theorem tracks_joinPara_fst (i : Fin a) :
    Tracks ((builtModel hA).paragraph (joinPara a b hs))
      (fun w => glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
        (componentHandle J a i w))
      fun w => glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
        (componentHandle J (b + a) ⟨i, by omega⟩ w) :=
  (exists_joinPara_cylinders hA a b hs).2.1 i

/-- **The necks of the first component keep their places.** -/
theorem tracks_joinPara_fst_neck (j : Fin (a + 1)) :
    Tracks ((builtModel hA).paragraph (joinPara a b hs))
      (fun w => glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
        (componentNeckLoop J a j w))
      fun w => glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
        (componentNeckLoop J (b + a) ⟨j, by omega⟩ w) :=
  (exists_joinPara_cylinders hA a b hs).2.2.1 j

/-- **The necks of the second component move `a` places on.** -/
theorem tracks_joinPara_snd_neck (j : Fin (b + 1)) :
    Tracks ((builtModel hA).paragraph (joinPara a b hs))
      (fun w => glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
        (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs)
          (componentNeckLoop J b j w)))
      fun w => glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)
        (componentNeckLoop J (b + a) ⟨j + a, by omega⟩ w) :=
  ((exists_joinPara_cylinders hA a b hs).2.2.2.1.comp
    (Y := circle.carrier) (g := rowNeck J b j) (continuous_rowNeck b j)).congr
      (fun _ => rfl) fun w =>
      congrArg (fun v => glueL _ (closedValue (builtModel hA) hs) (glueR J.unit _ (glueL _ _ v)))
        (suffixPiece_rowNeck a b j j.2 w).symm

/-- **Two components joined keep the others.** -/
theorem tracks_joinPara_rest :
    Tracks ((builtModel hA).paragraph (joinPara a b hs))
      (fun c => glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
        (glueR (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs) c))
      fun c => glueR (componentValue (builtModel hA) (b + a))
        (closedValue (builtModel hA) hs) c :=
  (exists_joinPara_cylinders hA a b hs).2.2.2.2

/-- **A handle inserted moves the necks one place on.** -/
theorem tracks_genusPara_neck (j : Fin (a + 1)) :
    Tracks ((builtModel hA).paragraph (genusPara a hs))
      (fun w => glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) hs)
        (componentNeckLoop J a j w))
      fun w => glueL (componentValue (builtModel hA) (a + 1)) (closedValue (builtModel hA) hs)
        (componentNeckLoop J (a + 1) j.succ w) :=
  ((tracks_genus_of_row (handlesValue J a)
    (closedValue (builtModel hA) hs) (P := componentValue (builtModel hA) a)
    (P' := componentValue (builtModel hA) (a + 1)) rfl rfl
    (y := (builtModel hA).paragraph (genusPara a hs))
    (y' := (builtModel hA).paragraph (lowerPara a hs))
    (heq_of_eq (dataValue_genusPara J.data a hs).1)
    (heq_of_eq (dataValue_genusPara J.data a hs).2) HEq.rfl HEq.rfl).2.1.comp
      (Y := circle.carrier) (g := rowNeck J a j) (continuous_rowNeck a j)).congr
        (fun _ => rfl) fun _ => rfl

end BordismPresentation.StandardPiece
