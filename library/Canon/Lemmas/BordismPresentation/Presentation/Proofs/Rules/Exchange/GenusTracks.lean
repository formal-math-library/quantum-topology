/-
What the cells of a handle inserted or removed track.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HandleInsert
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Tracks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Genus

/-!
# Tracks of a handle inserted

In the model of an input of the circle the standard cell which inserts a handle tracks the handles
of the first component by the handles one place further and the other components by themselves.

## Main results

* `BordismPresentation.StandardPiece.tracks_genusPara`: the first component.
* `BordismPresentation.StandardPiece.tracks_genusPara_rest`: the others.
-/

open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

variable {J : BuildInput}

/-- The whiskered cell with its isomorphisms tracks the row and the rest, and reversed it is the
whiskered reversed cell with the inverse isomorphisms. -/
theorem tracks_genus_of_row (T : BordismB circle circle)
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
    {u : T.carrier → P.carrier} {u' : T.carrier → P'.carrier}
    (hu : HEq u (fun z => glueR J.unit (glue T (BordismB.reverse J.unit))
      (glueL T (BordismB.reverse J.unit) z)))
    (hu' : HEq u' (fun z => glueR J.unit (glue (glue (handleBordism J) T) (BordismB.reverse J.unit))
      (glueL (glue (handleBordism J) T) (BordismB.reverse J.unit)
        (glueR (handleBordism J) T z)))) :
    classTimeReverse y = y' ∧
      Tracks y (fun z => glueL P C (u z)) (fun z => glueL P' C (u' z)) ∧
      Tracks y (fun c => glueR P C c) fun c => glueR P' C c := by
  subst hP hP'
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hy'
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hu'
  obtain ⟨p, q, hp, hq, -, -, hT, hC⟩ := exists_genusCylinders (J := J) T C
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := J.unit
  let L : BordismB circle (ClosedOrientedManifold.empty 1) :=
    glue (glue T (BordismB.reverse J.unit)) C
  have hg := isGluing_glueL_glueR (glue T (BordismB.reverse J.unit)) C
  let y₀ := Class.hglue (Class.hglue (Class.id U) (classTimeReverse J.epsilon)) (Class.id L)
  have e : Class.vcomp (genusSource (D := J.data) T C).hom
      (Class.vcomp y₀ (genusTarget (D := J.data) T C).hom) =
      Class.vcomp (Class.ofDiffeo p) (Class.vcomp y₀ (Class.ofDiffeo q)) :=
    congrArg₂ Class.vcomp hp (congrArg (Class.vcomp _) hq)
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg classTimeReverse e).trans ((classTimeReverse_between p q _).trans ?_)
    refine congrArg₂ Class.vcomp hq.inv_eq.symm (congrArg₂ Class.vcomp ?_ hp.inv_eq.symm)
    exact (classTimeReverse_whiskered U L _).trans
      (congrArg (fun z => Class.hglue (Class.hglue (Class.id U) z) (Class.id L))
        (classTimeReverse_classTimeReverse J.epsilon))
  · refine (congrArg (fun z => Tracks z _ _) e).mpr (Tracks.ofDiffeo_vcomp ?_)
    exact ((((tracks_id (S := L) (f := fun z => glueL _ C (glueL T _ z))
      (hg.continuous_left.comp (isGluing_glueL_glueR T _).continuous_left)).hglue_right
        _).vcomp_ofDiffeo q).congr (fun z => (hT z).1) fun z => (hT z).2.symm)
  · refine (congrArg (fun z => Tracks z _ _) e).mpr (Tracks.ofDiffeo_vcomp ?_)
    exact ((((tracks_id (S := L) (f := fun c => glueR _ C c) hg.continuous_right).hglue_right
        _).vcomp_ofDiffeo q).congr (fun c => (hC c).1) fun c => (hC c).2.symm)

variable (hA : J.data.IsAnomalyFree) (a : ℕ) (hs : List ℕ)

/-- **A handle inserted moves the handles one place on.** -/
theorem tracks_genusPara (i : Fin a) :
    Tracks ((builtModel hA).paragraph (genusPara a hs))
      (fun w => glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) hs)
        (componentHandle J a i w))
      fun w => glueL (componentValue (builtModel hA) (a + 1)) (closedValue (builtModel hA) hs)
        (componentHandle J (a + 1) i.succ w) :=
  ((tracks_genus_of_row (handlesValue J a)
    (closedValue (builtModel hA) hs) (P := componentValue (builtModel hA) a)
    (P' := componentValue (builtModel hA) (a + 1)) rfl rfl
    (y := (builtModel hA).paragraph (genusPara a hs))
    (y' := (builtModel hA).paragraph (lowerPara a hs))
    (heq_of_eq (dataValue_genusPara J.data a hs).1)
    (heq_of_eq (dataValue_genusPara J.data a hs).2) HEq.rfl HEq.rfl).2.1.comp
      (Y := (handleBordism J).carrier) (g := handlesPiece J a i)
      (isInteriorPiece_handlesPiece a i).continuous).congr (fun _ => rfl) fun _ => rfl

/-- **A handle inserted keeps the other components.** -/
theorem tracks_genusPara_rest :
    Tracks ((builtModel hA).paragraph (genusPara a hs))
      (fun c => glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) hs) c)
      fun c => glueR (componentValue (builtModel hA) (a + 1)) (closedValue (builtModel hA) hs) c :=
  (tracks_genus_of_row (row J.data a)
    (closedValue (builtModel hA) hs) (P := componentValue (builtModel hA) a)
    (P' := componentValue (builtModel hA) (a + 1)) rfl rfl
    (y := (builtModel hA).paragraph (genusPara a hs))
    (y' := (builtModel hA).paragraph (lowerPara a hs))
    (heq_of_eq (dataValue_genusPara J.data a hs).1)
    (heq_of_eq (dataValue_genusPara J.data a hs).2) HEq.rfl HEq.rfl).2.2

end BordismPresentation.StandardPiece
