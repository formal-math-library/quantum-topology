import Canon.HigherFusion.Ribbon.Proofs.EndComparison
import Canon.HigherFusion.Ribbon.Proofs.FramedLabels

/-!
# Framed tangles as tangles labelled by paths of frames

A framed tangle with any intervals is a tangle labelled by paths of frames with a simplex of
rotations at which all its labels end.  So transformations into a Segal space of Kan complexes
with contractible zeroth level do not see the framings of tangles.

## Main definitions

* `HigherFusion.FramedLabelled.framesLabel`: the labels of a framed tangle.
* `HigherFusion.framedToFrames`: the reading, an isomorphism.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_framedToLabelled`
* `HigherFusion.isWeakEquivalence_precomp_framedToOriented`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle Set
open TangleGeneral.Labels

open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- The point of space under a point of the fibres. -/
def fibreSpacePoint (q : TangleSpace 2 1 × ExtSimplex l) : SpacePoint l :=
  (fun j => q.1 (Sum.inr j), q.2)

/-- The point of the family over the point of space. -/
theorem totalPoint_eq (q : TangleSpace 2 1 × ExtSimplex l) :
    totalPoint q = (0, fibreSpacePoint q) :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- The point of space depends continuously on the point. -/
theorem continuous_fibreSpacePoint : Continuous (fibreSpacePoint (l := l)) := by
  unfold fibreSpacePoint
  fun_prop

namespace FramedLabelled

variable (a : FramedLabelled k l)

/-- The point of space under a point of the tangle is on the curves. -/
theorem fibreSpacePoint_mem (q : points a.tangle.M) :
    fibreSpacePoint q.1 ∈ curvesOf a.tangle := by
  show ((0, fibreSpacePoint q.1) : Total 0 3 l) ∈ a.tangle.M
  rw [← totalPoint_eq]
  exact q.2

/-- The path of frames at a point of the tangle. -/
def pathAt : C(points a.tangle.M, C(I, Matrix (Fin 3) (Fin 3) ℝ)) :=
  ContinuousMap.curry ⟨fun w => a.frame (fibreSpacePoint w.1.1) w.2,
    a.isFrame.continuousOn.comp_continuous
      (((continuous_fibreSpacePoint.comp continuous_subtype_val).comp continuous_fst).prodMk
        continuous_snd) fun w => ⟨a.fibreSpacePoint_mem w.1, trivial⟩⟩

/-- The paths of frames at the points, as labels. -/
def framesPoint : C(points a.tangle.M, FrameTrack) where
  toFun q := ⟨(a.pathAt q, a.rot q.1.2), a.isFrame.det_pos _ (a.fibreSpacePoint_mem q),
    a.isFrame.frame_one _ (a.fibreSpacePoint_mem q)⟩
  continuous_toFun := (a.pathAt.continuous.prodMk (a.rot.continuous.comp
    (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The frame at the start of a path is the label. -/
theorem startFrame_framesPoint (q : points a.tangle.M) :
    startFrame (a.framesPoint q) = a.tangle.label q := by
  refine Subtype.ext ((val_frameOfPair_topRows ((a.framesPoint q).1.1 0)
    ((a.framesPoint q).2.1 0).ne').trans ?_)
  have hx := a.fibreSpacePoint_mem q
  rw [show (a.framesPoint q).1.1 0 = a.frame (fibreSpacePoint q.1) 0 from rfl,
    a.isFrame.rows _ hx, normalAt_of_mem _ hx, frameOfNormal_normalOfFrame]
  refine congrArg Subtype.val (a.tangle.label_congr ?_)
  show fibrePoint ((0, fibreSpacePoint q.1) : Total 0 3 l) = q.1
  rw [← totalPoint_eq, fibrePoint_totalPoint]

/-- **The tangle labelled by its paths of frames.** -/
def framesLabel : LabelledSimplex (r := 0) (e := 2) (n := 1) framePlane k l where
  toPBordSimplex := a.tangle.toPBordSimplex
  isSubmanifold := a.tangle.isSubmanifold
  label := a.framesPoint
  toSubmodule_label q := by
    rw [← normalPlane_startFrame, a.startFrame_framesPoint q]
    exact a.tangle.toSubmodule_label q

/-- All these labels end at the rotations. -/
theorem hasEnds_framesLabel : HasEnds frameRot a.framesLabel a.rot :=
  fun _ => rfl

/-- The frames of the labels are the tangle. -/
theorem move_framesLabel :
    a.framesLabel.move (a' := normalPlane 2 1) (startFrame.comp .snd)
      (fun _ => normalPlane_startFrame) (.const _ 0) = a.tangle :=
  LabelledSimplex.ext_label rfl fun q hq _ => a.startFrame_framesPoint ⟨q, hq⟩

/-- A framed tangle is determined by its labels and rotations. -/
theorem framesLabel_injective {a b : FramedLabelled k l} (h : a.framesLabel = b.framesLabel)
    (h' : a.rot = b.rot) : a = b := by
  have ht : a.tangle = b.tangle := by rw [← a.move_framesLabel, h, b.move_framesLabel]
  refine FramedLabelled.ext' ht h' (funext fun x => funext fun t => ?_)
  by_cases hx : x ∈ curvesOf a.tangle
  · have key : ∀ {c d : LabelledSimplex (r := 0) (e := 2) (n := 1) framePlane k l}, c = d →
        ∀ (q : TangleSpace 2 1 × ExtSimplex l) hc hd, c.label ⟨q, hc⟩ = d.label ⟨q, hd⟩ := by
      rintro c d rfl q _ _
      rfl
    exact congrArg (fun z : FrameTrack => z.1.1 t)
      (key h (fibrePoint ((0, x) : Total 0 3 l)) hx (show x ∈ curvesOf b.tangle from ht ▸ hx))
  · rw [a.isFrame.eq_zero x hx t, b.isFrame.eq_zero x (ht ▸ hx) t]

end FramedLabelled

/-- A labelled tangle with paths of frames is that of a framed tangle. -/
theorem exists_framesLabel_eq (τ : LabelledSimplex (r := 0) (e := 2) (n := 1) framePlane k l)
    (γ : C(ExtSimplex l, Matrix.rotationGroup 3)) (h : HasEnds frameRot τ γ) :
    ∃ a : FramedLabelled k l, a.framesLabel = τ ∧ a.rot = γ := by
  classical
  let ρ := τ.move (a' := normalPlane 2 1) (startFrame.comp .snd)
    (fun _ => normalPlane_startFrame) (.const _ 0)
  let G : SpacePoint l → I → Matrix (Fin 3) (Fin 3) ℝ := fun x t =>
    if hx : x ∈ curvesOf ρ then (τ.label ⟨fibrePoint (0, x), hx⟩).1.1 t else 0
  have hG : ∀ x (hx : x ∈ curvesOf ρ) t, G x t = (τ.label ⟨fibrePoint (0, x), hx⟩).1.1 t :=
    fun x hx t => dif_pos hx
  have hF : IsFrameOn (curvesOf ρ) γ G (normalAt ρ) := by
    refine ⟨fun x hx t => dif_neg hx, ?_, fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      let inc : ↥(curvesOf ρ ×ˢ (univ : Set I)) → points τ.M × I := fun z =>
        (⟨fibrePoint (0, z.1.1), z.2.1⟩, z.1.2)
      have hinc : Continuous inc :=
        ((continuous_fibrePoint.comp (continuous_const.prodMk
          (continuous_fst.comp continuous_subtype_val))).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val)
      refine ((continuous_eval.comp (((continuous_fst.comp continuous_subtype_val).comp
        (τ.label.continuous.comp continuous_fst)).prodMk continuous_snd)).comp hinc).congr
          fun z => ?_
      exact (hG z.1.1 z.2.1 z.1.2).symm
    · rw [hG x hx t]
      exact (τ.label _).2.1 t
    · rw [hG x hx 1]
      exact (τ.label _).2.2.trans (congrArg rotationMatrix (h _))
    · rw [normalAt_of_mem ρ hx, hG x hx 0]
      refine (normalOfFrame_frameOfNormal _).symm.trans ?_
      exact congrArg normalOfFrame (val_frameOfPair_topRows _
        ((τ.label ⟨fibrePoint (0, x), hx⟩).2.1 0).ne').symm
  refine ⟨⟨ρ, γ, G, hF⟩, LabelledSimplex.ext_label rfl fun q hq hq' => ?_, rfl⟩
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (h ⟨q, hq'⟩).symm)
  change G (fibreSpacePoint q) t = _
  have hx : fibreSpacePoint q ∈ curvesOf ρ := by
    show ((0, fibreSpacePoint q) : Total 0 3 l) ∈ τ.M
    rw [← totalPoint_eq]
    exact hq'
  rw [hG _ hx t]
  refine congrArg (fun z : FrameTrack => z.1.1 t) (τ.label_congr ?_)
  show fibrePoint ((0, fibreSpacePoint q) : Total 0 3 l) = q
  rw [← totalPoint_eq, fibrePoint_totalPoint]

/-- Pulling back commutes with reading the paths as labels. -/
theorem framesLabel_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (a : FramedLabelled k l) :
    (a.spatial f).framesLabel = a.framesLabel.spatial f :=
  LabelledSimplex.ext_label rfl fun _ _ _ => rfl

/-- Selecting intervals commutes with reading the paths as labels. -/
theorem framesLabel_reindex {k' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (a : FramedLabelled k l) : (a.reindex g).framesLabel = a.framesLabel.reindex g := by
  refine LabelledSimplex.ext_label rfl fun q hq hq' => Subtype.ext (Prod.ext ?_ rfl)
  refine ContinuousMap.ext fun t => ?_
  change (curvesOf (a.tangle.reindex g)).indicator a.frame (fibreSpacePoint q) t = _
  rw [indicator_of_mem (show fibreSpacePoint q ∈ curvesOf (a.tangle.reindex g) from
    (a.reindex g).fibreSpacePoint_mem ⟨q, hq⟩)]
  rfl

/-- **Framed tangles read as tangles labelled by paths of frames.** -/
def framedToFrames : FramedTang ⟶ (endLabelled framePlane frameRot).toDiagram where
  app d :=
    { app := fun L => TypeCat.ofHom fun a : FramedLabelled (fun i => (d.unop i).len) L.unop.len =>
        ⟨(a.framesLabel, a.rot), a.hasEnds_framesLabel⟩
      naturality := fun L L' f => ConcreteCategory.hom_ext _ _ fun a =>
        Subtype.ext (Prod.ext (framesLabel_spatial f.unop.toOrderHom a) rfl) }
  naturality d d' g := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun a => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact framesLabel_reindex (fun i => (g.unop i).toOrderHom)
        (a : FramedLabelled (fun i => (d.unop i).len) L.unop.len)
    · rfl

/-- The reading keeps the tangle. -/
theorem framedToFrames_map_startFrame :
    framedToFrames ≫ endLabelledFst framePlane frameRot ≫
      Labelled.map (a' := normalPlane 2 1) startFrame normalPlane_startFrame =
        framedToLabelled :=
  NatTrans.ext <| funext fun d => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun a =>
    (a : FramedLabelled (fun i => (d.unop i).len) L.unop.len).move_framesLabel

/-- The reading is bijective on simplices. -/
theorem isWeakEquivalence_framedToFrames (d : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (framedToFrames.app d) := by
  have : ∀ L, IsIso ((framedToFrames.app d).app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun (a b : FramedLabelled (fun i => (d.unop i).len) L.unop.len) h =>
      FramedLabelled.framesLabel_injective (congrArg (fun z => z.1.1) h :)
        (congrArg (fun z => z.1.2) h :), fun z => by
        obtain ⟨a, ha, ha'⟩ := exists_framesLabel_eq
          (z.1.1 : LabelledSimplex (r := 0) (e := 2) (n := 1) framePlane
            (fun i => (d.unop i).len) L.unop.len)
          (z.1.2 : C(ExtSimplex L.unop.len, Matrix.rotationGroup 3)) z.2
        exact ⟨a, Subtype.ext (Prod.ext ha ha')⟩⟩
  have := NatIso.isIso_of_isIso_app (framedToFrames.app d)
  exact isWeakEquivalence_of_isIso _

variable {C : NUpleSimplicialSpace.{0} 3}

/-- **Transformations into a Segal space of Kan complexes with contractible zeroth level do not
see the framings of oriented tangles.** -/
theorem isWeakEquivalence_precomp_framedToOriented (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hS : IsNUpleSegal C)
    (h₀ : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (C.obj (op (zeroIndex 3))))) :
    IsWeakEquivalence
      (coherentNat.precomp (framedToLabelled ≫ orientedTangIso.inv) C) := by
  rw [← framedToFrames_map_startFrame, Category.assoc, Category.assoc,
    show endLabelledFst framePlane frameRot ≫ Labelled.map (a' := normalPlane 2 1) startFrame
      normalPlane_startFrame ≫ orientedTangIso.inv = framesForget from rfl,
    coherentNat.precomp_comp]
  exact (isWeakEquivalence_precomp_framesForget hK hS h₀).comp
    (Bridge.isWeakEquivalence_precomp isWeakEquivalence_framedToFrames hK)

/-- The same with tangles labelled by frames. -/
theorem isWeakEquivalence_precomp_framedToLabelled (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hS : IsNUpleSegal C)
    (h₀ : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (C.obj (op (zeroIndex 3))))) :
    IsWeakEquivalence (coherentNat.precomp framedToLabelled C) := by
  have h := isWeakEquivalence_precomp_framedToOriented hK hS h₀
  rw [coherentNat.precomp_comp] at h
  exact IsWeakEquivalence.of_comp_left (Bridge.isWeakEquivalence_precomp
    (fun d => isWeakEquivalence_of_isIso (orientedTangIso.inv.app d)) hK) h

end HigherFusion

end
