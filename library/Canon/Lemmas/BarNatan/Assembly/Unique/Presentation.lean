/-
Records that are put together from records up to a relabelling.
-/
import Canon.Lemmas.BarNatan.Assembly.Entry
import Canon.Lemmas.BarNatan.Assembly.Unique.Components

/-!
# Records put together up to a relabelling

A record of an oriented tangle diagram may be the relabelling of a record put together by a planar
arc diagram.  The cobordisms between smoothings of two such records that the planar arc diagram
composes from cobordisms in its holes are described by their components and the weights of these.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Presentation`: a record put together up to a relabelling.
* `BarNatan.OrientedPlanarArcCode.Presentation.surface`: the composed cobordisms.
* `BarNatan.OrientedPlanarArcCode.Presentation.isGlued_surface`: their components.
* `BarNatan.OrientedPlanarArcCode.Presentation.weight_surface`: the weights of these.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The record `X` is put together from the records `V i` in the holes of `D`, up to a
relabelling. -/
structure Presentation (D : OrientedPlanarArcCode ι ss s) (V : ∀ i, OrientedTangleDiagram (ss i))
    (X : OrientedTangleDiagram s) where
  /-- The record put together. -/
  record : OrientedTangleDiagram s
  /-- It is put together from the `V i`. -/
  assembly : D.Assembly V record
  /-- The relabelling. -/
  relabelling : record.Renaming X

namespace Presentation

variable {D : OrientedPlanarArcCode ι ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
  {X Y : OrientedTangleDiagram s} (P : D.Presentation V X) (P' : D.Presentation V' Y)

/-- The crossings. -/
def cross : (Σ i, Fin (V i).numCrossings) ≃ Fin X.numCrossings :=
  P.assembly.cross.trans P.relabelling.cross

/-- The rotations of the darts at the crossings. -/
def turn (x : Σ i, Fin (V i).numCrossings) : Fin 4 := P.relabelling.turn (P.assembly.cross x)

/-- The curves of the diagram. -/
def outer (c : D.Strand) : X.Strand := P.relabelling.strand (P.assembly.outer c)

/-- The curves of the records in the holes. -/
def inner (y : Σ i, (V i).Strand) : X.Strand := P.relabelling.strand (P.assembly.inner y)

theorem isGlued : IsGlued (fun x : Σ i, Fin (ss i).length => Curves.thru (Sum.inr x))
    (fun x => (⟨x.1, Curves.thru (Sum.inl x.2)⟩ : Σ i, (V i).Strand)) P.outer P.inner := by
  refine ⟨fun x => congrArg _ (P.assembly.isGlued.seam x), fun c => ?_, fun f' g' h => ?_⟩
  · obtain ⟨c, rfl⟩ := P.relabelling.bijective.2 c
    exact (P.assembly.isGlued.cover c).imp (fun ⟨x, h⟩ => ⟨x, congrArg _ h⟩)
      fun ⟨x, h⟩ => ⟨x, congrArg _ h⟩
  · obtain ⟨r, r1, r2⟩ := P.assembly.isGlued.desc f' g' h
    let e := Equiv.ofBijective _ P.relabelling.bijective
    exact ⟨fun c => r (e.symm c), fun c => (congrArg r (e.symm_apply_apply _)).trans (r1 c),
      fun c => (congrArg r (e.symm_apply_apply _)).trans (r2 c)⟩

theorem inner_dart (i : ι) (c : Fin (V i).numCrossings) (p : Fin 4) :
    P.inner ⟨i, Curves.thru (Sum.inr ⟨c, p⟩)⟩ =
      Curves.thru (Sum.inr ⟨P.cross ⟨i, c⟩, p + P.turn ⟨i, c⟩⟩) :=
  (congrArg P.relabelling.strand (P.assembly.inner_dart i c p)).trans (P.relabelling.strand_thru _)

theorem start_cross (x) (p : Fin 4) :
    X.start (Sum.inr ⟨P.cross x, p + P.turn x⟩) = (V x.1).start (Sum.inr ⟨x.2, p⟩) :=
  (P.relabelling.start_relabel (Sum.inr ⟨P.assembly.cross x, p⟩)).trans (P.assembly.start_cross x p)

theorem oddOver_cross (x) : X.oddOver (P.cross x) =
    ((V x.1).oddOver x.2 != decide (P.turn x = 1 ∨ P.turn x = 3)) :=
  (P.relabelling.oddOver_cross _).trans (congrArg (· != _) (P.assembly.oddOver_cross x))

variable {a : X.State} {a' : Y.State} {b : ∀ i, (V i).State} {b' : ∀ i, (V' i).State}
  (h : ∀ x, a (P.cross x) = b x.1 x.2) (h' : ∀ x, a' (P'.cross x) = b' x.1 x.2)

/-- The renaming of the loops from the smoothing composed from those of the records in the holes to
the smoothing of the record. -/
noncomputable def stateIso :
    (D.toArcDiagram.smoothing fun i => (V i).smoothing (b i)).Iso (X.smoothing a) :=
  (P.assembly.stateIso (a := fun c => a (P.relabelling.cross c)) h).symm.trans
    (P.relabelling.stateIso fun _ => rfl)

theorem stateIso_outer (c : D.Strand) : (P.stateIso h).curve ((Assembly.partJoint D b).outer c) =
    X.stateCurve a (P.outer c) := by
  rw [stateIso, Smoothing.Iso.curve_trans,
    ← P.assembly.stateIso_outer (a := fun c => a (P.relabelling.cross c)) h,
    Smoothing.Iso.curve_symm_curve, P.relabelling.stateIso_stateCurve]
  rfl

theorem stateIso_inner (i : ι) (c : (V i).Strand) :
    (P.stateIso h).curve ((Assembly.partJoint D b).inner ⟨i, (V i).stateCurve (b i) c⟩) =
      X.stateCurve a (P.inner ⟨i, c⟩) := by
  rw [stateIso, Smoothing.Iso.curve_trans,
    ← P.assembly.stateIso_inner (a := fun c => a (P.relabelling.cross c)) h,
    Smoothing.Iso.curve_symm_curve, P.relabelling.stateIso_stateCurve]
  rfl

variable (C : ∀ i, Cobordism ((V i).smoothing (b i)) ((V' i).smoothing (b' i)))

/-- The cobordism between smoothings of two records that `D` composes from cobordisms between the
smoothings of the records in its holes. -/
noncomputable def surface : Cobordism (X.smoothing a) (Y.smoothing a') :=
  (D.toArcDiagram.map C).transport (P.stateIso h) (P'.stateIso h')

/-- The component of the composed cobordism that contains a component of a cobordism in a hole. -/
noncomputable def holeComponent (y : Σ i, (C i).Component) : (P.surface P' h h' C).Component :=
  (D.toArcDiagram.map C).renamedComponent (P.stateIso h) (P'.stateIso h')
    (D.toArcDiagram.holeComponent C y)

theorem high_outer (c : D.Strand) :
    (P.surface P' h h' C).high (Y.stateCurve a' (P'.outer c)) =
      (P.surface P' h h' C).low (X.stateCurve a (P.outer c)) := by
  rw [← P'.stateIso_outer h', ← P.stateIso_outer h, surface, Cobordism.low_renamed,
    Cobordism.high_renamed]
  exact congrArg _ (D.toArcDiagram.high_outer C D.toPlanarArcCode.planar c)

theorem low_inner (i : ι) (c : (V i).Strand) :
    (P.surface P' h h' C).low (X.stateCurve a (P.inner ⟨i, c⟩)) =
      P.holeComponent P' h h' C ⟨i, (C i).low ((V i).stateCurve (b i) c)⟩ :=
  (congrArg (P.surface P' h h' C).low (P.stateIso_inner h i c).symm).trans
    ((Cobordism.low_renamed _ _ _ _).trans
      (congrArg _ (D.toArcDiagram.low_inner C D.toPlanarArcCode.planar i _)))

theorem high_inner (i : ι) (c : (V' i).Strand) :
    (P.surface P' h h' C).high (Y.stateCurve a' (P'.inner ⟨i, c⟩)) =
      P.holeComponent P' h h' C ⟨i, (C i).high ((V' i).stateCurve (b' i) c)⟩ :=
  (congrArg (P.surface P' h h' C).high (P'.stateIso_inner h' i c).symm).trans
    ((Cobordism.high_renamed _ _ _ _).trans
      (congrArg _ (D.toArcDiagram.high_inner C D.toPlanarArcCode.planar i _)))

/-- **The components of a composed cobordism** are those of the cobordisms in the holes and of the
curves of the diagram, identified along the seams. -/
theorem isGlued_surface : IsGlued (fun x : Σ i, Fin (ss i).length => Curves.thru (Sum.inr x))
    (fun x => ⟨x.1, Quotient.mk _ (Sum.inl x.2)⟩)
    (fun c => (P.surface P' h h' C).low (X.stateCurve a (P.outer c)))
    (P.holeComponent P' h h' C) := by
  let e := (D.toArcDiagram.map C).renamedComponent (P.stateIso h) (P'.stateIso h')
  have H := D.toArcDiagram.isGlued_map C D.toPlanarArcCode.planar
  have h1 : ∀ c, (P.surface P' h h' C).low (X.stateCurve a (P.outer c)) =
      e ((D.toArcDiagram.map C).low ((Assembly.partJoint D b).outer c)) := fun c =>
    (congrArg (P.surface P' h h' C).low (P.stateIso_outer h c).symm).trans
      (Cobordism.low_renamed _ _ _ _)
  refine ⟨fun x => (h1 _).trans (congrArg e (H.seam x)), fun c => ?_, fun f' g' h => ?_⟩
  · obtain ⟨c, rfl⟩ := e.surjective c
    exact (H.cover c).imp (fun ⟨x, h⟩ => ⟨x, (h1 x).trans (congrArg e h)⟩)
      fun ⟨x, h⟩ => ⟨x, congrArg e h⟩
  · obtain ⟨r, r1, r2⟩ := H.desc f' g' h
    exact ⟨fun c => r (e.symm c), fun c => (congrArg (fun x => r (e.symm x)) (h1 c)).trans
      ((congrArg r (e.symm_apply_apply _)).trans (r1 c)),
      fun c => (congrArg r (e.symm_apply_apply _)).trans (r2 c)⟩

/-- **The weights of the components of a composed cobordism** are the sums of the weights of the
components of the cobordisms in the holes. -/
theorem weight_surface (x : Port (X.smoothing a) (Y.smoothing a')) :
    open Classical in (P.surface P' h h' C).weight x = ∑ i, (C i).weightIn
      (Finset.univ.filter fun p =>
        P.holeComponent P' h h' C ⟨i, Quotient.mk _ p⟩ = Quotient.mk _ x) := by
  classical
  refine (Cobordism.transport_weight _ _ _ x).trans
    ((D.toArcDiagram.weight_map_eq_sum C D.toPlanarArcCode.planar _).trans
      (Finset.sum_congr rfl fun i _ => Cobordism.weightIn_congr _ fun p => ?_))
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← (Cobordism.renamedComponent _ (P.stateIso h) (P'.stateIso h')).injective.eq_iff]
  refine Eq.congr_right ?_
  exact congrArg (Quotient.mk _) (Equiv.apply_symm_apply _ x)

/-- The morphism between smoothings of two records that `D` composes from morphisms between the
smoothings of the records in its holes. -/
noncomputable def entry (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i))) : Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a') :=
  (P.stateIso h).symm.hom ≫ D.toArcDiagram.smoothingHom D.toPlanarArcCode.planar f ≫
    (P'.stateIso h').hom

theorem entry_homMk : P.entry P' h h' (fun i => Cob3l.homMk (C i)) =
    Cob3l.homMk (P.surface P' h h' C) := by
  have h1 := D.toArcDiagram.coblMap_homMk D.toPlanarArcCode.planar C
  refine (congrArg (fun f => (P.stateIso h).symm.hom ≫ f ≫ (P'.stateIso h').hom) h1).trans ?_
  rw [Cob3l.homMk_comp, Cob3l.homMk_comp, Cobordism.comp_ofIso, Cobordism.ofIso_comp,
    Cobordism.transport_transport]
  rfl

end Presentation

end OrientedPlanarArcCode

end BarNatan
