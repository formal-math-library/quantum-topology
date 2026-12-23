/-
The planar arc diagrams act on embedded cobordisms modulo the local relations.
-/
import Canon.BarNatan.PlanarAlgebra.DiskOperation
import Canon.Lemmas.BarNatan.DiskCob3.DrawingPlacing
import Canon.Lemmas.BarNatan.DiskCob3.PictureUnit
import Canon.Lemmas.BarNatan.MultiLiftLaws

/-!
# Planar arc diagrams act on the categories `Cob³/l`

Drawings of a planar arc diagram act on the categories `Cob³/l` of embedded cobordisms.  Here it is
shown that two drawings of one diagram have isomorphic actions, and that these actions make formal
complexes of embedded cobordisms a planar algebra.

## Main results

* `BarNatan.PlanarArcDiagram.Drawing.nonempty_coblOp_iso`: the action does not depend on the
  drawing.
* `BarNatan.diskFunctors`: the actions of the planar arc diagrams on the categories `Cob³/l`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace PlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

namespace Drawing

variable {D : PlanarArcDiagram ι ks k} (P P' : D.Drawing)

/-- The action of a drawing on the categories `Cob³/l` is additive in every hole. -/
theorem isSlotAdditive_coblOp : IsSlotAdditive P.coblOp := by
  have h := isSlotAdditive_multiLift
    (fun i => Preadditive.idealRel (DiskCob3.LocalRelation (circlePoints (ks i)))) _
    (ArcPicture.killsRel_act P.isCollared)
  exact h

/-- The action of a drawing on the classes of cobordisms is its action on the cobordisms. -/
def projCompCoblOp : Functor.pi (fun i => DiskCob3l.proj (circlePoints (ks i))) ⋙ P.coblOp ≅
    P.cobOp ⋙ DiskCob3l.proj (circlePoints k) :=
  multiLiftClasses (ArcPicture.killsRel_act P.isCollared)

/-- **Two drawings of a planar arc diagram have isomorphic actions on the categories `Cob³/l`.** -/
theorem nonempty_coblOp_iso : Nonempty (P.coblOp ≅ P'.coblOp) := by
  obtain ⟨α⟩ := P.nonempty_cobOp_iso P'
  exact ⟨multiLiftIso (ArcPicture.killsRel_act P.isCollared) (ArcPicture.killsRel_act P'.isCollared)
    (Functor.isoWhiskerRight α (DiskCob3l.proj (circlePoints k)))⟩

end Drawing

end PlanarArcDiagram

/-- The actions of the planar arc diagrams on the categories `Cob³/l` of embedded cobordisms. -/
def diskFunctors : PlanarFunctors fun k => DiskCob3l (circlePoints k) :=
  let P {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) : D.Drawing :=
    Classical.choice D.nonempty_drawing
  let r (k : ℕ) := Preadditive.idealRel (DiskCob3.LocalRelation (circlePoints k))
  (PlanarFunctors.ofKillsRel (r := r)
    (fun D => (P D).cobOp) (fun D => ArcPicture.killsRel_act (P D).isCollared)
    (fun k D h => by
      obtain ⟨c, hc, hc'⟩ := (P D).exists_isRecord
      exact (P D).isCollared.nonempty_act_iso_eval hc'
        ((congrArg PlanarArcDiagram.toArcDiagram hc).trans h))
    fun {_ _ _} D {_ _} E D' h => h.nonempty_cobOp_iso (P D) (fun i => P (E i)) (P D')
    : PlanarFunctors fun k => Quotient (r k))

namespace PlanarArcDiagram.Drawing

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k} (P : D.Drawing)

/-- The action of a planar arc diagram on formal complexes of embedded cobordisms is that of any of
its drawings. -/
theorem nonempty_complexOperation_iso (Ω : ∀ i, DiskKob (ks i)) :
    Nonempty (complexOperation (diskFunctors.functor D) Ω ≅ P.complexOp Ω) := by
  obtain ⟨α⟩ := (Classical.choice D.nonempty_drawing).nonempty_coblOp_iso P
  exact ⟨complexOperationCongr (diskFunctors.isSlotAdditive D) P.isSlotAdditive_coblOp α Ω⟩

theorem kom_op (Ω : ∀ i, DiskKob (ks i)) :
    diskFunctors.kom.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (P.complexOp Ω) :=
  (diskFunctors.kom_op D Ω).trans (Quotient.sound (P.nonempty_complexOperation_iso Ω))

theorem komH_op (Ω : ∀ i, DiskKob (ks i)) :
    diskFunctors.komH.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨P.complexOp Ω⟩ :=
  (diskFunctors.komH_op D Ω).trans (Quotient.sound ((KomH.nonempty_iso_iff _ _).2
    ((P.nonempty_complexOperation_iso Ω).elim Kom.nonempty_homotopyEquiv_of_iso)))

/-- The action of a drawing respects isomorphism modulo homotopy. -/
theorem nonempty_komH_iso {Ω Ω' : ∀ i, DiskKob (ks i)}
    (h : ∀ i, Nonempty ((⟨Ω i⟩ : DiskKobH (ks i)) ≅ ⟨Ω' i⟩)) :
    Nonempty ((⟨P.complexOp Ω⟩ : DiskKobH k) ≅ ⟨P.complexOp Ω'⟩) :=
  (KomH.nonempty_iso_iff _ _).2 (nonempty_homotopyEquiv_complexOperation P.isSlotAdditive_coblOp
    fun i => Classical.choice ((KomH.nonempty_iso_iff _ _).1 (h i)))

end PlanarArcDiagram.Drawing

end BarNatan
