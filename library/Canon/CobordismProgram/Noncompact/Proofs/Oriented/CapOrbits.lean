import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapCells
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameTurn
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OrbitAttach
import Canon.Lemmas.CobordismLow.Equivariant.StableSubcomplex
import Canon.Lemmas.HigherCat.FreeEquivariantLift

/-!
# Turning the surfaces with minima and their caps

The orthogonal group acts on the labelled surfaces by turning the frames, the labels fixed, and
keeps the classes without critical points and with minima only.  The cell of caps commutes with
this action, as turning a frame turns the framing of its cap.

## Main definitions

* `CobordismProgram.Oriented.noCriticalModObj`, `minimumModObj`: the actions on the two classes.

## Main results

* `CobordismProgram.Oriented.isModHom_capCells`: the cell of caps is equivariant.
* `CobordismProgram.Oriented.isModHom_lift_caps`: so is its restriction to a stable class.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open HigherBord
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub minimumSub)
open CobordismLow.Local (Index unitIndex Sub boundary part corep)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel

/-- The action on the labelled surfaces of the plane. -/
abbrev turnModObj (d : Index 2) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) ((fieldBord labelType).obj d) :=
  labelledModObj (L := ℝ × ℝ) d

attribute [local instance] turnModObj

/-- The maps of the labelled surfaces commute with turning. -/
theorem turnIsModHom (d d' : Index 2) (f : d ⟶ d') :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) ((fieldBord labelType).map f) :=
  labelledIsModHom (L := ℝ × ℝ) d d' f

attribute [local instance] turnIsModHom

/-- Turning keeps the surfaces without critical points. -/
theorem isStable_noCriticalSub (d : Index 2) :
    IsStable (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (noCriticalSub.set d) :=
  fun _ g _ h ↦ hasCriticalPointsIn_false_rotateField (stdRestrict g) h

/-- Turning keeps the surfaces with minima only. -/
theorem isStable_minimumSub (d : Index 2) :
    IsStable (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (minimumSub.set d) :=
  fun _ g _ h ↦ hasCriticalPointsIn_isMinimum_rotateField (stdRestrict g) h

/-- The action on the surfaces without critical points. -/
abbrev noCriticalModObj (d : Index 2) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (noCriticalSub.toDiagram.obj d) :=
  (isStable_noCriticalSub d).modObj

/-- The action on the surfaces with minima only. -/
abbrev minimumModObj (d : Index 2) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (minimumSub.toDiagram.obj d) :=
  (isStable_minimumSub d).modObj

attribute [local instance] noCriticalModObj minimumModObj paramModObj isModHom_param_map
  isModHom_param_whiskerRight

/-- The maps of the surfaces without critical points commute with turning. -/
theorem noCriticalIsModHom (d d' : Index 2) (f : d ⟶ d') :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (noCriticalSub.toDiagram.map f) :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun c g x ↦
    Subtype.ext ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _
      ((fieldBord labelType).map f)).1 inferInstance c g x.1)

/-- The maps of the surfaces with minima only commute with turning. -/
theorem minimumIsModHom (d d' : Index 2) (f : d ⟶ d') :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (minimumSub.toDiagram.map f) :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun c g x ↦
    Subtype.ext ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _
      ((fieldBord labelType).map f)).1 inferInstance c g x.1)

attribute [local instance] noCriticalIsModHom minimumIsModHom

/-- The cap of a turned simplex of frames is the turned cap. -/
theorem rotateField_capSimplex {L : SimplexCategoryᵒᵖ}
    (g : (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)).obj L) (x : (frameParams 2).obj L) :
    rotateField (L := ℝ × ℝ) (stdRestrict g) (capSimplex x) = capSimplex (turnFrames g x) := by
  refine StructuredFamily.eq_of_value_eq (family_capCells_turn g x).symm fun p hp hp' ↦ ?_
  refine Eq.trans ?_ (value_capCells_turn g x p hp' hp).symm
  refine Prod.ext rfl ?_
  show (value (capSimplex x) ⟨p, hp⟩).2 = 0
  obtain ⟨w, hw, he⟩ := (mem_total_capLabelled (linearIndependent_stdFrames x)
    (stdFrames_eq_zero x) p).1 hp
  exact congrArg Prod.snd (value_capLabelled (linearIndependent_stdFrames x)
    (stdFrames_eq_zero x) ⟨p, hp⟩ hw he)

/-- **The cell of caps is equivariant.** -/
theorem isModHom_capCells :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) capCells :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun _ g x ↦
    (rotateField_capSimplex g x).symm

/-- The map of the cell of caps commutes with turning at every index. -/
theorem isModHom_cellMap_capCells (d : Index 2) :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
      ((Local.cellMap (d := Index.mk 1 unitIndex) capCells).app d) :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun c g z ↦
    (congrArg (fun y ↦ ((fieldBord labelType).map z.1).app c y)
      ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).1
        isModHom_capCells c g z.2)).trans
      ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _
        ((fieldBord labelType).map z.1)).1 (turnIsModHom _ _ z.1) c g (capCells.app c z.2))

attribute [local instance] isModHom_cellMap_capCells

/-- The cell of caps into the surfaces with minima only commutes with turning. -/
theorem isModHom_lift_caps (W : Sub (fieldBord labelType))
    [∀ d, ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (W.toDiagram.obj d)]
    (hW : ∀ d c g (x : (W.toDiagram.obj d).obj c),
      (smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (W.toDiagram.obj d) g x).1 =
        smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) ((fieldBord labelType).obj d) g x.1)
    {A : Local.Diagram 2} (t : A ⟶ corep (Index.mk 1 unitIndex))
    (h : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((A ⋙ tensorRight (frameParams 2)).obj d).obj l),
      W.Mem (((Functor.whiskerRight t (tensorRight (frameParams 2)) ≫
        Local.cellMap capCells).app d).app l z)) (d : Index 2) :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
      ((Sub.lift (Functor.whiskerRight t (tensorRight (frameParams 2)) ≫
        Local.cellMap capCells) W h).app d) :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun c g z ↦ by
    refine Subtype.ext ?_
    rw [hW]
    exact (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _
      ((Local.cellMap capCells).app d)).1 inferInstance c g
        ((t.app d).app c z.1, z.2)

end CobordismProgram.Oriented
