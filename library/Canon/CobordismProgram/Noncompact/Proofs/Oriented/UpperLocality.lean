import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OrbitAttach
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RisingPoints
import Canon.CobordismProgram.Noncompact.Proofs.RisingStage
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Locality

/-!
# Surfaces meeting their upper cuts, with structure

Rotations keep the labelled surfaces meeting their upper cuts, and with a point of a principal
bundle these give surfaces with classes meeting theirs.  As surfaces of both kinds are up to a
local map those all whose points rise, and rising is a condition at points, the map out of the
orbits is local.

## Main definitions

* `CobordismProgram.Oriented.upperOrbits P L`: the orbits of the pairs.
* `CobordismProgram.Oriented.upperFieldMap`: their map to the surfaces with classes.

## Main results

* `CobordismProgram.Oriented.isLocal_upperFieldMap`: it is local.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord value)
open CobordismProgram.Noncompact (upperSub risingSub)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] labelledModObj labelledIsModHom

variable {P L : Type} [TopologicalSpace L] [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) L]

/-- Rotations keep the surfaces meeting their upper cuts. -/
theorem isStable_upperSub (d : Local.Index 2) :
    IsStable (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) ((upperSub (labelType 2 L)).set d) :=
  fun _ _ _ h ↦ h

/-- The action on the labelled surfaces meeting their upper cuts. -/
abbrev upperModObj (d : Local.Index 2) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
      ((upperSub (labelType 2 L)).toDiagram.obj d) :=
  (isStable_upperSub d).modObj

attribute [local instance] upperModObj

/-- The maps of these surfaces are equivariant. -/
theorem upperIsModHom (d d' : Local.Index 2) (f : d ⟶ d') :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
      ((upperSub (labelType 2 L)).toDiagram.map f) :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun c g x ↦
    Subtype.ext ((isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _
      ((fieldBord (labelType 2 L)).map f)).1 inferInstance c g x.1)

attribute [local instance] upperIsModHom

variable (P L) in
/-- The orbits of the pairs of a surface meeting its upper cuts and a point. -/
def upperOrbits : Local.Diagram 2 :=
  PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
    (upperSub (labelType 2 L)).toDiagram (extComplex P)

variable (P L) in
/-- The pairing of these surfaces with points into surfaces with classes. -/
def upperPairing (d : Local.Index 2) :
    (upperSub (labelType 2 L)).toDiagram.obj d ⊗ extComplex P ⟶
      (fieldBord (labelledClassType P L)).obj d where
  app c := ↾fun z ↦ classPair (a := c.unop) (stdRestrict z.2) z.1.1
  naturality c c' f := by
    ext z
    exact (congrArg (fun w ↦ classPair (a := c'.unop) w
      (((fieldBord (labelType 2 L)).obj d).map f z.1.1 :
        StructuredFamily (fieldStructure (labelType 2 L)) _ _ _))
      (stdRestrict_map z.2 f.unop)).trans
        (classPair_reindex (stdRestrict z.2) z.1.1 some (fun _ ↦ OrderHom.id) f.unop).symm

variable (P L) in
/-- The pairing is natural in the indices. -/
theorem upperPairing_natural (d d' : Local.Index 2) (f : d ⟶ d') :
    (upperSub (labelType 2 L)).toDiagram.map f ▷ _ ≫ upperPairing P L d' =
      upperPairing P L d ≫ (fieldBord (labelledClassType P L)).map f := by
  ext c z
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  refine congrArg (Quotient.mk _) (Prod.ext (Prod.ext (congrArg (stdRestrict z.2) ?_) rfl) rfl)
  show p.2 = Canon.TopologicalSimplex.map (𝟙 c.unop) (Canon.TopologicalSimplex.map (𝟙 c.unop) p.2)
  simp

variable (P L) in
/-- The pairing does not change when surfaces and points are moved by the same matrices. -/
theorem upperPairing_invariant (d : Local.Index 2) (c : SimplexCategoryᵒᵖ)
    (g : (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)).obj c)
    (x : ((upperSub (labelType 2 L)).toDiagram.obj d).obj c) (u : (extComplex P).obj c) :
    (upperPairing P L d).app c
        (smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ g x,
          smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ g u) =
      (upperPairing P L d).app c (x, u) :=
  classPair_rotateField (a := c.unop) (stdRestrict g) (stdRestrict u) x.1

variable (P L) in
/-- A point turns a surface meeting its upper cuts into one with classes meeting them. -/
def upperFieldMap : upperOrbits P L ⟶ (upperSub (labelledClassType P L)).toDiagram :=
  Local.Sub.lift
    (PairOrbit.desc (upperPairing P L) (upperPairing_natural P L) (upperPairing_invariant P L))
    (upperSub (labelledClassType P L)) fun z ↦ by
      induction z using Quot.ind with
      | _ w => exact w.1.2

/-- The rising surfaces with fields of any kind include locally as the class of the points which
rise into those meeting their upper cuts. -/
theorem exists_isLocal_homOfLE {D : FieldType 2} {A : Local.Sub (fieldBord D)}
    (e : risingSub D = A) : ∃ h : A ≤ upperSub D, Local.IsLocal (Local.Sub.homOfLE h) := by
  subst e
  exact ⟨_, Noncompact.isLocal_homOfLE_risingSub_upperSub D⟩

/-- **Surfaces meeting their upper cuts, with structure.** For a principal bundle over a CW
complex the orbits of the labelled surfaces meeting their upper cuts and the points map locally
to the surfaces with classes meeting theirs. -/
theorem isLocal_upperFieldMap {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {π : C(P, X)}
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 2) ℝ) π) :
    Local.IsLocal (upperFieldMap P L) := by
  let hR := isRotationStable_risingCondition (L := L)
  let hF : Tower.IsPointProperty (frameProperty (risingCondition L)) :=
    isPointProperty_risingPoints _
  have hC : Tower.IsPointProperty (classProperty (P := P) (risingCondition L)) := by
    rw [classProperty_risingCondition]
    exact isPointProperty_risingPoints _
  obtain ⟨hle, hl⟩ := exists_isLocal_homOfLE (A := Tower.pointSub hF)
    (risingSub_eq_pointSub (labelType 2 L))
  have eC : risingSub (labelledClassType P L) = Tower.pointSub hC := by
    rw [risingSub_eq_pointSub]
    simp only [classProperty_risingCondition]
  obtain ⟨hle', hl'⟩ := exists_isLocal_homOfLE eC
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  let t := Local.Sub.homOfLE hle
  have : ∀ d, IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (t.app d) := fun d ↦
    (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2
      fun c g x ↦ rfl
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (𝟙 (extComplex P)) := isModHom_id
  have := isIso_singOrbitMap h
  have : SSet.KanComplex (orbitSSet (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
      (extComplex P)) :=
    HomotopicalAlgebra.isFibrant_of_fibration (singOrbitMap h)
  refine Local.IsLocal.of_square (a := classWholeMap (P := P) hR hF hC)
    (u := PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) t (𝟙 (extComplex P)))
    (v := Local.Sub.homOfLE hle') ?_
    (isLocal_orbits_map (fun c p ↦ smulApp_extSing_injective h c p) t hl) hl'
    (isLocal_classWholeMap hR hF hC h)
  ext d c z
  induction z using Quot.ind with
  | _ w => rfl

end CobordismProgram.Oriented
