import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.TwoPointParameters

/-!
# The models of the families with two critical points in each member

A slot and a simplex of parameters give a long box at its start, and reading this family gives
them back.  The slot of a family is read off any chart: an interval of the first time goes to one
when it lies right of the fold, one of the last time when it lies above a value at which the fold
does not rise, and these points lie in the part of the label of the slot.

## Main definitions

* `CobordismLow.Sites.PairData.pairModel`: the long boxes as a map from slots and parameters.

## Main results

* `CobordismLow.Sites.pairSlot_spec`: the slot in a chart.
* `CobordismLow.Sites.PairData.pairModel_app`: the family of a slot and parameters.
* `CobordismLow.Sites.PairData.pairModel_pairReading`, `isWeakEquivalence_pairReading_of`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set Canon Canon.Bordism
  HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (unitIndex vertexMap boundary part corep)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismLow.Sites

variable {ε : ℝ} {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}

/-- **The slot in a chart.** At a point where the fold does not rise the point lies in the part of
the label of the slot, and an interval goes to one exactly when it lies after the time. -/
theorem pairSlot_spec (z : (pairPart ε d : SSet.{0}).obj L)
    (C : BirthChart ε (z.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop))
    {x : ℝ} {s : Canon.TopologicalSimplex L.unop.len} (hx : x ∈ C.foldSet s)
    (hd : C.slope (x, s) ≤ 0) :
    let t : Local.Sub.OffPart (part (boundary 1 unitIndex)) d :=
      (slotMap isSiteMarking_pairPart).app L z
    C.foldPoint (x, s) ∈ (family z.1).part (offLabel t) ∧
      (∀ j, vertexMap t.1 0 j = (1 : Fin 2) ↔ x < ((family z.1).intervals 0).lo j s) ∧
      ∀ j, vertexMap t.1 1 j = (1 : Fin 2) ↔
        C.profile (x, s) < ((family z.1).intervals 1).lo j s := by
  intro t
  obtain ⟨hpart, hslot⟩ := (slotAt_eq_iff t z.1 ⟨C.foldPoint (x, s), C.point_mem hx⟩).1
    (slotMap_pairPart_apply z C hx hd).symm
  refine ⟨hpart, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← hslot 0, slot_eq_one_iff]
    simp only [BirthChart.foldPoint, C.point_time, C.point_snd, C.times_eq hx]
    simp
  · rw [← hslot 1, slot_eq_one_iff]
    simp only [BirthChart.foldPoint, C.point_time, C.point_snd, C.times_eq hx]
    simp

/-- A map off the boundary has the colour of its label. -/
theorem colour_offLabel (t : Local.Sub.OffPart (part (boundary 1 unitIndex)) d) :
    colour t.1 = some (offLabel t) := by
  show finSuccEquiv _ (Semiadditive.valuesEquiv _ _ t.1.1 (0 : Fin 1)) = some (offLabel t)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (((notMem_boundary_iff t.1).1 t.2).1 0)
  have e : offLabel t = j := Fin.succ_injective _ ((Fin.succ_pred _ _).trans hj.symm)
  rw [← hj, finSuccEquiv_succ, e]

namespace PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] (A : PairData P ε) (hε : ε = 1 ∨ ε = -1)
  (hA : ∀ p, 0 < orientation ε (A.frame p))

/-- **The models**: slots and singular simplices of parameters as long boxes at their starts. -/
def pairModel :
    Canon.discreteSSet (Local.Sub.OffPart (part (boundary 1 unitIndex)) d) ⊗
        TopCat.toSSet.obj (TopCat.of P) ⟶ (pairPart ε d : SSet.{0}) :=
  SSet.Subcomplex.lift
    ((({ app := fun _ ↦ ↾fun t ↦ t.1
         naturality := fun _ _ _ ↦ rfl } :
        Canon.discreteSSet (Local.Sub.OffPart (part (boundary 1 unitIndex)) d) ⟶
          (corep (Local.Index.mk 1 unitIndex)).obj d) ▷ TopCat.toSSet.obj (TopCat.of P)) ≫
      (start _ ≫ A.bendCylinder (singReading P)).app d)
    (by
      rintro l _ ⟨x, rfl⟩
      exact A.start_mem_pairPart hε hA (singReading P) (x.1.1, x.2)
        fun hb ↦ x.1.2 ((Local.Sub.mem_degree_iff x.1.1 _ _).1 hb))

/-- The family of a slot and parameters: the standard cubic over the long box read along the
slot, with the frames and labels of the parameters and the colour of the label. -/
theorem pairModel_app (t : Local.Sub.OffPart (part (boundary 1 unitIndex)) d)
    (u : (TopCat.toSSet.obj (TopCat.of P)).obj L) :
    (((A.pairModel hε hA).app L (t, u)).1 :
        StructuredFamily (fieldStructure labelType) _ _ L.unop) =
      (BirthData.ofPair A hε
        (isStraightFold_long (P := Canon.TopologicalSimplex L.unop.len) t.1 (vertexMap_ends t))
        (offLabel t) ((singReading P).read u)).family (a := L.unop) (ContinuousMap.id _) :=
  A.start_bendCylinder_family hε (singReading P) (d := d) (L := L) (t.1, u) (colour_offLabel t)
    (vertexMap_ends t)

variable {ρ : C(PositiveValues ε, P)} (hρ : ρ.comp (A.values hA) = ContinuousMap.id P)
include hρ

/-- Reading a model gives back the slot and the parameters. -/
theorem pairModel_pairReading : A.pairModel hε hA ≫ pairReading ρ (d := d) = 𝟙 _ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have hx : ¬ (part (boundary 1 unitIndex)).Mem (d := d) (l := l) x.1.1 :=
    fun hb ↦ x.1.2 ((Local.Sub.mem_degree_iff x.1.1 _ _).1 hb)
  have hm := A.start_mem_pairPart hε hA (singReading P) (d := d) (L := l) (x.1.1, x.2) hx
  obtain ⟨h₁, h₂⟩ := A.pairReading_start hε hA (singReading P) (d := d) (L := l) (x.1.1, x.2) hx ρ
    (singReading P) (fun u ↦ by rw [← ContinuousMap.comp_assoc, hρ, ContinuousMap.id_comp]) hm
  have e : (A.pairModel hε hA).app l x = ⟨_, hm⟩ := Subtype.ext rfl
  refine Eq.trans (congrArg ((pairReading ρ).app l) e) (Prod.ext (Subtype.ext h₁) (h₂.trans ?_))
  rw [readingMap_singReading]
  rfl

/-- Slots and parameters are a weak equivalence when the models of those of the families are
homotopic to the families. -/
theorem isWeakEquivalence_pairReading_of
    (h : Canon.IsHomotopic (pairReading ρ ≫ A.pairModel hε hA) (𝟙 (pairPart ε d : SSet.{0}))) :
    Canon.IsWeakEquivalence (pairReading ρ (d := d) (ε := ε)) :=
  Canon.IsWeakEquivalence.of_comp_comp (f := pairReading ρ (d := d))
    (g := A.pairModel hε hA) (h := pairReading ρ (d := d))
    ((Canon.IsWeakEquivalence.id _).congr_isHomotopic h.symm)
    (by rw [A.pairModel_pairReading hε hA hρ]; exact Canon.IsWeakEquivalence.id _)

end PairData

end CobordismLow.Sites
