import Canon.CobordismGeneral.Generation.Proofs.Star.NewPoints
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached
import Canon.CobordismGeneral.Generation.Proofs.Legs.NewLeg

/-!
# Reading the pairs of a step of births

The families of pairs at an index are stars which are in the middle of the step of index `p + 1`
and not in the class before.  Each member has one Morse point of the upper index, so they have a
slot and read the framing there, and the starts of moving cells give them up to weak equivalence
when the rows at their Morse points are the images of the parameters under a weak equivalence and
they are homotopic to the cells of their slots and framings.

## Main definitions

* `CobordismGeneral.Generation.IsPairFamilies p Q E`: families of pairs.
* `CobordismGeneral.Generation.IsPairFamilies.pairReading`: their slots and framings.

## Main results

* `CobordismGeneral.Generation.IsPairFamilies.hasOneNewPoint`,
  `IsPairFamilies.isCriticalIn_isMorse`: the new point of a member.
* `CobordismGeneral.Generation.IsPairFamilies.isWeakEquivalence_fromPreimage`: the comparison.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord)
open Local (Index Sub boundary part corep)

variable {j : ℕ} (p : Fin (j + 2)) (Q : CriticalData (j + 2) → Prop) {d : Index (j + 2)}

/-- Families of pairs: stars of axis `p` in the middle of the step of index `p + 1` and not in the
class before. -/
structure IsPairFamilies (E : ((fieldBord (labelType (j + 2))).obj d).Subcomplex) : Prop where
  /-- They are stars. -/
  nonempty_chart : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord (labelType (j + 2))).obj d).obj L},
    z ∈ E.obj L →
      Nonempty (BirthChart p Q (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _))
  /-- Their data are those of the middle of the step. -/
  mem_middle : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord (labelType (j + 2))).obj d).obj L},
    z ∈ E.obj L → (criticalSub fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)).Mem z
  /-- They are not in the class before. -/
  not_mem_old : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord (labelType (j + 2))).obj d).obj L},
    z ∈ E.obj L → ¬ (filtration (j + 1) ((p : ℕ) + 1)).Mem z

variable {p Q} {E : ((fieldBord (labelType (j + 2))).obj d).Subcomplex}

namespace IsPairFamilies

variable (h : IsPairFamilies p Q E)
include h

/-- **Each member has one new point.** -/
theorem hasOneNewPoint :
    HasOneNewPoint (IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1))) E := by
  intro L z hz
  obtain ⟨C⟩ := h.nonempty_chart hz
  obtain ⟨x₀, hx₀⟩ : ∃ x : (family z).total,
      ¬ IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1))
        (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x := by
    by_contra! hall
    exact h.not_mem_old hz hall
  exact C.exists_newPoint_section (h.mem_middle hz) hx₀

/-- The data at the new point are those of a Morse point of the upper index. -/
theorem isCriticalIn_isMorse {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (j + 2))).obj d).obj L} (x : (family z).total) (hz : z ∈ E.obj L)
    (hx : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1))) L z x.1) :
    IsCriticalIn (fun J ↦ J.IsMorse ((p : ℕ) + 1))
      (z : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x :=
  isCriticalIn_isMorse_of_isNewPoint (W := criticalSub fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1))
    le_rfl x (h.mem_middle hz) hx

omit h in
/-- Not being old is a condition on points. -/
theorem isPointProperty_old :
    Tower.IsPointProperty
      (IsCriticalIn (CriticalData.IsInFiltration (n := j + 2) ((p : ℕ) + 1))) :=
  isPointProperty_isCriticalIn (isOpenCondition_isInFiltration _)

/-- **The slot and the framing at the new points.** -/
abbrev pairReading :
    (E : SSet.{0}) ⟶ Canon.discreteSSet (Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d) ⊗
      framingSimplices ((p : ℕ) + 1) (j + 2) :=
  slotReading h.hasOneNewPoint isPointProperty_old (isReadable_framingRows _)
    linearIndependent_framingRows_ofJet fun x hz hx ↦ h.isCriticalIn_isMorse x hz hx

variable
  (φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices ((p : ℕ) + 1) (j + 2)) ⟶ fieldBord (labelType (j + 2)))
  (hmem : ∀ {l : SimplexCategoryᵒᵖ} (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d)
    (u : (framingSimplices ((p : ℕ) + 1) (j + 2)).obj l), (φ.app d).app l (t.1, u) ∈ E.obj l)
  (ψ : C(FramingSpace ((p : ℕ) + 1) (j + 2), FramingSpace ((p : ℕ) + 1) (j + 2)))
  (hread : ∀ {l : SimplexCategoryᵒᵖ} (u : (framingSimplices ((p : ℕ) + 1) (j + 2)).obj l)
    (x : (family ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u))).total),
    IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1))) l
        ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)) x.1 →
      readAt (fun J ↦ J.framingRows ((p : ℕ) + 1))
          ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u) :
            StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) x =
        (ψ (((TopCat.of (FramingSpace ((p : ℕ) + 1) (j + 2))).toSSetObjEquiv l u) x.1.2)).1)

include hread in
/-- **The starts of the cells give the pairs** up to weak equivalence, when the pairs are
homotopic to the cells of their slots and framings. -/
theorem isWeakEquivalence_fromPreimage
    (hψ : Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (X := FramingSpace ((p : ℕ) + 1) (j + 2)) (Y := FramingSpace ((p : ℕ) + 1) (j + 2)) ψ)))
    (hhom : Canon.IsHomotopic (h.pairReading ≫ slotModel φ hmem) (𝟙 (E : SSet.{0}))) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage E (φ.app d)) :=
  isWeakEquivalence_fromPreimage_slotModel h.hasOneNewPoint isPointProperty_old
    (isReadable_framingRows _) linearIndependent_framingRows_ofJet
    (fun x hz hx ↦ h.isCriticalIn_isMorse x hz hx) φ hmem ψ hread hψ hhom

end IsPairFamilies

end CobordismGeneral.Generation
