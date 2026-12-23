import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading

/-!
# When readings at new points are weak equivalences

The reading of families with one new point in each member is a weak equivalence as soon as a
family over the values reads as given and, after a weak equivalence onto the families read, every
family deforms to the family of its values.  So the two hypotheses of
`IsCentredStep.exists_attached_of_reading` follow from a model over the space of values.

## Main results

* `CobordismGeneral.Generation.IsCentredStep.comp_reading`: families with given values.
* `CobordismGeneral.Generation.IsCentredStep.isWeakEquivalence_reading_of_model`: the criterion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord value)
open Local (Index Sub boundary part corep)

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] {R : CriticalData (n + 1) → Prop}
  {f : CriticalData (n + 1) → Y} {Q₀ : CriticalData (n + 1) → Prop}
  {hG₀ : Tower.IsPointProperty (IsCriticalIn Q₀)}
  {W : Sub (fieldBord (labelType (n + 1)))}

namespace IsCentredStep

variable (h : IsCentredStep hG₀ W) (hf : IsReadable R f)
  (hR : ∀ {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (p : (family z).total),
      W.Mem z → IsNewPoint (IsCriticalIn Q₀) L z p.1 →
        IsCriticalIn R (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p)
  {P : Y → Prop} (hP : ∀ z : SymmetricJet (n + 1), R (ofJet z.1) → P (f (ofJet z.1)))
  {d : Index (n + 1)}

/-- **Families with given values.** New families whose values at their new points are given read
as those values. -/
theorem comp_reading {S : SSet.{0}}
    (j : S ⟶ (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}))
    (V : DimensionOne.SimplexReading S {y // P y})
    (hj : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L) (p : (family (j.app L u).1).total),
      IsNewPoint (IsCriticalIn Q₀) L (j.app L u).1 p.1 →
        readAt f ((j.app L u).1 :
          StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p = (V.read u p.1.2).1) :
    j ≫ h.reading hf hR hP d = Sites.readingMap V := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
  refine congrArg ((TopCat.of {y // P y}).toSSetObjEquiv L).symm
    (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  obtain ⟨hnew, hs⟩ := (h.hasOneNewPoint d).newSection_spec (j.app L u) s
  change readAt f _ ((h.hasOneNewPoint d).newSection (j.app L u) s) = (V.read u s).1
  exact (hj L u _ hnew).trans (congrArg (fun t ↦ (V.read u t).1) hs)

/-- Families over the values which read as these values are right inverse to the reading. -/
theorem comp_reading_eq_id
    (g : TopCat.toSSet.obj (TopCat.of {y // P y}) ⟶
      (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}))
    (hg : ∀ (L : SimplexCategoryᵒᵖ) (u : (TopCat.toSSet.obj (TopCat.of {y // P y})).obj L)
      (p : (family (g.app L u).1).total), IsNewPoint (IsCriticalIn Q₀) L (g.app L u).1 p.1 →
        readAt f ((g.app L u).1 :
          StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p =
            ((Sites.singReading {y // P y}).read u p.1.2).1) :
    g ≫ h.reading hf hR hP d = 𝟙 _ :=
  (h.comp_reading hf hR hP g (Sites.singReading _) hg).trans (Sites.readingMap_singReading _)

/-- **The reading is a weak equivalence** when families over the values read as these values and,
after a weak equivalence, the families read deform to those of their values. -/
theorem isWeakEquivalence_reading_of_model {X M : SSet.{0}}
    (i : X ⟶ (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}))
    (g : TopCat.toSSet.obj (TopCat.of {y // P y}) ⟶ X)
    (hg : ∀ (L : SimplexCategoryᵒᵖ) (u : (TopCat.toSSet.obj (TopCat.of {y // P y})).obj L)
      (p : (family (i.app L (g.app L u)).1).total),
        IsNewPoint (IsCriticalIn Q₀) L (i.app L (g.app L u)).1 p.1 →
          readAt f ((i.app L (g.app L u)).1 :
            StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p =
              ((Sites.singReading {y // P y}).read u p.1.2).1)
    {π : M ⟶ X} (hπ : Canon.IsWeakEquivalence π)
    (hdef : Canon.IsHomotopic (π ≫ (i ≫ h.reading hf hR hP d) ≫ g) π) :
    Canon.IsWeakEquivalence (i ≫ h.reading hf hR hP d) := by
  have hid : g ≫ i ≫ h.reading hf hR hP d = 𝟙 _ := by
    rw [← Category.assoc]
    exact h.comp_reading_eq_id hf hR hP (g ≫ i) hg
  have h₁ : Canon.IsWeakEquivalence (π ≫ (i ≫ h.reading hf hR hP d) ≫ g) :=
    hπ.congr_isHomotopic hdef.symm
  exact Canon.IsWeakEquivalence.of_comp_comp ((Canon.IsWeakEquivalence.comp_iff_right hπ).1 h₁)
    (hid ▸ Canon.IsWeakEquivalence.id _)

end IsCentredStep

end CobordismGeneral.Generation
