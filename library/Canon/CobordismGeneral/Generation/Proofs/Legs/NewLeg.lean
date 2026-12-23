import Canon.CobordismGeneral.Generation.Proofs.Steps.PointReading
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# The starts of moving cells as the families with a new point

Let the images of a cell with parameters off the boundary have one new point in each member, with
values there the images of the parameters under a map of the parameters which is a weak
equivalence.  Then the slot and the values after the cell are this map, so the cell gives these
families up to weak equivalence as soon as the families are homotopic to the images of their slots
and values.  This is the form in which the new families of a step of births
are compared with the starts of the long boxes.

## Main definitions

* `CobordismGeneral.Generation.slotModel`: slots and parameters as families with a new point.

## Main results

* `CobordismGeneral.Generation.slotModel_slotReading`: reading the models gives back the slots
  and the values of the parameters.
* `CobordismGeneral.Generation.isWeakEquivalence_fromPreimage_slotModel`: the comparison, from a
  homotopy of the families to their models.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Canon
  Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord)
open Local (Index Sub boundary part corep)

variable {n : ℕ} {Q₀ : CriticalData (n + 1) → Prop} {d : Index (n + 1)}
  {E : ((fieldBord (labelType (n + 1))).obj d).Subcomplex}
  (hE : HasOneNewPoint (IsCriticalIn Q₀) E) (hG₀ : Tower.IsPointProperty (IsCriticalIn Q₀))
  {Y : Type} [TopologicalSpace Y] {R : CriticalData (n + 1) → Prop}
  {f : CriticalData (n + 1) → Y} (hf : IsReadable R f) {P : Y → Prop}
  (hP : ∀ z : SymmetricJet (n + 1), R (ofJet z.1) → P (f (ofJet z.1)))
  (hR : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
    (p : (family z).total), z ∈ E.obj L → IsNewPoint (IsCriticalIn Q₀) L z p.1 →
      IsCriticalIn R (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p)
  (φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙
      tensorRight (TopCat.toSSet.obj (TopCat.of {y // P y})) ⟶ fieldBord (labelType (n + 1)))
  (hmem : ∀ {l : SimplexCategoryᵒᵖ} (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)
    (u : (TopCat.toSSet.obj (TopCat.of {y // P y})).obj l), (φ.app d).app l (t.1, u) ∈ E.obj l)
  (ψ : C({y // P y}, {y // P y}))
  (hread : ∀ {l : SimplexCategoryᵒᵖ} (u : (TopCat.toSSet.obj (TopCat.of {y // P y})).obj l)
    (p : (family ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u))).total),
    IsNewPoint (IsCriticalIn Q₀) l
        ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u)) p.1 →
      readAt f ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u) :
          StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p =
        (ψ (((TopCat.of {y // P y}).toSSetObjEquiv l u) p.1.2)).1)

/-- Slots and parameters as the images of the cell. -/
def slotModel :
    Canon.discreteSSet (Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d) ⊗
        TopCat.toSSet.obj (TopCat.of {y // P y}) ⟶ (E : SSet.{0}) :=
  SSet.Subcomplex.lift
    (({ app := fun _ ↦ ↾fun t ↦ t.1
        naturality := fun _ _ _ ↦ rfl } :
        Canon.discreteSSet (Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d) ⟶
          (corep (Index.mk 1 (cubeIndex (n + 1)))).obj d) ▷
            TopCat.toSSet.obj (TopCat.of {y // P y}) ≫ φ.app d)
    (by
      rintro l _ ⟨x, rfl⟩
      exact hmem x.1 x.2)

include hread in
/-- **Reading the models** gives back the slots and the values of the parameters. -/
theorem slotModel_slotReading :
    slotModel φ hmem ≫ slotReading hE hG₀ hf hP hR =
      _ ◁ TopCat.toSSet.map (TopCat.ofHom (X := {y // P y}) (Y := {y // P y}) ψ) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have e := app_eq_map φ (d := d) (L := l) (x.1.1, x.2)
  have hτ := e ▸ hmem x.1 x.2
  obtain ⟨h₁, h₂⟩ := slotReading_map hE hG₀ hf hP hR hτ
    (ψ.comp ((TopCat.of {y // P y}).toSSetObjEquiv l x.2)) (hread x.2)
  have hx : (slotModel φ hmem).app l x = ⟨_, hτ⟩ := Subtype.ext e
  refine Eq.trans (congrArg ((slotReading hE hG₀ hf hP hR).app l) hx)
    (Prod.ext (Subtype.ext h₁) (h₂.trans ?_))
  rfl

include hread in
/-- **The cell gives the families with a new point** up to weak equivalence, when they are
homotopic to the models of their slots and values. -/
theorem isWeakEquivalence_fromPreimage_slotModel
    (hψ : Canon.IsWeakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom (X := {y // P y}) (Y := {y // P y}) ψ)))
    (h : Canon.IsHomotopic (slotReading hE hG₀ hf hP hR ≫ slotModel φ hmem)
      (𝟙 (E : SSet.{0}))) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage E (φ.app d)) := by
  have hid := slotModel_slotReading hE hG₀ hf hP hR φ hmem ψ hread
  have hψ' : Canon.IsWeakEquivalence (slotModel φ hmem ≫ slotReading hE hG₀ hf hP hR) := by
    rw [hid]
    exact hψ.whiskerLeft _
  have hmodel : Canon.IsWeakEquivalence (slotModel φ hmem) := by
    have hr : Canon.IsWeakEquivalence (slotReading hE hG₀ hf hP hR) :=
      Canon.IsWeakEquivalence.of_comp_comp (f := slotReading hE hG₀ hf hP hR)
        (g := slotModel φ hmem) (h := slotReading hE hG₀ hf hP hR)
        ((Canon.IsWeakEquivalence.id _).congr_isHomotopic h.symm) hψ'
    exact (Canon.IsWeakEquivalence.comp_iff_left hr).1 hψ'
  have hoff : ∀ {l : SimplexCategoryᵒᵖ}
      (w : ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙
        tensorRight (TopCat.toSSet.obj (TopCat.of {y // P y}))).obj d).obj l),
      (φ.app d).app l w ∈ E.obj l →
        ¬ (part (boundary 1 (cubeIndex (n + 1)))).Mem (d := d) (l := op ⦋0⦌) w.1 := fun w hw ↦ by
    have e := app_eq_map φ w
    exact slotMap_map (hE.isSiteMarking hG₀) (g := w.1) (e ▸ hw) ▸
      ((slotMap (hE.isSiteMarking hG₀)).app _ ⟨_, e ▸ hw⟩ :
        Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d).2
  let e : (E.preimage (φ.app d) : SSet.{0}) ⟶
      Canon.discreteSSet (Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d) ⊗
        TopCat.toSSet.obj (TopCat.of {y // P y}) :=
    CartesianMonoidalCategory.lift
      { app := fun l ↦ ↾fun w ↦ ⟨w.1.1, hoff w.1 w.2⟩
        naturality := fun _ _ _ ↦ rfl }
      ((E.preimage (φ.app d)).ι ≫ CartesianMonoidalCategory.snd _ _)
  have : IsIso e := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun v w h' ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h' :)
        (congrArg (fun z ↦ z.2) h' :)),
      fun v ↦ ⟨⟨(v.1.1, v.2), hmem v.1 v.2⟩, rfl⟩⟩
  have he : CategoryTheory.Subfunctor.fromPreimage E (φ.app d) = e ≫ slotModel φ hmem :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ rfl
  exact he ▸ (Canon.IsWeakEquivalence.of_isIso e).comp hmodel

end CobordismGeneral.Generation
