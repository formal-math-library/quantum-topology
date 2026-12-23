import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading

/-!
# The slot and the reading of families with one new point in each member

Some subcomplexes of the labelled bordisms at an index are no classes of bordisms, but still have
in each member one point whose data are not old, continuously in the parameter.  Such a point is
a centre, so it has a slot, and a quantity read there gives a map to singular simplices.  Both are
kept by the images of a cell, so they read off the map and the parameters of a cell with
parameters.

## Main definitions

* `CobordismGeneral.Generation.slotReading`: the slot of the new points and the values there.

## Main results

* `CobordismGeneral.Generation.slotReading_map`: slot and values of an image of the cube.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord value)
open Local (Index Sub boundary part corep)

variable {n : ℕ} {Q₀ : CriticalData (n + 1) → Prop} {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
  {E : ((fieldBord (labelType (n + 1))).obj d).Subcomplex}

/-- A new point of a family is a point between its intervals. -/
theorem isBetweenAll_of_isNewPoint {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
    {p : Point (n + 1) L.unop.len} (hp : IsNewPoint (IsCriticalIn Q₀) L z p) : IsBetweenAll z p :=
  ⟨hp.1, fun i ↦ (isCentre_of_not_isCriticalIn (p := ⟨p, hp.1⟩) hp.2).isBetween i⟩

variable (hE : HasOneNewPoint (IsCriticalIn Q₀) E)
  (hG₀ : Tower.IsPointProperty (IsCriticalIn Q₀))

include hG₀ hE in
/-- The new points mark the families. -/
theorem HasOneNewPoint.isSiteMarking : IsSiteMarking E fun L ↦ IsNewPoint (IsCriticalIn Q₀) L where
  isBetweenAll _ hp := isBetweenAll_of_isNewPoint hp
  exists_point {L z} hz :=
    ⟨_, (hE.newSection_spec ⟨z, hz⟩ (stdSimplex.vertex 0)).1⟩
  of_simplicial {L L'} f {z p} _ hp := (isNewPoint_simplicial_iff hG₀ f z p).1 hp
  slotAt_eq {L z p p'} hz hp hp' := by
    have key : ∀ q : (family z).total, IsNewPoint (IsCriticalIn Q₀) L z q.1 →
        q = hE.newSection ⟨z, hz⟩ q.1.2 := fun q hq ↦
      hE.eq hz hq (hE.newSection_spec ⟨z, hz⟩ _).1 (hE.newSection_spec ⟨z, hz⟩ _).2.symm
    rw [key p hp, key p' hp']
    exact slotAt_eq_of_section (hE.newSection ⟨z, hz⟩).continuous
      (fun s ↦ isBetweenAll_of_isNewPoint (hE.newSection_spec ⟨z, hz⟩ s).1) _ _

variable {Y : Type} [TopologicalSpace Y] {R : CriticalData (n + 1) → Prop}
  {f : CriticalData (n + 1) → Y} (hf : IsReadable R f) {P : Y → Prop}
  (hP : ∀ z : SymmetricJet (n + 1), R (ofJet z.1) → P (f (ofJet z.1)))
  (hR : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
    (p : (family z).total), z ∈ E.obj L → IsNewPoint (IsCriticalIn Q₀) L z p.1 →
      IsCriticalIn R (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p)

/-- The slot of the new points and the values there. -/
abbrev slotReading :
    (E : SSet.{0}) ⟶ Canon.discreteSSet (Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d) ⊗
      TopCat.toSSet.obj (TopCat.of {y // P y}) :=
  CartesianMonoidalCategory.lift (slotMap (hE.isSiteMarking hG₀))
    (pointReading hE hG₀ hf hP hR)

/-- **Slot and values of an image of the cube.** An image in the families gives back the map, and
the values of the member of the cube when these are at all its new points. -/
theorem slotReading_map {g : Index.mk 1 (cubeIndex (n + 1)) ⟶ d}
    {τ : ((fieldBord (labelType (n + 1))).obj (Index.mk 1 (cubeIndex (n + 1)))).obj L}
    (hτ : ((fieldBord (labelType (n + 1))).map g).app L τ ∈ E.obj L)
    (v : C(Canon.TopologicalSimplex L.unop.len, {y // P y}))
    (hv : ∀ p : (family τ).total, IsNewPoint (IsCriticalIn Q₀) L τ p.1 →
      readAt f (τ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p = (v p.1.2).1) :
    ((slotReading hE hG₀ hf hP hR).app L ⟨_, hτ⟩).1.1 = g ∧
      ((slotReading hE hG₀ hf hP hR).app L ⟨_, hτ⟩).2 =
        ((TopCat.of {y // P y}).toSSetObjEquiv L).symm v := by
  refine ⟨slotMap_map (hE.isSiteMarking hG₀) hτ,
    congrArg ((TopCat.of {y // P y}).toSSetObjEquiv L).symm
      (ContinuousMap.ext fun s ↦ Subtype.ext ?_)⟩
  obtain ⟨hnew, hs⟩ := hE.newSection_spec ⟨_, hτ⟩ s
  obtain ⟨-, hold⟩ := (isNewPoint_map_iff hG₀ g τ _).1 hnew
  refine (readAt_piece hf (Stage.isPiece_map 0 g τ) _
    (isCentre_of_not_isCriticalIn hnew.2)).trans ((hv _ hold).trans ?_)
  exact congrArg (fun t ↦ (v t).1) hs

end CobordismGeneral.Generation
