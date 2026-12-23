import Canon.Lemmas.DerivedGeometry.ModuleDescentBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.UnitExtension

/-!
# Descent data of rank one

The rings of the members of an atlas, glued by a unit at each point of the overlaps, form a descent
datum when the units are natural and satisfy the cocycle condition.

## Main definitions and results

* `DerivedGeometry.OverlapUnits.datum`: the datum of a family of units.
* `DerivedGeometry.OverlapUnits.exists_hom_iff`: the maps between two such data.
-/

universe u

open CategoryTheory SSet Simplicial

noncomputable section

namespace DerivedGeometry

/-- Identifications up to units are natural in the third ring. -/
theorem unitIso_natural {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    {f : R →+* S} {f' : R' →+* S} {g : S →+* S'} {e : R →+* S'} {e' : R' →+* S'}
    (h : e = g.comp f) (h' : e' = g.comp f') {c : Sˣ} {c' : S'ˣ} (hc : g c = c') :
    (unitIso f f' c).hom ≫ extendScalarsMap h' _ =
      extendScalarsMap h _ ≫ (ModuleCat.restrictScalars g).map (unitIso e e' c').hom :=
  unitIso_comp_eq hc (extendScalarsMap_one_tmul h (ModuleCat.of R R) (1 : R))
    (extendScalarsMap_one_tmul h' (ModuleCat.of R' R') (1 : R'))

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (v : ι → Y _⦋0⦌)

/-- Units at the points of the overlaps of an atlas, natural and with the cocycle condition. -/
structure OverlapUnits where
  /-- The unit at a point. -/
  unit : ∀ (i j : ι) (w : (overlap v i j : SSet.{u + 1}) _⦋0⦌), (pointRing π q w.1.1)ˣ
  natural : ∀ (i j : ι) (w w' : (overlap v i j : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w w'),
    (pointMap π q (overlap.edge e)).hom (unit i j w : pointRing π q w.1.1) = unit i j w'
  cocycle : ∀ (i j l : ι) (w : (tripleOverlap v i j l : SSet.{u + 1}) _⦋0⦌),
    unit i l (tripleOverlap.p₁₃ w) =
      unit i j (tripleOverlap.p₁₂ w) * unit j l (tripleOverlap.p₂₃ w)

variable {π q v} [Fact (leftFibrations q)]

/-- The descent datum of the rings of the members, glued by units. -/
def OverlapUnits.datum (c : OverlapUnits π q v) : ModuleDescentDatum π q v where
  obj i := ModuleCat.of (pointRing π q (v i)) (pointRing π q (v i))
  glue i j w := unitIso (projectionMap π q v (overlap.fst w)) (projectionMap π q v (overlap.snd w))
    (c.unit i j w)
  natural i j w w' e := unitIso_natural _ _ (c.natural i j w w' e)
  cocycle i j l w := unitIso_comp (c.cocycle i j l w)

/-- The maps between two such data are the families of elements that correspond under the units. -/
theorem OverlapUnits.exists_hom_iff (c c' : OverlapUnits π q v) (r : ∀ i, pointRing π q (v i)) :
    (∃ f : c.datum ⟶ c'.datum, ∀ i, f.hom i (1 : pointRing π q (v i)) = r i) ↔
      ∀ (i j : ι) (w : (overlap v i j : SSet.{u + 1}) _⦋0⦌),
        projectionMap π q v (overlap.fst w) (r i) * c'.unit i j w =
          c.unit i j w * projectionMap π q v (overlap.snd w) (r j) := by
  constructor
  · rintro ⟨f, hf⟩ i j w
    rw [← hf i, ← hf j]
    exact map_comp_unitIso_iff.1 (f.comm i j w)
  · intro h
    have h₁ (i : ι) :
        LinearMap.toSpanSingleton (pointRing π q (v i)) (pointRing π q (v i)) (r i) 1 = r i :=
      one_smul _ _
    refine ⟨⟨fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (r i)), fun i j w =>
      map_comp_unitIso_iff.2 ?_⟩, h₁⟩
    exact (congrArg (fun a => projectionMap π q v (overlap.fst w) a * _) (h₁ i)).trans
      ((h i j w).trans (congrArg (fun a => _ * projectionMap π q v (overlap.snd w) a) (h₁ j)).symm)

end DerivedGeometry
