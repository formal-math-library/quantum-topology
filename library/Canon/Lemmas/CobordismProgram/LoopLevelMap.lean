import Canon.Lemmas.SSet.CocycleLoop

/-!
# Maps of loop objects

A based map of simplicial sets acts on loop objects by composition.

## Main definitions

* `CobordismProgram.LoopLevel.map`: the map of loop objects of a based map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace CobordismProgram.LoopLevel

open SSet (loopLift loopEval loopLevel_hom_ext whiskerLeft_boundary_loopEval
  whiskerRight_loopLift_loopEval)

variable {L L' L'' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'}
  {ℓ'' : 𝟙_ SSet.{u} ⟶ L''}

/-- A based map carries loops to loops. -/
def map (f : L ⟶ L') (hf : ℓ ≫ f = ℓ') :
    SSet.SymmetricSpectrum.loopLevel L ℓ ⟶ SSet.SymmetricSpectrum.loopLevel L' ℓ' :=
  loopLift (loopEval ≫ f) (by
    rw [← Category.assoc, whiskerLeft_boundary_loopEval, Category.assoc, hf])

/-- The image of a loop is evaluated by evaluating it first. -/
theorem map_loopEval (f : L ⟶ L') (hf : ℓ ≫ f = ℓ') :
    (map f hf ▷ Δ[1]) ≫ loopEval = loopEval ≫ f :=
  whiskerRight_loopLift_loopEval _ _

/-- The identity induces the identity of loops. -/
theorem map_id : map (𝟙 L) (Category.comp_id ℓ) = 𝟙 _ :=
  loopLevel_hom_ext (by
    rw [map_loopEval, id_whiskerRight, Category.id_comp, Category.comp_id])

/-- Maps of loops compose. -/
theorem map_comp (f : L ⟶ L') (g : L' ⟶ L'') (hf : ℓ ≫ f = ℓ') (hg : ℓ' ≫ g = ℓ'') :
    map (f ≫ g) (by rw [← Category.assoc, hf, hg]) = map f hf ≫ map g hg :=
  loopLevel_hom_ext (by
    rw [map_loopEval, comp_whiskerRight, Category.assoc, map_loopEval, ← Category.assoc,
      ← Category.assoc, map_loopEval])

/-- Equal maps induce equal maps of loops. -/
theorem map_congr {f g : L ⟶ L'} (h : f = g) (hf : ℓ ≫ f = ℓ') (hg : ℓ ≫ g = ℓ') :
    map f hf = map g hg := by
  subst h; rfl

/-- The composite of two maps of loops, along an equation. -/
theorem map_map (f : L ⟶ L') (g : L' ⟶ L'') (hf : ℓ ≫ f = ℓ') (hg : ℓ' ≫ g = ℓ'') {h : L ⟶ L''}
    (e : f ≫ g = h) (hh : ℓ ≫ h = ℓ'') : map f hf ≫ map g hg = map h hh :=
  (map_comp f g hf hg).symm.trans (map_congr e _ hh)

/-- A map to the loop object followed by the map of loop objects, evaluated. -/
theorem comp_map_loopEval {Y : SSet.{u}} (x : Y ⟶ SSet.SymmetricSpectrum.loopLevel L ℓ) (f : L ⟶ L')
    (hf : ℓ ≫ f = ℓ') :
    ((x ≫ map f hf) ▷ Δ[1]) ≫ loopEval = ((x ▷ Δ[1]) ≫ loopEval) ≫ f := by
  rw [comp_whiskerRight, Category.assoc, map_loopEval, ← Category.assoc]

/-- The evaluation of a map to the loop object is based on the ends. -/
theorem boundary_eval {Y : SSet.{u}} (x : Y ⟶ SSet.SymmetricSpectrum.loopLevel L ℓ) :
    (Y ◁ (∂Δ[1]).ι) ≫ (x ▷ Δ[1]) ≫ loopEval = toUnit _ ≫ ℓ := by
  rw [whisker_exchange_assoc, whiskerLeft_boundary_loopEval, ← Category.assoc, comp_toUnit]

end CobordismProgram.LoopLevel
