/-
Small theories on decorated cobordisms that see little.
-/
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.DGGPR.OneSidedTheory

/-!
# Lines on surfaces that bound, and the empty theory with a summand

The invariant of the theory of the cobordisms without points; a line for every surface with a
filling and a cofilling, with maps that may multiply by a scalar out of surfaces with points; and
the theory of the cobordisms without points with a second line on the surfaces with points.

## Main definitions

* `DGGPR.SmallTheory.emptyValue`: `1` on the closed cobordisms without points, `0` on the others.
* `DGGPR.SmallTheory.constObj`, `DGGPR.SmallTheory.constMap`: lines on surfaces that bound.
* `DGGPR.SmallTheory.junkObj`, `DGGPR.SmallTheory.junkMap`: the second line.
-/

noncomputable section

universe v u

namespace DGGPR.SmallTheory

open CategoryTheory MonoidalCategory BordismB
open OneSided (Colours)

section Empty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

open Classical in
/-- The invariant `1` of the closed cobordisms without points, `0` of the others. -/
def emptyValue (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) : ℂ :=
  if IsEmpty X.toBordismB.carrier then 1 else 0

/-- The empty theory gives a closed cobordism the number `emptyValue`. -/
theorem map_closed_emptyTheory (X : DecoratedCobordism
    (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) :
    EmptyTheory.unit.hom ≫ EmptyTheory.map X ≫ EmptyTheory.unit.inv =
      emptyValue X • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  classical
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change EmptyTheory.linMap X (fun _ => (1 : ℂ)) ⟨inferInstance⟩ = emptyValue X • (1 : ℂ)
  by_cases h : IsEmpty X.toBordismB.carrier
  · rw [EmptyTheory.linMap_of_isEmpty X h _ ⟨inferInstance⟩ ⟨inferInstance⟩, emptyValue, if_pos h,
      one_smul]
  · rw [EmptyTheory.linMap_of_not_isEmpty X h, emptyValue, if_neg h, zero_smul]
    rfl

end Empty

/-- A surface with a filling and a cofilling. -/
def Bounds (S : DecoratedSurface Colours) : Prop :=
  Nonempty (DecoratedCobordism DecoratedSurface.empty S) ∧
    Nonempty (DecoratedCobordism S DecoratedSurface.empty)

/-- The empty surface bounds. -/
theorem bounds_empty : Bounds DecoratedSurface.empty :=
  ⟨OneSided.nonempty_empty, OneSided.nonempty_empty⟩

/-- A line for a surface that bounds and zero for the others. -/
def constObj (S : DecoratedSurface Colours) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (PLift (Bounds S) → ℂ)

open Classical in
/-- The map of a cobordism transports the value, multiplied by `c` out of a surface with points. -/
def constMap (c : ℂ) {S T : DecoratedSurface Colours} (_ : DecoratedCobordism S T) :
    constObj S ⟶ constObj T :=
  ModuleCat.ofHom
    { toFun := fun f _ => (if IsEmpty S.surface.carrier then 1 else c) *
        if h : Bounds S then f ⟨h⟩ else 0
      map_add' := fun f g => by funext _; dsimp; split_ifs <;> simp [mul_add]
      map_smul' := fun a f => by funext _; dsimp; split_ifs <;> simp [mul_left_comm] }

/-- The line of the empty surface. -/
def constUnit : 𝟙_ (ModuleCat.{0} ℂ) ≅ constObj DecoratedSurface.empty :=
  LinearEquiv.toModuleIso
    { toFun := fun z _ => z
      invFun := fun f => f ⟨bounds_empty⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The class of a filling is `1`. -/
theorem vector_const (c : ℂ) {S : DecoratedSurface Colours}
    (H : DecoratedCobordism DecoratedSurface.empty S) (h : PLift (Bounds S)) :
    (constUnit.hom ≫ constMap c H).hom (1 : ℂ) h = 1 := by
  classical
  change (if IsEmpty (DecoratedSurface.empty : DecoratedSurface Colours).surface.carrier then
    (1 : ℂ) else c) * (if hb : Bounds DecoratedSurface.empty then (1 : ℂ) else 0) = 1
  rw [if_pos (inferInstance : IsEmpty _), dif_pos bounds_empty, mul_one]

/-- The theory of the cobordisms without points with a second line on the surfaces with points. -/
def junkObj (S : DecoratedSurface Colours) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (EmptyTheory.Space S × (PLift (¬ IsEmpty S.surface.carrier) → ℂ))

/-- The maps vanish on the second line. -/
def junkMap {S T : DecoratedSurface Colours} (M : DecoratedCobordism S T) :
    junkObj S ⟶ junkObj T :=
  ModuleCat.ofHom (((EmptyTheory.linMap M).comp (LinearMap.fst ℂ _ _)).prod 0)

/-- The space of the empty surface is the line. -/
def junkUnit : 𝟙_ (ModuleCat.{0} ℂ) ≅ junkObj DecoratedSurface.empty :=
  LinearEquiv.toModuleIso
    { toFun := fun z => (fun _ => z, 0)
      invFun := fun f => f.1 ⟨inferInstance⟩
      map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (funext fun h => absurd (inferInstance : IsEmpty
        (DecoratedSurface.empty : DecoratedSurface Colours).surface.carrier) h.down) }

end DGGPR.SmallTheory

end
