/-
The module colour is initial among the small families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions

/-!
# The module colour among small families

A small family has at most one point of the module colour, and every module point of the target
of a morphism has one module preimage while no algebra point has one.  So exactly one morphism
leaves the module colour for each small family: it inserts units at the algebra points.

## Main results

* `FieldTheoryResults.DefectTriple.isInitialSmallModule`.
-/

universe u

open CategoryTheory Limits InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Classical in
/-- The image of the module point in a small family. -/
def moduleImage (x : SmallFamily.{u}) : Option (Fin x.obj.obj.points.1) :=
  if h : ∃ i, i ∈ x.obj.obj.points.2 then some h.choose else none

/-- The image of the module point is the module point. -/
theorem moduleImage_eq_some (x : SmallFamily.{u}) (i : Fin x.obj.obj.points.1) :
    moduleImage x = some i ↔ i ∈ x.obj.obj.points.2 := by
  unfold moduleImage
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,
      fun hi => x.property _ _ (iff_of_true h.choose_spec hi)⟩
  · next h => exact iff_of_false nofun fun hi => h ⟨i, hi⟩

open Classical in
/-- The morphism from the module colour. -/
def fromSmallModule (x : SmallFamily.{u}) : smallModule.{u} ⟶ x :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (⟨(⟨((fun _ => moduleImage x : Fin 1 → Option (Fin x.obj.obj.points.1)),
        fun t => if t ∈ x.obj.obj.points.2 then [(0 : Fin 1)] else []),
      fun t => by
        dsimp only
        split
        exacts [List.nodup_singleton _, List.nodup_nil],
      fun i t => by
        dsimp only
        split
        · next h =>
          exact iff_of_true (List.mem_singleton.2 (Subsingleton.elim (α := Fin 1) _ _))
            ((moduleImage_eq_some x t).2 h)
        · next h =>
          exact iff_of_false List.not_mem_nil fun e => h ((moduleImage_eq_some x t).1 e),
      fun _ _ t ht => (moduleImage_eq_some x t).1 ht,
      fun t ht =>
        ⟨[], (0 : Fin 1), if_pos ht, Set.mem_univ _, fun _ h => absurd h List.not_mem_nil⟩⟩,
      (fun _ => (moduleImage x).map x.obj.obj.index : Fin 1 → Option (Fin x.obj.obj.card))),
      fun _ => rfl⟩ : ModuleFamily.module.{u} ⟶ x.obj.obj))

/-- Every morphism from the module colour is this one. -/
theorem eq_fromSmallModule {x : SmallFamily.{u}} (f : smallModule.{u} ⟶ x) :
    f = fromSmallModule x := by
  let g : ModuleFamily.module.{u} ⟶ x.obj.obj := f.hom.hom
  have hmap : ∀ a : Fin 1, g.1.1.map a = moduleImage x := fun a => by
    refine Option.ext fun t => ?_
    refine ⟨fun h => (moduleImage_eq_some x t).2 (g.1.1.mem_of_map_eq (Set.mem_univ a) h),
      fun h => ?_⟩
    obtain ⟨l, s, hl, -, -⟩ := g.1.1.exists_fibre_eq ((moduleImage_eq_some x t).1 h)
    rw [Subsingleton.elim (α := Fin 1) a s]
    exact (g.1.1.mem_fibre s t).1 (hl ▸ List.mem_append_right l List.mem_cons_self)
  refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ModuleFamily.hom_ext (funext hmap) (funext fun t => ?_) (funext fun a => ?_)))
  · have hone : ∀ (L L' : List (Fin 1)), L.Nodup → L'.Nodup →
        ((0 : Fin 1) ∈ L ↔ (0 : Fin 1) ∈ L') → L = L' := fun L L' hL hL' h => by
      have hp : L.Perm L' := (List.perm_ext_iff_of_nodup hL hL').2 fun b => by
        rw [Subsingleton.elim b 0]
        exact h
      rcases L' with _ | ⟨b, L'⟩
      · exact hp.eq_nil
      · obtain rfl : L' = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc =>
          (List.nodup_cons.1 hL').1 (Subsingleton.elim c b ▸ hc)
        exact List.perm_singleton.1 hp
    refine hone _ _ (g.1.1.nodup_fibre t) ((fromSmallModule x).hom.hom.1.1.nodup_fibre t) ?_
    exact ((g.1.1.mem_fibre _ t).trans (by rw [hmap]; rfl)).trans
      ((fromSmallModule x).hom.hom.1.1.mem_fibre _ t).symm
  · have ha : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    subst ha
    exact (g.2 (0 : Fin 1)).trans (congrArg (Option.map x.obj.obj.index) (hmap 0))

/-- **The module colour is initial among the small families.** -/
def isInitialSmallModule : IsInitial smallModule.{u} :=
  IsInitial.ofUniqueHom fromSmallModule fun _ f => eq_fromSmallModule f

end FieldTheoryResults.DefectTriple

end
