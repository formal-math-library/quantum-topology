/-
Morphisms of split families of colours of left modules that absorb no algebra colour.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Morphisms that absorb no algebra colour

The morphisms of split families of colours of left modules under which every module point of the
target has one preimage form a wide subcategory, in which algebra colours multiply and module
colours are only permuted or forgotten.  In it an arrow to the module colour is the projection to
a module point and an arrow to algebra colours factors uniquely through forgetting the module
colours; it is null when it factors through the empty family.

See more: Lurie, *Higher algebra*, 4.2.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.nonAbsorbing`, `FieldTheoryResults.DefectTriple.NonAbsorbing` with
  `NonAbsorbing.index`.
* `NonAbsorbing.module`, `NonAbsorbing.empty`, `NonAbsorbing.dropObj` and their arrows.
* `NonAbsorbing.exists_eq_toModule`, `NonAbsorbing.existsUnique_toDrop`,
  `NonAbsorbing.isNull_toDrop_iff`.
-/

universe u

open CategoryTheory InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- Every module point of the target has one preimage: no algebra colour is absorbed. -/
def nonAbsorbing : MorphismProperty SplitFamily.{u} :=
  fun _ Y f => ∀ j ∈ Y.obj.points.2, ∃ i, f.hom.1.1.fibre j = [i]

instance : nonAbsorbing.{u}.IsMultiplicative where
  id_mem _ j _ := ⟨j, rfl⟩
  comp_mem {X Y Z} f g hf hg k hk := by
    obtain ⟨j, hj⟩ := hg k hk
    obtain ⟨l, s, hl, hs, -⟩ := g.hom.1.1.exists_fibre_eq hk
    obtain rfl : j = s := by simpa [hj] using congrArg List.getLast? hl
    obtain ⟨i, hi⟩ := hf j hs
    refine ⟨i, ?_⟩
    change (g.hom.1.1.fibre k).flatMap f.hom.1.1.fibre = [i]
    rw [hj, List.flatMap_singleton, hi]

/-- The split families with the morphisms that absorb no algebra colour. -/
abbrev NonAbsorbing : Type u :=
  WideSubcategory nonAbsorbing.{u}

namespace NonAbsorbing

/-- The inclusion of the non-absorbing morphisms in all morphisms of families. -/
abbrev inclusion : NonAbsorbing.{u} ⥤ ModuleFamily.{u} :=
  wideSubcategoryInclusion nonAbsorbing ⋙ splitInclusion

/-- The pointed set of members. -/
abbrev index : NonAbsorbing.{u} ⥤ FinPtd.{u} :=
  inclusion ⋙ ModuleFamily.indexFunctor

/-- Morphisms are determined by the morphisms of their points. -/
theorem hom_ext {X Y : NonAbsorbing.{u}} {f g : X ⟶ Y}
    (h : f.hom.hom.1.1 = g.hom.hom.1.1) : f = g :=
  WideSubcategory.hom_ext _ (hom_ext' h)

/-- A family of algebra colours. -/
abbrev IsAlgebra (X : NonAbsorbing.{u}) : Prop :=
  IsAlgebraFamily X.obj

/-- The module colour. -/
abbrev module : NonAbsorbing.{u} :=
  ⟨moduleColour⟩

/-- The module colour is not a family of algebra colours. -/
theorem not_isAlgebra_module : ¬ IsAlgebra module.{u} :=
  fun h => h (0 : Fin 1) (Set.mem_univ _)

/-- The empty family. -/
def empty : NonAbsorbing.{u} :=
  ⟨⟨⟨0, leftModuleOperad.Pair.mk 0 ∅, id⟩, Function.bijective_id⟩⟩

/-- The empty family has algebra colours only. -/
theorem isAlgebra_empty : IsAlgebra empty.{u} :=
  fun i => Fin.elim0 i

/-- The algebra colours of a family. -/
abbrev dropObj (X : NonAbsorbing.{u}) : NonAbsorbing.{u} :=
  ⟨dropModulesObj X.obj⟩

/-- The algebra colours form a family of algebra colours. -/
theorem isAlgebra_dropObj (X : NonAbsorbing.{u}) : IsAlgebra (dropObj X) :=
  isAlgebraFamily_dropModules X.obj

/-- A morphism to algebra colours absorbs nothing. -/
def homToAlgebra {X Y : NonAbsorbing.{u}} (hY : IsAlgebra Y) (f : X.obj ⟶ Y.obj) : X ⟶ Y :=
  ⟨f, fun j hj => absurd hj (hY j)⟩

/-- The forgetting of the module colours. -/
def toDrop (X : NonAbsorbing.{u}) : X ⟶ dropObj X :=
  homToAlgebra (isAlgebra_dropObj X) (toDropModules X.obj)

/-- The module points of a family. -/
abbrev ModuleAt (X : NonAbsorbing.{u}) : Type :=
  {i : Fin X.obj.obj.points.1 // i ∈ X.obj.obj.points.2}

/-- The projection to a module point. -/
def toModule (X : NonAbsorbing.{u}) (i : ModuleAt X) : X ⟶ module :=
  ⟨FieldTheoryResults.DefectTriple.toModule X.obj i.2, fun _ _ => ⟨i.1, rfl⟩⟩

/-- The forgetting of all points. -/
def toEmpty (X : NonAbsorbing.{u}) : X ⟶ empty :=
  homToAlgebra isAlgebra_empty (homOfPair
    (X := X.obj) (Y := empty.obj)
    ⟨((fun _ => none), fun j : Fin 0 => j.elim0), fun j : Fin 0 => j.elim0,
      fun _ (j : Fin 0) => j.elim0, fun _ _ (j : Fin 0) => j.elim0, fun j : Fin 0 => j.elim0⟩)

/-- The units of algebra colours. -/
def fromEmpty {Y : NonAbsorbing.{u}} (hY : IsAlgebra Y) : empty ⟶ Y :=
  homToAlgebra hY (homOfPair (X := empty.obj) (Y := Y.obj)
    ⟨((fun i : Fin 0 => i.elim0), fun _ => []), fun _ => List.nodup_nil,
      fun i : Fin 0 => i.elim0, fun i : Fin 0 => i.elim0, fun j hj => absurd hj (hY j)⟩)

/-- There is one morphism to the empty family. -/
theorem hom_empty_ext {X : NonAbsorbing.{u}} (f g : X ⟶ empty) : f = g := by
  refine hom_ext (leftModuleOperad.Pair.Hom.ext (funext fun i => ?_)
    (funext fun j : Fin 0 => j.elim0))
  have h : ∀ o : Option (Fin 0), o = none := fun o => by
    cases o with
    | none => rfl
    | some j => exact j.elim0
  exact (h _).trans (h _).symm

/-- There is one morphism from the empty family to a family of algebra colours. -/
theorem hom_from_empty_ext {Y : NonAbsorbing.{u}} (f g : empty ⟶ Y) : f = g := by
  have h : ∀ l : List (Fin 0), l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons a _ => exact a.elim0
  exact hom_ext (leftModuleOperad.Pair.Hom.ext (funext fun i : Fin 0 => i.elim0)
    (funext fun j => (h _).trans (h _).symm))

/-- No morphism leads from algebra colours to the module colour. -/
theorem false_of_hom_module {X : NonAbsorbing.{u}} (hX : IsAlgebra X) (f : X ⟶ module) :
    False := by
  obtain ⟨-, s, -, hs, -⟩ := f.hom.hom.1.1.exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
  exact hX s hs

/-- **An arrow to the module colour is the projection to a module point.** -/
theorem exists_eq_toModule {X : NonAbsorbing.{u}} (f : X ⟶ module) :
    ∃ i, f = toModule X i := by
  obtain ⟨i, hi⟩ := f.property (0 : Fin 1) (Set.mem_univ _)
  obtain ⟨l, s, hl, hs, -⟩ := f.hom.hom.1.1.exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
  obtain rfl : i = s := by simpa [hi] using congrArg List.getLast? hl
  refine ⟨⟨i, hs⟩, hom_ext (leftModuleOperad.Pair.Hom.ext (funext fun a => ?_)
    (funext fun j : Fin 1 => ?_))⟩
  · refine Option.ext fun (j : Fin 1) => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine (f.hom.hom.1.1.mem_fibre a (0 : Fin 1)).symm.trans ?_
    change a ∈ f.hom.hom.1.1.fibre (0 : Fin 1) ↔
      (if a = i then some (0 : Fin 1) else none) = some (0 : Fin 1)
    rw [hi, List.mem_singleton]
    split <;> simp_all
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hi

/-- The projections to distinct module points differ. -/
theorem toModule_injective (X : NonAbsorbing.{u}) : Function.Injective (toModule X) := by
  intro i i' h
  have := congrArg (fun f : X ⟶ module => f.hom.hom.1.1.fibre (0 : Fin 1)) h
  exact Subtype.ext (List.singleton_inj.1 this)

/-- **An arrow to algebra colours factors uniquely through forgetting the module colours.** -/
theorem existsUnique_toDrop {X Y : NonAbsorbing.{u}} (hY : IsAlgebra Y) (g : X ⟶ Y) :
    ∃! h : dropObj X ⟶ Y, toDrop X ≫ h = g := by
  obtain ⟨h, hh, huniq⟩ := existsUnique_fac_dropModules g.hom fun i hi => by
    rcases hm : g.hom.hom.1.1.map i with _ | j
    · rfl
    · exact absurd (g.hom.hom.1.1.mem_of_map_eq hi hm) (hY j)
  exact ⟨homToAlgebra hY h, WideSubcategory.hom_ext _ hh,
    fun k hk => WideSubcategory.hom_ext _ (huniq k.hom (congrArg (fun f => f.hom) hk))⟩

/-- An arrow to algebra colours is null when it factors through the empty family. -/
def IsNull {X Y : NonAbsorbing.{u}} (g : X ⟶ Y) : Prop :=
  ∃ hY : IsAlgebra Y, g = toEmpty X ≫ fromEmpty hY

/-- An arrow through the empty family is null. -/
theorem isNull_comp {X Y : NonAbsorbing.{u}} (hY : IsAlgebra Y) (f : X ⟶ empty)
    (g : empty ⟶ Y) : IsNull (f ≫ g) :=
  ⟨hY, congrArg₂ (· ≫ ·) (hom_empty_ext f _) (hom_from_empty_ext g _)⟩

/-- An arrow after a null one is null. -/
theorem IsNull.comp {X Y Z : NonAbsorbing.{u}} {g : X ⟶ Y} (hg : IsNull g) (hZ : IsAlgebra Z)
    (h : Y ⟶ Z) : IsNull (g ≫ h) := by
  obtain ⟨hY, rfl⟩ := hg
  rw [Category.assoc]
  exact isNull_comp hZ _ _

/-- An arrow from the module colour to algebra colours is null. -/
theorem isNull_of_module {Y : NonAbsorbing.{u}} (hY : IsAlgebra Y) (g : module ⟶ Y) :
    IsNull g := by
  have hnone : ∀ i, g.hom.hom.1.1.map i = none := fun i => by
    rcases hm : g.hom.hom.1.1.map i with _ | j
    · rfl
    · exact absurd (g.hom.hom.1.1.mem_of_map_eq (Set.mem_univ _) hm) (hY j)
  refine ⟨hY, hom_ext (leftModuleOperad.Pair.Hom.ext (funext fun i => hnone i)
    (funext fun j => ?_))⟩
  change g.hom.hom.1.1.fibre j = []
  exact List.eq_nil_iff_forall_not_mem.2 fun i hi =>
    Option.some_ne_none j (((g.hom.hom.1.1.mem_fibre i j).1 hi).symm.trans (hnone i))

/-- Forgetting the module colours is null exactly when there is no algebra colour. -/
theorem isNull_toDrop_iff (X : NonAbsorbing.{u}) :
    IsNull (toDrop X) ↔ IsEmpty (AlgebraPoint X.obj) := by
  refine ⟨fun ⟨_, h⟩ => ⟨fun a => ?_⟩, fun hX => ?_⟩
  · have h' := congrArg (fun f : X ⟶ dropObj X => f.hom.hom.1.1.map a.1) h
    have e : dropMap X.obj a.1 = none := h'
    rw [dropMap, dif_neg a.2] at e
    exact Option.some_ne_none _ e
  · have hz : ∀ t : Fin (Fintype.card (AlgebraPoint X.obj)), False := fun t =>
      isEmptyElim ((Fintype.equivFin _).symm t)
    refine ⟨isAlgebra_dropObj X, hom_ext (leftModuleOperad.Pair.Hom.ext (funext fun i => ?_)
      (funext fun t => (hz t).elim))⟩
    exact dif_pos (by_contra fun hi => hX.false ⟨i, hi⟩)

/-- A family with algebra colours only is not the module colour. -/
theorem ne_module {X : NonAbsorbing.{u}} (hX : IsAlgebra X) : X ≠ module :=
  fun h => not_isAlgebra_module (h ▸ hX)

end NonAbsorbing

end FieldTheoryResults.DefectTriple

end
