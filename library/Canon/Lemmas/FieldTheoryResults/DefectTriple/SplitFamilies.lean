/-
Families of colours of left modules with one point in each member.
-/
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges

/-!
# Families with one point in each member

The families of colours of left modules with one point in each member are the operad of left
modules inside its envelope, coreflective by splitting a family into its points.  Among them the
families of algebra colours are reflective, by forgetting the module colours; the units of this
reflection are coCartesian (Lurie, *Higher algebra*, 2.2.4 and 4.2.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.SplitFamily`, `FieldTheoryResults.DefectTriple.split` with counit `splitCounit`.
* `FieldTheoryResults.DefectTriple.dropModules` with unit `toDropModules`, coCartesian, and an isomorphism
  at the families of algebra colours.
* `FieldTheoryResults.DefectTriple.toModule`: the projection to a module point, coCartesian.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The families with one point in each member. -/
def isSplit : ObjectProperty ModuleFamily.{u} :=
  fun X => Function.Bijective X.index

/-- The category of families with one point in each member. -/
abbrev SplitFamily : Type u := isSplit.{u}.FullSubcategory

namespace SplitFamily

/-- The member of each point of a split family. -/
abbrev member (X : SplitFamily.{u}) : Fin X.obj.points.1 ≃ Fin X.obj.card :=
  Equiv.ofBijective _ X.property

/-- The points that are algebra colours. -/
abbrev AlgebraPoint (X : SplitFamily.{u}) : Type :=
  {i : Fin X.obj.points.1 // i ∉ X.obj.points.2}

/-- There are finitely many algebra points. -/
instance (X : SplitFamily.{u}) : Fintype (AlgebraPoint X) :=
  Fintype.ofFinite _

end SplitFamily

open SplitFamily

/-- The inclusion of the split families. -/
abbrev splitInclusion : SplitFamily.{u} ⥤ ModuleFamily.{u} :=
  isSplit.ι

/-- The family of the points of a family. -/
def splitObj (X : ModuleFamily.{u}) : SplitFamily.{u} :=
  ⟨⟨X.points.1, X.points, id⟩, Function.bijective_id⟩

/-- Splitting a family into its points. -/
def split : ModuleFamily.{u} ⥤ SplitFamily.{u} where
  obj := splitObj
  map f := ObjectProperty.homMk
    (⟨(f.1.1, f.1.1.map), fun _ => Option.map_id'.symm⟩ : (splitObj _).obj ⟶ (splitObj _).obj)

/-- The morphism that puts the points back into their members. -/
def splitCounit : split.{u} ⋙ splitInclusion ⟶ 𝟭 ModuleFamily.{u} where
  app X := ModuleFamily.regroup (splitObj X).obj X.index
  naturality X Y f := by
    refine ModuleFamily.hom_ext (funext fun i => ?_) (funext fun j => ?_) (funext fun i => ?_)
    · exact (Option.bind_fun_some (f.1.1.map i)).trans rfl
    · exact ((List.flatMap_singleton _ _).trans (List.flatMap_singleton' _).symm :)
    · exact (Option.map_eq_bind.symm.trans (f.2 i).symm :)

/-- Putting the points back is coCartesian. -/
theorem isCoCartesianEdge_splitCounit (X : ModuleFamily.{u}) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (splitCounit.app X)) :=
  ModuleFamily.isCoCartesianEdge_regroup _ _

/-- The algebra colours of a split family, as a split family. -/
def dropModulesObj (X : SplitFamily.{u}) : SplitFamily.{u} :=
  ⟨⟨Fintype.card (AlgebraPoint X), leftModuleOperad.Pair.mk _ ∅, id⟩, Function.bijective_id⟩

open Classical in
/-- The map of points that forgets the module colours. -/
def dropMap (X : SplitFamily.{u}) (i : Fin X.obj.points.1) :
    Option (Fin (Fintype.card (AlgebraPoint X))) :=
  if h : i ∈ X.obj.points.2 then none else some (Fintype.equivFin (AlgebraPoint X) ⟨i, h⟩)

/-- A point goes to the point `t` exactly when it is the algebra point under `t`. -/
theorem dropMap_eq_some (X : SplitFamily.{u}) (i : Fin X.obj.points.1)
    (t : Fin (Fintype.card (AlgebraPoint X))) :
    dropMap X i = some t ↔ ((Fintype.equivFin (AlgebraPoint X)).symm t).1 = i := by
  unfold dropMap
  split
  · next h =>
    exact ⟨fun e => absurd e.symm (Option.some_ne_none t),
      fun e => absurd (e ▸ h) ((Fintype.equivFin (AlgebraPoint X)).symm t).2⟩
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => by rw [← e, Equiv.symm_apply_apply],
      fun e => by rw [← Equiv.apply_symm_apply (Fintype.equivFin _) t]; exact congrArg _ (Subtype.ext e.symm)⟩

/-- The morphism that forgets the module colours. -/
def toDropModules (X : SplitFamily.{u}) : X ⟶ dropModulesObj X :=
  ObjectProperty.homMk (⟨(⟨(dropMap X,
      fun t => [((Fintype.equivFin (AlgebraPoint X)).symm t).1]),
    fun _ => List.nodup_singleton _,
    fun i t => List.mem_singleton.trans (eq_comm.trans (dropMap_eq_some X i t).symm),
    fun i hi t ht => absurd ((dropMap_eq_some X i t).1 ht ▸ hi)
      ((Fintype.equivFin (AlgebraPoint X)).symm t).2,
    fun _ h => h.elim⟩, fun a => dropMap X ((member X).symm a)),
    fun i => (congrArg (dropMap X) ((member X).symm_apply_apply i)).trans Option.map_id'.symm⟩ :
      X.obj ⟶ (dropModulesObj X).obj)

/-- Forgetting the module colours is coCartesian. -/
theorem isCoCartesianEdge_toDropModules (X : SplitFamily.{u}) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (toDropModules X).hom) :=
  ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ _ fun _ => rfl

/-- A morphism out of a split family that kills the module colours factors uniquely through
forgetting them. -/
theorem existsUnique_fac_dropModules {X Y : SplitFamily.{u}} (g : X ⟶ Y)
    (hg : ∀ i ∈ X.obj.points.2, g.hom.1.1.map i = none) :
    ∃! h : dropModulesObj X ⟶ Y, toDropModules X ≫ h = g := by
  let α : X.obj ⟶ (dropModulesObj X).obj := (toDropModules X).hom
  let w : Fin (dropModulesObj X).obj.card → Option (Fin Y.obj.card) := fun t =>
    g.hom.1.2 (member X ((Fintype.equivFin (AlgebraPoint X)).symm t).1)
  have hw : ∀ a, (α.1.2 a).bind w = g.hom.1.2 a := fun a => by
    obtain ⟨i, rfl⟩ := (member X).surjective a
    change (dropMap X ((member X).symm (member X i))).bind w = _
    rw [Equiv.symm_apply_apply]
    rcases hd : dropMap X i with _ | t
    · have hi : i ∈ X.obj.points.2 := by
        by_contra h
        rw [dropMap, dif_neg h] at hd
        exact Option.some_ne_none _ hd
      exact ((g.hom.2 i).trans (congrArg (Option.map Y.obj.index) (hg i hi))).symm
    · exact congrArg (fun i => g.hom.1.2 (member X i)) ((dropMap_eq_some X i t).1 hd)
  obtain ⟨h, ⟨hh₁, hh₂⟩, huniq⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff
    ModuleFamily.indexFunctor α).1 (isCoCartesianEdge_toDropModules X) g.hom w (funext hw)
  refine ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh₂, fun h' hh' => ?_⟩
  refine ObjectProperty.hom_ext _ (huniq _ ⟨?_, congrArg (fun k => k.hom) hh'⟩)
  funext t
  have e : dropMap X ((Fintype.equivFin (AlgebraPoint X)).symm t).1 = some t :=
    (dropMap_eq_some X _ t).2 rfl
  have := congrFun (congrArg (fun k : X ⟶ Y => k.hom.1.2) hh')
    (member X ((Fintype.equivFin (AlgebraPoint X)).symm t).1)
  change (dropMap X ((member X).symm (member X _))).bind h'.hom.1.2 = _ at this
  rw [Equiv.symm_apply_apply, e] at this
  exact this

/-- The module colours of the source go to module colours, which are forgotten. -/
theorem map_comp_toDropModules {X Y : SplitFamily.{u}} (f : X ⟶ Y) :
    ∀ i ∈ X.obj.points.2, (f ≫ toDropModules Y).hom.1.1.map i = none := fun i hi => by
  change (f.hom.1.1.map i).bind (dropMap Y) = none
  rcases h : f.hom.1.1.map i with _ | j
  · rfl
  · exact dif_pos (f.hom.1.1.mem_of_map_eq hi h)

/-- Forgetting the module colours, as a functor. -/
def dropModules : SplitFamily.{u} ⥤ SplitFamily.{u} where
  obj := dropModulesObj
  map f := (existsUnique_fac_dropModules _ (map_comp_toDropModules f)).choose
  map_id X := ((existsUnique_fac_dropModules _ (map_comp_toDropModules (𝟙 X))).choose_spec.2 _
    ((Category.comp_id _).trans (Category.id_comp _).symm)).symm
  map_comp {X Y Z} f g := by
    refine ((existsUnique_fac_dropModules _ (map_comp_toDropModules (f ≫ g))).choose_spec.2 _
      ?_).symm
    show toDropModules X ≫ _ ≫ _ = (f ≫ g) ≫ toDropModules Z
    rw [← Category.assoc, (existsUnique_fac_dropModules _ (map_comp_toDropModules f)).choose_spec.1,
      Category.assoc, (existsUnique_fac_dropModules _ (map_comp_toDropModules g)).choose_spec.1,
      Category.assoc]

/-- The morphisms that forget the module colours are natural. -/
def dropUnit : 𝟭 SplitFamily.{u} ⟶ dropModules where
  app := toDropModules
  naturality _ _ f :=
    (existsUnique_fac_dropModules _ (map_comp_toDropModules f)).choose_spec.1.symm

/-- The split families of algebra colours. -/
def IsAlgebraFamily (X : SplitFamily.{u}) : Prop := ∀ i, i ∉ X.obj.points.2

/-- Forgetting the module colours gives algebra colours. -/
theorem isAlgebraFamily_dropModules (X : SplitFamily.{u}) : IsAlgebraFamily (dropModules.obj X) :=
  fun _ => Set.notMem_empty _

/-- Forgetting the module colours is invertible at the algebra colours. -/
theorem isIso_toDropModules {X : SplitFamily.{u}} (hX : IsAlgebraFamily X) :
    IsIso (toDropModules X) := by
  obtain ⟨h, hh, -⟩ := existsUnique_fac_dropModules (𝟙 X) fun i hi => absurd hi (hX i)
  refine ⟨h, hh, ?_⟩
  have huniq := existsUnique_fac_dropModules (toDropModules X) fun i hi => absurd hi (hX i)
  exact huniq.unique (by rw [← Category.assoc, hh, Category.id_comp]) (Category.comp_id _)

/-- The module colour, as a split family. -/
def moduleColour : SplitFamily.{u} :=
  ⟨ModuleFamily.module, ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩

/-- The projection to a module point. -/
def toModule (X : SplitFamily.{u}) {i : Fin X.obj.points.1} (hi : i ∈ X.obj.points.2) :
    X ⟶ moduleColour :=
  ObjectProperty.homMk (⟨(⟨((fun j => if j = i then some (0 : Fin 1) else none), fun _ => [i]),
      fun _ => List.nodup_singleton _,
      fun j (t : Fin 1) => by
        refine List.mem_singleton.trans ?_
        change j = i ↔ (if j = i then some (0 : Fin 1) else none) = some t
        rw [Subsingleton.elim t 0]
        split <;> simp_all,
      fun _ _ t _ => Set.mem_univ t,
      fun _ _ => ⟨[], i, rfl, hi, fun _ h => absurd h List.not_mem_nil⟩⟩,
    fun a => if a = member X i then some (0 : Fin 1) else none), fun j => by
      change (if member X j = member X i then some (0 : Fin 1) else none) =
        (if j = i then some (0 : Fin 1) else none).map _
      simp only [(member X).apply_eq_iff_eq]
      split <;> rfl⟩ : X.obj ⟶ ModuleFamily.module)

/-- The projection to a module point is coCartesian. -/
theorem isCoCartesianEdge_toModule (X : SplitFamily.{u}) {i : Fin X.obj.points.1}
    (hi : i ∈ X.obj.points.2) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (toModule X hi).hom) :=
  ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun _ => i) fun _ => rfl

end FieldTheoryResults.DefectTriple

end
