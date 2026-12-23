/-
CoCartesian morphisms of families of colours of left modules.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitFamilies

/-!
# CoCartesian morphisms of families

A morphism of families of colours of left modules is coCartesian exactly when every point of the
target has one preimage.  Between split families such a morphism forgets to one of the same kind
and respects the projections to the module points (Lurie, *Higher algebra*, 4.2.2.4).

## Main results

* `FieldTheoryResults.DefectTriple.exists_fibre_singleton`.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_split_map`.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_dropModules_map`.
* `FieldTheoryResults.DefectTriple.exists_comp_toModule`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- Under a coCartesian morphism every point of the target has one preimage. -/
theorem exists_fibre_singleton {X Y : ModuleFamily.{u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f)) :
    ∃ ι : Fin Y.points.1 → Fin X.points.1, ∀ j, f.1.1.fibre j = [ι j] := by
  have hP := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor
    (ModuleFamily.toPushforward X f.1.2)).1 (ModuleFamily.isCoCartesianEdge_toPushforward X f.1.2)
  have hF := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor f).1 hf
  have hid : ∀ a : Option (Fin Y.card), a.bind some = a := fun a => by cases a <;> rfl
  obtain ⟨h, ⟨hh₁, hh₂⟩, -⟩ := hP f some (funext fun a => hid (f.1.2 a))
  obtain ⟨h', ⟨hh'₁, hh'₂⟩, -⟩ := hF (ModuleFamily.toPushforward X f.1.2) some
    (funext fun a => hid (f.1.2 a))
  have e₁ : h ≫ h' = 𝟙 _ := (hP (ModuleFamily.toPushforward X f.1.2) some
    (funext fun a => hid (f.1.2 a))).unique
      ⟨funext fun a => (congrArg (fun w => (w a).bind h'.1.2) hh₁).trans
        ((Option.bind_some ..).trans (congrFun hh'₁ a)), by rw [← Category.assoc, hh₂, hh'₂]⟩
      ⟨rfl, Category.comp_id _⟩
  have hmap : ∀ t, (h.1.1.map t).bind h'.1.1.map = some t := fun t =>
    congrArg (fun k => k.1.1.map t) e₁
  have e₂ : h' ≫ h = 𝟙 _ := (hF f some (funext fun a => hid (f.1.2 a))).unique
      ⟨funext fun a => (congrArg (fun w => (w a).bind h.1.2) hh'₁).trans
        ((Option.bind_some ..).trans (congrFun hh₁ a)), by rw [← Category.assoc, hh'₂, hh₂]⟩
      ⟨rfl, Category.comp_id _⟩
  have hmap' : ∀ j, (h'.1.1.map j).bind h.1.1.map = some j := fun j =>
    congrArg (fun k => k.1.1.map j) e₂
  choose t ht using fun j => Option.bind_eq_some_iff.1 (hmap' j)
  refine ⟨fun j => ((Fintype.equivFin (ModuleFamily.Kept X f.1.2)).symm (t j)).1, fun j => ?_⟩
  have hone : h.1.1.fibre j = [t j] := by
    have hmem : ∀ s, s ∈ h.1.1.fibre j ↔ s = t j := fun s => by
      rw [h.1.1.mem_fibre]
      refine ⟨fun hs => ?_, fun hs => hs ▸ (ht j).2⟩
      have := hmap s
      rw [hs, Option.bind_some, (ht j).1] at this
      exact (Option.some.inj this).symm
    exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (h.1.1.nodup_fibre j)
      (List.nodup_singleton _)).2 fun s => (hmem s).trans List.mem_singleton.symm)
  have hfib := congrArg (fun k : X ⟶ Y => k.1.1.fibre j) hh₂
  change (h.1.1.fibre j).flatMap (ModuleFamily.toPushforward X f.1.2).1.1.fibre = f.1.1.fibre j
    at hfib
  rw [hone, List.flatMap_singleton] at hfib
  exact hfib.symm

/-- Splitting keeps coCartesian morphisms. -/
theorem isCoCartesianEdge_split_map {X Y : ModuleFamily.{u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f)) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (split.map f).hom) := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton f hf
  exact ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ ι hι

/-- Forgetting the module colours keeps coCartesian morphisms. -/
theorem isCoCartesianEdge_dropModules_map {X Y : SplitFamily.{u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f.hom)) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (dropModules.map f).hom) := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton f.hom hf
  have hnat := congrArg (fun k : X ⟶ dropModules.obj Y => k.hom.1.1.fibre)
    (dropUnit.naturality f)
  have hone : ∀ t, ∃ s, (dropModules.map f).hom.1.1.fibre t = [s] := fun t => by
    have h : [((Fintype.equivFin (AlgebraPoint Y)).symm t).1].flatMap f.hom.1.1.fibre =
        ((dropModules.map f).hom.1.1.fibre t).flatMap (toDropModules X).hom.1.1.fibre :=
      congrFun hnat t
    rw [List.flatMap_singleton, hι] at h
    have hlen := congrArg List.length h.symm
    change (((dropModules.map f).hom.1.1.fibre t).flatMap fun s =>
      [((Fintype.equivFin (AlgebraPoint X)).symm s).1]).length = 1 at hlen
    have key : ∀ {α β : Type} (l : List α) (g : α → β),
        (l.flatMap fun s => [g s]).length = l.length := fun l g => by
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, ih]
    exact List.length_eq_one_iff.1 ((key _ _).symm.trans hlen)
  choose ι' hι' using hone
  exact ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ ι' hι'

/-- A coCartesian morphism followed by the projection to a module point is the projection to a
module point. -/
theorem exists_comp_toModule {X Y : SplitFamily.{u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f.hom))
    {j : Fin Y.obj.points.1} (hj : j ∈ Y.obj.points.2) :
    ∃ (i : Fin X.obj.points.1) (hi : i ∈ X.obj.points.2),
      f ≫ toModule Y hj = toModule X hi := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton f.hom hf
  obtain ⟨l, s, hl, hs, -⟩ := f.hom.1.1.exists_fibre_eq hj
  obtain rfl : ι j = s :=
    (List.mem_singleton.1 (hι j ▸ hl ▸ List.mem_append_right l List.mem_cons_self)).symm
  have hij : ∀ k, f.hom.1.1.map k = some j ↔ k = ι j := fun k => by
    rw [← f.hom.1.1.mem_fibre, hι, List.mem_singleton]
  have hmap : ∀ k, ((f.hom.1.1.map k).bind fun t => if t = j then some (0 : Fin 1) else none) =
      if k = ι j then some (0 : Fin 1) else none := fun k => by
    by_cases hk : k = ι j
    · rw [if_pos hk, (hij k).2 hk, Option.bind_some, if_pos rfl]
    · rw [if_neg hk]
      rcases h : f.hom.1.1.map k with _ | t
      · rfl
      · rw [Option.bind_some, if_neg fun e => hk ((hij k).1 (h.trans (congrArg some e)))]
  refine ⟨ι j, hs, ObjectProperty.hom_ext _
    (ModuleFamily.hom_ext (funext hmap) (funext fun _ => ?_) (funext fun a => ?_))⟩
  · change [j].flatMap f.hom.1.1.fibre = [ι j]
    rw [List.flatMap_singleton, hι]
  · obtain ⟨k, rfl⟩ := (member X).surjective a
    change ((f.hom.1.2 (X.obj.index k)).bind fun b =>
      if b = member Y j then some (0 : Fin 1) else none) =
      if member X k = member X (ι j) then some (0 : Fin 1) else none
    rw [f.hom.2 k, Option.bind_map]
    refine Eq.trans ?_ ((hmap k).trans (by simp only [(member X).apply_eq_iff_eq]))
    refine congrArg (f.hom.1.1.map k).bind (funext fun t => ?_)
    exact if_congr (member Y).apply_eq_iff_eq rfl rfl

end FieldTheoryResults.DefectTriple

end
