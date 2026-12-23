import Canon.CobordismLow.DimensionOne.Proofs.Lists.Renaming

/-!
# Renaming by a permutation of the names

A permutation of the names acts on families of lists and on their renamings, commuting strictly
with changes of labels and of levels.  So it gives a map of the diagram of lists to itself, and
facts about components with some names transport to any other names.

## Main definitions

* `Lists.Family.rename e`: a family with the names changed by a permutation.
* `Lists.renameLists e`: the map of the diagram of lists.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Lists

variable {k k' m m' : ℕ} (e : Name ≃ Name)

/-- Renaming the entries keeps shapes. -/
theorem shape_map_name {α β : Type*} (f : α → β) (l : List (Crossing k α)) :
    shape (l.map (Prod.map id f)) = shape l :=
  (List.map_map ..).trans rfl

namespace Family

/-- A named crossing with another name. -/
def renamePt : Pt k ↪ Pt k :=
  ⟨Prod.map id e, Function.injective_id.prodMap e.injective⟩

/-- A family with the names changed by a permutation. -/
def rename (F : Family m k) : Family m k where
  lists β := (F.lists β).map
    ⟨List.map (renamePt e), List.map_injective_iff.2 (renamePt e).injective⟩
  isList β l hl := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hl
    exact isList_shape_iff.1 ((shape_map_name e c).symm ▸ isList_shape_iff.2 (F.isList β c hc))
  nodup β l hl := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hl
    have h := (F.nodup β c hc).map (Function.injective_id.prodMap e.injective)
    rw [List.map_map] at h
    change ((c.map (renamePt e)).map site).Nodup
    rw [List.map_map]
    exact h
  eq_of_site β β' l hl l' hl' p hp q hq h := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hl
    obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 hl'
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨rfl, rfl⟩ := F.eq_of_site β β' c hc c' hc' p hp' q hq'
      (Prod.ext (congrArg Prod.fst h :) (e.injective (congrArg Prod.snd h :)))
    exact ⟨rfl, rfl⟩

variable {e} {F G : Family m k}

/-- The lists of a renamed family are the renamed lists. -/
theorem mem_lists_rename {β : Fin m} {l : List (Pt k)} :
    l ∈ (F.rename e).lists β ↔ ∃ c ∈ F.lists β, c.map (Prod.map id e) = l :=
  Finset.mem_map

/-- The crossings of a renamed family. -/
theorem mem_points_rename {p : Pt k} :
    p ∈ (F.rename e).points ↔ ((p.1, e.symm p.2) : Pt k) ∈ F.points := by
  constructor
  · rintro ⟨β, _, hl, hp⟩
    obtain ⟨c, hc, rfl⟩ := mem_lists_rename.1 hl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨β, c, hc, by simpa⟩
  · rintro ⟨β, c, hc, hp⟩
    exact ⟨β, _, mem_lists_rename.2 ⟨c, hc, rfl⟩, List.mem_map.2 ⟨_, hp, by simp⟩⟩

/-- A renamed family seen by other labels and levels is the renamed one seen by them. -/
theorem pull_rename (φ : Fin m → Option (Fin m')) (θ : Fin (k' + 1) →o Fin (k + 1)) :
    (F.rename e).pull φ θ = (F.pull φ θ).rename e := by
  refine Family.ext (funext fun β' ↦ Finset.ext fun l ↦ ?_)
  simp only [mem_lists_pull, mem_lists_rename]
  constructor
  · rintro ⟨β, hβ, _, ⟨c, hc, rfl⟩, hl⟩
    rw [pieces_map, List.mem_map] at hl
    obtain ⟨d, hd, rfl⟩ := hl
    exact ⟨d, ⟨β, hβ, c, hc, hd⟩, rfl⟩
  · rintro ⟨d, ⟨β, hβ, c, hc, hd⟩, rfl⟩
    exact ⟨β, hβ, _, ⟨c, hc, rfl⟩, pieces_map θ _ c ▸ List.mem_map_of_mem hd⟩

/-- The renamed morphism. -/
def Hom.rename (e : Name ≃ Name) (f : Hom F G) : Hom (F.rename e) (G.rename e) where
  toFun p := (p.1, e (f.toFun (p.1, e.symm p.2)).2)
  mark_eq _ := rfl
  outside p hp := by
    rw [f.outside _ fun h ↦ hp (mem_points_rename.2 h)]
    simp
  image_lists β := by
    ext l
    simp only [Set.mem_image, Finset.mem_coe, mem_lists_rename]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨_, f.map_mem hc, ?_⟩
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ by simp [Prod.map, f.mark_eq p]
    · rintro ⟨_, hd, rfl⟩
      obtain ⟨c, hc, rfl⟩ := f.exists_map_eq hd
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ by simp [Prod.map, f.mark_eq p]
  injOn p hp q hq h := by
    have h₁ : p.1 = q.1 := (congrArg Prod.fst h :)
    have h₂ := e.injective (congrArg Prod.snd h :)
    have := f.injOn (mem_points_rename.1 hp) (mem_points_rename.1 hq)
      (Prod.ext (by rw [f.mark_eq, f.mark_eq, h₁]) h₂)
    exact Prod.ext h₁ (e.symm.injective (congrArg Prod.snd this :))

end Family

open Family

/-- The functor of renaming by a permutation of the names. -/
noncomputable def renameFunctor : Family m k ⥤ Family m k where
  obj F := F.rename e
  map f := Hom.rename e f
  map_id F := hom_ext fun p _ ↦ Prod.ext rfl (e.apply_symm_apply p.2)
  map_comp {F G H} f g := hom_ext fun p hp ↦ by
    refine Eq.trans ?_ (toFun_comp _ _ hp).symm
    change (p.1, e (Hom.toFun (f ≫ g) (p.1, e.symm p.2)).2) =
      (p.1, e (Hom.toFun g (p.1, e.symm (e (Hom.toFun f (p.1, e.symm p.2)).2))).2)
    rw [toFun_comp _ _ (mem_points_rename.1 hp), e.symm_apply_apply]
    exact congrArg (fun q ↦ (p.1, e (Hom.toFun g q).2)) (Prod.ext (Hom.mark_eq f _) rfl)

/-- Renaming commutes with changes of labels and of levels. -/
theorem pullFunctor_renameFunctor (φ : Fin m → Option (Fin m'))
    (θ : Fin (k' + 1) →o Fin (k + 1)) :
    renameFunctor e ⋙ pullFunctor φ θ = pullFunctor φ θ ⋙ renameFunctor e := by
  refine CategoryTheory.Functor.ext (fun F ↦ pull_rename (F := F) φ θ) fun F G f ↦
    hom_ext fun p hp ↦ ?_
  refine Eq.trans ?_ (toFun_eqToHom_comp _ _ _ p).symm
  refine (toFun_pullFunctor_map ((renameFunctor e).map f) hp).trans ?_
  have hp' : ((p.1, e.symm p.2) : Pt k') ∈ (F.pull φ θ).points :=
    mem_points_rename.1 (pull_rename (F := F) φ θ ▸ hp)
  exact congrArg (fun q : Pt k' ↦ ((p.1, e q.2) : Pt k')) (toFun_pullFunctor_map f hp').symm

/-- The map of the diagram of lists of renaming by a permutation of the names. -/
noncomputable def renameLists : listsDiagram ⟶ listsDiagram :=
  Functor.whiskerRight ({
    app := fun _ ↦ (renameFunctor e).toCatHom
    naturality := fun _ _ _ ↦ Cat.Hom.ext (pullFunctor_renameFunctor e _ _).symm } :
      listsCat ⟶ listsCat) nerveFunctor

end CobordismLow.DimensionOne.Lists
