import Canon.CobordismLow.DimensionOne.Proofs.Lists.Family
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.EqToHom

/-!
# The groupoid of families of lists and the diagram of their nerves

A morphism of families renames the crossings: it keeps levels and signs and carries the
components with each label onto those with the same label.  Maps of labels and of levels act
strictly functorially, so the nerves of these groupoids form a diagram on `Γ × Δᵒᵖ`.

## Main definitions

* `Lists.Family.Hom`, the groupoid `Lists.Family m k`.
* `Lists.pullFunctor φ θ`: the functor of maps of labels and of levels.
* `Lists.listsDiagram`: the diagram of nerves.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Lists

variable {k k' k'' m m' m'' : ℕ}

namespace Family

/-- A morphism of families: a renaming of the crossings which carries the components with each
label onto those with the same label, and is the identity off the family. -/
@[ext]
structure Hom (F G : Family m k) where
  /-- The map of crossings. -/
  toFun : Pt k → Pt k
  mark_eq : ∀ p, (toFun p).1 = p.1
  outside : ∀ p, p ∉ F.points → toFun p = p
  image_lists : ∀ β, List.map toFun '' (F.lists β : Set (List (Pt k))) = G.lists β
  injOn : Set.InjOn toFun F.points

variable {F G H : Family m k}

/-- A morphism maps components to components. -/
theorem Hom.map_mem (f : Hom F G) {β : Fin m} {l : List (Pt k)} (hl : l ∈ F.lists β) :
    l.map f.toFun ∈ G.lists β :=
  Finset.mem_coe.1 (f.image_lists β ▸ Set.mem_image_of_mem _ (Finset.mem_coe.2 hl))

/-- Every component of the target is the image of one of the source. -/
theorem Hom.exists_map_eq (f : Hom F G) {β : Fin m} {c : List (Pt k)} (hc : c ∈ G.lists β) :
    ∃ l ∈ F.lists β, l.map f.toFun = c := by
  have := Finset.mem_coe.2 hc
  rw [← f.image_lists β] at this
  exact this

/-- A morphism maps crossings to crossings. -/
theorem Hom.map_point (f : Hom F G) {p : Pt k} (hp : p ∈ F.points) : f.toFun p ∈ G.points :=
  let ⟨_, _, hl, hpl⟩ := hp
  mem_points (f.map_mem hl) (List.mem_map_of_mem hpl)

/-- Every crossing of the target is the image of one of the source. -/
theorem Hom.exists_point_eq (f : Hom F G) {q : Pt k} (hq : q ∈ G.points) :
    ∃ p ∈ F.points, f.toFun p = q := by
  obtain ⟨β, c, hc, hq⟩ := hq
  obtain ⟨l, hl, rfl⟩ := f.exists_map_eq hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact ⟨p, mem_points hl hp, rfl⟩

/-- Morphisms equal on the crossings of the source are equal. -/
theorem Hom.ext_points {f g : Hom F G} (h : Set.EqOn f.toFun g.toFun F.points) : f = g := by
  refine Hom.ext (funext fun p => ?_)
  by_cases hp : p ∈ F.points
  · exact h hp
  · rw [f.outside p hp, g.outside p hp]

/-- The identity morphism. -/
def Hom.id (F : Family m k) : Hom F F where
  toFun p := p
  mark_eq _ := rfl
  outside _ _ := rfl
  image_lists β := by simp
  injOn := Function.injective_id.injOn

open scoped Classical in
/-- The composite of two morphisms. -/
noncomputable def Hom.comp (f : Hom F G) (g : Hom G H) : Hom F H where
  toFun p := if p ∈ F.points then g.toFun (f.toFun p) else p
  mark_eq p := by
    split_ifs
    · rw [g.mark_eq, f.mark_eq]
    · rfl
  outside p hp := if_neg hp
  image_lists β := by
    rw [← g.image_lists β, ← f.image_lists β, Set.image_image]
    refine Set.image_congr fun l hl => ?_
    rw [List.map_map]
    exact List.map_congr_left fun p hp => if_pos (mem_points (Finset.mem_coe.1 hl) hp)
  injOn p hp q hq e := by
    simp only [if_pos hp, if_pos hq] at e
    exact f.injOn hp hq (g.injOn (f.map_point hp) (f.map_point hq) e)

open scoped Classical in
/-- The inverse of a morphism. -/
noncomputable def Hom.inv (f : Hom F G) : Hom G F where
  toFun q := if h : q ∈ G.points then (f.exists_point_eq h).choose else q
  mark_eq q := by
    split_ifs with h
    · have := f.mark_eq (f.exists_point_eq h).choose
      rw [(f.exists_point_eq h).choose_spec.2] at this
      exact this.symm
    · rfl
  outside q hq := dif_neg hq
  image_lists β := by
    rw [← f.image_lists β, Set.image_image]
    refine (Set.image_congr fun l hl => ?_).trans (Set.image_id _)
    rw [List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id l)
    have hpF := mem_points (Finset.mem_coe.1 hl) hp
    have h := f.map_point hpF
    simp only [Function.comp_apply, dif_pos h, _root_.id]
    exact f.injOn (f.exists_point_eq h).choose_spec.1 hpF (f.exists_point_eq h).choose_spec.2
  injOn q hq q' hq' e := by
    simp only [dif_pos hq, dif_pos hq'] at e
    rw [← (f.exists_point_eq hq).choose_spec.2, e, (f.exists_point_eq hq').choose_spec.2]

noncomputable instance instCategory : Category.{0} (Family m k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext_points fun _ hp => if_pos hp
  comp_id f := Hom.ext_points fun _ hp => if_pos hp
  assoc {F G H J} f g h := Hom.ext_points fun p hp => by
    simp only [Hom.comp, if_pos hp, if_pos (f.map_point hp)]

/-- A composite acts as the composite on the crossings of its source. -/
theorem toFun_comp (f : F ⟶ G) (g : G ⟶ H) {p : Pt k} (hp : p ∈ F.points) :
    Hom.toFun (f ≫ g) p = Hom.toFun g (Hom.toFun f p) :=
  if_pos hp

/-- A morphism between equal families acts as itself. -/
theorem toFun_eqToHom_comp {F' G' : Family m k} (h : F = F') (g : F' ⟶ G') (h' : G' = G)
    (p : Pt k) : Hom.toFun (eqToHom h ≫ g ≫ eqToHom h') p = Hom.toFun g p := by
  subst h h'
  simp

/-- Morphisms equal on the crossings of the source are equal. -/
theorem hom_ext {f g : F ⟶ G} (h : ∀ p ∈ F.points, Hom.toFun f p = Hom.toFun g p) : f = g :=
  Hom.ext_points h

noncomputable instance instGroupoid : Groupoid.{0} (Family m k) where
  inv f := Hom.inv f
  inv_comp {F G} f := by
    refine hom_ext fun q hq => (toFun_comp _ _ hq).trans ?_
    change f.toFun ((Hom.inv f).toFun q) = q
    simp only [Hom.inv, dif_pos hq]
    exact (Hom.exists_point_eq f hq).choose_spec.2
  comp_inv {F G} f := by
    refine hom_ext fun p hp => (toFun_comp _ _ hp).trans ?_
    change (Hom.inv f).toFun (f.toFun p) = p
    have h := Hom.map_point f hp
    simp only [Hom.inv, dif_pos h]
    exact f.injOn (Hom.exists_point_eq f h).choose_spec.1 hp
      (Hom.exists_point_eq f h).choose_spec.2

/-- The renaming seen by new levels. -/
def pullFun (θ : Fin (k' + 1) →o Fin (k + 1)) (f : Pt k → Pt k) (q : Pt k') : Pt k' :=
  (q.1, (f ((θ q.1.1, q.1.2), q.2)).2)

/-- Pieces of a renamed component are the renamed pieces. -/
theorem pieces_map_renaming (θ : Fin (k' + 1) →o Fin (k + 1)) {f : Pt k → Pt k}
    (hf : ∀ p, (f p).1 = p.1) (l : List (Pt k)) :
    pieces θ (l.map f) = (pieces θ l).map (List.map (pullFun θ f)) := by
  have h : pullSeq θ (l.map f) = (pullSeq θ l).map (pullFun θ f) := by
    simp only [pullSeq, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    simp only [runCrossing, List.map_map, hf]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨h₁, h₂⟩ := mem_run hj
    simp [pullFun, h₁, h₂]
  rw [pieces, h, split, cutAfter_map]
  rfl

open scoped Classical in
/-- The image of a morphism under maps of labels and of levels. -/
noncomputable def Hom.pull (φ : Fin m → Option (Fin m')) (θ : Fin (k' + 1) →o Fin (k + 1))
    (f : Hom F G) : Hom (F.pull φ θ) (G.pull φ θ) where
  toFun q := if q ∈ (F.pull φ θ).points then pullFun θ f.toFun q else q
  mark_eq q := by split_ifs <;> rfl
  outside q hq := if_neg hq
  image_lists β' := by
    ext c
    simp only [Set.mem_image, Finset.mem_coe, mem_lists_pull]
    constructor
    · rintro ⟨d, ⟨β, hβ, l, hl, hd⟩, rfl⟩
      refine ⟨β, hβ, _, f.map_mem hl, ?_⟩
      rw [pieces_map_renaming θ f.mark_eq, List.mem_map]
      exact ⟨d, hd, List.map_congr_left fun q hq =>
        (if_pos (mem_points (mem_lists_pull.2 ⟨β, hβ, l, hl, hd⟩) hq)).symm⟩
    · rintro ⟨β, hβ, c', hc', hc⟩
      obtain ⟨l, hl, rfl⟩ := f.exists_map_eq hc'
      rw [pieces_map_renaming θ f.mark_eq, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact ⟨d, ⟨β, hβ, l, hl, hd⟩, List.map_congr_left fun q hq =>
        if_pos (mem_points (mem_lists_pull.2 ⟨β, hβ, l, hl, hd⟩) hq)⟩
  injOn q hq q' hq' e := by
    simp only [if_pos hq, if_pos hq'] at e
    have h₁ : q.1 = q'.1 := (congrArg Prod.fst e :)
    have h₂ : (f.toFun ((θ q.1.1, q.1.2), q.2)).2 = (f.toFun ((θ q'.1.1, q'.1.2), q'.2)).2 :=
      (congrArg Prod.snd e :)
    have := f.injOn (exists_of_mem_points_pull hq) (exists_of_mem_points_pull hq')
      (Prod.ext (by rw [f.mark_eq, f.mark_eq, h₁]) h₂)
    exact Prod.ext h₁ (congrArg Prod.snd this :)

end Family

open scoped Classical in
/-- The functor of families of a map of labels and a map of levels. -/
noncomputable def pullFunctor (φ : Fin m → Option (Fin m')) (θ : Fin (k' + 1) →o Fin (k + 1)) :
    Family m k ⥤ Family m' k' where
  obj F := F.pull φ θ
  map f := Family.Hom.pull φ θ f
  map_id F := Family.hom_ext fun q hq => by
    change (if q ∈ (F.pull φ θ).points then _ else _) = _
    rw [if_pos hq]
    rfl
  map_comp {F G H} f g := Family.hom_ext fun q hq => by
    have hq' := Family.Hom.map_point (Family.Hom.pull φ θ f) hq
    have hmem := Family.exists_of_mem_points_pull hq
    rw [Family.toFun_comp _ _ hq]
    simp only [Family.Hom.pull, if_pos hq] at hq' ⊢
    rw [if_pos hq']
    simp only [Family.pullFun, Family.toFun_comp _ _ hmem]
    refine congrArg (fun p => (q.1, (Family.Hom.toFun g p).2)) (Prod.ext ?_ rfl)
    exact Family.Hom.mark_eq f _

/-- The value of an image of a morphism at a crossing of its source. -/
theorem toFun_pullFunctor_map {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    {F G : Family m k} (f : F ⟶ G) {q : Pt k'} (hq : q ∈ (F.pull φ θ).points) :
    Family.Hom.toFun ((pullFunctor φ θ).map f) q = Family.pullFun θ (Family.Hom.toFun f) q := by
  classical exact if_pos hq

/-- The identity maps give the identity functor. -/
theorem pullFunctor_id (m k : ℕ) :
    pullFunctor some OrderHom.id = 𝟭 (Family m k) := by
  refine CategoryTheory.Functor.ext (fun _ => Family.pull_id) ?_
  intro F G f
  refine Family.hom_ext fun q hq => ?_
  rw [toFun_pullFunctor_map f hq]
  refine Eq.trans ?_ (Family.toFun_eqToHom_comp _ _ _ q).symm
  exact Prod.ext (Family.Hom.mark_eq f q).symm rfl

/-- Composites of maps give composites of functors. -/
theorem pullFunctor_comp (φ : Fin m → Option (Fin m')) (ψ : Fin m' → Option (Fin m''))
    (θ : Fin (k' + 1) →o Fin (k + 1)) (η : Fin (k'' + 1) →o Fin (k' + 1)) :
    pullFunctor (fun β => (φ β).bind ψ) (θ.comp η) = pullFunctor φ θ ⋙ pullFunctor ψ η := by
  refine CategoryTheory.Functor.ext (fun F => (Family.pull_pull φ ψ θ η).symm) ?_
  intro F G f
  refine Family.hom_ext fun q hq => ?_
  have hq' : q ∈ ((pullFunctor φ θ ⋙ pullFunctor ψ η).obj F).points := by
    change q ∈ ((F.pull φ θ).pull ψ η).points
    rw [Family.pull_pull]
    exact hq
  rw [toFun_pullFunctor_map f hq]
  refine Eq.trans ?_ (Family.toFun_eqToHom_comp _ _ _ q).symm
  refine Eq.trans ?_ (toFun_pullFunctor_map (φ := ψ) ((pullFunctor φ θ).map f) hq').symm
  refine Prod.ext rfl ?_
  change (Family.Hom.toFun f _).2 = (Family.Hom.toFun ((pullFunctor φ θ).map f) _).2
  rw [toFun_pullFunctor_map f (Family.exists_of_mem_points_pull hq')]
  rfl

/-- The labels of a map of Segal's category, as a partial map. -/
def labelMap {a b : SegalGamma} (f : a ⟶ b) (i : Fin a) : Option (Fin b) :=
  (HigherCat.Bridge.toCanonGamma.map f).toFun i

/-- The groupoids of families, functorial in labels and levels. -/
noncomputable def listsCat : Index ⥤ Cat.{0, 0} where
  obj d := Cat.of (Family d.1 ((d.2.unop 0).len))
  map u := (pullFunctor (labelMap u.1) (u.2.unop 0).toOrderHom).toCatHom
  map_id d := by
    refine Cat.Hom.ext (Eq.trans ?_ (pullFunctor_id _ _))
    have h : labelMap (𝟙 d.1) = some := funext fun i => finSuccEquiv_succ i
    change pullFunctor (labelMap (𝟙 d.1)) OrderHom.id = _
    rw [h]
  map_comp {d d' d''} u v := by
    refine Cat.Hom.ext (Eq.trans ?_ (pullFunctor_comp _ _ _ _))
    have h : labelMap (u.1 ≫ v.1) = fun β => (labelMap u.1 β).bind (labelMap v.1) := by
      funext β
      simp only [labelMap]
      rw [Functor.map_comp]
      rfl
    change pullFunctor (labelMap (u.1 ≫ v.1))
      ((u.2.unop 0).toOrderHom.comp (v.2.unop 0).toOrderHom) = _
    rw [h]

/-- The diagram of the nerves of the groupoids of families. -/
noncomputable def listsDiagram : Diagram :=
  listsCat ⋙ nerveFunctor

end CobordismLow.DimensionOne.Lists
