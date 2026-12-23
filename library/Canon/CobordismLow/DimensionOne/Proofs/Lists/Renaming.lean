import Canon.CobordismLow.DimensionOne.Proofs.Lists.Groupoid
import Canon.CobordismLow.DimensionOne.Proofs.Lists.Key
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Families up to renaming

A morphism of families is the same as a bijection of the components with each label that keeps
their shapes, so a family is determined up to isomorphism by the shapes of its components, and
every list of shapes occurs.

## Main definitions

* `Lists.Family.homEquiv`: morphisms as bijections of components keeping the shapes.
* `Lists.Family.ofShapes`: a family with given shapes.

## Main results

* `Lists.stage_eq_of_shape`, `Lists.Family.Hom.shape_map`: renamings keep stages and shapes.
-/

open CategoryTheory

namespace CobordismLow.DimensionOne.Lists

variable {α β : Type*} {k m : ℕ}

/-- Renamed walks are walks. -/
theorem walk_map_iff (f : α → β) {a b : ℕ} {l : List (Crossing k α)} :
    Walk a (l.map (Prod.map id f)) b ↔ Walk a l b := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih => simp [ih]

/-- A sequence is a component exactly when its shape is. -/
theorem isList_shape_iff {l : List (Crossing k α)} : IsList (shape l) ↔ IsList l := by
  unfold shape IsList
  simp only [walk_map_iff, split_map]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h, List.map_singleton]⟩
  obtain ⟨c, hc, -⟩ := List.map_eq_singleton_iff.1 h
  rw [hc, ← List.flatten_singleton (l := c), ← hc, split, flatten_cutAfter]

/-- The shapes of components decide their stages. -/
theorem stage_eq_of_shape {l l' : List (Crossing k α)} (h : shape l = shape l') :
    stage l = stage l' := by
  rw [stage, stage, ← turns_shape l, ← turns_shape l', ← startsUp_shape l, ← startsUp_shape l', h]

/-- The shapes of components decide their cores. -/
theorem core_eq_of_shape {l l' : List (Crossing k α)} (h : shape l = shape l') :
    core l = core l' := by
  rw [core, core, ← turns_shape l, ← turns_shape l', ← startsUp_shape l, ← startsUp_shape l', h]

namespace Family

variable {F G : Family m k}

/-- A morphism keeps shapes. -/
theorem Hom.shape_map (f : Hom F G) (l : List (Pt k)) : shape (l.map f.toFun) = shape l := by
  simp only [shape, List.map_map]
  exact List.map_congr_left fun p _ => Prod.ext (f.mark_eq p) rfl

/-- The bijection of components under a morphism. -/
noncomputable def Hom.listEquiv (f : Hom F G) (i : Fin m) :
    {l // l ∈ F.lists i} ≃ {l // l ∈ G.lists i} :=
  Equiv.ofBijective (fun l => ⟨l.1.map f.toFun, f.map_mem l.2⟩)
    ⟨fun l l' e => by
      have hne := (F.isList _ _ l.2).ne_nil
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
      have he : l.1.map f.toFun = l'.1.map f.toFun := congrArg Subtype.val e
      obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (he ▸ List.mem_map_of_mem (f := f.toFun) hp)
      have := f.injOn (mem_points l'.2 hq) (mem_points l.2 hp) hqp
      exact Subtype.ext (F.eq_of_site _ _ _ l.2 _ l'.2 _ hp _ hq (congrArg site this.symm)).2,
    fun c => by
      obtain ⟨l, hl, e⟩ := f.exists_map_eq c.2
      exact ⟨⟨l, hl⟩, Subtype.ext e⟩⟩

/-- The crossing that corresponds to one under bijections of components. -/
private def Rel (e : ∀ i, {l // l ∈ F.lists i} ≃ {l // l ∈ G.lists i}) (p q : Pt k) : Prop :=
  ∃ i, ∃ l : {l // l ∈ F.lists i}, ∃ n : ℕ, l.1[n]? = some p ∧ (e i l).1[n]? = some q

/-- Bijections of components keeping the shapes come from one renaming. -/
theorem exists_hom (e : ∀ i, {l // l ∈ F.lists i} ≃ {l // l ∈ G.lists i})
    (h : ∀ i l, shape (e i l).1 = shape l.1) :
    ∃ f : Hom F G, ∀ i (l : {l // l ∈ F.lists i}), l.1.map f.toFun = (e i l).1 := by
  classical
  have hlen : ∀ i l, (e i l).1.length = l.1.length := fun i l => by
    simpa [shape] using congrArg List.length (h i l)
  have huniq : ∀ p q q', Rel e p q → Rel e p q' → q = q' := by
    rintro p q q' ⟨i, l, n, hp, hq⟩ ⟨i', l', n', hp', hq'⟩
    obtain ⟨hn, hp⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨hn', hp'⟩ := List.getElem?_eq_some_iff.1 hp'
    obtain ⟨rfl, hl⟩ := F.eq_of_site _ _ _ l.2 _ l'.2 p (hp ▸ List.getElem_mem hn) p
      (hp' ▸ List.getElem_mem hn') rfl
    obtain rfl := Subtype.ext hl
    obtain rfl : n = n' :=
      ((F.nodup _ _ l.2).of_map _).getElem_inj_iff.1 (hp.trans hp'.symm)
    exact Option.some.inj (hq.symm.trans hq')
  set g : Pt k → Pt k := fun p => if hq : ∃ q, Rel e p q then hq.choose else p with hg
  have hget : ∀ {p q}, Rel e p q → g p = q := fun {p q} hr => by
    simp only [hg, dif_pos (show ∃ q, Rel e p q from ⟨q, hr⟩)]
    exact huniq _ _ _ (Exists.choose_spec (⟨q, hr⟩ : ∃ q, Rel e p q)) hr
  have hmap : ∀ i (l : {l // l ∈ F.lists i}), l.1.map g = (e i l).1 := fun i l => by
    refine List.ext_getElem (by simp [hlen]) fun n h₁ h₂ => ?_
    rw [List.getElem_map]
    exact hget ⟨i, l, n, by simp, by simp⟩
  have hrel : ∀ {p}, p ∈ F.points → Rel e p (g p) := fun {p} hp => by
    obtain ⟨i, l, hl, hpl⟩ := hp
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hpl
    refine ⟨i, ⟨l, hl⟩, n, by simp, ?_⟩
    rw [← hmap i ⟨l, hl⟩, List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some]
  refine ⟨⟨g, fun p => ?_, fun p hp => ?_, fun i => ?_, fun p hp p' hp' hpp => ?_⟩, hmap⟩
  · by_cases hq : ∃ q, Rel e p q
    · obtain ⟨q, hr⟩ := hq
      obtain ⟨i, l, n, hp, hq⟩ := id hr
      have := congrArg (fun s => (s[n]?).map Prod.fst) (h i l)
      simp only [shape, List.getElem?_map, hp, hq, Option.map_some, Prod.map_fst, id_eq,
        Option.some.injEq] at this
      rw [hget hr, this]
    · simp only [hg, dif_neg hq]
  · refine dif_neg fun hq => hp ?_
    obtain ⟨q, i, l, n, hpl, -⟩ := hq
    exact mem_points l.2 (List.mem_of_getElem? hpl)
  · ext c
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact Finset.mem_coe.2 (hmap i ⟨l, hl⟩ ▸ (e i ⟨l, hl⟩).2)
    · intro hc
      refine ⟨((e i).symm ⟨c, hc⟩).1, ((e i).symm ⟨c, hc⟩).2, ?_⟩
      rw [hmap i ((e i).symm ⟨c, hc⟩), Equiv.apply_symm_apply]
  · obtain ⟨i, l, n, hl, hq⟩ := hrel hp
    obtain ⟨i', l', n', hl', hq'⟩ := hrel hp'
    rw [← hpp] at hq'
    obtain ⟨rfl, hee⟩ := G.eq_of_site _ _ _ (e i l).2 _ (e i' l').2 _ (List.mem_of_getElem? hq) _
      (List.mem_of_getElem? hq') rfl
    obtain rfl := (e i).injective (Subtype.ext hee)
    obtain ⟨hn, hq⟩ := List.getElem?_eq_some_iff.1 hq
    obtain ⟨hn', hq'⟩ := List.getElem?_eq_some_iff.1 hq'
    obtain rfl : n = n' :=
      ((G.nodup _ _ (e i l).2).of_map _).getElem_inj_iff.1 (hq.trans hq'.symm)
    exact Option.some.inj (hl.symm.trans hl')

/-- Morphisms are the bijections of components that keep the shapes. -/
noncomputable def homEquiv :
    (F ⟶ G) ≃ {e : ∀ i, {l // l ∈ F.lists i} ≃ {l // l ∈ G.lists i} //
      ∀ i l, shape (e i l).1 = shape l.1} :=
  Equiv.ofBijective (fun f => ⟨Hom.listEquiv f, fun _ _ => Hom.shape_map f _⟩)
    ⟨fun f g e => hom_ext fun p ⟨i, l, hl, hp⟩ => by
      have := congrArg Subtype.val
        (congrArg (fun t => t i ⟨l, hl⟩) (congrArg Subtype.val e))
      exact List.map_inj_left.1 this p hp,
    fun e => by
      obtain ⟨f, hf⟩ := exists_hom e.1 e.2
      exact ⟨f, Subtype.ext (funext fun i => Equiv.ext fun l => Subtype.ext (hf i l))⟩⟩

/-- The name of a crossing of a model family: its label, component and place. -/
noncomputable def modelName (i n p : ℕ) : Name := fun _ => (Nat.pair i (Nat.pair n p) : ℝ)

/-- Different places have different names. -/
theorem modelName_inj {i n p i' n' p' : ℕ} (h : modelName i n p = modelName i' n' p') :
    i = i' ∧ n = n' ∧ p = p' := by
  simpa [modelName, Nat.pair_eq_pair] using congrFun h 0

/-- A component of a model family. -/
noncomputable def modelList (L : Fin m → List (List (Crossing k Unit))) (i : Fin m)
    (n : Fin (L i).length) : List (Pt k) :=
  (L i)[n].mapIdx fun p c => (c.1, modelName i n p)

/-- A component of a model family has the given shape. -/
theorem shape_modelList (L : Fin m → List (List (Crossing k Unit))) (i : Fin m)
    (n : Fin (L i).length) : shape (modelList L i n) = (L i)[n] := by
  refine List.ext_getElem (by simp [shape, modelList]) fun p h₁ h₂ => ?_
  simp [shape, modelList]

open scoped Classical in
/-- A family with the given shapes of components. -/
noncomputable def ofShapes (L : Fin m → List (List (Crossing k Unit)))
    (hL : ∀ i, ∀ l ∈ L i, IsList l) : Family m k where
  lists i := Finset.univ.image (modelList L i)
  isList i l hl := by
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hl
    exact isList_shape_iff.1 (by rw [shape_modelList]; exact hL i _ (List.getElem_mem n.2))
  nodup i l hl := by
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hl
    refine List.nodup_iff_injective_getElem.2 fun a b e => Fin.ext ?_
    simp only [List.getElem_map, modelList, List.getElem_mapIdx, site] at e
    exact (modelName_inj (congrArg Prod.snd e)).2.2
  eq_of_site i i' l hl l' hl' p hp q hq e := by
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨n', -, rfl⟩ := Finset.mem_image.1 hl'
    obtain ⟨a, _, rfl⟩ := List.mem_mapIdx.1 hp
    obtain ⟨a', _, rfl⟩ := List.mem_mapIdx.1 hq
    obtain ⟨hi, hn, -⟩ := modelName_inj (congrArg Prod.snd e)
    obtain rfl := Fin.ext hi
    exact ⟨rfl, by rw [Fin.ext hn]⟩

/-- The components of a model family are numbered, with their shapes. -/
theorem exists_equiv_ofShapes (L : Fin m → List (List (Crossing k Unit)))
    (hL : ∀ i, ∀ l ∈ L i, IsList l) (i : Fin m) :
    ∃ e : Fin (L i).length ≃ {l // l ∈ (ofShapes L hL).lists i},
      ∀ n, shape (e n).1 = (L i)[n] := by
  classical
  refine ⟨Equiv.ofBijective
    (fun n => ⟨modelList L i n, Finset.mem_image_of_mem _ (Finset.mem_univ n)⟩)
    ⟨fun n n' e => ?_, fun l => ?_⟩, fun n => shape_modelList L i n⟩
  · have e' : modelList L i n = modelList L i n' := congrArg Subtype.val e
    have hne : (L i)[n] ≠ [] := (hL i _ (List.getElem_mem n.2)).ne_nil
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
      (show modelList L i n ≠ [] by simpa [modelList] using hne)
    obtain ⟨a, _, rfl⟩ := List.mem_mapIdx.1 hc
    obtain ⟨a', _, e''⟩ := List.mem_mapIdx.1 (e' ▸ hc)
    exact Fin.ext (modelName_inj (congrArg Prod.snd e'')).2.1.symm
  · obtain ⟨n, -, hn⟩ := Finset.mem_image.1 l.2
    exact ⟨n, Subtype.ext hn⟩

end Family

end CobordismLow.DimensionOne.Lists
