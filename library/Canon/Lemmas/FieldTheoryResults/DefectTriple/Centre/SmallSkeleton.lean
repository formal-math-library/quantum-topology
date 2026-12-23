/-
A skeleton of the category of small families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions

/-!
# The four standard small families

A small family has no point, an algebra point, a module point, or one of each.  A morphism of
small families is determined by its values at the algebra points, and every small family is
isomorphic to one of four standard ones: the empty family, the algebra colour, the module colour
and their pair.  The algebra colour and the pair have coreflections into the families without
algebra points: the unit and the insertion of the unit beside the module colour.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.SmallFamily.hom_ext_of_algebra`.
* `FieldTheoryResults.DefectTriple.SmallFamily.exists_iso_standard`.
* `FieldTheoryResults.DefectTriple.StandardFamily`, `FieldTheoryResults.DefectTriple.standardise`.
* `FieldTheoryResults.DefectTriple.SmallFamily.exists_guard`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

namespace SmallFamily

/-- The points of a small family, with their colours. -/
abbrev points (X : SmallFamily.{u}) : Pair :=
  X.obj.obj.points

/-- The morphism of the points under a morphism of small families. -/
abbrev onPoints {X Y : SmallFamily.{u}} (f : X ⟶ Y) : Pair.Hom (points X) (points Y) :=
  f.hom.hom.1.1

/-- A morphism of the points, as one of small families. -/
def homOfPoints {X Y : SmallFamily.{u}} (φ : Pair.Hom (points X) (points Y)) : X ⟶ Y :=
  ObjectProperty.homMk (SplitFamily.homOfPair φ)

/-- A list without repetition all of whose members are equal is determined by its members. -/
theorem eq_of_members_eq {α : Type} {l l' : List α} (hl : l.Nodup) (hl' : l'.Nodup)
    (hsub : ∀ a ∈ l, ∀ b ∈ l, a = b) (h : ∀ a, a ∈ l ↔ a ∈ l') : l = l' := by
  have hp := (List.perm_ext_iff_of_nodup hl hl').2 h
  match l, hl, hsub, hp with
  | [], _, _, hp => exact hp.symm.eq_nil.symm
  | [a], _, _, hp => exact (List.perm_singleton.1 hp.symm).symm
  | a :: b :: t, hl, hsub, _ =>
    exact absurd (hsub a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self))
      fun hab => (List.nodup_cons.1 hl).1 (hab ▸ List.mem_cons_self)

variable {X Y Z : SmallFamily.{u}}

/-- The module point goes to a point exactly when that is the module point of the target. -/
theorem map_module_eq_some_iff (f : X ⟶ Y) {i : Fin (points X).1} (hi : i ∈ (points X).2)
    (j : Fin (points Y).1) : (onPoints f).map i = some j ↔ j ∈ (points Y).2 := by
  refine ⟨(onPoints f).mem_of_map_eq hi, fun hj => ?_⟩
  obtain ⟨l, s, hl, hs, -⟩ := (onPoints f).exists_fibre_eq hj
  obtain rfl : s = i := X.property s i (iff_of_true hs hi)
  exact ((onPoints f).mem_fibre s j).1 (hl ▸ List.mem_append_right l List.mem_cons_self)

/-- **A morphism of small families is determined by its values at the algebra points.** -/
theorem hom_ext_of_algebra {f g : X ⟶ Y}
    (h : ∀ i, i ∉ (points X).2 → (onPoints f).map i = (onPoints g).map i) : f = g := by
  have hmap : (onPoints f).map = (onPoints g).map := funext fun i => by
    by_cases hi : i ∈ (points X).2
    · exact Option.ext fun j =>
        (map_module_eq_some_iff f hi j).trans (map_module_eq_some_iff g hi j).symm
    · exact h i hi
  refine ObjectProperty.hom_ext _ (SplitFamily.hom_ext' (Pair.Hom.ext hmap (funext fun j => ?_)))
  have hmem : ∀ a, a ∈ (onPoints f).fibre j ↔ a ∈ (onPoints g).fibre j := fun a => by
    rw [(onPoints f).mem_fibre, (onPoints g).mem_fibre, hmap]
  by_cases hj : j ∈ (points Y).2
  · obtain ⟨l, s, hl, hs, hls⟩ := (onPoints f).exists_fibre_eq hj
    obtain ⟨l', s', hl', hs', hls'⟩ := (onPoints g).exists_fibre_eq hj
    obtain rfl : s = s' := X.property s s' (iff_of_true hs hs')
    rw [hl, hl']
    refine congrArg (· ++ [s]) (eq_of_members_eq (l := l) (l' := l') ?_ ?_
      (fun a ha b hb => X.property a b (iff_of_false (hls a ha) (hls b hb))) fun a => ?_)
    · exact (List.nodup_append.1 (hl ▸ (onPoints f).nodup_fibre j)).1
    · exact (List.nodup_append.1 (hl' ▸ (onPoints g).nodup_fibre j)).1
    · have := hmem a
      rw [hl, hl', List.mem_append, List.mem_append, List.mem_singleton] at this
      exact ⟨fun ha => (this.1 (Or.inl ha)).resolve_right fun e => hls a ha (e ▸ hs),
        fun ha => (this.2 (Or.inl ha)).resolve_right fun e => hls' a ha (e ▸ hs)⟩
  · have hout : ∀ a ∈ (onPoints f).fibre j, a ∉ (points X).2 := fun a ha has =>
      hj ((onPoints f).mem_of_map_eq has (((onPoints f).mem_fibre a j).1 ha))
    exact eq_of_members_eq ((onPoints f).nodup_fibre j) ((onPoints g).nodup_fibre j)
      (fun a ha b hb => X.property a b (iff_of_false (hout a ha) (hout b hb))) hmem

/-- A family without algebra points. -/
def IsWithoutAlgebra (X : SmallFamily.{u}) : Prop :=
  ∀ i, i ∈ (points X).2

/-- Out of a family without algebra points there is at most one morphism to a family. -/
theorem hom_ext_of_isWithoutAlgebra (hX : IsWithoutAlgebra X) (f g : X ⟶ Y) : f = g :=
  hom_ext_of_algebra fun i hi => absurd (hX i) hi

/-- A bijection of the points that keeps the colours gives an isomorphism. -/
theorem nonempty_iso_of_equiv (σ : Fin (points X).1 ≃ Fin (points Y).1)
    (hσ : ∀ i, σ i ∈ (points Y).2 ↔ i ∈ (points X).2) : Nonempty (X ≅ Y) := by
  have hom : ∀ {x y : Pair} (e : Fin x.1 ≃ Fin y.1), (∀ i, e i ∈ y.2 ↔ i ∈ x.2) →
      Pair.IsHom x y ((fun i => some (e i)), fun j => [e.symm j]) := fun {x y} e he =>
    ⟨fun _ => List.nodup_singleton _,
      fun i j => List.mem_singleton.trans ⟨fun h => congrArg some (h ▸ e.apply_symm_apply j),
        fun h => by rw [← Option.some.inj h, e.symm_apply_apply]⟩,
      fun i hi j h => Option.some.inj h ▸ (he i).2 hi,
      fun j hj => ⟨[], e.symm j, rfl, (he _).1 ((e.apply_symm_apply j).symm ▸ hj),
        fun _ h => absurd h List.not_mem_nil⟩⟩
  have hσ' : ∀ j, σ.symm j ∈ (points X).2 ↔ j ∈ (points Y).2 := fun j =>
    (hσ _).symm.trans (by rw [σ.apply_symm_apply])
  exact ⟨⟨homOfPoints ⟨_, hom σ hσ⟩, homOfPoints ⟨_, hom σ.symm hσ'⟩,
    hom_ext_of_algebra fun i _ => congrArg some (σ.symm_apply_apply i),
    hom_ext_of_algebra fun i _ => congrArg some (σ.apply_symm_apply i)⟩⟩

/-- The empty family. -/
def empty : SmallFamily.{u} :=
  ⟨⟨⟨0, Pair.mk 0 ∅, id⟩, Function.bijective_id⟩, fun i => Fin.elim0 i⟩

/-- The algebra colour, as a small family. -/
def algebra : SmallFamily.{u} :=
  ⟨⟨ModuleFamily.algebra, ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩,
    fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩

/-- The pair of the algebra and the module colour, as a small family. -/
def pair : SmallFamily.{u} :=
  ⟨⟨ModuleFamily.actingPair, Function.bijective_id⟩, fun (i j : Fin 2) h => by
    have key : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b := by decide
    exact key i j (Set.mem_singleton_iff.symm.trans (h.trans Set.mem_singleton_iff))⟩

/-- The standard small families. -/
def isStandard : ObjectProperty SmallFamily.{u} :=
  fun X => X = empty ∨ X = algebra ∨ X = smallModule ∨ X = pair

/-- **Every small family is isomorphic to a standard one.** -/
theorem exists_iso_standard (X : SmallFamily.{u}) :
    ∃ Y : SmallFamily.{u}, isStandard Y ∧ Nonempty (Y ≅ X) := by
  obtain ⟨⟨⟨k, ⟨n, S⟩, idx⟩, hb⟩, hs⟩ := X
  have hs' : ∀ i j : Fin n, (i ∈ S ↔ j ∈ S) → i = j := hs
  have hn : n ≤ 2 := by
    by_contra h
    let a : Fin 3 → Fin n := fun i => ⟨i, by omega⟩
    have ha : Function.Injective a := fun i j e => Fin.ext (congrArg (fun z : Fin n => z.val) e :)
    have key : ∀ x y : Fin 3, (a x ∈ S ↔ a y ∈ S) → x = y := fun x y e => ha (hs' _ _ e)
    by_cases h₀ : a 0 ∈ S <;> by_cases h₁ : a 1 ∈ S <;> by_cases h₂ : a 2 ∈ S
    · exact absurd (key 0 1 (iff_of_true h₀ h₁)) (by decide)
    · exact absurd (key 0 1 (iff_of_true h₀ h₁)) (by decide)
    · exact absurd (key 0 2 (iff_of_true h₀ h₂)) (by decide)
    · exact absurd (key 1 2 (iff_of_false h₁ h₂)) (by decide)
    · exact absurd (key 1 2 (iff_of_true h₁ h₂)) (by decide)
    · exact absurd (key 0 2 (iff_of_false h₀ h₂)) (by decide)
    · exact absurd (key 0 1 (iff_of_false h₀ h₁)) (by decide)
    · exact absurd (key 0 1 (iff_of_false h₀ h₁)) (by decide)
  interval_cases n
  · exact ⟨empty, Or.inl rfl, nonempty_iso_of_equiv (Equiv.refl _) fun i => Fin.elim0 i⟩
  · by_cases h : (0 : Fin 1) ∈ S
    · refine ⟨smallModule, Or.inr (Or.inr (Or.inl rfl)), nonempty_iso_of_equiv (Equiv.refl _)
        fun (i : Fin 1) => ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact iff_of_true h (Set.mem_univ _)
    · refine ⟨algebra, Or.inr (Or.inl rfl), nonempty_iso_of_equiv (Equiv.refl _)
        fun (i : Fin 1) => ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact iff_of_false h id
  · refine ⟨pair, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    by_cases h : (1 : Fin 2) ∈ S
    · refine nonempty_iso_of_equiv (Equiv.refl _) fun (i : Fin 2) => ?_
      change i ∈ S ↔ i ∈ ({1} : Set (Fin 2))
      rw [Set.mem_singleton_iff]
      exact ⟨fun hi => hs' i 1 (iff_of_true hi h), fun hi => hi ▸ h⟩
    · refine nonempty_iso_of_equiv (Y := ⟨⟨⟨k, ⟨2, S⟩, idx⟩, hb⟩, hs⟩)
        (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2) fun (i : Fin 2) => ?_
      change Equiv.swap (0 : Fin 2) 1 i ∈ S ↔ i ∈ ({1} : Set (Fin 2))
      have h₀ : (0 : Fin 2) ∈ S := by
        by_contra h₀
        exact absurd (hs' 0 1 (iff_of_false h₀ h)) (by decide)
      rw [Set.mem_singleton_iff]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact iff_of_false h (by decide)
      · rw [Equiv.swap_apply_right]
        exact iff_of_true h₀ rfl

/-- Forgetting all points. -/
def toEmpty (X : SmallFamily.{u}) : X ⟶ empty :=
  homOfPoints (Y := empty) ⟨((fun _ => none), fun j : Fin 0 => j.elim0), fun j : Fin 0 => j.elim0,
    fun _ (j : Fin 0) => j.elim0, fun _ _ (j : Fin 0) => j.elim0, fun j : Fin 0 => j.elim0⟩

/-- The unit of the algebra colour. -/
def unit : empty.{u} ⟶ algebra :=
  homOfPoints (X := empty) (Y := algebra) ⟨((fun i : Fin 0 => i.elim0), fun _ => []),
    fun _ => List.nodup_nil, fun i : Fin 0 => i.elim0, fun i : Fin 0 => i.elim0,
    fun _ h => h.elim⟩

/-- The unit inserted beside the module colour. -/
def insertUnit : smallModule.{u} ⟶ pair :=
  homOfPoints (X := smallModule) (Y := pair)
    ⟨((fun _ => some (1 : Fin 2) : Fin 1 → Option (Fin 2)),
      (fun j => if j = 1 then [0] else [] : Fin 2 → List (Fin 1))),
      (by decide : ∀ j : Fin 2, (if j = 1 then ([0] : List (Fin 1)) else []).Nodup),
      (by decide : ∀ (i : Fin 1) (j : Fin 2),
        i ∈ (if j = 1 then ([0] : List (Fin 1)) else []) ↔ some (1 : Fin 2) = some j),
      fun (i : Fin 1) _ (j : Fin 2) h => Set.mem_singleton_iff.2 (Option.some.inj h).symm,
      fun (j : Fin 2) (hj : j ∈ ({1} : Set (Fin 2))) =>
        ⟨[], (0 : Fin 1), by rw [Set.mem_singleton_iff.1 hj]; rfl, Set.mem_univ _,
          fun _ h => absurd h List.not_mem_nil⟩⟩

/-- The action of the algebra colour on the module colour. -/
def action : pair.{u} ⟶ smallModule :=
  homOfPoints (X := pair) (Y := smallModule) ⟨_, ModuleFamily.isHom_act⟩

/-- The projection of the pair to the module colour. -/
def projection : pair.{u} ⟶ smallModule :=
  ObjectProperty.homMk (DefectTriple.toModule pair.obj (i := (1 : Fin 2)) (Set.mem_singleton _))

/-- The projection of the pair to the algebra colour. -/
def toAlgebra : pair.{u} ⟶ algebra :=
  homOfPoints (X := pair) (Y := algebra) ⟨_, ModuleFamily.isHom_toAlgebra⟩

/-- The two colours of the pair come back from the insertion of the unit. -/
theorem insertUnit_projection : insertUnit ≫ projection = 𝟙 smallModule.{u} :=
  hom_ext_of_isWithoutAlgebra (fun _ => Set.mem_univ _) _ _

/-- The unit keeps maps apart. -/
instance mono_unit : Mono unit.{u} :=
  ⟨fun f g _ => hom_ext_of_algebra fun i _ => by
    rcases (onPoints f).map i with _ | j
    · rcases (onPoints g).map i with _ | j'
      · rfl
      · exact Fin.elim0 j'
    · exact Fin.elim0 j⟩

/-- The insertion of the unit keeps maps apart. -/
instance mono_insertUnit : Mono insertUnit.{u} :=
  SplitMono.mono ⟨projection, insertUnit_projection⟩

end SmallFamily

/-- The standard small families, as a category. -/
abbrev StandardFamily : Type u :=
  SmallFamily.isStandard.{u}.FullSubcategory

open Classical in
/-- A standard family with an isomorphism to a small family, the family itself if it is
standard. -/
def standardIso (X : SmallFamily.{u}) : Σ Y : StandardFamily.{u}, Y.obj ≅ X :=
  if h : SmallFamily.isStandard X then ⟨⟨X, h⟩, Iso.refl X⟩
  else ⟨⟨_, (SmallFamily.exists_iso_standard X).choose_spec.1⟩,
    (SmallFamily.exists_iso_standard X).choose_spec.2.some⟩

/-- Replacing a small family by a standard one. -/
def standardise : SmallFamily.{u} ⥤ StandardFamily.{u} where
  obj X := (standardIso X).1
  map {X Y} f := ObjectProperty.homMk ((standardIso X).2.hom ≫ f ≫ (standardIso Y).2.inv)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp f g := ObjectProperty.hom_ext _ (by simp)

/-- The inclusion of the standard families. -/
abbrev standardInclusion : StandardFamily.{u} ⥤ SmallFamily.{u} :=
  SmallFamily.isStandard.ι

/-- The isomorphisms to the standard families are natural. -/
def standardCounit : standardise.{u} ⋙ standardInclusion ⟶ 𝟭 SmallFamily.{u} where
  app X := (standardIso X).2.hom
  naturality X Y f := by simp [standardise]

/-- The isomorphisms to the standard families, on the standard families. -/
def standardCounitOn : standardInclusion.{u} ⋙ standardise ⟶ 𝟭 StandardFamily.{u} where
  app X := ObjectProperty.homMk ((standardIso X.obj).2.hom)
  naturality X Y f := ObjectProperty.hom_ext _ (by simp [standardise])

namespace StandardFamily

/-- A standard family without algebra points. -/
def IsWithoutAlgebra (X : StandardFamily.{u}) : Prop :=
  SmallFamily.IsWithoutAlgebra X.obj

/-- A morphism keeps the algebra point: it sends it to an algebra point. -/
def KeepsAlgebra {X Y : StandardFamily.{u}} (f : X ⟶ Y) : Prop :=
  ∀ i, i ∉ (SmallFamily.points X.obj).2 →
    ∃ j, j ∉ (SmallFamily.points Y.obj).2 ∧ (SmallFamily.onPoints f.hom).map i = some j

/-- The empty family, as a standard one. -/
abbrev empty : StandardFamily.{u} :=
  ⟨SmallFamily.empty, Or.inl rfl⟩

/-- The algebra colour, as a standard family. -/
abbrev algebra : StandardFamily.{u} :=
  ⟨SmallFamily.algebra, Or.inr (Or.inl rfl)⟩

/-- The module colour, as a standard family. -/
abbrev module : StandardFamily.{u} :=
  ⟨smallModule, Or.inr (Or.inr (Or.inl rfl))⟩

/-- The pair, as a standard family. -/
abbrev pair : StandardFamily.{u} :=
  ⟨SmallFamily.pair, Or.inr (Or.inr (Or.inr rfl))⟩

/-- The four standard families. -/
theorem eq_cases (X : StandardFamily.{u}) :
    X = empty ∨ X = algebra ∨ X = module ∨ X = pair :=
  X.property.imp ObjectProperty.FullSubcategory.ext
    (Or.imp ObjectProperty.FullSubcategory.ext
      (Or.imp ObjectProperty.FullSubcategory.ext ObjectProperty.FullSubcategory.ext))

/-- The empty family has no algebra point. -/
theorem isWithoutAlgebra_empty : IsWithoutAlgebra empty.{u} :=
  fun i => Fin.elim0 i

/-- The module colour has no algebra point. -/
theorem isWithoutAlgebra_module : IsWithoutAlgebra module.{u} :=
  fun _ => Set.mem_univ _

/-- The algebra colour has an algebra point. -/
theorem not_isWithoutAlgebra_algebra : ¬ IsWithoutAlgebra algebra.{u} :=
  fun h => h (0 : Fin 1)

/-- The pair has an algebra point. -/
theorem not_isWithoutAlgebra_pair : ¬ IsWithoutAlgebra pair.{u} :=
  fun h => absurd (Set.mem_singleton_iff.1 (h (0 : Fin 2))) (zero_ne_one (α := Fin 2))

/-- Out of a family without algebra points there is at most one morphism to a family. -/
theorem hom_ext_of_isWithoutAlgebra {X Y : StandardFamily.{u}} (hX : IsWithoutAlgebra X)
    (f g : X ⟶ Y) : f = g :=
  ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_isWithoutAlgebra hX _ _)

/-- Keeping the algebra point composes. -/
theorem KeepsAlgebra.comp {X Y Z : StandardFamily.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : KeepsAlgebra f) (hg : KeepsAlgebra g) : KeepsAlgebra (f ≫ g) := fun i hi => by
  obtain ⟨j, hj, hfj⟩ := hf i hi
  obtain ⟨k, hk, hgk⟩ := hg j hj
  refine ⟨k, hk, ?_⟩
  change ((SmallFamily.onPoints f.hom).map i).bind (SmallFamily.onPoints g.hom).map = _
  rw [hfj]
  exact hgk

/-- **The guards.**  A family with an algebra point has a monomorphism from a family without one
through which all morphisms from such families factor. -/
theorem exists_guard (Y : StandardFamily.{u}) (hY : ¬ IsWithoutAlgebra Y) :
    ∃ (Z : StandardFamily.{u}) (f : Z ⟶ Y), IsWithoutAlgebra Z ∧ Mono f ∧
      ∀ {X : StandardFamily.{u}}, IsWithoutAlgebra X → ∀ g : X ⟶ Y, ∃ k : X ⟶ Z, k ≫ f = g := by
  rcases eq_cases Y with rfl | rfl | rfl | rfl
  · exact absurd isWithoutAlgebra_empty hY
  · refine ⟨empty, ObjectProperty.homMk SmallFamily.unit, isWithoutAlgebra_empty,
      standardInclusion.mono_of_mono_map (inferInstanceAs (Mono SmallFamily.unit)),
      fun {X} hX g => ⟨ObjectProperty.homMk (SmallFamily.toEmpty X.obj),
        hom_ext_of_isWithoutAlgebra hX _ _⟩⟩
  · exact absurd isWithoutAlgebra_module hY
  · refine ⟨module, ObjectProperty.homMk SmallFamily.insertUnit, isWithoutAlgebra_module,
      standardInclusion.mono_of_mono_map (inferInstanceAs (Mono SmallFamily.insertUnit)),
      fun {X} hX g => ?_⟩
    obtain ⟨l, s, -, hs, -⟩ :=
      (SmallFamily.onPoints g.hom).exists_fibre_eq (j := (1 : Fin 2)) (Set.mem_singleton _)
    rcases eq_cases X with rfl | rfl | rfl | rfl
    · exact Fin.elim0 s
    · exact absurd hX not_isWithoutAlgebra_algebra
    · exact ⟨𝟙 _, hom_ext_of_isWithoutAlgebra hX _ _⟩
    · exact absurd hX not_isWithoutAlgebra_pair

/-- Between families with an algebra point, the morphisms through a family without one are those
that do not keep it. -/
theorem exists_fac_iff {X Y : StandardFamily.{u}} (hX : ¬ IsWithoutAlgebra X)
    (hY : ¬ IsWithoutAlgebra Y) (f : X ⟶ Y) :
    (∃ (Z : StandardFamily.{u}) (g : X ⟶ Z) (h : Z ⟶ Y), IsWithoutAlgebra Z ∧ g ≫ h = f) ↔
      ¬ KeepsAlgebra f := by
  constructor
  · rintro ⟨Z, g, h, hZ, rfl⟩ hk
    obtain ⟨i, hi⟩ : ∃ i, i ∉ (SmallFamily.points X.obj).2 := by
      by_contra he
      exact hX fun i => by_contra fun hi => he ⟨i, hi⟩
    obtain ⟨j, hj, e⟩ := hk i hi
    change ((SmallFamily.onPoints g.hom).map i).bind (SmallFamily.onPoints h.hom).map = _ at e
    obtain ⟨z, -, ez⟩ := Option.bind_eq_some_iff.1 e
    exact hj ((SmallFamily.onPoints h.hom).mem_of_map_eq (hZ z) ez)
  · intro hk
    obtain ⟨i, hi, hik⟩ : ∃ i, i ∉ (SmallFamily.points X.obj).2 ∧
        ∀ j, j ∉ (SmallFamily.points Y.obj).2 →
          (SmallFamily.onPoints f.hom).map i ≠ some j := by
      simpa [KeepsAlgebra] using hk
    rcases eq_cases Y with rfl | rfl | rfl | rfl
    · exact absurd isWithoutAlgebra_empty hY
    · refine ⟨empty, ObjectProperty.homMk (SmallFamily.toEmpty X.obj),
        ObjectProperty.homMk SmallFamily.unit, isWithoutAlgebra_empty, ?_⟩
      refine ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra fun i' hi' => ?_)
      obtain rfl : i' = i := X.obj.property i' i (iff_of_false hi' hi)
      refine (rfl : _ = (none : Option (Fin 1))).trans ?_
      rcases hm : (SmallFamily.onPoints f.hom).map i' with _ | j
      · rfl
      · exact absurd hm (hik j (Set.notMem_empty j))
    · exact absurd isWithoutAlgebra_module hY
    · rcases eq_cases X with rfl | rfl | rfl | rfl
      · exact Fin.elim0 i
      · obtain ⟨l, s, -, hs, -⟩ :=
          (SmallFamily.onPoints f.hom).exists_fibre_eq (j := (1 : Fin 2)) (Set.mem_singleton _)
        exact hs.elim
      · exact absurd isWithoutAlgebra_module hX
      · change Fin 2 at i
        have hi₀ : i = (0 : Fin 2) := by
          rcases Fin.exists_fin_two.1 ⟨(i : Fin 2), rfl⟩ with rfl | rfl
          · rfl
          · exact absurd (Set.mem_singleton _) hi
        rcases hm : (SmallFamily.onPoints f.hom).map i with _ | (j : Fin 2)
        · refine ⟨module, ObjectProperty.homMk SmallFamily.projection,
            ObjectProperty.homMk SmallFamily.insertUnit, isWithoutAlgebra_module, ?_⟩
          refine ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra fun i' hi' => ?_)
          obtain rfl : i' = i := SmallFamily.pair.{u}.property i' i (iff_of_false hi' hi)
          obtain rfl : i' = (0 : Fin 2) := hi₀
          exact hm.symm
        · have hj : j = 1 := by
            rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
            · exact absurd hm (hik _ fun e =>
                absurd (Set.mem_singleton_iff.1 e) (zero_ne_one (α := Fin 2)))
            · rfl
          refine ⟨module, ObjectProperty.homMk SmallFamily.action,
            ObjectProperty.homMk SmallFamily.insertUnit, isWithoutAlgebra_module, ?_⟩
          refine ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra fun i' hi' => ?_)
          obtain rfl : i' = i := SmallFamily.pair.{u}.property i' i (iff_of_false hi' hi)
          obtain rfl : i' = (0 : Fin 2) := hi₀
          exact (congrArg some hj.symm).trans hm.symm

/-- The identity keeps the algebra point. -/
theorem keepsAlgebra_id (X : StandardFamily.{u}) : KeepsAlgebra (𝟙 X) :=
  fun i hi => ⟨i, hi, rfl⟩

end StandardFamily

end FieldTheoryResults.DefectTriple

end
