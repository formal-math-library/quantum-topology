/-
Split families with a letter at each algebra colour.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitFamilies
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Split families with a letter at each algebra colour

A lettered family is a finite set of letters with a split family of colours of left modules whose
algebra colours carry distinct letters.  A morphism is a morphism of the letters in the
associative operad with one of the families that multiplies letters only in their order.  Over
the letters this is a fibred category: the pullback along a morphism puts in place of an algebra
colour those of the letters over its letter.  A split family is lettered by its own algebra
colours (Lurie, *Higher algebra*, 4.7.1).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Letters`, `FieldTheoryResults.DefectTriple.LetteredFamily`, with the functors
  `toLetters` and `toFamily`, and `isFibered_toLetters`.
* `FieldTheoryResults.DefectTriple.ownLetters`: a split family with its own letters, a section of
  `toFamily`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The finite sets of letters, with the morphisms of the associative operad. -/
abbrev Letters : Type u :=
  InducedCategory Pair fun n : ULift.{u} ℕ => Pair.mk n.down ∅

namespace SplitFamily

/-- The points of a split family. -/
abbrev Points (X : SplitFamily.{u}) : Type :=
  Fin X.obj.points.1

/-- A morphism of the points, as one of split families. -/
def homOfPair {X Y : SplitFamily.{u}} (φ : Pair.Hom X.obj.points Y.obj.points) : X ⟶ Y :=
  ObjectProperty.homMk (⟨(φ, fun a => (φ.map ((member X).symm a)).map (member Y)), fun i =>
    congrArg (fun j => (φ.map j).map (member Y)) ((member X).symm_apply_apply i)⟩ :
      X.obj ⟶ Y.obj)

/-- Morphisms of split families are those of their points. -/
theorem hom_ext' {X Y : SplitFamily.{u}} {f g : X ⟶ Y} (h : f.hom.1.1 = g.hom.1.1) : f = g :=
  ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext h (funext fun a => by
    obtain ⟨i, rfl⟩ := (member X).surjective a
    exact (f.hom.2 i).trans ((congrArg (fun φ => (Pair.Hom.map φ i).map Y.obj.index) h).trans
      (g.hom.2 i).symm))))

open Classical in
/-- The split family on given points with given module colours. -/
def ofPoints (ι : Type) [Fintype ι] (isModule : ι → Prop) : SplitFamily.{u} :=
  ⟨⟨Fintype.card ι, Pair.mk _ {i | isModule ((Fintype.equivFin ι).symm i)}, id⟩,
    Function.bijective_id⟩

end SplitFamily

open SplitFamily

/-- A set of letters with a split family whose algebra colours carry distinct letters. -/
structure LetteredFamily : Type u where
  /-- The letters. -/
  letters : Letters.{u}
  /-- The family. -/
  family : SplitFamily.{u}
  /-- The letter of an algebra colour. -/
  label : Points family → Option (Fin letters.down)
  /-- The points without letter are the module colours. -/
  label_eq_none_iff : ∀ i, label i = none ↔ i ∈ family.obj.points.2
  /-- The letters are distinct. -/
  label_injective : ∀ i j l, label i = some l → label j = some l → i = j

namespace LetteredFamily

/-- A point is an algebra colour when it has a letter. -/
theorem notMem_of_label_eq (x : LetteredFamily.{u}) {i : Points x.family}
    {l : Fin x.letters.down} (h : x.label i = some l) : i ∉ x.family.obj.points.2 := fun hi =>
  Option.some_ne_none _ (h.symm.trans ((x.label_eq_none_iff i).2 hi))

/-- An algebra colour has a letter. -/
theorem exists_label_eq (x : LetteredFamily.{u}) {i : Points x.family}
    (hi : i ∉ x.family.obj.points.2) : ∃ l, x.label i = some l :=
  Option.ne_none_iff_exists'.1 fun h => hi ((x.label_eq_none_iff i).1 h)

/-- A morphism of lettered families: one of the letters and one of the families, the letters of
the preimages of an algebra colour being, in their order, among those over its letter. -/
@[ext]
structure Hom (x y : LetteredFamily.{u}) where
  /-- On the letters. -/
  onLetters : x.letters ⟶ y.letters
  /-- On the families. -/
  onFamily : x.family ⟶ y.family
  /-- The letters are multiplied in their order. -/
  sublist : ∀ t l, y.label t = some l →
    ((onFamily.hom.1.1.fibre t).filterMap x.label).Sublist (onLetters.hom.fibre l)

/-- A list is a sublist of an equal one. -/
theorem sublist_of_eq {α : Type} {l l' : List α} (h : l = l') : l.Sublist l' :=
  h ▸ List.Sublist.refl l

/-- A sublist of a list without repetition is determined by its members. -/
theorem eq_of_sublist_of_mem_iff {α : Type} {L l₁ l₂ : List α} (hL : L.Nodup)
    (h₁ : l₁.Sublist L) (h₂ : l₂.Sublist L) (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction L generalizing l₁ l₂ with
  | nil => rw [List.sublist_nil.1 h₁, List.sublist_nil.1 h₂]
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
    cases h₁ with
    | cons _ h₁ => cases h₂ with
      | cons _ h₂ => exact ih hL h₁ h₂ h
      | cons_cons _ h₂ => exact absurd (h₁.subset ((h a).2 List.mem_cons_self)) ha
    | @cons_cons m₁ _ _ h₁ => cases h₂ with
      | cons _ h₂ => exact absurd (h₂.subset ((h a).1 List.mem_cons_self)) ha
      | @cons_cons m₂ _ _ h₂ =>
        refine congrArg (a :: ·) (ih hL h₁ h₂ fun b => ?_)
        by_cases hb : b = a
        · subst hb
          exact ⟨fun hb => absurd (h₁.subset hb) ha, fun hb => absurd (h₂.subset hb) ha⟩
        · simpa [hb] using h b

/-- A sublist of blocks whose members lie in one block is a sublist of that block. -/
theorem sublist_of_sublist_flatMap {α β : Type} {L : List α} (hL : L.Nodup) (φ : α → List β)
    {l : List β} (h : l.Sublist (L.flatMap φ)) {k : α} (hl : ∀ b ∈ l, b ∈ φ k)
    (hφ : ∀ b j, b ∈ φ j → b ∈ φ k → j = k) : l.Sublist (φ k) := by
  induction L generalizing l with
  | nil => exact List.sublist_nil.1 h ▸ List.nil_sublist _
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
    rw [List.flatMap_cons] at h
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 h
    by_cases hak : a = k
    · subst hak
      obtain rfl : l₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by
        obtain ⟨j, hj, hbj⟩ := List.mem_flatMap.1 (h₂.subset hb)
        exact ha (hφ b j hbj (hl b (List.mem_append_right _ hb)) ▸ hj)
      rwa [List.append_nil]
    · obtain rfl : l₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb =>
        hak (hφ b a (h₁.subset hb) (hl b (List.mem_append_left _ hb)))
      exact ih hL h₂ hl

/-- Selecting from lists selected in blocks gives a sublist of the blocks. -/
theorem flatMap_sublist {α β γ : Type} (L : List α) (h : α → Option γ) (φ : α → List β)
    (ψ : γ → List β) (hL : ∀ a ∈ L, ∃ c, h a = some c ∧ (φ a).Sublist (ψ c)) :
    (L.flatMap φ).Sublist ((L.filterMap h).flatMap ψ) := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a L ih =>
    obtain ⟨c, hc, hac⟩ := hL a List.mem_cons_self
    rw [List.flatMap_cons, List.filterMap_cons_some hc, List.flatMap_cons]
    exact hac.append (ih fun a' ha' => hL a' (List.mem_cons_of_mem _ ha'))

/-- Lists of labelled points with the same labels are equal. -/
theorem filterMap_label_injective (x : LetteredFamily.{u}) :
    ∀ {L₁ L₂ : List (Points x.family)}, (∀ i ∈ L₁, i ∉ x.family.obj.points.2) →
      (∀ i ∈ L₂, i ∉ x.family.obj.points.2) →
        L₁.filterMap x.label = L₂.filterMap x.label → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: L₂, _, h₂, h => by
    obtain ⟨l, hl⟩ := x.exists_label_eq (h₂ b List.mem_cons_self)
    rw [List.filterMap_cons_some hl] at h
    simp at h
  | a :: L₁, [], h₁, _, h => by
    obtain ⟨l, hl⟩ := x.exists_label_eq (h₁ a List.mem_cons_self)
    rw [List.filterMap_cons_some hl] at h
    simp at h
  | a :: L₁, b :: L₂, h₁, h₂, h => by
    obtain ⟨l, hl⟩ := x.exists_label_eq (h₁ a List.mem_cons_self)
    obtain ⟨m, hm⟩ := x.exists_label_eq (h₂ b List.mem_cons_self)
    rw [List.filterMap_cons_some hl, List.filterMap_cons_some hm] at h
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    exact congrArg₂ _ (x.label_injective a b _ hl hm) (filterMap_label_injective x
      (fun i hi => h₁ i (List.mem_cons_of_mem _ hi))
      (fun i hi => h₂ i (List.mem_cons_of_mem _ hi)) h')

/-- The preimages of an algebra colour are algebra colours. -/
theorem notMem_of_mem_fibre {X Y : SplitFamily.{u}} (f : X ⟶ Y) {t : Points Y}
    (ht : t ∉ Y.obj.points.2) {i : Points X} (hi : i ∈ f.hom.1.1.fibre t) :
    i ∉ X.obj.points.2 := fun him =>
  ht (f.hom.1.1.mem_of_map_eq him ((f.hom.1.1.mem_fibre i t).1 hi))

/-- The category of lettered families. -/
instance category : Category.{0} LetteredFamily.{u} where
  Hom := Hom
  id x :=
    { onLetters := 𝟙 _
      onFamily := 𝟙 _
      sublist := fun t l h => by
        change ([t].filterMap x.label).Sublist [l]
        rw [List.filterMap_cons_some h]
        exact List.Sublist.refl _ }
  comp {x y z} φ ψ :=
    { onLetters := φ.onLetters ≫ ψ.onLetters
      onFamily := φ.onFamily ≫ ψ.onFamily
      sublist := fun t l h => by
        change (((ψ.onFamily.hom.1.1.fibre t).flatMap φ.onFamily.hom.1.1.fibre).filterMap
          x.label).Sublist ((ψ.onLetters.hom.fibre l).flatMap φ.onLetters.hom.fibre)
        rw [List.filterMap_flatMap]
        refine (flatMap_sublist _ y.label _ φ.onLetters.hom.fibre fun s hs => ?_).trans
          ((ψ.sublist t l h).flatMap _)
        obtain ⟨m, hm⟩ := y.exists_label_eq
          (notMem_of_mem_fibre ψ.onFamily (z.notMem_of_label_eq h) hs)
        exact ⟨m, hm, φ.sublist s m hm⟩ }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The functor that keeps the letters. -/
def toLetters : LetteredFamily.{u} ⥤ Letters.{u} where
  obj x := x.letters
  map φ := φ.onLetters

/-- The functor that forgets the letters. -/
def toFamily : LetteredFamily.{u} ⥤ SplitFamily.{u} where
  obj x := x.family
  map φ := φ.onFamily

/-- The letter of the image of an algebra colour is the image of its letter. -/
theorem map_label {x y : LetteredFamily.{u}} (φ : x ⟶ y) {i : Points x.family}
    {t : Points y.family} (h : φ.onFamily.hom.1.1.map i = some t) {l : Fin x.letters.down}
    {l' : Fin y.letters.down} (hl : x.label i = some l) (hl' : y.label t = some l') :
    φ.onLetters.hom.map l = some l' :=
  (φ.onLetters.hom.mem_fibre l l').1 ((φ.sublist t l' hl').subset
    (List.mem_filterMap.2 ⟨i, (φ.onFamily.hom.1.1.mem_fibre i t).2 h, hl⟩))

/-- A morphism is determined by the letters, the map of the points and the preimages of the
module colours. -/
theorem hom_ext_of_map {x y : LetteredFamily.{u}} {φ ψ : x ⟶ y}
    (hg : φ.onLetters = ψ.onLetters)
    (hmap : φ.onFamily.hom.1.1.map = ψ.onFamily.hom.1.1.map)
    (hmod : ∀ t ∈ y.family.obj.points.2,
      φ.onFamily.hom.1.1.fibre t = ψ.onFamily.hom.1.1.fibre t) : φ = ψ := by
  refine Hom.ext hg (hom_ext' (Pair.Hom.ext hmap (funext fun t => ?_)))
  by_cases ht : t ∈ y.family.obj.points.2
  · exact hmod t ht
  obtain ⟨l, hl⟩ := y.exists_label_eq ht
  have hmem : ∀ i, i ∈ φ.onFamily.hom.1.1.fibre t ↔ i ∈ ψ.onFamily.hom.1.1.fibre t := fun i => by
    rw [φ.onFamily.hom.1.1.mem_fibre, ψ.onFamily.hom.1.1.mem_fibre, hmap]
  refine x.filterMap_label_injective (fun i hi => notMem_of_mem_fibre _ ht hi)
    (fun i hi => notMem_of_mem_fibre _ ht hi) ?_
  exact eq_of_sublist_of_mem_iff (φ.onLetters.hom.nodup_fibre l) (φ.sublist t l hl)
    (hg ▸ ψ.sublist t l hl) fun a => by simp only [List.mem_filterMap, hmem]

section Lift

variable (y : LetteredFamily.{u}) {R : Letters.{u}} (g : R ⟶ y.letters)

/-- The points of the pullback along `g`: the letters over those of `y`, and the module colours
of `y`. -/
abbrev LiftPoint : Type :=
  {k : Fin R.down // ∃ t l, g.hom.map k = some l ∧ y.label t = some l} ⊕
    {t : Points y.family // t ∈ y.family.obj.points.2}

open Classical in
/-- The pullback of a lettered family along a morphism of letters. -/
def lift : LetteredFamily.{u} where
  letters := R
  family := SplitFamily.ofPoints (LiftPoint y g) fun p => p.isRight = true
  label i := ((Fintype.equivFin (LiftPoint y g)).symm i).elim (fun k => some k.1) fun _ => none
  label_eq_none_iff i := by
    change _ ↔ ((Fintype.equivFin (LiftPoint y g)).symm i).isRight = true
    rcases (Fintype.equivFin (LiftPoint y g)).symm i with k | t <;> simp
  label_injective i j l hi hj := by
    apply (Fintype.equivFin (LiftPoint y g)).symm.injective
    rcases h : (Fintype.equivFin (LiftPoint y g)).symm i with k | t <;>
      rcases h' : (Fintype.equivFin (LiftPoint y g)).symm j with k' | t' <;>
        simp_all
    exact Subtype.ext (hi.trans hj.symm)

/-- The colour under a point of the pullback. -/
def liftTarget : LiftPoint y g → Points y.family :=
  Sum.elim (fun k => k.2.choose) Subtype.val

/-- The letter of the colour under a letter is its image. -/
theorem label_liftTarget
    (k : {k : Fin R.down // ∃ t l, g.hom.map k = some l ∧ y.label t = some l})
    {l : Fin y.letters.down} :
    y.label (liftTarget y g (.inl k)) = some l ↔ g.hom.map k.1 = some l := by
  obtain ⟨m, hm, hm'⟩ := k.2.choose_spec
  change y.label k.2.choose = some l ↔ _
  exact (iff_of_eq (congrArg (· = some l) hm')).trans (iff_of_eq (congrArg (· = some l) hm)).symm

/-- The colour under a letter is an algebra colour. -/
theorem liftTarget_mem_iff (p : LiftPoint y g) :
    liftTarget y g p ∈ y.family.obj.points.2 ↔ p.isRight = true := by
  rcases p with k | t
  · obtain ⟨m, -, hm'⟩ := k.2.choose_spec
    exact iff_of_false (y.notMem_of_label_eq hm') Bool.false_ne_true
  · exact iff_of_true t.2 rfl

/-- The letters over the letter of a colour lie under it alone. -/
theorem liftTarget_eq {k : {k : Fin R.down // ∃ t l, g.hom.map k = some l ∧ y.label t = some l}}
    {t : Points y.family} {l : Fin y.letters.down} (hk : g.hom.map k.1 = some l)
    (ht : y.label t = some l) : liftTarget y g (.inl k) = t :=
  y.label_injective _ _ l ((label_liftTarget y g k).2 hk) ht

open Classical in
/-- The points over a colour, in their order. -/
def liftFibre (t : Points y.family) : List (Points (lift y g).family) :=
  if ht : t ∈ y.family.obj.points.2 then [Fintype.equivFin (LiftPoint y g) (.inr ⟨t, ht⟩)]
  else (g.hom.fibre (y.exists_label_eq ht).choose).filterMap fun k =>
    if hk : ∃ t l, g.hom.map k = some l ∧ y.label t = some l then
      some (Fintype.equivFin (LiftPoint y g) (.inl ⟨k, hk⟩)) else none

open Classical in
theorem mem_liftFibre (i : Points (lift y g).family) (t : Points y.family) :
    i ∈ liftFibre y g t ↔ liftTarget y g ((Fintype.equivFin (LiftPoint y g)).symm i) = t := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (LiftPoint y g)).surjective i
  rw [Equiv.symm_apply_apply, liftFibre]
  split
  · next ht =>
    refine (List.mem_singleton.trans (Fintype.equivFin (LiftPoint y g)).apply_eq_iff_eq).trans ?_
    refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
    rcases p with k | s
    · exact absurd ((liftTarget_mem_iff y g (.inl k)).1 (h.symm ▸ ht)) Bool.false_ne_true
    · exact congrArg Sum.inr (Subtype.ext h)
  · next ht =>
    have hl := (y.exists_label_eq ht).choose_spec
    refine List.mem_filterMap.trans ⟨?_, ?_⟩
    · rintro ⟨k, hk, hi⟩
      by_cases hk' : ∃ t l, g.hom.map k = some l ∧ y.label t = some l
      · replace hi := (dif_pos hk').symm.trans hi
        obtain rfl := (Fintype.equivFin (LiftPoint y g)).injective (Option.some.inj hi)
        exact liftTarget_eq y g ((g.hom.mem_fibre k _).1 hk) hl
      · exact absurd ((dif_neg hk').symm.trans hi).symm (Option.some_ne_none _)
    · intro h
      rcases p with k | s
      · exact ⟨k.1, (g.hom.mem_fibre k.1 _).2 ((label_liftTarget y g k).1 (h.symm ▸ hl)),
          dif_pos k.2⟩
      · exact absurd (h ▸ s.2) ht

open Classical in
/-- The morphism from the pullback. -/
def liftMap : lift y g ⟶ y where
  onLetters := g
  onFamily := homOfPair ⟨(fun i =>
      some (liftTarget y g ((Fintype.equivFin (LiftPoint y g)).symm i)),
      liftFibre y g), fun t => by
      change (liftFibre y g t).Nodup
      unfold liftFibre
      split
      · exact List.nodup_singleton _
      · refine List.Nodup.filterMap (fun a a' b h h' => ?_) (g.hom.nodup_fibre _)
        rw [Option.mem_def] at h h'
        by_cases ha : ∃ t l, g.hom.map a = some l ∧ y.label t = some l
        · by_cases ha' : ∃ t l, g.hom.map a' = some l ∧ y.label t = some l
          · exact congrArg Subtype.val (Sum.inl.inj ((Fintype.equivFin (LiftPoint y g)).injective
              ((Option.some.inj ((dif_pos ha).symm.trans h)).trans
                (Option.some.inj ((dif_pos ha').symm.trans h')).symm)))
          · exact absurd ((dif_neg ha').symm.trans h').symm (Option.some_ne_none _)
        · exact absurd ((dif_neg ha).symm.trans h).symm (Option.some_ne_none _),
    fun i t => (mem_liftFibre y g i t).trans Option.some_inj.symm,
    fun i hi t ht => Option.some.inj ht ▸ (liftTarget_mem_iff y g _).2 hi,
    fun t ht => ⟨[], Fintype.equivFin (LiftPoint y g) (.inr ⟨t, ht⟩), dif_pos ht, by
      change ((Fintype.equivFin (LiftPoint y g)).symm _).isRight = true
      rw [Equiv.symm_apply_apply]
      rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  sublist t l hl := by
    change ((liftFibre y g t).filterMap _).Sublist (g.hom.fibre l)
    rw [liftFibre, dif_neg (y.notMem_of_label_eq hl)]
    refine (sublist_of_eq List.filterMap_filterMap).trans ?_
    have e : (y.exists_label_eq (y.notMem_of_label_eq hl)).choose = l :=
      Option.some.inj ((y.exists_label_eq (y.notMem_of_label_eq hl)).choose_spec.symm.trans hl)
    rw [e]
    refine (sublist_of_eq (List.filterMap_congr fun k hk => ?_)).trans
      (sublist_of_eq List.filterMap_some)
    rw [dif_pos ⟨t, l, (g.hom.mem_fibre k l).1 hk, hl⟩]
    change ((Fintype.equivFin (LiftPoint y g)).symm _).elim _ _ = _
    rw [Equiv.symm_apply_apply]
    rfl

variable {y g}

/-- A point goes to a point of the pullback: the same colour of `y`, with the letters agreeing. -/
def LiftRel {x : LetteredFamily.{u}} (φ : x ⟶ y) (h : x.letters ⟶ R) (i : Points x.family)
    (p : LiftPoint y g) : Prop :=
  φ.onFamily.hom.1.1.map i = some (liftTarget y g p) ∧
    ∀ k, p = .inl k → (x.label i).bind h.hom.map = some k.1

/-- A point that is not discarded goes to exactly one point of the pullback. -/
theorem existsUnique_liftRel {x : LetteredFamily.{u}} (φ : x ⟶ y) (h : x.letters ⟶ R)
    (hφ : φ.onLetters = h ≫ g) {i : Points x.family} {t : Points y.family}
    (hi : φ.onFamily.hom.1.1.map i = some t) : ∃! p : LiftPoint y g, LiftRel φ h i p := by
  by_cases ht : t ∈ y.family.obj.points.2
  · refine ⟨.inr ⟨t, ht⟩, ⟨hi, fun _ e => absurd e Sum.inr_ne_inl⟩, fun p hp => ?_⟩
    have e : t = liftTarget y g p := Option.some.inj (hi.symm.trans hp.1)
    rcases p with k | s
    · exact absurd ((liftTarget_mem_iff y g (.inl k)).1 (e ▸ ht)) Bool.false_ne_true
    · exact congrArg Sum.inr (Subtype.ext e.symm)
  · obtain ⟨l', hl'⟩ := y.exists_label_eq ht
    obtain ⟨l, hl⟩ := x.exists_label_eq fun him => ht (φ.onFamily.hom.1.1.mem_of_map_eq him hi)
    have := map_label φ hi hl hl'
    rw [hφ] at this
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 (this : (h.hom.map l).bind g.hom.map = _)
    refine ⟨.inl ⟨k, t, l', hk', hl'⟩, ⟨hi.trans (congrArg some
      (liftTarget_eq y g (k := ⟨k, t, l', hk', hl'⟩) hk' hl').symm), ?_⟩, fun p hp => ?_⟩
    · rintro _ ⟨⟩
      rw [hl]
      exact hk
    · have e : t = liftTarget y g p := Option.some.inj (hi.symm.trans hp.1)
      rcases p with k' | s
      · have := hp.2 k' rfl
        rw [hl, Option.bind_some, hk] at this
        exact congrArg Sum.inl (Subtype.ext (Option.some.inj this).symm)
      · exact absurd (e ▸ s.2) ht

open Classical in
/-- A morphism over a composite factors through the pullback. -/
theorem exists_factor {x : LetteredFamily.{u}} (φ : x ⟶ y) (h : x.letters ⟶ R)
    (hφ : φ.onLetters = h ≫ g) :
    ∃! ψ : x ⟶ lift y g, ψ.onLetters = h ∧ ψ ≫ liftMap y g = φ := by
  let e := Fintype.equivFin (LiftPoint y g)
  let m : Points x.family → Option (Points (lift y g).family) := fun i =>
    if hi : ∃ p, LiftRel φ h i p then some (e hi.choose) else none
  have hm : ∀ i p, m i = some p ↔ LiftRel φ h i (e.symm p) := fun i p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · simp only [m] at hp
      split at hp
      · next hi =>
        obtain rfl := Option.some.inj hp
        rw [Equiv.symm_apply_apply]
        exact hi.choose_spec
      · exact absurd hp.symm (Option.some_ne_none _)
    · simp only [m]
      rw [dif_pos ⟨_, hp⟩]
      refine congrArg some (e.eq_symm_apply.1 ?_)
      exact (existsUnique_liftRel φ h hφ hp.1).unique (Exists.choose_spec _) hp
  have hmod : ∀ {i p}, m i = some p → i ∈ x.family.obj.points.2 → (e.symm p).isRight = true :=
    fun {i p} hp him => (liftTarget_mem_iff y g _).1
      (φ.onFamily.hom.1.1.mem_of_map_eq him ((hm i p).1 hp).1)
  let f : Points (lift y g).family → List (Points x.family) := fun p =>
    (φ.onFamily.hom.1.1.fibre (liftTarget y g (e.symm p))).filter fun i => m i = some p
  have hf : ∀ i p, i ∈ f p ↔ m i = some p := fun i p => by
    simp only [f, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hp => (φ.onFamily.hom.1.1.mem_fibre _ _).2 ((hm i p).1 hp).1
  have hmodfib : ∀ (p : Points (lift y g).family), (e.symm p).isRight = true →
      f p = φ.onFamily.hom.1.1.fibre (liftTarget y g (e.symm p)) := fun p hp => by
    refine List.filter_eq_self.2 fun i hi => decide_eq_true ((hm i p).2
      ⟨(φ.onFamily.hom.1.1.mem_fibre i _).1 hi, fun k hk => ?_⟩)
    rw [hk] at hp
    exact absurd hp Bool.false_ne_true
  let Φ : Pair.Hom x.family.obj.points (lift y g).family.obj.points :=
    ⟨(m, f), fun p => (φ.onFamily.hom.1.1.nodup_fibre _).filter _, hf,
      fun i hi p hp => hmod hp hi, fun p hp => by
        obtain ⟨l, s, hl, hs, hls⟩ :=
          φ.onFamily.hom.1.1.exists_fibre_eq ((liftTarget_mem_iff y g (e.symm p)).2 hp)
        exact ⟨l, s, (hmodfib p hp).trans hl, hs, hls⟩⟩
  let ψ : x ⟶ lift y g :=
    { onLetters := h
      onFamily := homOfPair Φ
      sublist := fun p k hk => by
        change ((f p).filterMap x.label).Sublist (h.hom.fibre k)
        change (e.symm p).elim (fun k => some k.1) (fun _ => none) = some k at hk
        rcases hp : e.symm p with k' | t
        · rw [hp] at hk
          obtain rfl : k'.1 = k := Option.some.inj hk
          obtain ⟨l', hl'⟩ := y.exists_label_eq (fun hm' : liftTarget y g (.inl k') ∈ _ =>
            Bool.false_ne_true ((liftTarget_mem_iff y g _).1 hm'))
          have h₁ : ((f p).filterMap x.label).Sublist
              ((g.hom.fibre l').flatMap h.hom.fibre) := by
            refine ((List.filter_sublist).filterMap _).trans ?_
            have := φ.sublist _ l' (hp.symm ▸ hl' :)
            rwa [hφ] at this
          refine sublist_of_sublist_flatMap (g.hom.nodup_fibre l') h.hom.fibre h₁
            (fun b hb => ?_) fun b j hj hk' => Option.some.inj
              (((h.hom.mem_fibre b j).1 hj).symm.trans ((h.hom.mem_fibre b _).1 hk'))
          obtain ⟨i, hi, hib⟩ := List.mem_filterMap.1 hb
          have := ((hm i p).1 ((hf i p).1 hi)).2 k' hp
          rw [hib, Option.bind_some] at this
          exact (h.hom.mem_fibre b _).2 this
        · rw [hp] at hk
          exact absurd hk.symm (Option.some_ne_none _) }
  refine ⟨ψ, ⟨rfl, hom_ext_of_map hφ.symm (funext fun i => ?_) fun t ht => ?_⟩, ?_⟩
  · change ((m i).bind fun p => some (liftTarget y g (e.symm p))) = φ.onFamily.hom.1.1.map i
    cases hmi : m i with
    | some p => exact ((hm i p).1 hmi).1.symm
    | none =>
      refine (Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_).symm
      obtain ⟨p, hp, -⟩ := existsUnique_liftRel φ h hφ ht
      exact Option.some_ne_none _
        (((hm i (e p)).2 (by rw [Equiv.symm_apply_apply]; exact hp)).symm.trans hmi)
  · change (liftFibre y g t).flatMap f = _
    rw [liftFibre, dif_pos ht]
    refine (List.flatMap_singleton _ _).trans ((hmodfib _ ?_).trans ?_) <;>
      rw [Equiv.symm_apply_apply] <;> rfl
  · rintro ψ' ⟨rfl, hψ'⟩
    have hcomp : ∀ i, (ψ'.onFamily.hom.1.1.map i).bind
        (fun p => some (liftTarget y g (e.symm p))) = φ.onFamily.hom.1.1.map i := fun i =>
      congrArg (fun k : x ⟶ y => k.onFamily.hom.1.1.map i) hψ'
    refine hom_ext_of_map rfl (funext fun i => ?_) fun p hp => ?_
    · change _ = m i
      cases hp : ψ'.onFamily.hom.1.1.map i with
      | some p =>
        refine ((hm i p).2 ⟨?_, fun k hk => ?_⟩).symm
        · have := hcomp i
          rw [hp] at this
          exact this.symm
        · have hk' : (lift y g).label p = some k.1 := by
            change (e.symm p).elim _ _ = _
            rw [hk]
            rfl
          obtain ⟨l, hl⟩ := x.exists_label_eq fun him =>
            (lift y g).notMem_of_label_eq hk' (ψ'.onFamily.hom.1.1.mem_of_map_eq him hp)
          rw [hl]
          exact map_label ψ' hp hl hk'
      | none =>
        refine (Option.eq_none_iff_forall_ne_some.2 fun p hp' => ?_).symm
        have := hcomp i
        rw [hp] at this
        exact Option.some_ne_none _ (((hm i p).1 hp').1.symm.trans this.symm)
    · have ht := (liftTarget_mem_iff y g (e.symm p)).2 hp
      have hc : (liftFibre y g (liftTarget y g (e.symm p))).flatMap ψ'.onFamily.hom.1.1.fibre =
          φ.onFamily.hom.1.1.fibre (liftTarget y g (e.symm p)) :=
        congrArg (fun k : x ⟶ y => k.onFamily.hom.1.1.fibre _) hψ'
      rw [liftFibre, dif_pos ht] at hc
      replace hc := (List.flatMap_singleton _ _).symm.trans hc
      refine Eq.trans ?_ ((hmodfib p hp).trans rfl).symm
      refine Eq.trans (congrArg ψ'.onFamily.hom.1.1.fibre ?_) hc
      refine e.symm_apply_eq.1 ?_
      have key : ∀ q : LiftPoint y g, q.isRight = true →
          ∀ hq : liftTarget y g q ∈ y.family.obj.points.2, q = .inr ⟨liftTarget y g q, hq⟩ := by
        rintro (k | s) h' hq
        · exact absurd h' Bool.false_ne_true
        · rfl
      exact key _ hp ht

end Lift

/-- The pullback is strongly cartesian. -/
theorem isStronglyCartesian_liftMap (y : LetteredFamily.{u}) {R : Letters.{u}}
    (g : R ⟶ y.letters) : toLetters.IsStronglyCartesian g (liftMap y g) where
  toIsHomLift := IsHomLift.map toLetters (liftMap y g)
  universal_property' {x} h φ _ := by
    have hφ : φ.onLetters = h ≫ g :=
      (IsHomLift.fac' toLetters (h ≫ g) φ).trans ((Category.id_comp _).trans (Category.comp_id _))
    obtain ⟨ψ, ⟨rfl, hψ⟩, huniq⟩ := exists_factor φ h hφ
    refine ⟨ψ, ⟨IsHomLift.map toLetters ψ, hψ⟩, fun ψ' hψ' => huniq ψ' ⟨?_, hψ'.2⟩⟩
    exact (@IsHomLift.fac' _ _ _ _ toLetters _ _ _ _ ψ.onLetters ψ' hψ'.1).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- Lettered families are fibred over the letters. -/
instance isFibered_toLetters : toLetters.{u}.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun y _ g =>
    ⟨lift y g, liftMap y g, isStronglyCartesian_liftMap y g⟩

/-- A split family with its algebra colours as letters. -/
def ownLettersObj (X : SplitFamily.{u}) : LetteredFamily.{u} where
  letters := ULift.up (Fintype.card (AlgebraPoint X))
  family := X
  label := dropMap X
  label_eq_none_iff i := by
    by_cases h : i ∈ X.obj.points.2 <;> simp [dropMap, h]
  label_injective i j l hi hj :=
    ((dropMap_eq_some X i l).1 hi).symm.trans ((dropMap_eq_some X j l).1 hj)

/-- Split families are lettered by their own algebra colours, functorially. -/
def ownLetters : SplitFamily.{u} ⥤ LetteredFamily.{u} where
  obj := ownLettersObj
  map {X Y} f :=
    { onLetters := InducedCategory.homMk (dropModules.map f).hom.1.1
      onFamily := f
      sublist := fun t l hl => by
        have h := congrArg (fun k : X ⟶ dropModules.obj Y => k.hom.1.1.fibre l)
          (dropUnit.naturality f)
        change [((Fintype.equivFin (AlgebraPoint Y)).symm l).1].flatMap f.hom.1.1.fibre =
          ((dropModules.map f).hom.1.1.fibre l).flatMap
            (fun s => [((Fintype.equivFin (AlgebraPoint X)).symm s).1]) at h
        replace h := ((congrArg f.hom.1.1.fibre ((dropMap_eq_some Y t l).1 hl)).symm.trans
          (List.flatMap_singleton _ _).symm).trans h
        change ((f.hom.1.1.fibre t).filterMap (dropMap X)).Sublist _
        rw [h]
        refine sublist_of_eq (List.filterMap_flatMap.trans
          ((congrArg (List.flatMap · _) (funext fun s => ?_)).trans (List.flatMap_singleton' _)))
        exact List.filterMap_cons_some ((dropMap_eq_some X _ s).2 rfl) }
  map_id X := Hom.ext (InducedCategory.hom_ext
    (congrArg (fun k => k.hom.1.1) (dropModules.map_id X))) rfl
  map_comp f g := Hom.ext (InducedCategory.hom_ext
    (congrArg (fun k => k.hom.1.1) (dropModules.map_comp f g))) rfl

/-- Forgetting the letters of a family with its own gives it back. -/
theorem ownLetters_comp_toFamily : ownLetters.{u} ⋙ toFamily = 𝟭 SplitFamily.{u} :=
  rfl

end LetteredFamily

end FieldTheoryResults.DefectTriple

end
