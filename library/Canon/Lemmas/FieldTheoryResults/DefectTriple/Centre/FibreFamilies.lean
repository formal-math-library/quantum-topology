/-
Lettered families with given letters.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFamilies
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The fibres of the lettered families over their letters

A morphism of lettered families over the identity of the letters is given by its fibres: lists
of points, one point of the same letter at most over an algebra colour, and algebra colours in
any order followed by a module colour over a module colour.  The families of some of the points
of a family receive the projection from it and, when they have all module colours, include into
it by units (Lurie, *Higher algebra*, 4.2.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.LetterFibre`, with `letterOf`, `fibreList`, `homOfFibres` and `hom_ext`.
* `FieldTheoryResults.DefectTriple.LetterFibre.part`, `toPart`, `ofPart`, with their universal properties.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily LetteredFamily

/-- The lettered families with given letters. -/
abbrev LetterFibre (S : Letters.{u}) : Type u :=
  LetteredFamily.toLetters.Fiber S

namespace LetterFibre

variable {S : Letters.{u}}

/-- The points of a family. -/
abbrev Pts (x : LetterFibre S) : Type :=
  Points x.1.family

/-- The letter of a point, none at a module colour. -/
def letterOf (x : LetterFibre S) (i : Pts x) : Option (Fin S.down) :=
  (x.1.label i).map (Fin.cast (congrArg (fun T : Letters.{u} => T.down) x.2))

/-- A point without letter is a module colour. -/
theorem letterOf_eq_none_iff (x : LetterFibre S) (i : Pts x) :
    letterOf x i = none ↔ i ∈ x.1.family.obj.points.2 :=
  Option.map_eq_none_iff.trans (x.1.label_eq_none_iff i)

/-- Different algebra colours have different letters. -/
theorem eq_of_letterOf (x : LetterFibre S) {i j : Pts x} {l : Fin S.down}
    (hi : letterOf x i = some l) (hj : letterOf x j = some l) : i = j := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hj
  obtain rfl : b = a := Fin.cast_injective _ e
  exact x.1.label_injective i j b ha hb

variable {x y : LetterFibre S}

/-- The list of points over a point of the target. -/
def fibreList (f : x ⟶ y) (t : Pts y) : List (Pts x) :=
  f.1.onFamily.hom.1.1.fibre t

/-- The lists of a composite. -/
theorem fibreList_comp {z : LetterFibre S} (f : x ⟶ y) (g : y ⟶ z) (t : Pts z) :
    fibreList (f ≫ g) t = (fibreList g t).flatMap (fibreList f) :=
  rfl

/-- No point occurs twice. -/
theorem nodup_fibreList (f : x ⟶ y) (t : Pts y) : (fibreList f t).Nodup :=
  f.1.onFamily.hom.1.1.nodup_fibre t

/-- The lists are disjoint. -/
theorem eq_of_mem_fibreList (f : x ⟶ y) {i : Pts x} {t t' : Pts y} (h : i ∈ fibreList f t)
    (h' : i ∈ fibreList f t') : t = t' :=
  Option.some.inj (((f.1.onFamily.hom.1.1.mem_fibre i t).1 h).symm.trans
    ((f.1.onFamily.hom.1.1.mem_fibre i t').1 h'))

/-- The points over an algebra colour have its letter. -/
theorem letterOf_of_mem_fibreList (f : x ⟶ y) {i : Pts x} {t : Pts y} (h : i ∈ fibreList f t)
    {l : Fin S.down} (hl : letterOf y t = some l) : letterOf x i = some l := by
  obtain ⟨⟨R, X, lx, hx₁, hx₂⟩, rfl⟩ := x
  obtain ⟨⟨R', Y, ly, hy₁, hy₂⟩, hy⟩ := y
  cases hy
  obtain ⟨φ, hφ⟩ := f
  have e : φ.onLetters = 𝟙 R := by
    have := @IsHomLift.fac' _ _ _ _ LetteredFamily.toLetters _ _ _ _ _ φ hφ
    simp only [LetteredFamily.toLetters, Category.id_comp] at this
    exact this.trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hl
  refine Option.map_eq_some_iff.2 ?_
  obtain ⟨b, hb⟩ : ∃ b, lx i = some b := LetteredFamily.exists_label_eq ⟨R, X, lx, hx₁, hx₂⟩
    (notMem_of_mem_fibre φ.onFamily (LetteredFamily.notMem_of_label_eq
      ⟨R, Y, ly, hy₁, hy₂⟩ ha) h)
  have := map_label φ ((φ.onFamily.hom.1.1.mem_fibre i t).1 h) hb ha
  rw [e] at this
  obtain rfl : b = a := Option.some.inj this
  exact ⟨b, hb, rfl⟩

/-- Over an algebra colour there is at most one point. -/
theorem fibreList_eq_of_mem (f : x ⟶ y) {i : Pts x} {t : Pts y} (h : i ∈ fibreList f t)
    {l : Fin S.down} (hl : letterOf y t = some l) : fibreList f t = [i] := by
  refine List.perm_singleton.1 ?_
  refine (List.perm_ext_iff_of_nodup (nodup_fibreList f t) (List.nodup_singleton i)).2 fun j => ?_
  exact ⟨fun hj => List.mem_singleton.2
      (eq_of_letterOf x (letterOf_of_mem_fibreList f hj hl) (letterOf_of_mem_fibreList f h hl)),
    fun hj => List.mem_singleton.1 hj ▸ h⟩

/-- Over a module colour there are algebra colours and then one module colour. -/
theorem exists_fibreList_eq (f : x ⟶ y) {t : Pts y} (ht : letterOf y t = none) :
    ∃ l s, fibreList f t = l ++ [s] ∧ letterOf x s = none ∧ ∀ i ∈ l, letterOf x i ≠ none := by
  obtain ⟨l, s, e, hs, hl⟩ :=
    f.1.onFamily.hom.1.1.exists_fibre_eq ((letterOf_eq_none_iff y t).1 ht)
  exact ⟨l, s, e, (letterOf_eq_none_iff x s).2 hs,
    fun i hi h => hl i hi ((letterOf_eq_none_iff x i).1 h)⟩

/-- Morphisms with equal lists are equal. -/
theorem hom_ext {f g : x ⟶ y} (h : ∀ t, fibreList f t = fibreList g t) : f = g := by
  refine Functor.Fiber.hom_ext (LetteredFamily.Hom.ext ?_ (hom_ext' (Pair.Hom.ext (funext
    fun i => ?_) (funext h))))
  · have e : ∀ k : x ⟶ y, k.1.onLetters = eqToHom (x.2.trans y.2.symm) := fun k => by
      have := k.2
      have := IsHomLift.fac' LetteredFamily.toLetters (𝟙 S) k.1
      simp only [LetteredFamily.toLetters, Category.id_comp] at this
      exact this.trans (eqToHom_trans _ _)
    exact (e f).trans (e g).symm
  · refine Option.ext fun t => ?_
    rw [← Pair.Hom.mem_fibre, ← Pair.Hom.mem_fibre]
    exact iff_of_eq (congrArg (i ∈ ·) (h t))

section Mk

variable (F : Pts y → List (Pts x)) (hnd : ∀ t, (F t).Nodup)
  (hdisj : ∀ {i t t'}, i ∈ F t → i ∈ F t' → t = t')
  (hlet : ∀ {i t}, i ∈ F t → ∀ {l}, letterOf y t = some l → letterOf x i = some l)
  (hmod : ∀ t, letterOf y t = none → ∃ l s, F t = l ++ [s] ∧ letterOf x s = none ∧
    ∀ i ∈ l, letterOf x i ≠ none)

open Classical in
/-- The morphism of points with given lists. -/
def pairOfFibres : Pair.Hom x.1.family.obj.points y.1.family.obj.points :=
  ⟨(fun i => if h : ∃ t, i ∈ F t then some h.choose else none, F), hnd,
    fun i t => by
      dsimp only
      constructor
      · intro hi
        rw [dif_pos ⟨t, hi⟩]
        exact congrArg some (hdisj (Exists.choose_spec (⟨t, hi⟩ : ∃ t, i ∈ F t)) hi)
      · intro hi
        split at hi
        · next h => exact Option.some.inj hi ▸ h.choose_spec
        · exact absurd hi.symm (Option.some_ne_none _),
    fun i hi t ht => by
      by_contra hmem
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 fun h => hmem ((letterOf_eq_none_iff y t).1 h)
      have hit : i ∈ F t := by
        dsimp only at ht
        split at ht
        · next h => exact Option.some.inj ht ▸ h.choose_spec
        · exact absurd ht.symm (Option.some_ne_none _)
      exact Option.some_ne_none l ((hlet hit hl).symm.trans ((letterOf_eq_none_iff x i).2 hi)),
    fun t ht => by
      obtain ⟨l, s, e, hs, hl⟩ := hmod t ((letterOf_eq_none_iff y t).2 ht)
      exact ⟨l, s, e, (letterOf_eq_none_iff x s).1 hs,
        fun i hi h => hl i hi ((letterOf_eq_none_iff x i).2 h)⟩⟩

/-- The morphism of lettered families with given lists. -/
def lettersHom : x.1 ⟶ y.1 where
  onLetters := eqToHom (x.2.trans y.2.symm)
  onFamily := homOfPair (pairOfFibres F hnd hdisj hlet hmod)
  sublist t l hl := by
    obtain ⟨⟨R, X, lx, hx₁, hx₂⟩, rfl⟩ := x
    obtain ⟨⟨R', Y, ly, hy₁, hy₂⟩, hy⟩ := y
    cases hy
    change ((F t).filterMap lx).Sublist [l]
    have h : ∀ a ∈ (F t).filterMap lx, a = l := fun a ha => by
      obtain ⟨i, hi, hia⟩ := List.mem_filterMap.1 ha
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1
        (hlet hi (l := Fin.cast rfl l) (Option.map_eq_some_iff.2 ⟨l, hl, rfl⟩))
      obtain rfl : b = l := Fin.cast_injective _ e
      exact Option.some.inj (hia.symm.trans hb)
    have hn : ((F t).filterMap lx).Nodup :=
      List.Nodup.filterMap (fun a a' b hb hb' => hx₂ a a' b hb hb') (hnd t)
    rcases hL : (F t).filterMap lx with _ | ⟨a, _ | ⟨a', L⟩⟩
    · exact List.nil_sublist _
    · rw [hL] at h
      exact h a List.mem_cons_self ▸ List.Sublist.refl _
    · rw [hL] at h hn
      exact absurd ((h a List.mem_cons_self).trans
        (h a' (List.mem_cons_of_mem _ List.mem_cons_self)).symm) fun e =>
          (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self)

/-- A morphism over the identity of the letters from its lists. -/
def homOfFibres : x ⟶ y :=
  ⟨lettersHom F hnd hdisj hlet hmod, IsHomLift.of_fac' _ _ _ x.2 y.2 (by
    change eqToHom (x.2.trans y.2.symm) = eqToHom x.2 ≫ 𝟙 S ≫ eqToHom y.2.symm
    rw [Category.id_comp, eqToHom_trans])⟩

end Mk

variable (x) (p : Pts x → Prop)

open Classical in
/-- The family of the points with a property. -/
def part : LetterFibre S :=
  ⟨{ letters := x.1.letters
     family := SplitFamily.ofPoints {i // p i} fun i => i.1 ∈ x.1.family.obj.points.2
     label := fun j => x.1.label ((Fintype.equivFin {i // p i}).symm j).1
     label_eq_none_iff := fun _ => x.1.label_eq_none_iff _
     label_injective := fun _ _ l ha hb => (Fintype.equivFin {i // p i}).symm.injective
       (Subtype.ext (x.1.label_injective _ _ l ha hb)) }, x.2⟩

open Classical in
/-- The points of the part. -/
def partEquiv : Pts (part x p) ≃ {i // p i} :=
  (Fintype.equivFin {i // p i}).symm

/-- A point of the part has the same letter. -/
theorem letterOf_part (j : Pts (part x p)) :
    letterOf (part x p) j = letterOf x (partEquiv x p j).1 :=
  rfl

/-- The projection to the part. -/
def toPart : x ⟶ part x p :=
  homOfFibres (fun j => [(partEquiv x p j).1]) (fun _ => List.nodup_singleton _)
    (fun h h' => (partEquiv x p).injective (Subtype.ext
      ((List.mem_singleton.1 h).symm.trans (List.mem_singleton.1 h'))))
    (fun h _ hl => List.mem_singleton.1 h ▸ hl)
    (fun _ hj => ⟨[], _, rfl, hj, fun _ h => absurd h List.not_mem_nil⟩)

/-- The lists of the projection. -/
theorem fibreList_toPart (j : Pts (part x p)) :
    fibreList (toPart x p) j = [(partEquiv x p j).1] :=
  rfl

variable {x p}

/-- A morphism that uses only the points of the part factors uniquely through the projection. -/
theorem existsUnique_fac_toPart (f : x ⟶ y) (h : ∀ t, ∀ i ∈ fibreList f t, p i) :
    ∃! g : part x p ⟶ y, toPart x p ≫ g = f := by
  let F : Pts y → List (Pts (part x p)) := fun t =>
    (fibreList f t).pmap (fun i hi => (partEquiv x p).symm ⟨i, hi⟩) (h t)
  have hF : ∀ t, (F t).map (fun j => (partEquiv x p j).1) = fibreList f t := fun t => by
    simp [F, List.map_pmap, List.pmap_eq_map]
  have hmem : ∀ {j t}, j ∈ F t → (partEquiv x p j).1 ∈ fibreList f t := fun {j t} hj => by
    rw [← hF t]
    exact List.mem_map_of_mem hj
  refine ⟨homOfFibres F (fun t => List.Nodup.of_map _ (hF t ▸ nodup_fibreList f t))
    (fun hi hi' => eq_of_mem_fibreList f (hmem hi) (hmem hi'))
    (fun hi l hl => letterOf_of_mem_fibreList f (hmem hi) hl)
    (fun t ht => ?_), hom_ext fun t => ?_, fun g hg => hom_ext fun t => ?_⟩
  · obtain ⟨l, s, e, hs, hl⟩ := exists_fibreList_eq f ht
    obtain ⟨L₁, L₂, eL, h₁, h₂⟩ := List.map_eq_append_iff.1 ((hF t).trans e)
    obtain ⟨s', rfl, hs'⟩ : ∃ s', L₂ = [s'] ∧ (partEquiv x p s').1 = s := by
      match L₂, h₂ with
      | [s'], h₂ => exact ⟨s', rfl, List.singleton_inj.1 h₂⟩
    exact ⟨L₁, s', eL, by rw [letterOf_part, hs']; exact hs,
      fun j hj => hl _ (h₁ ▸ List.mem_map_of_mem hj :)⟩
  · exact (List.map_eq_flatMap ..).symm.trans (hF t)
  · have e := congrArg (fibreList · t) hg
    rw [fibreList_comp, ← hF t] at e
    refine List.map_injective_iff.2 (fun a b hab => (partEquiv x p).injective (Subtype.ext hab))
      ((List.map_eq_flatMap ..).trans e)

variable (x p)

open Classical in
/-- The inclusion of a part with all module colours, by units. -/
def ofPart (hp : ∀ i, letterOf x i = none → p i) : part x p ⟶ x :=
  homOfFibres (fun t => if ht : p t then [(partEquiv x p).symm ⟨t, ht⟩] else [])
    (fun t => by split <;> simp)
    (fun {i t t'} h h' => by
      split at h <;> simp at h
      split at h' <;> simp at h'
      simpa using h.symm.trans h')
    (fun {i t} h l hl => by
      split at h <;> simp at h
      rw [h, letterOf_part, Equiv.apply_symm_apply]
      exact hl)
    (fun t ht => ⟨[], (partEquiv x p).symm ⟨t, hp t ht⟩, by rw [dif_pos (hp t ht)]; rfl,
      by rw [letterOf_part, Equiv.apply_symm_apply]; exact ht,
      fun _ h => absurd h List.not_mem_nil⟩)

/-- The list of the inclusion at a point of the part. -/
theorem fibreList_ofPart_apply (hp : ∀ i, letterOf x i = none → p i) (j : Pts (part x p)) :
    fibreList (ofPart x p hp) (partEquiv x p j).1 = [j] := by
  refine (dif_pos (partEquiv x p j).2).trans ?_
  rw [Subtype.coe_eta, Equiv.symm_apply_apply]

/-- The list of the inclusion at another point. -/
theorem fibreList_ofPart_of_not (hp : ∀ i, letterOf x i = none → p i) {t : Pts x} (ht : ¬ p t) :
    fibreList (ofPart x p hp) t = [] :=
  dif_neg ht

variable {x p}

/-- A morphism with no point over the others factors uniquely through the inclusion. -/
theorem existsUnique_fac_ofPart (hp : ∀ i, letterOf x i = none → p i) (f : y ⟶ x)
    (h : ∀ t, ¬ p t → fibreList f t = []) :
    ∃! g : y ⟶ part x p, g ≫ ofPart x p hp = f := by
  refine ⟨homOfFibres (fun j => fibreList f (partEquiv x p j).1) (fun _ => nodup_fibreList f _)
    (fun hi hi' => (partEquiv x p).injective (Subtype.ext (eq_of_mem_fibreList f hi hi')))
    (fun hi l hl => letterOf_of_mem_fibreList f hi hl)
    (fun j hj => exists_fibreList_eq f hj), hom_ext fun t => ?_, fun g hg => hom_ext fun j => ?_⟩
  · rw [fibreList_comp]
    by_cases ht : p t
    · obtain ⟨j, rfl⟩ : ∃ j, (partEquiv x p j).1 = t :=
        ⟨(partEquiv x p).symm ⟨t, ht⟩, congrArg Subtype.val ((partEquiv x p).apply_symm_apply _)⟩
      rw [fibreList_ofPart_apply, List.flatMap_singleton]
      rfl
    · rw [fibreList_ofPart_of_not x p hp ht, List.flatMap_nil, h t ht]
  · have e := congrArg (fibreList · (partEquiv x p j).1) hg
    rw [fibreList_comp, fibreList_ofPart_apply, List.flatMap_singleton] at e
    exact e

end LetterFibre

end FieldTheoryResults.DefectTriple

end
