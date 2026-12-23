/-
Small families among the lettered families with given letters.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Coreflections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreKillCones
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions

/-!
# Small families with a letter

A small family with given letters is a small split family with a letter at its algebra colour.
Forgetting the letter is a functor; giving all algebra colours one letter is a section of it, and
inverse to it on the families with that letter.  The classes of small families with one letter
meet in the families of module colours, the coreflection onto which forgets the algebra colour
(Lurie, *Higher algebra*, 4.7.1).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.smallSections`.
* `LetterFibre.toSmall`, `LetterFibre.ofSmall`, `LetterFibre.nerveMap_ofSmall_toSmall`.
* `LetterFibre.InLetter`, `LetterFibre.exists_coreflection_inLetter`.
* `LetterFibre.moduleFibre`, `LetterFibre.eq_const_of_forall_obj`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.leftModuleOperad ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (b : V _⦋0⦌)

/-- A map on small families sends inert morphisms to coCartesian edges. -/
abbrev IsSmallInert (g : nerve SmallFamily.{u} ⟶ V) : Prop :=
  ∀ e, IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
    IsCoCartesianEdge q (g.app _ e)

/-- The inert-preserving maps on small families that are `b` at the module colour: objects
under the unit acting on `b`. -/
abbrev smallSections : ((ihom (nerve SmallFamily.{u})).obj V).Subcomplex :=
  relativeSections q smallEnvelope (IsSmallInert q)
    (SSet.const (nerveEquiv.symm smallModule.{u}) : Δ[0] ⟶ nerve SmallFamily.{u}) (SSet.const b)

/-- The only family with one point, a module colour. -/
theorem eq_moduleColour {X : SplitFamily.{u}} (i : SplitFamily.Points X) (h : ∀ j, j = i)
    (hi : i ∈ X.obj.points.2) : X = moduleColour := by
  obtain ⟨⟨c, ⟨n, s⟩, ix⟩, hb⟩ := X
  obtain rfl : n = 1 := (Fintype.card_fin n).symm.trans
    (Fintype.card_eq_one_iff.2 ⟨i, h⟩)
  obtain rfl : c = 1 := (Fintype.card_fin c).symm.trans
    ((Fintype.card_congr (Equiv.ofBijective ix hb)).symm.trans (Fintype.card_fin 1))
  obtain rfl : s = Set.univ := Set.eq_univ_of_forall fun j => (h j).symm ▸ hi
  obtain rfl : ix = fun _ => 0 := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
  rfl

namespace LetterFibre

open SplitFamily

variable {S : Letters.{u}}

/-- A family of the stage zero is small. -/
theorem isSmallFibre_of_stage_zero (x : Stage S 0) : IsSmallFibre x.obj :=
  x.property.elim id fun h => isSmallFibre_of_le_one (h.trans zero_le_one)

/-- Forgetting the letters of a small family. -/
def toSmall (S : Letters.{u}) : Stage S 0 ⥤ SmallFamily.{u} :=
  ObjectProperty.lift isSmall (ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion ⋙
    LetteredFamily.toFamily) fun x i j h => isSmallFibre_of_stage_zero x i j
      ((letterOf_eq_none_iff _ i).trans (h.trans (letterOf_eq_none_iff _ j).symm))

open Classical in
/-- A small family with one letter at all its algebra colours. -/
def ofSmallObj (l : Fin S.down) (X : SmallFamily.{u}) : Stage S 0 :=
  ⟨⟨{ letters := S
      family := X.obj
      label := fun i => if i ∈ X.obj.obj.points.2 then none else some l
      label_eq_none_iff := fun i => by split <;> simp_all
      label_injective := fun i j k hi hj => by
        split at hi <;> simp at hi
        split at hj <;> simp at hj
        exact X.property i j (iff_of_false ‹_› ‹_›) }, rfl⟩,
    Or.inl fun i j h => X.property i j
      ((letterOf_eq_none_iff _ i).symm.trans (h.trans (letterOf_eq_none_iff _ j)))⟩

open Classical in
/-- A morphism of small families with one letter. -/
def ofSmallHom (l : Fin S.down) {X Y : SmallFamily.{u}} (f : X ⟶ Y) :
    (ofSmallObj l X).obj.1 ⟶ (ofSmallObj l Y).obj.1 where
  onLetters := 𝟙 S
  onFamily := f.hom
  sublist t k hk := by
    change ((f.hom.hom.1.1.fibre t).filterMap
      fun i => if i ∈ X.obj.obj.points.2 then none else some l).Sublist [k]
    change (if t ∈ Y.obj.obj.points.2 then none else some l) = some k at hk
    split at hk
    · cases hk
    next ht =>
      obtain rfl : l = k := Option.some.inj hk
      rcases hL : f.hom.hom.1.1.fibre t with _ | ⟨i, _ | ⟨j, L⟩⟩
      · exact List.nil_sublist _
      · have hi : i ∉ X.obj.obj.points.2 :=
          LetteredFamily.notMem_of_mem_fibre f.hom ht (hL ▸ List.mem_cons_self)
        exact LetteredFamily.sublist_of_eq (by simp [hi])
      · have hi : i ∈ f.hom.hom.1.1.fibre t := hL ▸ List.mem_cons_self
        have hj : j ∈ f.hom.hom.1.1.fibre t :=
          hL ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have e : i = j := X.property i j (iff_of_false
          (LetteredFamily.notMem_of_mem_fibre f.hom ht hi)
          (LetteredFamily.notMem_of_mem_fibre f.hom ht hj))
        exact absurd (e ▸ List.mem_cons_self)
          (List.nodup_cons.1 (hL ▸ f.hom.hom.1.1.nodup_fibre t)).1

/-- **Small families with a given letter.** -/
def ofSmall (l : Fin S.down) : SmallFamily.{u} ⥤ Stage S 0 where
  obj := ofSmallObj l
  map f := ObjectProperty.homMk ⟨ofSmallHom l f, IsHomLift.of_fac' _ _ _ rfl rfl (by
    simp only [Category.id_comp]
    rfl)⟩
  map_id _ := ObjectProperty.hom_ext _ (hom_ext fun _ => rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (hom_ext fun _ => rfl)

/-- The algebra colours have the given letter, if any. -/
def InLetter (o : Option (Fin S.down)) (x : Stage S 0) : Prop :=
  ∀ i, letterOf x.obj i ≠ none → letterOf x.obj i = o

/-- A family of module colours is in every class. -/
theorem inLetter_of_forall {x : Stage S 0} (h : ∀ i, letterOf x.obj i = none)
    (o : Option (Fin S.down)) : InLetter o x :=
  fun i hi => absurd (h i) hi

/-- Each small family is in some class. -/
theorem exists_inLetter (x : Stage S 0) : ∃ o, InLetter o x := by
  by_cases h : ∀ i, letterOf x.obj i = none
  · exact ⟨none, inLetter_of_forall h none⟩
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ⟨letterOf x.obj i, fun j hj =>
      congrArg (letterOf x.obj) (isSmallFibre_of_stage_zero x j i (iff_of_false hj hi))⟩

/-- The members of two classes are families of module colours. -/
theorem inLetter_of_two {o o' : Option (Fin S.down)} (h : o ≠ o') {x : Stage S 0}
    (ho : InLetter o x) (ho' : InLetter o' x) (o'' : Option (Fin S.down)) : InLetter o'' x :=
  inLetter_of_forall (fun i => by_contra fun hi => h ((ho i hi).symm.trans (ho' i hi))) o''

/-- The classes are closed under isomorphism. -/
theorem inLetter_of_iso {o : Option (Fin S.down)} {x y : Stage S 0} (e : x ≅ y)
    (h : InLetter o x) : InLetter o y := fun t ht => by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ht
  have hid : fibreList (e.inv.hom ≫ e.hom.hom) t = [t] := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, e.inv_hom_id]
    rfl
  rw [fibreList_comp] at hid
  obtain ⟨i, hi, -⟩ := List.mem_flatMap.1 (hid.symm ▸ List.mem_singleton_self t)
  have hil := letterOf_of_mem_fibreList e.hom.hom hi hl
  rw [hl, ← hil]
  exact h i (hil.symm ▸ Option.some_ne_none l)

/-- **A family outside a class has a coreflection into it, a family of module colours.** -/
theorem exists_coreflection_inLetter (o : Option (Fin S.down)) (x : Stage S 0)
    (hx : ¬ InLetter o x) : ∃ (z : Stage S 0) (f : z ⟶ x),
      FieldTheoryResults.DefectTriple.IsCoreflection (InLetter o) f ∧ ∀ o', InLetter o' z := by
  obtain ⟨i₀, hi₀, hio⟩ : ∃ i, letterOf x.obj i ≠ none ∧ letterOf x.obj i ≠ o :=
    by simpa [InLetter] using hx
  let p : Pts x.obj → Prop := fun i => letterOf x.obj i = none
  let z : Stage S 0 := ⟨part x.obj p, Or.inl ((isSmallFibre_of_stage_zero x).part p)⟩
  have hz : ∀ j, letterOf z.obj j = none := fun j => (partEquiv x.obj p j).2
  refine ⟨z, ObjectProperty.homMk (ofPart x.obj p fun _ h => h),
    ⟨inLetter_of_forall hz o, fun w hw g => ?_⟩, inLetter_of_forall hz⟩
  obtain ⟨k, hk, hk'⟩ := existsUnique_fac_ofPart (fun _ h => h) g.hom fun t ht => by
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ht
    obtain rfl : t = i₀ :=
      isSmallFibre_of_stage_zero x t i₀ (iff_of_false ht hi₀)
    refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
    have hil := letterOf_of_mem_fibreList g.hom hi hl
    exact hio (hl.trans (hil.symm.trans (hw i (hil.symm ▸ Option.some_ne_none l))))
  exact ⟨ObjectProperty.homMk k, ObjectProperty.hom_ext _ hk,
    fun k' h => ObjectProperty.hom_ext _ (hk' k'.hom (congrArg (fun m => m.hom) h))⟩

open Classical in
/-- The letters of a family with a given letter. -/
theorem label_eq_of_inLetter {R : Letters.{u}} {X : SplitFamily.{u}}
    {lx : Points X → Option (Fin R.down)} {h₁ : ∀ i, lx i = none ↔ i ∈ X.obj.points.2}
    {h₂ : ∀ i j l, lx i = some l → lx j = some l → i = j}
    {hp : InStage R 0 ⟨⟨R, X, lx, h₁, h₂⟩, rfl⟩} {l : Fin R.down}
    (hz : InLetter (some l) (⟨⟨⟨R, X, lx, h₁, h₂⟩, rfl⟩, hp⟩ : Stage R 0)) :
    lx = fun i => if i ∈ X.obj.points.2 then none else some l := by
  funext i
  by_cases hi : i ∈ X.obj.points.2
  · exact ((h₁ i).2 hi).trans (if_pos hi).symm
  · obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1
      (hz i fun h => hi ((h₁ i).1 (Option.map_eq_none_iff.1 h)))
    exact (ha.trans (congrArg some (Fin.ext (congrArg Fin.val e :)))).trans (if_neg hi).symm

/-- On the families with a given letter forgetting it loses nothing. -/
theorem mk_ofSmall_toSmall (l : Fin S.down) {x y : Stage S 0} (f : x ⟶ y)
    (hx : InLetter (some l) x) (hy : InLetter (some l) y) :
    Arrow.mk ((ofSmall l).map ((toSmall S).map f)) = Arrow.mk f := by
  obtain ⟨⟨⟨R, X, lx, h₁, h₂⟩, rfl⟩, hp⟩ := x
  obtain ⟨⟨⟨R', Y, ly, h₁', h₂'⟩, hy'⟩, hp'⟩ := y
  cases hy'
  change Fin R.down at l
  obtain rfl := label_eq_of_inLetter (R := R) hx
  obtain rfl := label_eq_of_inLetter (R := R) hy
  exact congrArg Arrow.mk (ObjectProperty.hom_ext _ (hom_ext fun _ => rfl))

/-- The same on chains. -/
theorem nerveMap_ofSmall_toSmall (l : Fin S.down) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Stage S 0)).obj d)
    (hx : ∀ i, InLetter (some l) ((x : ComposableArrows (Stage S 0) d.unop.len).obj i)) :
    (nerveMap (ofSmall l)).app d ((nerveMap (toSmall S)).app d x) = x := by
  let c : ComposableArrows (Stage S 0) d.unop.len := x
  change (c ⋙ toSmall S) ⋙ ofSmall l = c
  exact CategoryTheory.Functor.hext (fun i => congrArg Comma.left
    (mk_ofSmall_toSmall l (𝟙 (c.obj i)) (hx i) (hx i))) fun i j f =>
      congr_arg_heq (fun a : Arrow (Stage S 0) => a.hom)
        (mk_ofSmall_toSmall l (c.map f) (hx i) (hx j))

variable (S) in
/-- The module colour, with given letters. -/
def moduleFibre : Stage S 0 :=
  ⟨⟨{ letters := S
      family := moduleColour
      label := fun _ => none
      label_eq_none_iff := fun _ => iff_of_true rfl (Set.mem_univ _)
      label_injective := fun _ _ _ h => (Option.some_ne_none _ h.symm).elim }, rfl⟩,
    Or.inl fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩

/-- A family with one point, a module colour, is the module colour. -/
theorem eq_moduleFibre {x : Stage S 0} (i : Pts x.obj) (h : ∀ j, j = i)
    (hi : letterOf x.obj i = none) : x = moduleFibre S := by
  obtain ⟨⟨⟨R, X, lx, h₁, h₂⟩, rfl⟩, hp⟩ := x
  obtain rfl : X = moduleColour := eq_moduleColour i h ((letterOf_eq_none_iff _ i).1 hi)
  obtain rfl : lx = fun _ => none := funext fun j => (h₁ j).2 (Set.mem_univ _)
  rfl

/-- The module colour has one endomorphism. -/
theorem hom_moduleFibre_eq (f : moduleFibre S ⟶ moduleFibre S) : f = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (hom_ext fun t => ?_)
  obtain ⟨l, s, e, -, hl⟩ := exists_fibreList_eq f.hom (y := (moduleFibre S).obj) (t := t) rfl
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => hl i hi rfl
  rw [e]
  exact congrArg (fun a => [a]) (Subsingleton.elim (α := Fin 1) s t)

/-- A chain of module colours is constant. -/
theorem eq_const_of_forall_obj {d : SimplexCategoryᵒᵖ} (x : (nerve (Stage S 0)).obj d)
    (hx : ∀ i, (x : ComposableArrows (Stage S 0) d.unop.len).obj i = moduleFibre S) :
    x = (nerve (Stage S 0)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (moduleFibre S)) := by
  let c : ComposableArrows (Stage S 0) d.unop.len := x
  change c = _
  refine CategoryTheory.Functor.ext hx fun i j f => ?_
  have e := hom_moduleFibre_eq (eqToHom (hx i).symm ≫ c.map f ≫ eqToHom (hx j))
  have e' : c.map f = eqToHom (hx i) ≫ (eqToHom (hx i).symm ≫ c.map f ≫ eqToHom (hx j)) ≫
      eqToHom (hx j).symm := by simp
  rw [e', e]
  simp
  change eqToHom _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
  exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

end LetterFibre

end FieldTheoryResults.DefectTriple

end
