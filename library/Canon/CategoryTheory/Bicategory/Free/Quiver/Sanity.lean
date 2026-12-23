import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.Lemmas.CategoryTheory.Tricategory.ThinPivotal
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Data.List.ReduceOption

universe w v u

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Computad

/-- One object, no edges, two scalar 2-generators `𝟙 ⇒ 𝟙` (`Bool`). -/
def scalars : Computad.{0, 0, 0} where
  Obj := Unit
  quiver := ⟨fun _ _ => PEmpty⟩
  Cell := fun _ _ => Bool

/-- The one-object quiver with one loop. -/
abbrev loopQuiver : Quiver.{1} Unit := ⟨fun _ _ => PUnit⟩

/-- One object, one loop `()`, and one 2-generator from the empty word to the loop. -/
def unitK : Computad.{0, 0, 0} where
  Obj := Unit
  quiver := loopQuiver
  Cell := fun u v => PLift (@Quiver.Path.length _ loopQuiver _ _ u = 0 ∧
    @Quiver.Path.length _ loopQuiver _ _ v = 1)

/-- The object of `scalars`. -/
abbrev scalars.o : scalars.Obj := ()

/-- The object of `unitK`. -/
abbrev unitK.o : unitK.Obj := ()

/-- The loop of `unitK`. -/
abbrev unitK.x : unitK.o ⟶ unitK.o := PUnit.unit

section gens

variable {K : Computad.{u, v, w}} {α : Type*} (ℓ : ∀ {a b : K.Obj} {u v : Quiver.Path a b},
  K.Cell u v → α)

/-- The generators of a formal 2-cell in vertical order, labelled by `ℓ`. -/
def gens : ∀ {a b : K.Obj} {f g : K.Hom1 a b}, Term f g → List α
  | _, _, _, _, .gen c => [ℓ c]
  | _, _, _, _, .id _ => []
  | _, _, _, _, .comp s t => gens s ++ gens t
  | _, _, _, _, .whiskerLeft _ s => gens s
  | _, _, _, _, .whiskerRight _ s => gens s

/-- Without interchange the generator list is an invariant of `F^p K`. -/
theorem gens_eq_of_rel {a b : K.Obj} {f g : K.Hom1 a b} {s t : Term f g}
    (h : Rel K.noRel false s t) : gens ℓ s = gens ℓ t := by
  induction h <;> simp_all [gens, noRel] <;> rfl

/-- With interchange the generator list is an invariant of `F K` up to permutation. -/
theorem gens_perm_of_rel {ic : Bool} {a b : K.Obj} {f g : K.Hom1 a b} {s t : Term f g}
    (h : Rel K.noRel ic s t) : (gens ℓ s).Perm (gens ℓ t) := by
  induction h with
  | comp_right _ _ _ _ ih => exact ih.append_left _
  | comp_left _ _ _ _ ih => exact ih.append_right _
  | _ => simp_all [gens, noRel, List.perm_append_comm] <;> exact List.Perm.refl _

end gens

/-- The labels of the doubled `scalars`: `some c` on a generator of `scalars`. -/
def dlabel : ∀ {a b : scalars.double.Obj} {u v : Quiver.Path a b}, DoubleCell scalars u v →
    Option Bool
  | _, _, _, _, .cell c => some c
  | _, _, _, _, .coev _ => none
  | _, _, _, _, .ev _ => none
  | _, _, _, _, .coev' _ => none
  | _, _, _, _, .ev' _ => none

/-- A 2-generator may go from the empty word to a one-letter word (CMS's `K₁^(0) = K₂`, sources
and targets in `⊔ K₁^(m)`). Catches 2-generators only between single edges (a 2-globular set) or
only between nonempty words. Catalogue: qt-def-2-quiver. -/
theorem cell_nil_one :
    Nonempty (unitK.Cell (Quiver.Path.nil : Quiver.Path unitK.o unitK.o)
      (Quiver.Path.nil.cons unitK.x)) :=
  ⟨⟨⟨rfl, rfl⟩⟩⟩

/-- The object type of the one-object quiver whose loops are the letters `X`. -/
def LetterObj (X : Type) : Type := Unit

/-- The loops of `LetterObj X` are the letters. -/
instance (X : Type) : Quiver.{1} (LetterObj X) := ⟨fun _ _ => ULift X⟩

/-- The object of `LetterObj X`. -/
def LetterObj.pt (X : Type) : LetterObj X := ()

/-- The letters of a word, first letter first. -/
def letters {X : Type} {a : LetterObj X} : ∀ {b : LetterObj X}, Quiver.Path a b → List X
  | _, .nil => []
  | _, .cons p x => letters p ++ [x.down]

/-- The word of a list of letters. -/
def ofLetters {X : Type} (l : List X) : Quiver.Path (LetterObj.pt X) (LetterObj.pt X) :=
  l.foldl (fun p x => p.cons (ULift.up x)) .nil

/-- A tensor scheme `T` (CMS fn. 3), a family of generator types indexed by pairs of
letter lists, as a one-object computad. -/
def tensorScheme (X : Type) (T : List X → List X → Type) : Computad.{0, 0, 0} where
  Obj := LetterObj X
  Cell u v := T (letters u) (letters v)

/-- Helper lemma: `letters` inverts `ofLetters`. -/
theorem letters_foldl {X : Type} (l : List X) (p : Quiver.Path (LetterObj.pt X) (LetterObj.pt X)) :
    letters (l.foldl (fun p x => p.cons (ULift.up x)) p) = letters p ++ l := by
  induction l generalizing p with
  | nil => exact (List.append_nil _).symm
  | cons x l ih => rw [List.foldl_cons, ih]; simp only [letters, List.append_assoc,
      List.singleton_append]

/-- Helper lemma: `ofLetters` inverts `letters`. -/
theorem ofLetters_letters {X : Type} :
    ∀ {b : LetterObj X} (p : Quiver.Path (LetterObj.pt X) b), ofLetters (letters p) = p
  | _, .nil => rfl
  | _, .cons p x => by
    show List.foldl _ _ (letters p ++ [x.down]) = _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (Quiver.Path.cons · x) (ofLetters_letters p)

/-- A one-object computad is a tensor scheme (CMS fn. 3): the words of the one-object quiver on
the letters `X` are exactly the letter lists, the empty list included, and the tensor scheme `T`
has cells from the word of `l` to the word of `l'` given by `T l l'`. Catches 2-generators
indexed by single edges (a 2-globular set) or only by nonempty words. Catalogue: qt-def-2-quiver. -/
theorem tensorScheme_cell (X : Type) (T : List X → List X → Type) :
    Function.Bijective
        (letters : Quiver.Path (LetterObj.pt X) (LetterObj.pt X) → List X) ∧
      ∀ l l' : List X,
        Nonempty ((tensorScheme X T).Cell (ofLetters l) (ofLetters l') ≃ T l l') := by
  refine ⟨⟨fun p q h => ?_, fun l => ⟨ofLetters l, ?_⟩⟩, fun l l' => ?_⟩
  · rw [← ofLetters_letters p, ← ofLetters_letters q, h]
  · exact (letters_foldl l .nil).trans (List.nil_append l)
  · change Nonempty (T (letters (ofLetters l)) (letters (ofLetters l')) ≃ T l l')
    rw [ofLetters, ofLetters, letters_foldl, letters_foldl]
    exact ⟨Equiv.refl _⟩

/-- Linear isotopy is exactly equality of words (the straight-line isotopy joins any two
diagrams with the same word). Catches a relation comparing only word lengths, lines allowed on the
boundary of the square, and an isotopy not required to keep the order. Catalogue:
qt-def-linear-isotopy. -/
theorem linearIsotopic_iff {K : Computad.{u, v, w}} {a b : K.Obj} (D E : LineDiagram a b) :
    D.LinearIsotopic E ↔ D.word = E.word := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  obtain ⟨w, x, hx, hx'⟩ := D
  obtain ⟨w', y, hy, hy'⟩ := E
  obtain rfl : w = w' := h
  refine ⟨rfl, fun t i => (1 - (t : ℝ)) * x i + (t : ℝ) * y i, by fun_prop, fun t => ?_,
    fun t i => ?_, by funext i; simp, by funext i; simp⟩
  · intro i j hij
    have h1 := hx hij
    have h2 := hy hij
    rcases t.2.2.lt_or_eq with ht | ht
    · nlinarith [t.2.1]
    · simp only [ht]; linarith
  · simpa [smul_eq_mul] using
      (convex_Ioo (0 : ℝ) 1) (hx' i) (hy' i) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)

/-- Degenerate case: every word, the empty word included, has a line diagram (lines at heights
`(i + 1) / (m + 1)`). Catches a diagram type that is empty for some words, which would make
`linearIsotopic_iff` vacuous. Catalogue: qt-def-linear-isotopy. -/
theorem exists_lineDiagram_word {K : Computad.{u, v, w}} {a b : K.Obj} (p : Quiver.Path a b) :
    ∃ D : LineDiagram a b, D.word = p :=
  ⟨{ word := p
     height := fun i => ((i : ℕ) + 1 : ℝ) / (p.length + 1)
     strictMono := fun i j hij => by
       have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
       exact div_lt_div_of_pos_right (by linarith) (by positivity)
     mem_Ioo := fun i => by
       have h : ((i : ℕ) : ℝ) < p.length := by exact_mod_cast i.2
       exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩ }, rfl⟩

/-- Every line of a diagram can be moved down a little, the lowest one too. Catches lines allowed on
the lower edge of the square. Catalogue: qt-def-linear-isotopy. -/
theorem exists_height_lt {K : Computad.{u, v, w}} {a b : K.Obj} (D : LineDiagram a b)
    (i : Fin D.word.length) :
    ∃ (E : LineDiagram a b) (e : E.word = D.word),
      E.height (Fin.cast (congrArg Quiver.Path.length e.symm) i) < D.height i :=
  ⟨{ word := D.word
     height := fun j => D.height j / 2
     strictMono := fun _ _ h => div_lt_div_of_pos_right (D.strictMono h) two_pos
     mem_Ioo := fun j => ⟨half_pos (D.mem_Ioo j).1,
      (half_lt_self (D.mem_Ioo j).1).trans (D.mem_Ioo j).2⟩ },
    rfl, half_lt_self (D.mem_Ioo i).1⟩

/-- Helper lemma: the word of a path acts by precomposition with the path. -/
theorem ofPath_apply {K : Computad.{u, v, w}} {a : K.Obj} :
    ∀ {b : K.Obj} (p : Quiver.Path a b) {c : K.Obj} (q : Quiver.Path b c),
      (ofPath p).1 q = p.comp q
  | _, .nil, _, q => q.nil_comp.symm
  | _, .cons p e, _, q => by
    show (ofPath p).1 (e.toPath.comp q) = _
    rw [ofPath_apply p, ← Quiver.Path.comp_assoc]; rfl

/-- The 1-cells `a ⟶ b` of `F K` are exactly the paths `a ⟶ b` (characterisation item 1).
Catches 1-cells recording arbitrary path transformers, or words modulo a coarser relation.
Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
theorem ofPath_bijective {K : Computad.{u, v, w}} {a b : K.Obj} :
    Function.Bijective (ofPath : Quiver.Path a b → K.Hom1 a b) := by
  refine ⟨fun p p' h => ?_, fun ⟨F, p, hp⟩ => ⟨p, Subtype.ext ?_⟩⟩
  · simpa [ofPath_apply] using congrArg (fun f : K.Hom1 a b => f.1 Quiver.Path.nil) h
  · funext c q; rw [ofPath_apply]; exact (hp q).symm

/-- In `F K` two parallel generators stay distinct 2-cells. Catches relations that identify too
much (the empty relation family written `True`, `Rel.rel` without its hypothesis). Catalogue:
qt-con-free-2-category-on-a-2-quiver. -/
theorem freeTwoCategory_gen_ne :
    Free.gen (R := scalars.noRel) (ic := true) (a := scalars.o) (u := .nil) (v := .nil) true ≠
      Free.gen (a := scalars.o) (u := .nil) (v := .nil) false := by
  intro h
  have := congrArg (Quot.lift (fun t => ((gens (K := scalars) (fun c => c) t : List Bool) :
    Multiset Bool)) (fun _ _ r => Multiset.coe_eq_coe.2 (gens_perm_of_rel _ r))) h
  simp [gens, Free.gen, Free.homMk] at this

/-- Eckmann–Hilton: scalar 2-cells of `F K` commute, by interchange. Catches an `F K` presented
without the interchange law. Catalogue: qt-con-free-2-category-on-a-2-quiver. -/
theorem freeTwoCategory_scalar_comm
    (η θ : 𝟙 (Free.of scalars.o : scalars.FreeTwoCategory) ⟶ 𝟙 (Free.of scalars.o)) :
    η ≫ θ = θ ≫ η := by
  revert η θ
  exact Quot.ind fun s => Quot.ind fun t =>
    (Quot.sound (Rel.comp_left _ _ _ (Rel.whiskerRight_id s))).symm.trans <|
    (Quot.sound (Rel.comp_right _ _ _ (Rel.id_whiskerLeft t))).symm.trans <|
    (Quot.sound (Rel.whisker_exchange rfl s t)).symm.trans <|
    (Quot.sound (Rel.comp_left _ _ _ (Rel.id_whiskerLeft t))).trans
      (Quot.sound (Rel.comp_right _ _ _ (Rel.whiskerRight_id s)))

/-- Every strict 2-category is a pre-2-category (characterisation). Catches a pre-2-category
asking for more than the strict laws, or laws stated with the wrong constraint. Catalogue:
qt-def-pre-2-category. -/
theorem nonempty_preTwoCategory_of_strict (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] :
    Nonempty (PreTwoCategory.{w, v} B) :=
  ⟨{ whiskerLeft := fun f _ _ η => f ◁ η
     whiskerRight := fun η h => η ▷ h
     id_comp := Strict.id_comp
     comp_id := Strict.comp_id
     assoc := Strict.assoc
     whiskerLeft_id := Bicategory.whiskerLeft_id
     whiskerLeft_comp := Bicategory.whiskerLeft_comp
     id_whiskerLeft := by intros; simp [Strict.leftUnitor_eqToIso]
     comp_whiskerLeft := by intros; simp [Strict.associator_eqToIso]
     id_whiskerRight := Bicategory.id_whiskerRight
     comp_whiskerRight := Bicategory.comp_whiskerRight
     whiskerRight_id := by intros; simp [Strict.rightUnitor_eqToIso]
     whiskerRight_comp := by intros; simp [Strict.associator_eqToIso]
     whisker_assoc := by intros; simp [Strict.associator_eqToIso] }⟩

/-- Interchange fails in `F^p K`: two scalar generators do not commute (characterisation item 2).
Catches `F^p K` presented with interchange (`= F K`). Catalogue:
qt-def-free-pre-2-category-f-p-k; also non-instance for qt-def-pre-2-category. -/
theorem freePreTwoCategory_scalar_not_comm :
    ∃ η θ : 𝟙 (Free.of scalars.o : scalars.FreePreTwoCategory) ⟶ 𝟙 (Free.of scalars.o),
      η ≫ θ ≠ θ ≫ η := by
  refine ⟨Free.gen (a := scalars.o) (u := .nil) (v := .nil) true,
    Free.gen (a := scalars.o) (u := .nil) (v := .nil) false, fun h => ?_⟩
  have := congrArg (Quot.lift (gens (K := scalars) (α := Bool) (fun c => c))
    (fun _ _ r => gens_eq_of_rel _ r)) h
  exact absurd this (by decide)

/-- Degenerate case: with no 2-generators, `F^p K` is locally discrete (every hom-type of 2-cells
has at most one element). Catches spurious 2-cells (formal terms not identified by the
sesquicategory laws, or extra generators). Catalogue: qt-def-free-pre-2-category-f-p-k. -/
theorem freePreTwoCategory_subsingleton {K : Computad.{u, v, w}}
    (h : ∀ {a b : K.Obj} (u v : Quiver.Path a b), IsEmpty (K.Cell u v))
    {a b : K.FreePreTwoCategory} (f g : a ⟶ b) : Subsingleton (f ⟶ g) := by
  have key : ∀ {a b : K.Obj} {f g : K.Hom1 a b} (s : Term f g), ∃ e : f = g,
      Free.homMk (R := K.noRel) (ic := false) s = eqToHom (congrArg Free.ofHom1 e) := by
    intro a b f g s
    induction s with
    | gen c => exact (h _ _).elim c
    | id f => exact ⟨rfl, rfl⟩
    | @comp a b f g k s t ihs iht =>
      obtain ⟨e₁, hs⟩ := ihs
      obtain ⟨e₂, ht⟩ := iht
      subst e₁ e₂
      exact ⟨rfl, (congrArg₂ (fun (x y : Free.ofHom1 (R := K.noRel) (ic := false) f ⟶
        Free.ofHom1 f) => x ≫ y) hs ht).trans
        (eqToHom_trans _ _)⟩
    | whiskerLeft f s ih =>
      obtain ⟨rfl, hs⟩ := ih
      refine ⟨rfl, ?_⟩
      show PreTwoCategory.whiskerLeft (Free.ofHom1 f) (Free.homMk s) = _
      rw [hs]
      exact PreTwoCategory.whiskerLeft_id (Free.ofHom1 f) (Free.ofHom1 _)
    | whiskerRight h s ih =>
      obtain ⟨rfl, hs⟩ := ih
      refine ⟨rfl, ?_⟩
      show PreTwoCategory.whiskerRight (Free.homMk s) (Free.ofHom1 h) = _
      rw [hs]
      exact PreTwoCategory.id_whiskerRight (Free.ofHom1 _) (Free.ofHom1 h)
  constructor
  rintro ⟨s⟩ ⟨t⟩
  obtain ⟨e, hs⟩ := key s
  obtain ⟨_, ht⟩ := key t
  exact hs.trans ht.symm

/-- Composition of 1-cells of `F^b K` is not strictly associative: two bracketings of the word
`(e)` are distinct 1-cells (CMS: 1-morphisms are diagrams, not identified). Catches `F^b K` with
the paths of `F K` as 1-cells. Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_comp_assoc_ne {K : Computad.{u, v, w}} {a b : K.Obj} (e : a ⟶ b) :
    (FreeBicategory.ofEdge e ≫ 𝟙 _) ≫ 𝟙 _ ≠ FreeBicategory.ofEdge e ≫ 𝟙 _ ≫ 𝟙 _ := by
  intro h
  have h2 := congrArg (fun D : LineDiagram a b =>
    if hD : 0 < D.word.length then D.height ⟨0, hD⟩ else 0) h
  change (1 / 2 / 2 / 2 : ℝ) = 1 / 2 / 2 at h2
  norm_num at h2

/-- `F^b K` has the 2-cells of `F K`: for `scalars`, the two generators are distinct scalar
2-cells on the unit 1-cell, and scalars commute (interchange in `F K`). Catches 2-cells modulo
a relation identifying generators, and 2-cells without interchange. Catalogue:
qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_scalars :
    ∃ η θ : 𝟙 (FreeBicategory.of scalars.o) ⟶ 𝟙 (FreeBicategory.of scalars.o),
      η ≠ θ ∧ η ≫ θ = θ ≫ η :=
  ⟨Free.gen (a := scalars.o) (u := .nil) (v := .nil) true,
    Free.gen (a := scalars.o) (u := .nil) (v := .nil) false, freeTwoCategory_gen_ne,
    freeTwoCategory_scalar_comm _ _⟩

section noncollapse

variable {K : Computad.{u, v, w}}

/-- The label of a generator of `K_d`: the generator of `K` it comes from, or `none` for
a cap or cup. -/
def klabel : ∀ {a b : K.double.Obj} {u v : Quiver.Path a b}, K.double.Cell u v →
    Option (Σ a b : K.Obj, Σ u v : Quiver.Path a b, K.Cell u v)
  | _, _, _, _, .cell c => some ⟨_, _, _, _, c⟩
  | _, _, _, _, .coev _ => none
  | _, _, _, _, .ev _ => none
  | _, _, _, _, .coev' _ => none
  | _, _, _, _, .ev' _ => none

/-- Helper lemma: the maps (3.10) of a word contain no generator of `K`. -/
theorem klabel_wordCoev {a b : K.double.Obj} (p : Quiver.Path a b) :
    (gens klabel (wordCoev p)).reduceOption = [] ∧ (gens klabel (wordEv p)).reduceOption = [] ∧
      (gens klabel (wordCoev' p)).reduceOption = [] ∧
        (gens klabel (wordEv' p)).reduceOption = [] := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p x ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    cases x <;>
      simp only [wordCoev, wordEv, wordCoev', wordEv', gens, List.reduceOption_append, h₁, h₃,
        h₄, letterCoev, letterEv, letterCoev', letterEv', coevT, evT, coevT', evT', klabel,
        List.reduceOption_cons_of_none, List.reduceOption_nil, List.append_nil, List.nil_append,
        and_self] <;> trivial

/-- Helper lemma: the `K`-labels of a formal 2-cell of `F_d K` are invariant up to permutation
(Zorro moves only involve caps and cups, rotation keeps the one vertex, interchange permutes). -/
theorem klabel_perm_of_rel {a b : K.double.Obj} {f g : K.double.Hom1 a b} {s t : Term f g}
    (h : Rel PivotalRel true s t) :
    (gens klabel s).reduceOption.Perm (gens klabel t).reduceOption := by
  induction h with
  | rel s t h =>
    cases h with
    | rotation c =>
      simp only [gens, List.reduceOption_append, coevP, evP, coevP', evP', cellT, klabel]
      exact List.Perm.append
        (List.Perm.of_eq ((klabel_wordCoev _).1.trans (klabel_wordCoev _).2.2.1.symm))
        (List.Perm.append_left _
          (List.Perm.of_eq ((klabel_wordCoev _).2.1.trans (klabel_wordCoev _).2.2.2.symm)))
    | _ =>
      simp only [gens, List.reduceOption_append, coevT, evT, coevT', evT', klabel,
        List.reduceOption_cons_of_none, List.reduceOption_nil, List.append_nil, List.Perm.refl]
  | comp_right _ _ _ _ ih =>
    simp only [gens, List.reduceOption_append]; exact ih.append_left _
  | comp_left _ _ _ _ ih =>
    simp only [gens, List.reduceOption_append]; exact ih.append_right _
  | whiskerLeft _ _ _ _ ih => exact ih
  | whiskerRight _ _ _ _ ih => exact ih
  | whisker_exchange _ _ _ =>
    simp only [gens, List.reduceOption_append]; exact List.perm_append_comm
  | _ => simp only [gens, List.reduceOption_append, List.append_nil, List.nil_append,
      List.append_assoc] <;> exact List.Perm.refl _

/-- Distinct generators of `K` stay distinct 2-cells of `F_d K`: the Zorro moves and vertex
rotation do not collapse the pivotalisation. Catches rotation or Zorro relations that identify
vertices (for instance a relation family written `True`). Catalogue:
qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
theorem pivotalisation_cellT_ne {a b : K.Obj} {p q : Quiver.Path a b} (c d : K.Cell p q)
    (h : c ≠ d) :
    Free.homMk (R := PivotalRel) (ic := true) (cellT c) ≠ Free.homMk (cellT d) := by
  intro e
  have := congrArg (Quot.lift (fun t => ((gens klabel t).reduceOption :
    Multiset (Σ a b : K.Obj, Σ u v : Quiver.Path a b, K.Cell u v)))
    (fun _ _ r => Multiset.coe_eq_coe.2 (klabel_perm_of_rel r))) e
  simp only [Free.homMk, gens, cellT, klabel, List.reduceOption_cons_of_some, List.reduceOption_nil,
    Multiset.coe_eq_coe, List.perm_singleton, List.singleton_inj, Sigma.mk.inj_iff, heq_eq_eq,
    true_and] at this
  exact h this

end noncollapse

/-- The first Zorro move holds in `F_d K`. Catches `F_d K` presented without the Zorro moves
(e.g. as the free 2-category on `K_d`). Catalogue:
qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
theorem pivotalisation_zorro₁ {K : Computad.{u, v, w}} {a b : K.Obj} (e : a ⟶ b) :
    Free.homMk (.comp (.whiskerRight (bw e) (coevT e)) (.whiskerLeft (bw e) (evT e))) =
      𝟙 (Free.ofHom1 (bw e) : (Free.of b : K.Pivotalisation) ⟶ Free.of a) :=
  Quot.sound (Rel.rel _ _ (PivotalRel.zorro₁ e))

/-- For a one-letter word `(e)`, the dual is `ē` and `coev_(e)` of display (3.10) is the
cap `coev_e` of `e` itself. Catches a dual word that does not reverse orientation and a nesting of
(3.10) with the wrong base case. Catalogue:
qt-con-pivotalisation-f-d-k-of-the-free-2-category-f-k. -/
theorem pivotalisation_coevP_single {K : Computad.{u, v, w}} {a b : K.Obj} (e : a ⟶ b) :
    Free.homMk (R := PivotalRel (K := K)) (ic := true) (coevP (Quiver.Path.nil.cons e)) =
      Free.homMk (coevT e) :=
  (Quot.sound (Rel.comp_right _ _ _ (Rel.whiskerLeft _ _ _ (Rel.id_whiskerRight _ _)))).trans
    ((Quot.sound (Rel.comp_right _ _ _ (Rel.whiskerLeft_id _ _))).trans
      (Quot.sound (Rel.comp_id _)))

/-- The Zorro move fails in `F_d^p K`: the snake has two generators, the identity none. Catches
`F_d^p K` presented with the Zorro moves. Catalogue:
qt-con-free-strictly-pivotal-pre-2-category-f-d-p-k-d. -/
theorem freePivotalPreTwoCategory_zorro_ne {K : Computad.{u, v, w}} {a b : K.Obj} (e : a ⟶ b) :
    Free.homMk (.comp (.whiskerRight (bw e) (coevT e)) (.whiskerLeft (bw e) (evT e))) ≠
      𝟙 (Free.ofHom1 (bw e) : (Free.of b : K.FreePivotalPreTwoCategory) ⟶ Free.of a) := by
  intro h
  have := congrArg (Quot.lift (fun t => (gens (K := K.double) (fun _ => ()) t).length)
    (fun _ _ r => congrArg _ (gens_eq_of_rel _ r))) (h.trans (c := Free.homMk (Term.id (bw e))) rfl)
  simp [Free.homMk, gens, coevT, evT] at this

/-- Interchange fails in `F_d^p K`: two scalar generators of `K` do not commute. Catches
`F_d^p K` presented with interchange. Catalogue:
qt-con-free-strictly-pivotal-pre-2-category-f-d-p-k-d. -/
theorem freePivotalPreTwoCategory_scalar_not_comm :
    ∃ η θ : 𝟙 (Free.of (K := scalars.double) scalars.o : scalars.FreePivotalPreTwoCategory) ⟶
      𝟙 (Free.of (K := scalars.double) scalars.o), η ≫ θ ≠ θ ≫ η := by
  refine ⟨Free.homMk (cellT (K := scalars) (a := scalars.o) (u := .nil) (v := .nil) true),
    Free.homMk (cellT (K := scalars) (a := scalars.o) (u := .nil) (v := .nil) false),
    fun h => ?_⟩
  have := congrArg (Quot.lift (gens (K := scalars.double) dlabel)
    (fun _ _ r => gens_eq_of_rel _ r)) h
  exact absurd this (by decide)

/-- The two objects of `twoK`. -/
inductive TwoVert : Type where
  /-- The source object. -/
  | src : TwoVert
  /-- The target object. -/
  | tgt : TwoVert

/-- The 1-generators of `twoK`: `x : src ⟶ tgt` and `y : tgt ⟶ src` (in `Type 1`, the universe
of the 1-generators of a `Computad.{0, 0, 0}`). -/
inductive TwoEdge : TwoVert → TwoVert → Type 1 where
  /-- The generator `x`. -/
  | x : TwoEdge .src .tgt
  /-- The generator `y`. -/
  | y : TwoEdge .tgt .src

/-- The quiver of `twoK`. -/
abbrev twoQuiver : Quiver.{1} TwoVert := ⟨TwoEdge⟩

/-- The computad with two objects, the 1-generators `x : src ⟶ tgt`, `y : tgt ⟶ src`, and a
2-generator from the empty word to every word of length two (the loops `(x, y)` and `(y, x)`). -/
def twoK : Computad.{0, 0, 0} where
  Obj := TwoVert
  quiver := twoQuiver
  Cell := fun u v => PLift (@Quiver.Path.length _ twoQuiver _ _ u = 0 ∧
    @Quiver.Path.length _ twoQuiver _ _ v = 2)

/-- The object `src` of `twoK`. -/
abbrev twoK.src : twoK.Obj := TwoVert.src

/-- The object `tgt` of `twoK`. -/
abbrev twoK.tgt : twoK.Obj := TwoVert.tgt

/-- `twoK` really has two objects. -/
theorem twoK.src_ne_tgt : twoK.src ≠ twoK.tgt := fun h => TwoVert.noConfusion h

/-- The 1-generator `x` of `twoK`. -/
abbrev twoK.x : twoK.src ⟶ twoK.tgt := TwoEdge.x

/-- The 1-generator `y` of `twoK`. -/
abbrev twoK.y : twoK.tgt ⟶ twoK.src := TwoEdge.y

/-- The word `(x, y) : src ⟶ src` of `twoK`. -/
def twoK.xy : Quiver.Path twoK.src twoK.src := twoK.x.toPath.cons twoK.y

/-- The word `(x, y)` has two letters. -/
theorem twoK.xy_length : twoK.xy.length = 2 := rfl

/-- The 2-generator `∅ ⇒ (x, y)` of `twoK` (a coevaluation-shaped generator between the empty
word and a composite). -/
def twoK.coev : twoK.Cell (Quiver.Path.nil : Quiver.Path twoK.src twoK.src) twoK.xy :=
  ⟨rfl, rfl⟩

/-- `twoK` has no 2-generator between two one-letter words: the 2-generators are between
composites only. -/
theorem twoK.cell_toPath_empty : IsEmpty (twoK.Cell twoK.x.toPath twoK.x.toPath) :=
  ⟨fun c => absurd c.down.1 Nat.one_ne_zero⟩

/-- Model: the line diagram of the word `(x, y)` with strands at heights `1/3`, `2/3`. -/
noncomputable def lineXY : LineDiagram (K := twoK) twoK.src twoK.src where
  word := twoK.xy
  height i := ((i : ℕ) + 1 : ℝ) / 3
  strictMono i j hij := by
    have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  mem_Ioo i := by
    have hi : (i : ℕ) < 2 := lt_of_lt_of_eq i.2 twoK.xy_length
    have h : ((i : ℕ) : ℝ) < 2 := by exact_mod_cast hi
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Model: the line diagram of the word `(x, y)` with strands at heights `1/4`, `3/4`. -/
noncomputable def lineXY' : LineDiagram (K := twoK) twoK.src twoK.src where
  word := twoK.xy
  height i := (2 * (i : ℕ) + 1 : ℝ) / 4
  strictMono i j hij := by
    have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  mem_Ioo i := by
    have hi : (i : ℕ) < 2 := lt_of_lt_of_eq i.2 twoK.xy_length
    have hi' : (i : ℕ) ≤ 1 := by omega
    have h : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hi'
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- The two diagrams of `(x, y)` are linearly isotopic (CMS p. 17: only the word is an
invariant of linear isotopy). -/
theorem lineXY_linearIsotopic_lineXY' : lineXY.LinearIsotopic lineXY' :=
  (linearIsotopic_iff _ _).2 rfl

/-- The words of both diagrams have two letters. -/
theorem lineXY_word_length_pos : 0 < lineXY.word.length :=
  lt_of_lt_of_eq Nat.zero_lt_two twoK.xy_length.symm

/-- The two diagrams differ as diagrams (first strands at `1/3` and `1/4`). -/
theorem lineXY_height_ne :
    lineXY.height ⟨0, lineXY_word_length_pos⟩ ≠ lineXY'.height ⟨0, lineXY_word_length_pos⟩ := by
  change ((0 : ℕ) + 1 : ℝ) / 3 ≠ (2 * (0 : ℕ) + 1 : ℝ) / 4
  norm_num

/-- Model: the free pre-2-category `F^p twoK` of CMS (p. 18) on the two-object computad. -/
abbrev preTwoCategoryFreeTwoK : PreTwoCategory.{1, 1} twoK.FreePreTwoCategory := inferInstance

/-- `F^p twoK` has two objects. -/
theorem freeTwoK_of_ne :
    (Free.of (R := twoK.noRel) (ic := false) twoK.src) ≠ Free.of twoK.tgt :=
  fun h => TwoVert.noConfusion h

/-- The 2-generator `∅ ⇒ (x, y)` as a 2-cell `𝟙 ⟶ (x, y)` of `F^p twoK` between a
composite and the empty word. -/
def freeTwoK_coev := Free.gen (R := twoK.noRel) (ic := false) twoK.coev

end CategoryTheory.Computad

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Composition in `B^op` is reversed: `op g ≫ op f = op (f ≫ g)`. Catches a `B^op` keeping the
order of composition. Catalogue: qt-def-opposite-bicategory. -/
theorem coop_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    g.toCoop ≫ f.toCoop = (f ≫ g).toCoop :=
  rfl

/-- 2-cells of `B^op` are reversed 2-cells of `B` (`B^op(α, β) = B(β, α)^op`). Catches Mathlib's
`Bᵒᵖ`, which reverses only 1-cells. Catalogue: qt-def-opposite-bicategory. -/
theorem coop_hom₂ {a b : B} (f g : a ⟶ b) :
    Nonempty (f.toCoop ⟶ g.toCoop) ↔ Nonempty (g ⟶ f) :=
  ⟨fun ⟨η⟩ => ⟨unCoop₂ η⟩, fun ⟨η⟩ => ⟨toCoop₂ η⟩⟩

/-- `(B^op)^op = B`: the associator of the double opposite is that of `B`. Catches an
associator of `B^op` built from the inverse or from the reversed triple. Catalogue:
qt-def-opposite-bicategory. -/
theorem coop_coop_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f.toCoop.toCoop g.toCoop.toCoop h.toCoop.toCoop).hom = toCoop₂ (toCoop₂ (α_ f g h).hom) :=
  rfl

/-- CMS's formula `φ† = (ev_Y ⊗ 1) ∘ (1 ⊗ φ ⊗ 1) ∘ (1 ⊗ coev_X)` for the mate, with
`coev_X : 𝟙 ⟶ X† ≫ X` and `ev_Y : Y ≫ Y† ⟶ 𝟙`. Catches left duals (`X ⊣ X†`) in place of right
duals. Catalogue: qt-con-dualization-functor. -/
theorem RightDuals.mate_eq (D : RightDuals B) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    D.mate η = (λ_ _).inv ≫ (D.adj f).unit ▷ D.dual g ≫ (α_ _ _ _).hom ≫
      D.dual f ◁ η ▷ D.dual g ≫ D.dual f ◁ (D.adj g).counit ≫ (ρ_ _).hom :=
  conjugateEquiv_symm_apply' _ _ η

/-- The left duals of a monoidal category `C` given by right duals of its one-object
bicategory (`ᘁY = Y†`, `η = coev_Y`, `ε = ev_Y`). -/
def RightDuals.hasLeftDual {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (D : RightDuals (MonoidalSingleObj C)) (Y : C) : HasLeftDual Y where
  leftDual := D.dual (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) Y
  exact :=
    { coevaluation' :=
        (D.adj (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) Y).unit
      evaluation' :=
        (D.adj (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) Y).counit
      coevaluation_evaluation' := by
        refine Eq.trans ?_
          (D.adj (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) Y).right_triangle
        simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom,
          Bicategory.id_whiskerRight, Category.id_comp]
        rfl
      evaluation_coevaluation' := by
        refine Eq.trans ?_
          (D.adj (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) Y).left_triangle
        simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
        simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom,
          Bicategory.id_whiskerRight, Category.comp_id]
        rfl }

/-- Test (one-object case): for a monoidal category `C` viewed as a one-object bicategory, the
mate `φ†` is Mathlib's dual morphism `ᘁφ` (`leftAdjointMate`) for the left duals given by the
chosen adjunctions. Catches a mate built from the wrong unit or counit, or a transposed
composite. Catalogue: qt-con-dualization-functor. -/
theorem RightDuals.mate_eq_leftAdjointMate {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (D : RightDuals (MonoidalSingleObj C)) {X Y : C} (η : X ⟶ Y) :
    letI : ∀ Z : C, HasLeftDual Z := D.hasLeftDual
    (D.mate (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) η : (ᘁY : C) ⟶ ᘁX) =
      leftAdjointMate η := by
  rw [RightDuals.mate_eq]
  simp only [leftAdjointMate]
  rw [MonoidalCategory.whisker_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- In a strictly pivotal 2-category every 1-cell is also left adjoint to its dual (`(-)†† = 1`).
Catches a definition without `(-)†† = 1_B`. Catalogue: qt-def-pivotal-bicategory-strict-case. -/
theorem StrictPivotal.ambidextrous [Bicategory.Strict B] (P : StrictPivotal B) {a b : B}
    (f : a ⟶ b) : Nonempty (f ⊣ P.dual f) := by
  have h := P.adj (P.dual f)
  rw [P.dual_dual] at h
  exact ⟨h⟩

/-- Duality preserves left whiskering strictly: `(f ◁ η)† = η† ▷ f†` (from the pseudofunctor
axioms of `dualization` and the strict comparison cells). Catches strictly pivotal structures
whose comparison cells are not identities. Catalogue: qt-def-pivotal-bicategory-strict-case. -/
theorem StrictPivotal.mate_whiskerLeft [Bicategory.Strict B] (P : StrictPivotal B) {a b c : B}
    (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    P.mate (f ◁ η) =
      eqToHom (P.dual_comp f h) ≫ P.mate η ▷ P.dual f ≫ eqToHom (P.dual_comp f g).symm := by
  have e := congrArg Quiver.Hom.unop ((RightDuals.dualizationOf P.adj).map₂_whisker_left f η)
  change P.mate (f ◁ η) =
    ((P.dualCompIso f h).inv ≫ P.mate η ▷ P.dual f) ≫ (P.dualCompIso f g).hom at e
  rw [e, P.dualCompIso_eq, P.dualCompIso_eq]
  simp only [eqToIso.inv, eqToIso.hom, Category.assoc]

/-- Duality preserves right whiskering strictly: `(η ▷ h)† = h† ◁ η†` (from the pseudofunctor
axioms of `dualization` and the strict comparison cells). Catches strictly pivotal structures
whose comparison cells are not identities. Catalogue: qt-def-pivotal-bicategory-strict-case. -/
theorem StrictPivotal.mate_whiskerRight [Bicategory.Strict B] (P : StrictPivotal B) {a b c : B}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    P.mate (η ▷ h) =
      eqToHom (P.dual_comp g h) ≫ P.dual h ◁ P.mate η ≫ eqToHom (P.dual_comp f h).symm := by
  have e := congrArg Quiver.Hom.unop ((RightDuals.dualizationOf P.adj).map₂_whisker_right η h)
  change P.mate (η ▷ h) =
    ((P.dualCompIso g h).inv ≫ P.dual h ◁ P.mate η) ≫ (P.dualCompIso f h).hom at e
  rw [e, P.dualCompIso_eq, P.dualCompIso_eq]
  simp only [eqToIso.inv, eqToIso.hom, Category.assoc]

/-- An evaluation turns a 2-cell `η` on one leg into its dual `η†` on the other. -/
theorem RightDuals.whiskerLeft_mate_counit (D : RightDuals B) {a b : B} {f g : a ⟶ b}
    (η : f ⟶ g) : f ◁ D.mate η ≫ (D.adj f).counit = η ▷ D.dual g ≫ (D.adj g).counit := by
  rw [D.mate_eq]
  calc
    _ = 𝟙 (f ≫ D.dual g) ⊗≫ f ◁ (D.adj f).unit ▷ D.dual g ⊗≫
          ((f ≫ D.dual f) ◁ (η ▷ D.dual g ≫ (D.adj g).counit) ≫
            (D.adj f).counit ▷ 𝟙 a) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 (f ≫ D.dual g) ⊗≫ rightZigzag (D.adj f).unit (D.adj f).counit ▷ D.dual g ⊗≫
          η ▷ D.dual g ⊗≫ (D.adj g).counit := by
      rw [whisker_exchange]; dsimp only [rightZigzag]; bicategory
    _ = _ := by rw [(D.adj f).right_triangle]; bicategory

/-- A coevaluation turns a 2-cell `η` on one leg into its mate on the other. -/
theorem unit_comp_conjugateEquiv_symm {a b : B} {f g : a ⟶ b} {l m : b ⟶ a} (A : l ⊣ f)
    (A' : m ⊣ g) (η : f ⟶ g) :
    A'.unit ≫ (conjugateEquiv A A').symm η ▷ g = A.unit ≫ l ◁ η := by
  rw [conjugateEquiv_symm_apply']
  calc
    _ = 𝟙 (𝟙 b) ⊗≫ (𝟙 b ◁ A'.unit ≫ A.unit ▷ (m ≫ g)) ⊗≫
          l ◁ η ▷ m ▷ g ⊗≫ l ◁ A'.counit ▷ g ⊗≫ 𝟙 (l ≫ g) := by bicategory
    _ = 𝟙 (𝟙 b) ⊗≫ A.unit ⊗≫ l ◁ (f ◁ A'.unit ≫ η ▷ (m ≫ g)) ⊗≫
          l ◁ A'.counit ▷ g ⊗≫ 𝟙 (l ≫ g) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (𝟙 b) ⊗≫ A.unit ⊗≫ l ◁ η ⊗≫
          l ◁ rightZigzag A'.unit A'.counit ⊗≫ 𝟙 (l ≫ g) := by
      rw [whisker_exchange]; dsimp only [rightZigzag]; bicategory
    _ = _ := by rw [A'.right_triangle]; bicategory

/-- The coevaluation of a composite is the nested coevaluation, the last of the three conditions of
display (3.8): this is where the comparison cell of `(-)†` being an identity is used. -/
theorem strictPivotal_unit_comp [Bicategory.Strict B] (P : StrictPivotal B) {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) :
    (P.adj (f ≫ g)).unit =
      ((P.adj g).comp (P.adj f)).unit ≫ eqToHom (P.dual_comp f g).symm ▷ (f ≫ g) := by
  have h := unit_comp_conjugateEquiv_symm (P.adj (f ≫ g)) ((P.adj g).comp (P.adj f)) (𝟙 _)
  rw [whiskerLeft_id, Category.comp_id] at h
  have hd : (conjugateEquiv (P.adj (f ≫ g)) ((P.adj g).comp (P.adj f))).symm (𝟙 _) =
      eqToHom (P.dual_comp f g).symm := by
    have e := congrArg Iso.hom (P.dualCompIso_eq f g)
    rwa [RightDuals.dualCompIso, conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
      eqToIso.hom] at e
  rw [hd] at h
  exact h.symm

/-- The comparison cells of the duality 2-functor carry the nested coevaluation to that of the
composite, and the identity to the coevaluation of the identity. So they are determined. -/
theorem RightDuals.dualization_comparison (D : RightDuals B) :
    (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), ((D.adj g).comp (D.adj f)).unit ≫
        ((RightDuals.dualizationOf D.adj).mapComp f g).hom.unop ▷ (f ≫ g) = (D.adj (f ≫ g)).unit) ∧
      ∀ a : B, (Bicategory.Adjunction.id a).unit ≫
        ((RightDuals.dualizationOf D.adj).mapId a).hom.unop ▷ 𝟙 a = (D.adj (𝟙 a)).unit := by
  refine ⟨fun f g => ?_, fun a => ?_⟩
  · exact (unit_comp_conjugateEquiv_symm (D.adj (f ≫ g)) ((D.adj g).comp (D.adj f)) (𝟙 _)).trans
      (by rw [whiskerLeft_id, Category.comp_id])
  · exact (unit_comp_conjugateEquiv_symm (D.adj (𝟙 a)) (Bicategory.Adjunction.id a) (𝟙 _)).trans
      (by rw [whiskerLeft_id, Category.comp_id])

/-- Whiskering commutes with the identification of equal 1-cells. -/
theorem whiskerLeft_eqToHom' {a b c : B} {f g : a ⟶ b} (h : f = g) {k l : b ⟶ c} (η : k ⟶ l) :
    f ◁ η ≫ eqToHom (congrArg (· ≫ l) h) = eqToHom (congrArg (· ≫ k) h) ≫ g ◁ η := by
  subst h; simp

/-- The trace `ev_f ∘ (α ⊗ 1) ∘ coev_{f†}` is cyclic: `η` after `θ` and `θ` after `η` have one
trace.  This needs `(-)†† = 1` on 2-cells and not only on 1-cells. -/
theorem strictPivotal_trace_comp_comm [Bicategory.Strict B] (P : StrictPivotal B) {a b : B}
    {f g : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ f) :
    (P.adj (P.dual f)).unit ≫ eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f)) ≫
        (η ≫ θ) ▷ P.dual f ≫ (P.adj f).counit =
      (P.adj (P.dual g)).unit ≫ eqToHom (congrArg (· ≫ P.dual g) (P.dual_dual g)) ≫
        (θ ≫ η) ▷ P.dual g ≫ (P.adj g).counit := by
  have hm := unit_comp_conjugateEquiv_symm (P.adj (P.dual f)) (P.adj (P.dual g)) (P.mate θ)
  rw [← RightDuals.mate, P.mate_mate, comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight,
    eqToHom_whiskerRight] at hm
  calc
    _ = (P.adj (P.dual f)).unit ≫ eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f)) ≫
        (η ▷ P.dual f ≫ g ◁ P.mate θ) ≫ (P.adj g).counit := by
      rw [comp_whiskerRight, Category.assoc, Category.assoc, P.whiskerLeft_mate_counit]
    _ = ((P.adj (P.dual f)).unit ≫ P.dual (P.dual f) ◁ P.mate θ) ≫
        eqToHom (congrArg (· ≫ P.dual g) (P.dual_dual f)) ≫ η ▷ P.dual g ≫
          (P.adj g).counit := by
      rw [← whisker_exchange]
      simp only [Category.assoc]
      rw [reassoc_of% (whiskerLeft_eqToHom' (P.dual_dual f) (P.mate θ))]
    _ = _ := by
      rw [← hm, comp_whiskerRight]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A bicategory has a choice of right duals exactly when every 1-cell has a right dual; a left
dual is not asked for. -/
theorem rightDuals_nonempty_iff :
    Nonempty (RightDuals B) ↔ ∀ {a b : B} (f : a ⟶ b), ∃ l : b ⟶ a, Nonempty (l ⊣ f) :=
  ⟨fun ⟨D⟩ _ _ f => ⟨D.dual f, ⟨D.adj f⟩⟩,
    fun h => ⟨{ dual := fun f => (h f).choose, adj := fun f => (h f).choose_spec.some }⟩⟩

/-- The duality 2-functor carried by a choice of duals is the identity on objects. -/
theorem RightDuals.dualization_obj (D : RightDuals B) (a : B) : D.dualization.obj a = a := by
  rw [D.dualization_eq]
  rfl

/-- The duality 2-functor carried by a choice of duals is `X ↦ X†` on 1-cells and `φ ↦ φ†` on
2-cells. -/
theorem RightDuals.dualization_values (D : RightDuals B) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (D.dualization.map f) (op (D.dual f)) ∧ HEq (D.dualization.map₂ η) (D.mate η).op := by
  rw [D.dualization_eq]
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Two choices with the same duals and adjunctions carry the same 2-functor: it is no further
datum. -/
theorem RightDuals.dualization_unique (D : RightDuals B) (F : Pseudofunctor B (Coop B))
    (h : F = RightDuals.dualizationOf D.adj) :
    ({ dual := D.dual, adj := D.adj, dualization := F, dualization_eq := h } : RightDuals B) =
      D := by
  obtain ⟨_, _, _, h'⟩ := D
  subst h h'
  rfl

/-- The duality 2-functor is built from the prescribed coevaluations and evaluations: sliding a
2-cell through the evaluation turns it into its image under `(-)†`. -/
theorem RightDuals.dualization_map₂_counit (D : RightDuals B) {a b : B} {f g : a ⟶ b}
    (η : f ⟶ g) : f ◁ ((RightDuals.dualizationOf D.adj).map₂ η).unop ≫ (D.adj f).counit =
      η ▷ D.dual g ≫ (D.adj g).counit :=
  D.whiskerLeft_mate_counit η

/-- The poset `0 ≤ 1` has no choice of right duals: a dual would be a 1-cell `1 ⟶ 0`. -/
theorem not_rightDuals_fin_two : IsEmpty (RightDuals (LocallyDiscrete (Fin 2))) :=
  ⟨fun D => absurd (leOfHom (D.dual (⟨homOfLE (by decide : (0 : Fin 2) ≤ 1)⟩ :
    (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩)).as) (by decide)⟩

/-- Test (one-object case, and more generally): a groupoid as a locally discrete 2-category is
strictly pivotal with `X† = X⁻¹`. Catches conditions no strict pivotal monoidal category meets.
Catalogue: qt-def-pivotal-bicategory-strict-case. -/
theorem strictPivotal_locallyDiscrete_groupoid (C : Type) [Groupoid C] :
    Nonempty (StrictPivotal (LocallyDiscrete C)) :=
  ⟨{ dual := fun f => ⟨inv f.as⟩
     adj := fun f =>
      { unit := eqToHom (Discrete.ext (IsIso.inv_hom_id f.as).symm)
        counit := eqToHom (Discrete.ext (IsIso.hom_inv_id f.as))
        left_triangle := Subsingleton.elim _ _
        right_triangle := Subsingleton.elim _ _ }
     dual_id := fun _ => Discrete.ext (by simp)
     dual_comp := fun _ _ => Discrete.ext (by simp)
     dualCompIso_eq := fun _ _ => Iso.ext (Subsingleton.elim _ _)
     dualIdIso_eq := fun _ => Iso.ext (Subsingleton.elim _ _)
     dual_dual := fun _ => Discrete.ext (by simp)
     mate_mate := fun _ => Subsingleton.elim _ _ }⟩

/-- A 2-category with a non-invertible 1-cell (the poset `0 ≤ 1`) has no strictly pivotal
structure: the dual would be a 1-cell `1 ⟶ 0`. Catches a definition without chosen duals.
Catalogue: qt-def-pivotal-bicategory-strict-case. -/
theorem not_strictPivotal_fin_two : IsEmpty (StrictPivotal (LocallyDiscrete (Fin 2))) :=
  ⟨fun P => absurd (leOfHom (P.dual (⟨homOfLE (by decide : (0 : Fin 2) ≤ 1)⟩ :
    (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩)).as) (by decide)⟩

namespace CharacterDuals

/-- The two objects. -/
structure Obj where
  /-- Which of the two objects. -/
  side : Bool

/-- A 1-cell: an integer modulo four. -/
@[ext] structure One where
  val : ZMod 4

/-- A 2-cell: two equal 1-cells and a scalar, written additively. -/
@[ext] structure Two (f g : One) where
  eq : f = g
  val : ZMod 4

/-- The 1-cells compose by addition. -/
instance : CategoryStruct Obj where
  Hom _ _ := One
  id _ := ⟨0⟩
  comp f g := ⟨f.val + g.val⟩

/-- The scalar of a 1-cell. -/
def v1 {a b : Obj} (f : a ⟶ b) : ZMod 4 := One.val f

theorem ext1 {a b : Obj} {f g : a ⟶ b} (h : v1 f = v1 g) : f = g := One.ext h

@[simp] theorem v1_id (a : Obj) : v1 (𝟙 a) = 0 := rfl

@[simp] theorem v1_comp {a b c : Obj} (f : a ⟶ b) (g : b ⟶ c) : v1 (f ≫ g) = v1 f + v1 g := rfl

/-- The 2-cells compose by addition. -/
@[instance_reducible]
def homCat (a b : Obj) : Category (a ⟶ b) where
  Hom f g := Two f g
  id _ := ⟨rfl, 0⟩
  comp η θ := ⟨η.eq.trans θ.eq, η.val + θ.val⟩
  id_comp η := Two.ext (zero_add η.val)
  comp_id η := Two.ext (add_zero η.val)
  assoc η θ ι := Two.ext (add_assoc η.val θ.val ι.val)

section

attribute [local instance] homCat

/-- The scalar of a 2-cell. -/
def cc {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) : ZMod 4 := Two.val η

/-- The 2-cell with a given scalar. -/
def mk2 {a b : Obj} {f g : a ⟶ b} (e : v1 f = v1 g) (x : ZMod 4) : f ⟶ g :=
  (⟨ext1 e, x⟩ : Two f g)

theorem v1_eq {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) : v1 f = v1 g := congrArg One.val (Two.eq η)

theorem ext2 {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (h : cc η = cc θ) : η = θ := Two.ext h

@[simp] theorem cc_mk2 {a b : Obj} {f g : a ⟶ b} (e : v1 f = v1 g) (x : ZMod 4) : cc (mk2 e x : f ⟶ g) = x := rfl

@[simp] theorem cc_id {a b : Obj} (f : a ⟶ b) : cc (𝟙 f) = 0 := rfl

@[simp] theorem cc_comp {a b : Obj} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cc (η ≫ θ) = cc η + cc θ := rfl

@[simp] theorem cc_eqToHom {a b : Obj} {f g : a ⟶ b} (h : f = g) : cc (eqToHom h) = 0 := by
  subst h; rfl

theorem one_assoc {a b c d : Obj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := ext1 (by simp [add_assoc])

theorem one_id_comp {a b : Obj} (f : a ⟶ b) : 𝟙 a ≫ f = f := ext1 (by simp)

theorem one_comp_id {a b : Obj} (f : a ⟶ b) : f ≫ 𝟙 b = f := ext1 (by simp)

instance bicat : Bicategory Obj where
  homCategory := homCat
  whiskerLeft {a b c} f {g h} η := mk2 (by rw [v1_comp, v1_comp, v1_eq η]) (cc η)
  whiskerRight {a b c f g} η h := mk2 (by rw [v1_comp, v1_comp, v1_eq η]) (cc η)
  associator f g h := eqToIso (one_assoc f g h)
  leftUnitor f := eqToIso (one_id_comp f)
  rightUnitor f := eqToIso (one_comp_id f)
  whiskerLeft_id := by intros; exact ext2 (by simp)
  whiskerLeft_comp := by intros; exact ext2 (by simp)
  id_whiskerLeft := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv])
  comp_whiskerLeft := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv])
  id_whiskerRight := by intros; exact ext2 (by simp)
  comp_whiskerRight := by intros; exact ext2 (by simp)
  whiskerRight_id := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv])
  whiskerRight_comp := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv])
  whisker_assoc := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv])
  whisker_exchange := by intros; exact ext2 (by simp [add_comm])
  pentagon := by intros; exact ext2 (by simp [eqToIso.hom])
  triangle := by intros; exact ext2 (by simp [eqToIso.hom])

end

instance : Bicategory.Strict Obj where
  id_comp := one_id_comp
  comp_id := one_comp_id
  assoc := one_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp] theorem cc_id2 {a b : Obj} (f : a ⟶ b) : cc (𝟙 f) = 0 := rfl

@[simp] theorem cc_comp2 {a b : Obj} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cc (η ≫ θ) = cc η + cc θ := rfl

@[simp] theorem cc_eqToHom2 {a b : Obj} {f g : a ⟶ b} (h : f = g) :
    cc (eqToHom h : f ⟶ g) = 0 := by
  subst h; rfl

@[simp] theorem cc_whiskerLeft {a b c : Obj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cc (f ◁ η) = cc η := rfl

@[simp] theorem cc_whiskerRight {a b c : Obj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cc (η ▷ h) = cc η := rfl

@[simp] theorem cc_assoc_hom {a b c d : Obj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cc (α_ f g h).hom = 0 := cc_eqToHom2 (one_assoc f g h)

@[simp] theorem cc_assoc_inv {a b c d : Obj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cc (α_ f g h).inv = 0 := cc_eqToHom2 (one_assoc f g h).symm

@[simp] theorem cc_lu_hom {a b : Obj} (f : a ⟶ b) : cc (λ_ f).hom = 0 :=
  cc_eqToHom2 (one_id_comp f)

@[simp] theorem cc_lu_inv {a b : Obj} (f : a ⟶ b) : cc (λ_ f).inv = 0 :=
  cc_eqToHom2 (one_id_comp f).symm

@[simp] theorem cc_ru_hom {a b : Obj} (f : a ⟶ b) : cc (ρ_ f).hom = 0 :=
  cc_eqToHom2 (one_comp_id f)

@[simp] theorem cc_ru_inv {a b : Obj} (f : a ⟶ b) : cc (ρ_ f).inv = 0 :=
  cc_eqToHom2 (one_comp_id f).symm

/-- The duals `f† = -f` whose coevaluation is the character `f ↦ t f`, written additively. -/
def duals (t : ZMod 4) : RightDuals Obj where
  dual {a b} f := (⟨-v1 f⟩ : One)
  adj f :=
    { unit := mk2 (neg_add_cancel (v1 f)).symm (t * v1 f)
      counit := mk2 (add_neg_cancel (v1 f)) (-(t * v1 f))
      left_triangle := ext2 (by
        simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
        exact add_neg_cancel (t * v1 f))
      right_triangle := ext2 (by
        simp [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso]
        exact add_neg_cancel (t * v1 f)) }

variable (t : ZMod 4)

@[simp] theorem v1_dual {a b : Obj} (f : a ⟶ b) : v1 ((duals t).dual f) = -v1 f := rfl

@[simp] theorem cc_unit {a b : Obj} (f : a ⟶ b) : cc ((duals t).adj f).unit = t * v1 f := rfl

@[simp] theorem cc_counit {a b : Obj} (f : a ⟶ b) :
    cc ((duals t).adj f).counit = -(t * v1 f) := rfl

theorem cc_mate {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) : cc ((duals t).mate η) = cc η := by
  rw [RightDuals.mate, Bicategory.conjugateEquiv_symm_apply']
  simp [v1_eq η]

theorem cc_dualCompIso {a b c : Obj} (f : a ⟶ b) (g : b ⟶ c) :
    cc ((duals t).dualCompIso f g).hom = 0 := by
  rw [RightDuals.dualCompIso, Bicategory.conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
    Bicategory.conjugateEquiv_symm_apply']
  simp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, bicategoricalComp,
    BicategoricalCoherence.iso, mul_add, add_assoc, add_comm, add_left_comm]

theorem cc_dualIdIso (a : Obj) : cc ((duals t).dualIdIso a).hom = 0 := by
  rw [RightDuals.dualIdIso, Bicategory.conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
    Bicategory.conjugateEquiv_symm_apply']
  simp [Bicategory.Adjunction.id]

/-- These duals are strictly pivotal. -/
def pivotal : StrictPivotal Obj where
  toRightDuals := duals t
  dual_id _ := ext1 (by simp)
  dual_comp f g := ext1 (by simp [add_comm])
  dualCompIso_eq f g := Iso.ext (ext2 (by rw [cc_dualCompIso, eqToIso.hom, cc_eqToHom2]))
  dualIdIso_eq a := Iso.ext (ext2 (by rw [cc_dualIdIso, eqToIso.hom, cc_eqToHom2]))
  dual_dual f := ext1 (by simp)
  mate_mate η := ext2 (by simp [cc_mate])

end CharacterDuals

open CharacterDuals in
/-- The two-object 2-category of `ℤ/4`-graded lines with `f† = -f` and coevaluation a character
is strictly pivotal: duals differ from the cells they are duals of and coevaluations are no
identities. -/
theorem strictPivotal_characterDuals :
    ∃ P : StrictPivotal Obj, P.toRightDuals = duals 1 ∧
      ∃ (a b : Obj) (f : a ⟶ b), a ≠ b ∧ v1 (P.dual f) ≠ v1 f ∧ cc (P.adj f).unit ≠ 0 :=
  ⟨pivotal 1, rfl, ⟨false⟩, ⟨true⟩, (⟨1⟩ : One), fun h => Bool.noConfusion (congrArg Obj.side h),
    (by decide : (-1 : ZMod 4) ≠ 1), (by decide : (1 : ZMod 4) * 1 ≠ 0)⟩

namespace RescaledDuals

/-- The scalars. -/
abbrev G := Multiplicative (ZMod 3)

/-- The object type. -/
def Obj : Type := Unit

/-- The 2-cells. -/
def Hom2 (f g : ZMod 2) : Type := PLift (f = g) × G

/-- 1-cells are `ZMod 2`, composed by `+`. -/
instance : CategoryStruct Obj where
  Hom _ _ := ZMod 2
  id _ := 0
  comp f g := f + g

/-- The hom-categories. -/
instance homCat (a b : Obj) : Category (a ⟶ b) where
  Hom f g := Hom2 f g
  id _ := (⟨rfl⟩, 1)
  comp η θ := (⟨η.1.down.trans θ.1.down⟩, η.2 * θ.2)
  id_comp η := Prod.ext rfl (one_mul _)
  comp_id η := Prod.ext rfl (mul_one _)
  assoc _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

/-- The scalar of a 2-cell. -/
def cc {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) : G := _root_.Prod.snd (α := PLift (f = g)) η

/-- Helper lemma: a 2-cell is determined by its scalar. -/
theorem ext2 {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (h : cc η = cc θ) : η = θ := by
  rcases η with ⟨⟨p⟩, x⟩; rcases θ with ⟨⟨q⟩, y⟩; change x = y at h; subst h; rfl

/-- A 1-cell as an element of `ZMod 2`. -/
@[reducible] def z {a b : Obj} (f : a ⟶ b) : ZMod 2 := f

/-- Helper lemma. -/
@[simp] theorem cc_id {a b : Obj} (f : a ⟶ b) : cc (𝟙 f) = 1 := rfl

/-- Helper lemma. -/
@[simp] theorem cc_comp {a b : Obj} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cc (η ≫ θ) = cc η * cc θ := rfl

/-- Helper lemma. -/
@[simp] theorem cc_eqToHom {a b : Obj} {f g : a ⟶ b} (h : f = g) : cc (eqToHom h) = 1 := by
  subst h; rfl

/-- Left whiskering. -/
def wl {a b c : Obj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (f ≫ g : a ⟶ c) ⟶ (f ≫ h : a ⟶ c) :=
  ((⟨congrArg (z f + ·) η.1.down⟩ : PLift _), η.2)

/-- Right whiskering. -/
def wr {a b c : Obj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (f ≫ h : a ⟶ c) ⟶ (g ≫ h : a ⟶ c) :=
  ((⟨congrArg (· + z h) η.1.down⟩ : PLift _), η.2)

/-- Helper lemma. -/
@[simp] theorem cc_wl {a b c : Obj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cc (wl f η) = cc η := rfl

/-- Helper lemma. -/
@[simp] theorem cc_wr {a b c : Obj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cc (wr η h) = cc η := rfl

/-- The bicategory. -/
instance bicat : Bicategory Obj where
  homCategory := homCat
  whiskerLeft := wl
  whiskerRight := wr
  associator f g h := eqToIso (add_assoc (z f) (z g) (z h))
  leftUnitor f := eqToIso (zero_add (z f))
  rightUnitor f := eqToIso (add_zero (z f))
  whiskerLeft_id := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  whiskerLeft_comp := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  id_whiskerLeft := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  comp_whiskerLeft := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  id_whiskerRight := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  comp_whiskerRight := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  whiskerRight_id := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  whiskerRight_comp := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  whisker_assoc := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  whisker_exchange := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  pentagon := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])
  triangle := by intros; exact ext2 (by simp [eqToIso.hom, eqToIso.inv, mul_comm])

attribute [-instance] homCat

/-- The bicategory is strict. -/
instance : Bicategory.Strict Obj where
  id_comp f := zero_add (z f)
  comp_id f := add_zero (z f)
  assoc f g h := add_assoc (z f) (z g) (z h)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Helper lemma. -/
@[simp] theorem cc_comp2 {a b : Obj} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cc (η ≫ θ) = cc η * cc θ := rfl

/-- Helper lemma. -/
@[simp] theorem cc_eqToHom2 {a b : Obj} {f g : a ⟶ b} (h : f = g) :
    cc (eqToHom h : f ⟶ g) = 1 := by
  subst h; rfl

/-- Helper lemma. -/
@[simp] theorem cc_whiskerLeft {a b c : Obj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cc (f ◁ η) = cc η := rfl

/-- Helper lemma. -/
@[simp] theorem cc_whiskerRight {a b c : Obj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cc (η ▷ h) = cc η := rfl

/-- Helper lemma. -/
@[simp] theorem cc_assoc_hom {a b c d : Obj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cc (α_ f g h).hom = 1 :=
  cc_eqToHom (add_assoc (z f) (z g) (z h))

/-- Helper lemma. -/
@[simp] theorem cc_assoc_inv {a b c d : Obj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cc (α_ f g h).inv = 1 :=
  cc_eqToHom (add_assoc (z f) (z g) (z h)).symm

/-- Helper lemma. -/
@[simp] theorem cc_lu_hom {a b : Obj} (f : a ⟶ b) : cc (λ_ f).hom = 1 :=
  cc_eqToHom (zero_add (z f))

/-- Helper lemma. -/
@[simp] theorem cc_lu_inv {a b : Obj} (f : a ⟶ b) : cc (λ_ f).inv = 1 :=
  cc_eqToHom (zero_add (z f)).symm

/-- Helper lemma. -/
@[simp] theorem cc_ru_hom {a b : Obj} (f : a ⟶ b) : cc (ρ_ f).hom = 1 :=
  cc_eqToHom (add_zero (z f))

/-- Helper lemma. -/
@[simp] theorem cc_ru_inv {a b : Obj} (f : a ⟶ b) : cc (ρ_ f).inv = 1 :=
  cc_eqToHom (add_zero (z f)).symm

/-- The non-multiplicative rescaling. -/
def lam (f : ZMod 2) : G := if f = 0 then 1 else Multiplicative.ofAdd 1

/-- Helper lemma. -/
theorem ff (f : ZMod 2) : f + f = 0 := by fin_cases f <;> decide

/-- The rescaled adjunction `X ⊣ X`. -/
def adjX {a b : Obj} (f : a ⟶ b) : (f : b ⟶ a) ⊣ f where
  unit := ((⟨(ff f).symm⟩ : PLift _), (lam f)⁻¹)
  counit := ((⟨ff f⟩ : PLift _), lam f)
  left_triangle := ext2 (by
    simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, eqToIso.hom]
    exact inv_mul_cancel (lam f))
  right_triangle := ext2 (by
    simp [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, eqToIso.hom]
    exact inv_mul_cancel (lam f))

/-- The duals `X† = X` with the rescaled adjunctions. -/
def duals : RightDuals Obj where
  dual f := f
  adj f := adjX f

/-- Helper lemma. -/
theorem lam_eq {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) : lam f = lam g := by
  rcases η with ⟨⟨h⟩, _⟩; cases h; rfl

/-- Helper lemma: mates are the identity on scalars. -/
@[simp] theorem cc_mate {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) : cc (duals.mate η) = cc η := by
  rw [RightDuals.mate, conjugateEquiv_symm_apply']
  simp only [cc_comp, cc_whiskerLeft, cc_whiskerRight, cc_lu_inv, cc_ru_hom, cc_assoc_hom]
  change 1 * ((lam f)⁻¹ * (1 * (cc η * (lam g * 1)))) = cc η
  rw [lam_eq η]; simp only [one_mul, mul_one]; rw [mul_comm, mul_assoc, mul_inv_cancel, mul_one]

/-- The object. -/
def pt : Obj := ()

/-- The 1-cell `1 : pt ⟶ pt`. -/
def one : pt ⟶ pt := (1 : ZMod 2)

end RescaledDuals

open RescaledDuals in
/-- Duals with coevaluations rescaled by a non-multiplicative scalar (`RescaledDuals`) satisfy
`𝟙† = 𝟙`, `(f ≫ g)† = g† ≫ f†`, strict compatibility of mates with whiskering and `(-)†† = 1` on
1-cells and 2-cells, but they are not strictly pivotal: the comparison cell `1† ≫ 1† ≅ (1 ≫ 1)†`
is the scalar `lam 1 ^ 2 ≠ 1`, so `coev_{1 ≫ 1}` is not the nested coevaluation (CMS (3.8), third
line). Catches a definition without strict comparison cells of `(-)†`. Catalogue:
qt-def-pivotal-bicategory-strict-case. -/
theorem not_strictPivotal_rescaledDuals :
    (∀ a : Obj, duals.dual (𝟙 a) = 𝟙 a) ∧
    (∃ hc : ∀ {a b c : Obj} (f : a ⟶ b) (g : b ⟶ c),
        duals.dual (f ≫ g) = duals.dual g ≫ duals.dual f,
      (∀ {a b c : Obj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h), duals.mate (f ◁ η) =
        eqToHom (hc f h) ≫ duals.mate η ▷ duals.dual f ≫ eqToHom (hc f g).symm) ∧
      (∀ {a b c : Obj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c), duals.mate (η ▷ h) =
        eqToHom (hc g h) ≫ duals.dual h ◁ duals.mate η ≫ eqToHom (hc f h).symm)) ∧
    (∃ hd : ∀ {a b : Obj} (f : a ⟶ b), duals.dual (duals.dual f) = f,
      ∀ {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g),
        duals.mate (duals.mate η) = eqToHom (hd f) ≫ η ≫ eqToHom (hd g).symm) ∧
    ¬ ∃ P : StrictPivotal Obj, P.toRightDuals = duals := by
  refine ⟨fun _ => rfl, ⟨fun f g => add_comm (z f) (z g), ?_, ?_⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  all_goals try (intros; apply ext2
                 simp only [cc_mate, cc_comp2, cc_eqToHom2, cc_whiskerLeft, cc_whiskerRight,
                   mul_one]
                 exact (one_mul _).symm.trans (congrArg (· * _) (cc_eqToHom _).symm))
  rintro ⟨⟨D, _, _, hcomp, _, _, _⟩, rfl⟩
  have h := congrArg (fun i => cc i.hom) (hcomp one one)
  rw [RightDuals.dualCompIso, conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
    conjugateEquiv_symm_apply', eqToIso.hom, cc_eqToHom] at h
  simp [Bicategory.Adjunction.comp, bicategoricalComp, BicategoricalCoherence.iso, duals,
    adjX] at h
  revert h
  decide

/-- The identity 2-functor of a strictly pivotal 2-category is strictly pivotal. Catches
a condition that `F` commutes with something other than `(-)†`. Catalogue:
qt-def-pivotal-2-functor-strict-case. -/
theorem isStrictPivotal_id [Bicategory.Strict B] (P : StrictPivotal B) :
    (Pseudofunctor.id B).IsStrictPivotal P P :=
  fun _ => rfl

/-- The identity 2-functor is strictly pivotal from `P` to `Q` exactly when `P` and `Q` choose
the same duals. Catches a condition on double duals only (`F(X††) = F(X)††` holds for every
`F`, since `X†† = X`). Catalogue: qt-def-pivotal-2-functor-strict-case. -/
theorem isStrictPivotal_id_iff [Bicategory.Strict B] (P Q : StrictPivotal B) :
    (Pseudofunctor.id B).IsStrictPivotal P Q ↔ ∀ {a b : B} (f : a ⟶ b), P.dual f = Q.dual f :=
  ⟨fun h _ _ f => h f, fun h _ _ f => h f⟩

open CharacterDuals in
/-- A strictly pivotal 2-functor need not preserve coevaluations, since the source asks only for
`F(X†) = F(X)†`: the identity is one between two structures with the same duals and different
coevaluations. -/
theorem isStrictPivotal_id_and_unit_ne :
    (Pseudofunctor.id Obj).IsStrictPivotal (pivotal 0) (pivotal 1) ∧
      ∃ (a b : Obj) (f : a ⟶ b), ((pivotal 0).adj f).unit ≠ ((pivotal 1).adj f).unit :=
  ⟨fun _ => rfl, ⟨false⟩, ⟨true⟩, (⟨1⟩ : One), fun h =>
    (by decide : (0 : ZMod 4) * 1 ≠ 1 * 1) (congrArg cc h)⟩

/-- Strictly pivotal 2-functors are closed under composition (Mathlib's `Pseudofunctor.comp`).
Catches a condition that is not stable under composition, such as one comparing `F(X†)` with a
dual in the source. Catalogue: qt-def-pivotal-2-functor-strict-case. -/
theorem isStrictPivotal_comp [Bicategory.Strict B] {C : Type*} [Bicategory C]
    [Bicategory.Strict C] {E : Type*} [Bicategory E] [Bicategory.Strict E] {P : StrictPivotal B}
    {Q : StrictPivotal C} {R : StrictPivotal E} {F : Pseudofunctor B C}
    {G : Pseudofunctor C E} (hF : F.IsStrictPivotal P Q) (hG : G.IsStrictPivotal Q R) :
    (F.comp G).IsStrictPivotal P R := fun f => by
  show G.map (F.map (P.dual f)) = R.dual (G.map (F.map f))
  rw [hF, hG]

end CategoryTheory.Bicategory

universe w₁ v₁ u₁

open CategoryTheory Bicategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Free.Quiver

abbrev Cell1 : Type := ZMod 4 × ZMod 4

/-- The two objects. -/
inductive TwoObj : Type
  /-- The first object. -/
  | zero : TwoObj
  /-- The second object. -/
  | one : TwoObj

def Hom2 (f g : Cell1) : Type := PLift (f.1 = g.1) × ZMod 5

/-- The 1-cells between any two objects are `Cell1`, composed by addition. -/
instance : CategoryStruct TwoObj where
  Hom _ _ := Cell1
  id _ := 0
  comp f g := f + g

/-- The hom-categories: scalars, composed by multiplication. -/
instance homCat (a b : TwoObj) : Category (a ⟶ b) where
  Hom f g := Hom2 f g
  id _ := (⟨rfl⟩, 1)
  comp η θ := (⟨η.1.down.trans θ.1.down⟩, η.2 * θ.2)
  id_comp _ := Prod.ext rfl (one_mul _)
  comp_id _ := Prod.ext rfl (mul_one _)
  assoc _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

/-- A 1-cell as an element of `Cell1`. -/
@[reducible] def z {a b : TwoObj} (f : a ⟶ b) : Cell1 := f

/-- The scalar of a 2-cell. -/
def cc {a b : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) : ZMod 5 :=
  _root_.Prod.snd (α := PLift ((z f).1 = (z g).1)) η

/-- A 2-cell is determined by its scalar. -/
theorem ext2 {a b : TwoObj} {f g : a ⟶ b} {η θ : f ⟶ g} (h : cc η = cc θ) : η = θ := by
  rcases η with ⟨⟨p⟩, x⟩; rcases θ with ⟨⟨q⟩, y⟩; change x = y at h; subst h; rfl

/-- The scalar of an identity 2-cell. -/
@[simp] theorem cc_id {a b : TwoObj} (f : a ⟶ b) : cc (𝟙 f) = 1 := rfl

/-- The scalar of a vertical composite. -/
@[simp] theorem cc_comp {a b : TwoObj} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cc (η ≫ θ) = cc η * cc θ := rfl

/-- The scalar of an `eqToHom`. -/
@[simp] theorem cc_eqToHom {a b : TwoObj} {f g : a ⟶ b} (h : f = g) : cc (eqToHom h) = 1 := by
  subst h; rfl

/-- Left whiskering keeps the scalar. -/
def wl {a b c : TwoObj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (f ≫ g : a ⟶ c) ⟶ (f ≫ h : a ⟶ c) :=
  ((⟨congrArg ((z f).1 + ·) η.1.down⟩ : PLift _), η.2)

/-- Right whiskering keeps the scalar. -/
def wr {a b c : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (f ≫ h : a ⟶ c) ⟶ (g ≫ h : a ⟶ c) :=
  ((⟨congrArg (· + (z h).1) η.1.down⟩ : PLift _), η.2)

/-- The scalar of a left whiskering. -/
@[simp] theorem cc_wl {a b c : TwoObj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cc (wl f η) = cc η := rfl

/-- The scalar of a right whiskering. -/
@[simp] theorem cc_wr {a b c : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cc (wr η h) = cc η := rfl

/-- The strict 2-category `TwoObj`: constraints `eqToIso`. -/
instance bicat : Bicategory TwoObj where
  homCategory := homCat
  whiskerLeft := wl
  whiskerRight := wr
  associator f g h := eqToIso (add_assoc (z f) (z g) (z h))
  leftUnitor f := eqToIso (zero_add (z f))
  rightUnitor f := eqToIso (add_zero (z f))
  whiskerLeft_id := by
    intros; exact ext2 (by
      simp only [cc_wl, cc_id])
  whiskerLeft_comp := by
    intros; exact ext2 (by
      simp only [cc_wl, cc_comp])
  id_whiskerLeft := by
    intros; exact ext2 (by
      simp only [cc_wl, eqToIso.hom, eqToIso.inv, cc_comp, cc_eqToHom, mul_comm, one_mul])
  comp_whiskerLeft := by
    intros; exact ext2 (by
      simp only [cc_wl, eqToIso.hom, eqToIso.inv, cc_comp, cc_eqToHom, mul_comm, one_mul])
  id_whiskerRight := by
    intros; exact ext2 (by
      simp only [cc_wr, cc_id])
  comp_whiskerRight := by
    intros; exact ext2 (by
      simp only [cc_wr, cc_comp])
  whiskerRight_id := by
    intros; exact ext2 (by
      simp only [cc_wr, eqToIso.hom, eqToIso.inv, cc_comp, cc_eqToHom, mul_comm, one_mul])
  whiskerRight_comp := by
    intros; exact ext2 (by
      simp only [cc_wr, eqToIso.inv, eqToIso.hom, cc_comp, cc_eqToHom, mul_comm, one_mul])
  whisker_assoc := by
    intros; exact ext2 (by
      simp only [cc_wr, cc_wl, eqToIso.hom, eqToIso.inv, cc_comp, cc_eqToHom, mul_comm, one_mul])
  whisker_exchange := by
    intros; exact ext2 (by
      simp only [cc_comp, cc_wl, cc_wr, mul_comm])
  pentagon := by
    intros; exact ext2 (by
      simp only [eqToIso.hom, cc_comp, cc_wr, cc_eqToHom, cc_wl, mul_one, eqToHom_trans])
  triangle := by
    intros; exact ext2 (by
      simp only [eqToIso.hom, cc_comp, cc_eqToHom, cc_wl, mul_one, cc_wr])

attribute [-instance] homCat

/-- `TwoObj` is a strict 2-category. -/
instance : Bicategory.Strict TwoObj where
  id_comp f := zero_add (z f)
  comp_id f := add_zero (z f)
  assoc f g h := add_assoc (z f) (z g) (z h)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The scalar of a vertical composite in the bicategory. -/
@[simp] theorem cc_comp2 {a b : TwoObj} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cc (η ≫ θ) = cc η * cc θ := rfl

/-- The scalar of an `eqToHom` in the bicategory. -/
@[simp] theorem cc_eqToHom2 {a b : TwoObj} {f g : a ⟶ b} (h : f = g) :
    cc (eqToHom h : f ⟶ g) = 1 := by
  subst h; rfl

/-- The scalar of an identity 2-cell in the bicategory. -/
@[simp] theorem cc_id2 {a b : TwoObj} (f : a ⟶ b) : cc (𝟙 f) = 1 := rfl

/-- Conjugating by `eqToHom`s keeps the scalar. -/
theorem cc_eqToHom_comp_eqToHom {a b : TwoObj} {f f' g g' : a ⟶ b} (p : f = f') (η : f' ⟶ g')
    (q : g' = g) : cc (eqToHom p ≫ η ≫ eqToHom q) = cc η := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The scalar of `f ◁ η`. -/
@[simp] theorem cc_whiskerLeft {a b c : TwoObj} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cc (f ◁ η) = cc η := rfl

/-- The scalar of `η ▷ h`. -/
@[simp] theorem cc_whiskerRight {a b c : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cc (η ▷ h) = cc η := rfl

/-- The associator has scalar `1`. -/
@[simp] theorem cc_assoc_hom {a b c d : TwoObj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cc (α_ f g h).hom = 1 :=
  cc_eqToHom (add_assoc (z f) (z g) (z h))

/-- The inverse associator has scalar `1`. -/
@[simp] theorem cc_assoc_inv {a b c d : TwoObj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cc (α_ f g h).inv = 1 :=
  cc_eqToHom (add_assoc (z f) (z g) (z h)).symm

/-- The left unitor has scalar `1`. -/
@[simp] theorem cc_lu_hom {a b : TwoObj} (f : a ⟶ b) : cc (λ_ f).hom = 1 :=
  cc_eqToHom (zero_add (z f))

/-- The inverse left unitor has scalar `1`. -/
@[simp] theorem cc_lu_inv {a b : TwoObj} (f : a ⟶ b) : cc (λ_ f).inv = 1 :=
  cc_eqToHom (zero_add (z f)).symm

/-- The right unitor has scalar `1`. -/
@[simp] theorem cc_ru_hom {a b : TwoObj} (f : a ⟶ b) : cc (ρ_ f).hom = 1 :=
  cc_eqToHom (add_zero (z f))

/-- The inverse right unitor has scalar `1`. -/
@[simp] theorem cc_ru_inv {a b : TwoObj} (f : a ⟶ b) : cc (ρ_ f).inv = 1 :=
  cc_eqToHom (add_zero (z f)).symm

/-- The character `χ(k) = 2 ^ k` of `ZMod 4` in `ZMod 5`. -/
def chi (k : ZMod 4) : ZMod 5 := 2 ^ k.val

/-- `χ` is a character. -/
theorem chi_add : ∀ k l : ZMod 4, chi (k + l) = chi k * chi l := by decide

/-- `χ(0) = 1`. -/
theorem chi_zero : chi 0 = 1 := rfl

theorem grade_eq {a b : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) : (z f).1 = (z g).1 := by
  rcases η with ⟨⟨h⟩, _⟩; exact h

/-- The coevaluation scalar `χ(f.1 + 2 f.2)`, a character of `ZMod 4 × ZMod 4`. -/
def coevTwo (f : Cell1) : ZMod 5 := chi (f.1 + 2 * f.2)

/-- `coevTwo` is a character. -/
theorem coevTwo_add (f g : Cell1) : coevTwo (f + g) = coevTwo f * coevTwo g := by
  unfold coevTwo; rw [← chi_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- `coev_f * ev_f = 1` for `ev_f = coevTwo (-f)`. -/
theorem coevTwo_mul_neg (f : Cell1) : coevTwo f * coevTwo (-f) = 1 := by
  rw [← coevTwo_add, add_neg_cancel]; rfl

/-- The 1-cell `(1, 0) : zero ⟶ one`. -/
def xTwo : TwoObj.zero ⟶ TwoObj.one := ((1 : ZMod 4), (0 : ZMod 4))

def xTwo' : TwoObj.zero ⟶ TwoObj.one := ((1 : ZMod 4), (1 : ZMod 4))

/-- The 2-cell `xTwo ⟶ xTwo'` with scalar `1`. -/
def isoTwo : xTwo ⟶ xTwo' := ((⟨rfl⟩ : PLift _), (1 : ZMod 5))

/-- `χ(2 (q - p)) χ(2 (p - q)) = 1`. -/
theorem chi_two_mul : ∀ p q : ZMod 4, chi (2 * (-q - -p)) * chi (2 * (p - q)) = 1 := by decide

/-- The loop `(1, 0) : zero ⟶ zero`. -/
def yTwo : TwoObj.zero ⟶ TwoObj.zero := ((1 : ZMod 4), (0 : ZMod 4))

def wTwo : TwoObj.zero ⟶ TwoObj.zero := ((0 : ZMod 4), (1 : ZMod 4))

/-- The transposition of `1` and `2` in `ZMod 4`, an involution fixing `0` that is not additive. -/
def swap12 (n : ZMod 4) : ZMod 4 := if n = 1 then 2 else if n = 2 then 1 else n

/-- A coevaluation scalar that is not a character: `1` at `0`, `2` elsewhere. -/
def coevBad (f : Cell1) : ZMod 5 := if f = 0 then 1 else 2

/-- Its inverse: `1` at `0`, `3` elsewhere. -/
def evBad (f : Cell1) : ZMod 5 := if f = 0 then 1 else 3

/-- The character `χ(f.1 + f.2)` of `ZMod 4 × ZMod 4`, odd on the label. -/
def coevOdd (f : Cell1) : ZMod 5 := chi (f.1 + f.2)

/-- `coevOdd` is a character. -/
theorem coevOdd_add (f g : Cell1) : coevOdd (f + g) = coevOdd f * coevOdd g := by
  unfold coevOdd; rw [← chi_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- `coevOdd f * coevOdd (-f) = 1`. -/
theorem coevOdd_mul_neg (f : Cell1) : coevOdd f * coevOdd (-f) = 1 := by
  rw [← coevOdd_add, add_neg_cancel]; rfl

/-- Right duals on `TwoObj` from a dual map `d` that negates grades and scalars `c`, `e` with
`c f * e f = 1`: `coev_f = c f`, `ev_f = e f`. -/
def mkDuals (d : Cell1 → Cell1) (hd : ∀ f, (d f).1 = -f.1) (c e : Cell1 → ZMod 5)
    (hce : ∀ f, c f * e f = 1) : RightDuals TwoObj where
  dual f := d f
  adj f :=
    { unit := ((⟨by show (0 : ZMod 4) = (d f).1 + f.1; rw [hd, neg_add_cancel]⟩ : PLift _), c f)
      counit := ((⟨by show f.1 + (d f).1 = 0; rw [hd, add_neg_cancel]⟩ : PLift _), e f)
      left_triangle := ext2 (by
        simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
          whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
          Iso.inv_hom_id, Category.comp_id, cc_comp, cc_assoc_hom, one_mul, cc_lu_hom, cc_ru_inv,
          mul_one]
        exact hce f)
      right_triangle := ext2 (by
        simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
          whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
          Iso.inv_hom_id, Iso.symm_hom, cc_comp, cc_assoc_inv, one_mul, cc_ru_hom, cc_lu_inv,
          mul_one]
        exact hce f) }

section mk

variable (d : Cell1 → Cell1) (hd : ∀ f, (d f).1 = -f.1) (c e : Cell1 → ZMod 5)
  (hce : ∀ f, c f * e f = 1)

/-- The coevaluation of `mkDuals` has scalar `c f`. -/
@[simp] theorem cc_unit_mkDuals {a b : TwoObj} (f : a ⟶ b) :
    cc ((mkDuals d hd c e hce).adj f).unit = c (z f) := rfl

/-- The evaluation of `mkDuals` has scalar `e f`. -/
@[simp] theorem cc_counit_mkDuals {a b : TwoObj} (f : a ⟶ b) :
    cc ((mkDuals d hd c e hce).adj f).counit = e (z f) := rfl

/-- The mate `η† = (ev_g ⊗ 1) ∘ (1 ⊗ η ⊗ 1) ∘ (1 ⊗ coev_f)` of `η : f ⟶ g` has scalar
`c f * η * e g`. -/
theorem cc_mate_mkDuals {a b : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) :
    cc ((mkDuals d hd c e hce).mate η) = c (z f) * cc η * e (z g) := by
  rw [RightDuals.mate_eq]
  simp only [cc_comp, cc_lu_inv, cc_whiskerRight, cc_unit_mkDuals, cc_assoc_hom, cc_whiskerLeft,
    cc_counit_mkDuals, cc_ru_hom, mul_one, one_mul]
  ring

/-- The comparison cell `g† ≫ f† ≅ (f ≫ g)†` of `mkDuals` has scalar `c (f ≫ g) * e g * e f`. -/
theorem cc_dualCompIso_mkDuals {a b c' : TwoObj} (f : a ⟶ b) (g : b ⟶ c') :
    cc ((mkDuals d hd c e hce).dualCompIso f g).hom = c (z (f ≫ g)) * (e (z g) * e (z f)) := by
  rw [RightDuals.dualCompIso, Bicategory.conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
    Bicategory.conjugateEquiv_symm_apply']
  simp only [whiskerRight_comp, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id,
    Bicategory.Adjunction.comp, Adjunction.compUnit, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.refl_trans, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_hom, whiskerRightIso_hom,
    Iso.refl_hom, Category.comp_id, Adjunction.compCounit, Iso.trans_refl, Category.assoc,
    whiskerLeft_comp, cc_comp, cc_lu_inv, cc_assoc_inv, cc_whiskerRight, cc_unit_mkDuals,
    cc_assoc_hom, cc_whiskerLeft, cc_counit_mkDuals, cc_lu_hom, cc_ru_hom, mul_one, one_mul]

/-- The comparison cell `𝟙 ≅ 𝟙†` of `mkDuals` has scalar `c 0`. -/
theorem cc_dualIdIso_mkDuals (a : TwoObj) :
    cc ((mkDuals d hd c e hce).dualIdIso a).hom = c (z (𝟙 a)) := by
  rw [RightDuals.dualIdIso, Bicategory.conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom,
    Bicategory.conjugateEquiv_symm_apply']
  simp only [unitors_inv_equal, whiskerRight_id, Category.id_comp, Iso.hom_inv_id, whiskerLeft_id,
    Bicategory.Adjunction.id, whiskerLeft_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, cc_comp, cc_unit_mkDuals, cc_ru_hom, mul_one]

/-- The double mate `η††` of `mkDuals` has scalar `c g† * (c f * η * e g) * e f†`. -/
theorem cc_mate_mate_mkDuals {a b : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) :
    cc ((mkDuals d hd c e hce).mate ((mkDuals d hd c e hce).mate η)) =
      c (d (z g)) * (c (z f) * cc η * e (z g)) * e (d (z f)) := by
  rw [cc_mate_mkDuals, cc_mate_mkDuals]
  rfl

end mk

/-- Right duals on the two-object strict 2-category `TwoObj`: `f† = -f`,
`coev_f = χ(f.1 + 2 f.2)`, `ev_f = χ(-(f.1 + 2 f.2))` with `χ(k) = 2 ^ k` in `ZMod 5`,
in the sense of right duals of Carqueville–Meusburger–Schaumann (p. 24). Their example is
the pivotalisation `F_d K` with the adjunction maps (3.10) of the 1-morphism (3.9) (p. 25),
here `pivRightDualsTwoK` below. Every 1-cell is invertible (`f ≫ f† = 𝟙`), so the duals are
inverses, the two Zorro moves are the one equation `coev_f · ev_f = 1`, and the two objects
are isomorphic through the 1-cell `0`: the second object adds nothing. -/
def rightDualsTwo : RightDuals TwoObj :=
  mkDuals (fun f => -f) (fun _ => rfl) coevTwo (fun f => coevTwo (-f)) coevTwo_mul_neg

/-- The mate `φ†` of a 2-cell `φ` with respect to right duals, as in CMS, p. 24.
In `rightDualsTwo` this `φ†` is the scalar of `φ` times `χ(2 (X.2 - Y.2)) = ±1` (a value of
the formula). The comparison cells of `(−)†` are identities here (`strictPivotalTwo`) and not
at `dualsBad` (`dualsBad_dualCompIso_ne`). -/
theorem rightDualsTwo_mate {a b : TwoObj} {f g : a ⟶ b} (η : f ⟶ g) :
    cc (rightDualsTwo.mate η) = chi (2 * ((z f).2 - (z g).2)) * cc η := by
  have h := grade_eq η
  refine (cc_mate_mkDuals _ _ _ _ _ η).trans ?_
  rw [mul_comm (coevTwo _) (cc η), mul_assoc, ← coevTwo_add, mul_comm]
  unfold coevTwo; congr 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, h]; ring

/-- In `rightDualsTwo` the mate of `isoTwo` has scalar `-1`. -/
theorem rightDualsTwo_mate_isoTwo : cc (rightDualsTwo.mate isoTwo) = -1 := by
  rw [rightDualsTwo_mate]; decide

/-- The evaluation `xTwo ≫ xTwo† ⟶ 𝟙` with scalar `coev_xTwo = 2` in place of `ev = 3`. -/
def evWrong : xTwo ≫ rightDualsTwo.dual xTwo ⟶ 𝟙 TwoObj.zero :=
  ((⟨rfl⟩ : PLift _), coevTwo (z xTwo))

/-- With `evWrong`, the first Zorro move of `xTwo† ⊣ xTwo` fails. -/
theorem leftZigzag_evWrong_ne :
    leftZigzag (rightDualsTwo.adj xTwo).unit evWrong ≠ (λ_ _).hom ≫ (ρ_ _).inv := by
  intro h
  have h' := congrArg cc h
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id, cc_comp, cc_whiskerRight, cc_assoc_hom, cc_whiskerLeft,
    one_mul, cc_lu_hom, cc_ru_inv, mul_one] at h'
  revert h'; decide

/-- With `evWrong`, the second Zorro move of `xTwo† ⊣ xTwo` fails. -/
theorem rightZigzag_evWrong_ne :
    rightZigzag (rightDualsTwo.adj xTwo).unit evWrong ≠ (ρ_ _).hom ≫ (λ_ _).inv := by
  intro h
  have h' := congrArg cc h
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id, Iso.symm_hom, cc_comp, cc_whiskerLeft, cc_assoc_inv, cc_whiskerRight, one_mul,
    cc_ru_hom, cc_lu_inv, mul_one] at h'
  revert h'; decide

/-- `𝟙† = 𝟙` in `rightDualsTwo`. -/
theorem rightDualsTwo_dual_id (a : TwoObj) : rightDualsTwo.dual (𝟙 a) = 𝟙 a :=
  (neg_zero : -(0 : Cell1) = 0)

/-- `(f ≫ g)† = g† ≫ f†` in `rightDualsTwo`. -/
theorem rightDualsTwo_dual_comp {a b c : TwoObj} (f : a ⟶ b) (g : b ⟶ c) :
    rightDualsTwo.dual (f ≫ g) = rightDualsTwo.dual g ≫ rightDualsTwo.dual f :=
  neg_add_rev (z f) (z g)

/-- `f†† = f` in `rightDualsTwo`. -/
theorem rightDualsTwo_dual_dual {a b : TwoObj} (f : a ⟶ b) :
    rightDualsTwo.dual (rightDualsTwo.dual f) = f :=
  neg_neg (z f)

/-- `TwoObj` with the duals `rightDualsTwo` (`f† = -f`, `coev_f = χ(f.1 + 2 f.2)`) is strictly
pivotal: `χ(f.1 + 2 f.2)` is a character, so the comparison cells of `(-)†` are identities, and
`φ†† = φ` since `χ(2 (X.2 - Y.2)) ^ 2 = 1`. This is the notion of strict pivotality of
Carqueville–Meusburger–Schaumann, Definition 3.6(i). Their examples are the pivotalisations of
Corollary 3.7. Here the structure is on all of `TwoObj`, as for `rightDualsTwo`. The 1-cell
clauses are negation in an abelian group, so the order reversal in `(f ≫ g)† = g† ≫ f†` is
invisible here. `dualIdIso_eq` appears to follow from `dualCompIso_eq`; this is argued
informally and is not formalised. -/
def strictPivotalTwo : StrictPivotal TwoObj where
  toRightDuals := rightDualsTwo
  dual_id := rightDualsTwo_dual_id
  dual_comp := rightDualsTwo_dual_comp
  dualCompIso_eq f g := Iso.ext (ext2 ((cc_dualCompIso_mkDuals _ _ _ _ _ f g).trans (by
    rw [eqToIso.hom, cc_eqToHom2, ← coevTwo_add, ← coevTwo_add]
    change coevTwo (z f + z g + (-(z g) + -(z f))) = 1
    rw [show z f + z g + (-(z g) + -(z f)) = 0 by abel]; rfl)))
  dualIdIso_eq a := Iso.ext (ext2 ((cc_dualIdIso_mkDuals _ _ _ _ _ a).trans (by
    rw [eqToIso.hom, cc_eqToHom2]; rfl)))
  dual_dual := rightDualsTwo_dual_dual
  mate_mate η := ext2 (by
    rw [cc_comp2, cc_comp2, cc_eqToHom2, cc_eqToHom2, one_mul, mul_one]
    refine (rightDualsTwo_mate _).trans ?_
    rw [rightDualsTwo_mate, ← mul_assoc]
    exact (congrArg (· * cc η) (chi_two_mul _ _)).trans (one_mul _))

/-- CMS, p. 24: in a strictly pivotal bicategory the evaluation of `f` agrees with the mate of
the coevaluation of `f†` (the conditions are their (3.8)). In `strictPivotalTwo`,
`ev_f = (coev_{f†})†` up to the identities `f ≫ f† = (f†† ≫ f†)†` and `𝟙† = 𝟙`. The equation
fails at `dualsBad` (`dualsBad_ev_ne_mate_coev`). -/
theorem strictPivotalTwo_ev_eq_mate_coev {a b : TwoObj} (f : a ⟶ b) :
    (strictPivotalTwo.adj f).counit =
      eqToHom (by rw [strictPivotalTwo.dual_comp, strictPivotalTwo.dual_dual]) ≫
        strictPivotalTwo.mate (strictPivotalTwo.adj (strictPivotalTwo.dual f)).unit ≫
          eqToHom (strictPivotalTwo.dual_id a) := by
  apply ext2
  rw [cc_comp2, cc_comp2, cc_eqToHom2, cc_eqToHom2, one_mul, mul_one]
  refine Eq.trans ?_ (rightDualsTwo_mate _).symm
  change coevTwo (-(z f)) = chi (2 * ((0 : Cell1).2 - (- -(z f) + -(z f)).2)) * coevTwo (-(z f))
  rw [neg_neg, add_neg_cancel, sub_self, mul_zero, chi_zero, one_mul]

/-- In `strictPivotalTwo` the loop `ev_x ∘ coev_{x†} : 𝟙 ⟶ 𝟙` at `x = xTwo` has scalar
`χ(2 x.1) = -1`: the strictly pivotal structure is not the one with all loops `1`. -/
theorem strictPivotalTwo_loop_xTwo :
    cc ((strictPivotalTwo.adj (strictPivotalTwo.dual xTwo)).unit ≫
      eqToHom (congrArg (· ≫ strictPivotalTwo.dual xTwo) (strictPivotalTwo.dual_dual xTwo)) ≫
        (strictPivotalTwo.adj xTwo).counit) = -1 := by
  rw [cc_comp2, cc_comp2, cc_eqToHom2, one_mul]
  decide

/-- `rightDualsTwo` with the label of the dual shifted: `f† = (-f.1, f.2 + 1)`. -/
def dualsShift : RightDuals TwoObj :=
  mkDuals (fun f => (-f.1, f.2 + 1)) (fun _ => rfl) coevTwo (fun f => coevTwo (-f))
    coevTwo_mul_neg

/-- In `dualsShift`, `𝟙† ≠ 𝟙`. -/
theorem dualsShift_dual_id_ne : ¬ ∀ a : TwoObj, dualsShift.dual (𝟙 a) = 𝟙 a := by
  intro h
  have h' := congrArg (fun x : Cell1 => x.2) (h .zero)
  revert h'; decide

/-- `rightDualsTwo` with the labels of duals transposed: `f† = (-f.1, swap12 f.2)`. -/
def dualsSwap : RightDuals TwoObj :=
  mkDuals (fun f => (-f.1, swap12 f.2)) (fun _ => rfl) coevTwo (fun f => coevTwo (-f))
    coevTwo_mul_neg

/-- In `dualsSwap`, `(f ≫ g)† ≠ g† ≫ f†` (at `f = g = wTwo`). -/
theorem dualsSwap_dual_comp_ne :
    ¬ ∀ {a b c : TwoObj} (f : a ⟶ b) (g : b ⟶ c),
      dualsSwap.dual (f ≫ g) = dualsSwap.dual g ≫ dualsSwap.dual f := by
  intro h
  have h' := congrArg (fun x : Cell1 => x.2) (h wTwo wTwo)
  revert h'; decide

/-- `rightDualsTwo` with the label of the dual doubled: `f† = (-f.1, 2 f.2)`. -/
def dualsDouble : RightDuals TwoObj :=
  mkDuals (fun f => (-f.1, 2 * f.2)) (fun _ => rfl) coevTwo (fun f => coevTwo (-f))
    coevTwo_mul_neg

/-- In `dualsDouble`, `f†† ≠ f` (at `f = wTwo`). -/
theorem dualsDouble_dual_dual_ne :
    ¬ ∀ {a b : TwoObj} (f : a ⟶ b), dualsDouble.dual (dualsDouble.dual f) = f := by
  intro h
  have h' := congrArg (fun x : Cell1 => x.2) (h wTwo)
  revert h'; decide

/-- `rightDualsTwo` with the coevaluations doubled and the evaluations halved:
`coev_f = 2 χ(f.1 + 2 f.2)`, `ev_f = 3 χ(-(f.1 + 2 f.2))`. -/
def dualsScaled : RightDuals TwoObj :=
  mkDuals (fun f => -f) (fun _ => rfl) (fun f => 2 * coevTwo f) (fun f => 3 * coevTwo (-f))
    (fun f => by
      rw [mul_mul_mul_comm, coevTwo_mul_neg, mul_one]; rfl)

/-- In `dualsScaled`, the comparison cell `𝟙 ≅ 𝟙†` is not the identity. -/
theorem dualsScaled_dualIdIso_ne :
    ¬ ∀ a : TwoObj, dualsScaled.dualIdIso a =
      eqToIso (show dualsScaled.dual (𝟙 a) = 𝟙 a from (neg_zero : -(0 : Cell1) = 0)).symm := by
  intro h
  have h' := (cc_dualIdIso_mkDuals _ _ _ _ _ TwoObj.zero).symm.trans
    (congrArg (fun i => cc i.hom) (h .zero))
  simp only [eqToIso.hom, cc_eqToHom2] at h'
  revert h'; decide

/-- `rightDualsTwo` with the coevaluation `coevBad` and evaluation `evBad`. -/
def dualsBad : RightDuals TwoObj :=
  mkDuals (fun f => -f) (fun _ => rfl) coevBad evBad
    (fun f => by unfold coevBad evBad; split_ifs <;> rfl)

/-- In `dualsBad`, the comparison cell `g† ≫ f† ≅ (f ≫ g)†` is not the identity
(at `f = g = yTwo`: scalar `2 · 3 · 3 = 3`). -/
theorem dualsBad_dualCompIso_ne :
    ¬ ∀ {a b c : TwoObj} (f : a ⟶ b) (g : b ⟶ c), dualsBad.dualCompIso f g =
      eqToIso (show dualsBad.dual (f ≫ g) = dualsBad.dual g ≫ dualsBad.dual f from
        neg_add_rev (z f) (z g)).symm := by
  intro h
  have h' := (cc_dualCompIso_mkDuals _ _ _ _ _ yTwo yTwo).symm.trans
    (congrArg (fun i => cc i.hom) (h yTwo yTwo))
  simp only [eqToIso.hom, cc_eqToHom2] at h'
  revert h'; decide

/-- In `dualsBad`, `ev_f ≠ (coev_{f†})†` (at `f = xTwo`: scalar `3`, against `2`). -/
theorem dualsBad_ev_ne_mate_coev :
    ¬ ∀ {a b : TwoObj} (f : a ⟶ b), (dualsBad.adj f).counit =
      eqToHom (show f ≫ dualsBad.dual f =
          dualsBad.dual (dualsBad.dual (dualsBad.dual f) ≫ dualsBad.dual f) by
        change z f + -(z f) = -(- -(z f) + -(z f)); abel) ≫
        dualsBad.mate (dualsBad.adj (dualsBad.dual f)).unit ≫
          eqToHom (show dualsBad.dual (𝟙 a) = 𝟙 a from (neg_zero : -(0 : Cell1) = 0)) := by
  intro h
  have h' := ((congrArg cc (h xTwo)).trans (cc_eqToHom_comp_eqToHom _ _ _)).trans
    (cc_mate_mkDuals _ _ _ _ _ _)
  revert h'; decide

/-- `rightDualsTwo` with the coevaluation `χ(f.1 + f.2)`, again a character. -/
def dualsOdd : RightDuals TwoObj :=
  mkDuals (fun f => -f) (fun _ => rfl) coevOdd (fun f => coevOdd (-f)) coevOdd_mul_neg

/-- In `dualsOdd`, `φ†† ≠ φ` (at `φ = isoTwo`: scalar `-1`). -/
theorem dualsOdd_mate_mate_ne :
    ¬ ∀ {a b : TwoObj} {f g : a ⟶ b} (η : f ⟶ g),
      dualsOdd.mate (dualsOdd.mate η) =
        eqToHom (show dualsOdd.dual (dualsOdd.dual f) = f from neg_neg (z f)) ≫ η ≫
          eqToHom (show dualsOdd.dual (dualsOdd.dual g) = g from neg_neg (z g)).symm := by
  intro h
  have h' := ((cc_mate_mate_mkDuals _ _ _ _ _ isoTwo).symm.trans (congrArg cc (h isoTwo))).trans
    (cc_eqToHom_comp_eqToHom _ _ _)
  revert h'; decide

/-- `dualsOdd` has the dual map of `rightDualsTwo`, so it satisfies `dual_id`, `dual_comp` and
`dual_dual` as `rightDualsTwo` does. -/
theorem dualsOdd_dual {a b : TwoObj} (f : a ⟶ b) : dualsOdd.dual f = rightDualsTwo.dual f :=
  rfl

/-- The comparison cell `𝟙 ≅ 𝟙†` of `dualsOdd` is the identity: `coevOdd 0 = 1`. -/
theorem dualsOdd_dualIdIso (a : TwoObj) :
    dualsOdd.dualIdIso a =
      eqToIso (show dualsOdd.dual (𝟙 a) = 𝟙 a from (neg_zero : -(0 : Cell1) = 0)).symm :=
  Iso.ext (ext2 ((cc_dualIdIso_mkDuals _ _ _ _ _ a).trans (by
    rw [eqToIso.hom, cc_eqToHom2]; rfl)))

/-- The comparison cell `g† ≫ f† ≅ (f ≫ g)†` of `dualsOdd` is the identity: `coevOdd` is a
character. -/
theorem dualsOdd_dualCompIso {a b c : TwoObj} (f : a ⟶ b) (g : b ⟶ c) :
    dualsOdd.dualCompIso f g =
      eqToIso (show dualsOdd.dual (f ≫ g) = dualsOdd.dual g ≫ dualsOdd.dual f from
        neg_add_rev (z f) (z g)).symm := by
  refine Iso.ext (ext2 ((cc_dualCompIso_mkDuals _ _ _ _ _ f g).trans ?_))
  rw [eqToIso.hom, cc_eqToHom2, ← coevOdd_add, ← coevOdd_add]
  change coevOdd (z f + z g + (-(z g) + -(z f))) = 1
  rw [show z f + z g + (-(z g) + -(z f)) = 0 by abel]; rfl

/-- Conjugating by `eqToHom`s between definitionally equal objects does nothing. -/
theorem eqToHom_comp_comp_eqToHom {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) (p : X = X)
    (q : Y = Y) : eqToHom p ≫ f ≫ eqToHom q = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

section Pivotalisation

open CategoryTheory.Computad

variable {K : Computad.{u₁, v₁, w₁}}

/-- The word `ofPath p` acts on paths by precomposition with `p`. -/
theorem ofPath_apply {L : Computad.{u₁, v₁, w₁}} {a : L.Obj} :
    ∀ {b : L.Obj} (p : Quiver.Path a b) {c : L.Obj} (q : Quiver.Path b c),
      (ofPath p).1 q = p.comp q
  | _, .nil, _, q => (Quiver.Path.nil_comp q).symm
  | _, .cons p e, _, q => by
    change (ofPath p).1 (e.toPath.comp q) = _
    rw [ofPath_apply p, ← Quiver.Path.comp_assoc]; rfl

/-- Every 1-cell of a presented (pre-)2-category is the word of its underlying path. -/
theorem ofPath_underlying {L : Computad.{u₁, v₁, w₁}} {a b : L.Obj} (X : L.Hom1 a b) :
    ofPath (X.1 .nil) = X := by
  obtain ⟨p, hp⟩ := X.2
  refine Subtype.ext ?_
  funext c q
  rw [ofPath_apply, hp, hp, Quiver.Path.comp_nil]

/-- The dual `X#` of a 1-cell `X` of `F_d K`: the letters of `X` in reverse order, each with the
opposite orientation. -/
def pivDual {a b : K.Pivotalisation} (X : a ⟶ b) : b ⟶ a :=
  wordDual (K := K) (X.1 .nil)

/-- The nested coevaluation `coev_X : 𝟙 ⟶ X# ≫ X` of (3.10) in `F_d K`. -/
def pivCoev {a b : K.Pivotalisation} (X : a ⟶ b) : 𝟙 b ⟶ pivDual X ≫ X :=
  Free.homMk (R := PivotalRel) (ic := true) (wordCoev (K := K) (X.1 .nil)) ≫
    eqToHom (congrArg (pivDual X ≫ ·) (ofPath_underlying X))

/-- The nested evaluation `ev_X : X ≫ X# ⟶ 𝟙` of (3.10) in `F_d K`. -/
def pivEv {a b : K.Pivotalisation} (X : a ⟶ b) : X ≫ pivDual X ⟶ 𝟙 a :=
  eqToHom (congrArg (· ≫ pivDual X) (ofPath_underlying X)).symm ≫
    Free.homMk (R := PivotalRel) (ic := true) (wordEv (K := K) (X.1 .nil))

/-- The object `a` of `K` as an object of `F_d K`. -/
abbrev objP (a : K.Obj) : K.Pivotalisation := Free.of (a : K.double.Obj)

/-- The one-letter word `e` of `F_d K`. -/
abbrev fwP {a b : K.Obj} (e : a ⟶ b) : objP a ⟶ objP b := fw e

/-- The one-letter word `ē` of `F_d K`. -/
abbrev bwP {a b : K.Obj} (e : a ⟶ b) : objP b ⟶ objP a := bw e

/-- The generator `coev_e : 𝟙 ⟶ ē ≫ e` of `F_d K`. -/
abbrev coevP {a b : K.Obj} (e : a ⟶ b) : 𝟙 (objP b) ⟶ bwP e ≫ fwP e :=
  Free.homMk (R := PivotalRel) (ic := true) (coevT e)

/-- The generator `ev_e : e ≫ ē ⟶ 𝟙` of `F_d K`. -/
abbrev evP {a b : K.Obj} (e : a ⟶ b) : fwP e ≫ bwP e ⟶ 𝟙 (objP a) :=
  Free.homMk (R := PivotalRel) (ic := true) (evT e)

/-- The nested coevaluation of a one-letter word is the generator `coev_e`. -/
theorem pivCoev_fw {a b : K.Obj} (e : a ⟶ b) : pivCoev (fwP e) = coevP e := by
  change (coevP e ≫ (bwP e ◁ (𝟙 (𝟙 (objP a)) ▷ fwP e))) ≫ 𝟙 _ = _
  simp only [id_whiskerRight, Category.comp_id]
  exact (congrArg (coevP e ≫ ·) (whiskerLeft_id (bwP e) (fwP e))).trans (Category.comp_id _)

/-- The nested evaluation of a one-letter word is the generator `ev_e`. -/
theorem pivEv_fw {a b : K.Obj} (e : a ⟶ b) : pivEv (fwP e) = evP e := by
  change 𝟙 _ ≫ ((𝟙 (objP a) ◁ (evP e ▷ 𝟙 (objP a))) ≫ 𝟙 _) = _
  simp only [whiskerRight_id, whiskerLeft_comp, id_whiskerLeft, Category.assoc, Category.comp_id,
    Category.id_comp, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc]
  exact eqToHom_comp_comp_eqToHom _ _ _

/-- The relation `zorro₁` of `F_d K`: `(coev_e ▷ ē) ≫ (ē ◁ ev_e) = 𝟙`. -/
theorem zorro₁P {a b : K.Obj} (e : a ⟶ b) : coevP e ▷ bwP e ≫ bwP e ◁ evP e = 𝟙 (bwP e) :=
  Quot.sound (Rel.rel _ _ (PivotalRel.zorro₁ e))

/-- The first Zorro move of `e# ⊣ e` for a one-letter word `e` of `F_d K`. -/
theorem pivLeftZigzag_fw {a b : K.Obj} (e : a ⟶ b) :
    leftZigzag (pivCoev (fwP e)) (pivEv (fwP e)) = (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [pivCoev_fw, pivEv_fw]
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
    id_whiskerRight, Category.assoc, eqToHom_naturality, Category.comp_id, eqToHom_trans,
    eqToHom_refl, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  show coevP e ▷ bwP e ≫ 𝟙 _ ≫ bwP e ◁ evP e = 𝟙 _
  exact (congrArg (coevP e ▷ bwP e ≫ ·) (Category.id_comp (bwP e ◁ evP e))).trans (zorro₁P e)

/-- In `F_d K`, the first Zorro move reduces to `(η ▷ l) ≫ (l ◁ ε) = 𝟙 l` (the constraints are
identities). -/
theorem leftZigzag_eq {a b : K.Pivotalisation} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ⟶ l ≫ r)
    (ε : r ≫ l ⟶ 𝟙 b) (h : η ▷ l ≫ l ◁ ε = 𝟙 l) :
    leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv := by
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
    id_whiskerRight, Category.assoc, eqToHom_naturality, Category.comp_id, eqToHom_trans,
    eqToHom_refl, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  show η ▷ l ≫ 𝟙 _ ≫ l ◁ ε = 𝟙 _
  exact (congrArg (η ▷ l ≫ ·) (Category.id_comp (l ◁ ε))).trans h

/-- In `F_d K`, the second Zorro move reduces to `(r ◁ η) ≫ (ε ▷ r) = 𝟙 r`. -/
theorem rightZigzag_eq {a b : K.Pivotalisation} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ⟶ l ≫ r)
    (ε : r ≫ l ⟶ 𝟙 b) (h : r ◁ η ≫ ε ▷ r = 𝟙 r) :
    rightZigzag η ε = (ρ_ _).hom ≫ (λ_ _).inv := by
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Strict.associator_eqToIso,
    Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
    id_whiskerRight, eqToIso.hom, Category.assoc, eqToHom_naturality, Category.comp_id,
    eqToHom_trans, eqToHom_refl, Iso.symm_hom, Strict.rightUnitor_eqToIso,
    Strict.leftUnitor_eqToIso]
  show r ◁ η ≫ 𝟙 _ ≫ ε ▷ r = 𝟙 _
  exact (congrArg (r ◁ η ≫ ·) (Category.id_comp (ε ▷ r))).trans h

/-- The generator `coev'_e : 𝟙 ⟶ e ≫ ē` of `F_d K`. -/
abbrev coevP' {a b : K.Obj} (e : a ⟶ b) : 𝟙 (objP a) ⟶ fwP e ≫ bwP e :=
  Free.homMk (R := PivotalRel) (ic := true) (coevT' e)

/-- The generator `ev'_e : ē ≫ e ⟶ 𝟙` of `F_d K`. -/
abbrev evP' {a b : K.Obj} (e : a ⟶ b) : bwP e ≫ fwP e ⟶ 𝟙 (objP b) :=
  Free.homMk (R := PivotalRel) (ic := true) (evT' e)

/-- The adjunction `x# ⊣ x` of a letter `x` of `K_d` in `F_d K`: `ē ⊣ e` with `coev_e`, `ev_e`
(Zorro moves `zorro₁`, `zorro₂`) and `e ⊣ ē` with `coev'_e`, `ev'_e` (`zorro₃`, `zorro₄`). -/
def letterAdj : ∀ {a b : K.double.Obj} (x : a ⟶ b),
    Bicategory.Adjunction
      (Free.ofHom1 (R := PivotalRel (K := K)) (ic := true) (letterDual x))
      (Free.ofHom1 (R := PivotalRel (K := K)) (ic := true) (ofEdge x))
  | _, _, .inl e =>
    { unit := coevP e
      counit := evP e
      left_triangle := leftZigzag_eq _ _ (Quot.sound (Rel.rel _ _ (PivotalRel.zorro₁ e)))
      right_triangle := rightZigzag_eq _ _ (Quot.sound (Rel.rel _ _ (PivotalRel.zorro₂ e))) }
  | _, _, .inr e =>
    { unit := coevP' e
      counit := evP' e
      left_triangle := leftZigzag_eq _ _ (Quot.sound (Rel.rel _ _ (PivotalRel.zorro₃ e)))
      right_triangle := rightZigzag_eq _ _ (Quot.sound (Rel.rel _ _ (PivotalRel.zorro₄ e))) }

/-- The adjunction `X# ⊣ X` of a word `X` of `K_d` in `F_d K`, composed from those of its
letters. -/
def wordAdj {a : K.double.Obj} : ∀ {b : K.double.Obj} (p : Quiver.Path a b),
    Bicategory.Adjunction
      (Free.ofHom1 (R := PivotalRel (K := K)) (ic := true) (wordDual p))
      (Free.ofHom1 (R := PivotalRel (K := K)) (ic := true) (ofPath p))
  | _, .nil => Adjunction.id _
  | _, .cons p x => (letterAdj x).comp (wordAdj p)

/-- Right duals on the pivotalisation `F_d K` of any computad `K`: `X† = X#`, with the
adjunction `X# ⊣ X` composed from the generating adjunctions of the letters of `X`. -/
def pivRightDuals (K : Computad.{u₁, v₁, w₁}) : RightDuals K.Pivotalisation where
  dual X := pivDual X
  adj X := by
    have h := wordAdj (K := K) (X.1 .nil)
    rw [ofPath_underlying X] at h
    exact h

/-- Right duals on `F_d twoK`, the pivotalisation of the two-object computad `twoK`. This is
Carqueville–Meusburger–Schaumann's own kind of example (p. 25): the dual `X#` of (3.9) with the
adjunction maps of (3.10), here composed from the generators `coev_e`, `ev_e`, `coev'_e`,
`ev'_e` of the pivotalisation. Unit and counit are `Adjunction.comp` of letter adjunctions;
equality with `pivCoev`, `pivEv` is not stated, and no separation result is formalised. -/
def pivRightDualsTwoK : RightDuals twoK.Pivotalisation := pivRightDuals twoK

/-- CMS, p. 25: the dual of a word is the reversed word with each letter replaced by its dual.
In `F_d twoK` the dual of the word `(x, y)` is `(ȳ, x̄)` (a value of the dual). -/
theorem pivRightDualsTwoK_dual_xy :
    pivRightDualsTwoK.dual (Free.ofHom1 (up twoK.xy)) =
      Free.ofHom1 ((bw twoK.y).comp (bw twoK.x)) :=
  rfl

end Pivotalisation

end QT.Witnesses.CategoryTheory.Bicategory.Free.Quiver

namespace CategoryTheory.Computad

/-- CMS, p. 18: the unit 1-morphism is the diagram with no lines, and horizontal composition is
vertical alignment followed by a rescaling, so the composite of the unit with itself is again the
diagram with no lines. Catches `F^b K` with bracketed words as
1-cells, where `𝟙 a ≫ 𝟙 a` is a word other than `𝟙 a`.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_id_comp_id {K : Computad.{u, v, w}} (a : K.FreeBicategory) :
    𝟙 a ≫ 𝟙 a = 𝟙 a := by
  have key : ∀ D : LineDiagram (K := K) a a, D.word = .nil → D = LineDiagram.empty a := by
    rintro ⟨p, h, hm, hi⟩ hp
    subst hp
    have hh : h = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hh
    rfl
  exact key _ rfl

/-- CMS, p. 18: composition is vertical alignment of the squares followed by a rescaling, and
the lines of a 1-morphism are labelled from bottom to top: the word of the
composite of the one-line diagrams of `e` and `e'` is the two-letter word `(e, e')`.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_word_ofEdge_comp {K : Computad.{u, v, w}} {a b c : K.Obj} (e : a ⟶ b)
    (e' : b ⟶ c) :
    FreeBicategory.word (FreeBicategory.ofEdge e ≫ FreeBicategory.ofEdge e') =
      e.toPath.comp e'.toPath :=
  rfl

/-- CMS, p. 18: the 2-morphisms of `F^b K` are those of `F K`: the
2-cells `D ⟶ E` of `F^b K` are the 2-cells of `F K` between the words of `D` and `E`.
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_hom₂_word {K : Computad.{u, v, w}} {a b : K.FreeBicategory}
    (D E : a ⟶ b) :
    (D ⟶ E) = (Free.ofHom1 (R := K.noRel) (ic := true) (ofPath (FreeBicategory.word D)) ⟶
      Free.ofHom1 (ofPath (FreeBicategory.word E))) :=
  rfl

end CategoryTheory.Computad

namespace CategoryTheory.Computad

/-- The 2-cells `f ⟶ g` of `F^b K` are the 2-cells of `F K` between the words of `f` and `g`.
The 1-cells of `F^b K` are line diagrams, not bracketed words, so the flattening
`FreeBicategory.flat` no longer applies to them and its place is taken by the word of the
diagram, `ofPath (FreeBicategory.word f)`. Catches 2-cells taken in another presentation (fewer
or more relations, e.g. `F^p K`, or all parallel 2-cells identified).
Catalogue: qt-def-free-bicategory-on-a-computad. -/
theorem freeBicategory_hom₂_ofPath_word {K : Computad.{u, v, w}} {a b : K.FreeBicategory}
    (f g : a ⟶ b) :
    (f ⟶ g) = (Free.ofHom1 (R := K.noRel) (ic := true) (ofPath (FreeBicategory.word f)) ⟶
      Free.ofHom1 (ofPath (FreeBicategory.word g))) :=
  rfl

end CategoryTheory.Computad

namespace CategoryTheory.Bicategory.IsStrictPivotalSanity

open CategoryTheory Bicategory ThinModel

/-- The thin 2-category with `ℤ/3` as 1-cells. -/
abbrev C3 : Type := Cells PUnit (Multiplicative (ZMod 3))

/-- Every 1-cell self-dual. -/
abbrev selfDual : StrictPivotal C3 :=
  ThinModel.pivotal (fun x => x) rfl (fun x y => mul_comm x y) (fun _ => rfl)

/-- Inverse 1-cells as duals. -/
abbrev inverseDual : StrictPivotal C3 :=
  ThinModel.pivotal (fun x => x⁻¹) inv_one (fun x y => mul_inv_rev x y) inv_inv

/-- Inversion of 1-cells. -/
abbrev inversion : Pseudofunctor C3 C3 :=
  ThinModel.functor (fun _ => PUnit.unit) fun f => f.val⁻¹

/-- **Example.** Inversion is strictly pivotal for inverse duals. -/
theorem isStrictPivotal_inversion : inversion.IsStrictPivotal inverseDual inverseDual :=
  fun {_ _} _ => rfl

/-- **Non-example.** The identity is not strictly pivotal from self-duals to inverse duals. -/
theorem not_isStrictPivotal_id :
    ¬ (Pseudofunctor.id C3).IsStrictPivotal selfDual inverseDual := fun h =>
  absurd (congrArg Arr.val (h (a := ⟨PUnit.unit⟩) (b := ⟨PUnit.unit⟩) ⟨Multiplicative.ofAdd 1⟩))
    (show ¬ Multiplicative.ofAdd (1 : ZMod 3) = (Multiplicative.ofAdd 1)⁻¹ by decide)

end CategoryTheory.Bicategory.IsStrictPivotalSanity
