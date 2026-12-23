/-
Evaluation of the diagrams of a presented 2-category in a strict 2-category.
-/
import Canon.Bicategory.Presented
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.Bicategory.Semistrict.Word.Congr
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Evaluation of presented 2-categories

A 2-category given by objects, letters, generating 2-morphisms and relations maps to a strict
`k`-linear 2-category `B` as soon as its objects, letters and generators have values in `B` for
which the relations hold. This file constructs the strict 2-functor; its uniqueness is in
`Canon.Lemmas.Bicategory.PresentedUniversal`.

## Main definitions

* `PresentedBicategory.Values`: values in a bicategory of the objects, letters and generators.
* `PresentedBicategory.Values.eval`: the 2-morphism of a combination of diagrams.
* `PresentedBicategory.Values.Satisfies`: the values satisfy given relations.
* `PresentedBicategory.Values.Satisfies.functor`: the strict 2-functor with these values.

## Main results

* `PresentedBicategory.Values.eval_mul`: stacking diagrams composes their 2-morphisms.
* `PresentedBicategory.Values.eval_whisk`: words on the sides whisker the 2-morphism.
* `PresentedBicategory.Values.Satisfies.eval_eq_zero`: values that satisfy the given relations
  satisfy all relations of the 2-category.
-/

noncomputable section

open CategoryTheory Bicategory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄ w v u

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {act : L → X → X} {reg : G → X}
  {dom cod : G → List L} {B : Type u} [Bicategory.{w, v} B]

/-- Whiskering sends zero to zero. -/
theorem whisker_zero (k : Type u₄) [CommRing k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [BicategoryLinear k B] {a b c d : B} (f : a ⟶ b)
    (g g' : b ⟶ c) (h : c ⟶ d) : f ◁ (0 : g ⟶ g') ▷ h = 0 := by
  have h₁ := BicategoryLinear.smul_whiskerRight (k := k) 0 (0 : g ⟶ g') h
  have h₂ := BicategoryLinear.whiskerLeft_smul (k := k) f 0 (0 : g ≫ h ⟶ g' ≫ h)
  rw [zero_smul, zero_smul] at h₁ h₂
  rw [h₁, h₂]

/-- The composite of the 1-morphisms of the letters of a word, the last letter first. -/
def wordHom {V : X → B} (e : ∀ l x, V x ⟶ V (act l x)) :
    ∀ (w : List L) {x y : X}, wordAct act w x = y → (V x ⟶ V y)
  | [], _, _, h => eqToHom (congrArg V h)
  | l :: w, x, _, h => wordHom e w rfl ≫ e l (wordAct act w x) ≫ eqToHom (congrArg V h)

/-- The first letter of a word acts last. -/
theorem wordHom_cons {V : X → B} (e : ∀ l x, V x ⟶ V (act l x)) {l : L} {w : List L}
    {x y z : X} (h₁ : wordAct act w x = y) (h₂ : act l y = z) (h : wordAct act (l :: w) x = z) :
    wordHom e (l :: w) h = wordHom e w h₁ ≫ e l y ≫ eqToHom (congrArg V h₂) := by
  subst h₁
  rfl

/-- A concatenation of words has the composite of their values. -/
theorem wordHom_append [Bicategory.Strict B] {V : X → B} (e : ∀ l x, V x ⟶ V (act l x))
    {u v : List L} {x y z : X} (hv : wordAct act v x = y) (hu : wordAct act u y = z)
    (h : wordAct act (u ++ v) x = z) :
    wordHom e (u ++ v) h = wordHom e v hv ≫ wordHom e u hu := by
  subst hv
  induction u generalizing z with
  | nil =>
    subst hu
    exact (Strict.comp_id _).symm
  | cons l u ih =>
    have h₁ : wordAct act (u ++ v) x = wordAct act u (wordAct act v x) := wordAct_append u v x
    refine (wordHom_cons e h₁ hu h).trans ?_
    rw [ih h₁ rfl, Strict.assoc]
    rfl

/-- A combination of diagrams between words with different targets is zero. -/
theorem eq_zero_or_wordAct_eq {k : Type u₄} [CommRing k] {a : X} {x y : List L}
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    m = 0 ∨ wordAct act x a = wordAct act y a := by
  refine or_iff_not_imp_right.2 fun h => ?_
  induction hm using Submodule.span_induction with
  | zero => rfl
  | add m m' _ _ h h' => rw [h, h', add_zero]
  | smul c m _ h => rw [h, smul_zero]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact absurd hd.wordAct_eq h

/-- Values in a bicategory of the objects, the letters and the generators of a presentation. -/
structure Values (act : L → X → X) (reg : G → X) (dom cod : G → List L) (B : Type u)
    [Bicategory.{w, v} B] where
  /-- The value of an object. -/
  obj : X → B
  /-- The value of a letter at an object. -/
  map (l : L) (x : X) : obj x ⟶ obj (act l x)
  /-- The value of a generator whose two words have the same target. -/
  cell (g : G) (h : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g)) :
    wordHom map (dom g) h ⟶ wordHom map (cod g) rfl

namespace Values

variable (E : Values act reg dom cod B)

/-- The value of a word. -/
abbrev word (w : List L) {x y : X} (h : wordAct act w x = y) : E.obj x ⟶ E.obj y :=
  wordHom E.map w h

/-- Equal words have the same value. -/
theorem word_congr {x y : List L} {a b : X} (h : x = y) (hx : wordAct act x a = b)
    (hy : wordAct act y a = b) : E.word x hx = E.word y hy := by
  subst h
  rfl

variable [Bicategory.Strict B]

omit E in
/-- Whiskering on the right by a composite after whiskering on the left. -/
theorem whisker_comp_heq {a b c d e : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d)
    (i : d ⟶ e) : f ◁ η ▷ (h ≫ i) ≍ (f ◁ η ▷ h) ▷ i :=
  (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl (heq_of_eq (Strict.assoc _ _ _).symm)
    (heq_of_eq (Strict.assoc _ _ _).symm) (whiskerRight_comp_heq _ _ _)).trans
      (whisker_assoc_heq _ _ _).symm

/-- The value of a word in three parts. -/
theorem word_append₃ {u d v : List L} {a b r t : X} (hv : wordAct act v a = r)
    (hd : wordAct act d r = t) (hu : wordAct act u t = b) (h : wordAct act (u ++ d ++ v) a = b) :
    E.word (u ++ d ++ v) h = E.word v hv ≫ E.word d hd ≫ E.word u hu := by
  have hud : wordAct act (u ++ d) r = b := by rw [wordAct_append, hd, hu]
  rw [word, wordHom_append E.map hv hud h, wordHom_append E.map hd hu hud]

/-- The target of the word on the left of a generator. -/
theorem wordAct_left {u v : List L} {g : G} {a b : X} (hg : reg g = wordAct act v a)
    (hy : wordAct act (u ++ cod g ++ v) a = b) :
    wordAct act u (wordAct act (cod g) (reg g)) = b := by
  rw [← hy, wordAct_append, wordAct_append, ← hg]

/-- The 2-morphism of a layer. -/
def layer {u v : List L} {g : G} {a b : X} (hg : reg g = wordAct act v a)
    (hw : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g))
    (hx : wordAct act (u ++ dom g ++ v) a = b) (hy : wordAct act (u ++ cod g ++ v) a = b) :
    E.word (u ++ dom g ++ v) hx ⟶ E.word (u ++ cod g ++ v) hy :=
  eqToHom (E.word_append₃ hg.symm hw (wordAct_left hg hy) hx) ≫
    (E.word v hg.symm ◁ E.cell g hw ▷ E.word u (wordAct_left hg hy)) ≫
      eqToHom (E.word_append₃ hg.symm rfl (wordAct_left hg hy) hy).symm

/-- The 2-morphism of a layer, without casts. -/
theorem layer_heq {u v : List L} {g : G} {a b : X} (hg : reg g = wordAct act v a)
    (hw : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g))
    (hx : wordAct act (u ++ dom g ++ v) a = b) (hy : wordAct act (u ++ cod g ++ v) a = b) :
    E.layer hg hw hx hy ≍
      E.word v hg.symm ◁ E.cell g hw ▷ E.word u (wordAct_left hg hy) :=
  eqToHom_conj_cell_heq _ _ _

/-- A layer does not change the target of a word. -/
theorem wordAct_step {x : List L} {l : Layer L G} {a b : X}
    (h : reg l.2.1 = wordAct act l.2.2 a ∧
      wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1) ∧
      x = l.1 ++ dom l.2.1 ++ l.2.2) (hx : wordAct act x a = b) :
    wordAct act (l.1 ++ cod l.2.1 ++ l.2.2) a = b := by
  rw [← hx, h.2.2]
  simp only [wordAct_append, ← h.1, h.2.1]

/-- The 2-morphism of a layer with words on its sides. -/
theorem layer_whisk {u v p q : List L} {g : G} {a b c t : X} (hv : wordAct act v a = c)
    (hu : wordAct act u t = b) (hg : reg g = wordAct act q c)
    (hw : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g))
    (hx : wordAct act (p ++ dom g ++ q) c = t) (hy : wordAct act (p ++ cod g ++ q) c = t)
    (hg' : reg g = wordAct act (q ++ v) a)
    (hx' : wordAct act ((u ++ p) ++ dom g ++ (q ++ v)) a = b)
    (hy' : wordAct act ((u ++ p) ++ cod g ++ (q ++ v)) a = b) :
    E.layer hg' hw hx' hy' ≍ E.word v hv ◁ (E.layer hg hw hx hy ▷ E.word u hu) := by
  have hp := wordAct_left hg hy
  have e₁ : E.word (q ++ v) hg'.symm = E.word v hv ≫ E.word q hg.symm := wordHom_append _ _ _ _
  have e₂ : E.word (u ++ p) (wordAct_left hg' hy') = E.word p hp ≫ E.word u hu :=
    wordHom_append _ _ _ _
  refine (E.layer_heq hg' hw hx' hy').trans ?_
  rw [e₁, e₂]
  have h₂ : (E.word q hg.symm ◁ E.cell g hw ▷ E.word p hp) ▷ E.word u hu ≍
      E.layer hg hw hx hy ▷ E.word u hu :=
    whiskerRight_cell_heq rfl rfl rfl (heq_of_eq (E.word_append₃ hg.symm hw hp hx).symm)
      (heq_of_eq (E.word_append₃ hg.symm rfl hp hy).symm) (E.layer_heq hg hw hx hy).symm HEq.rfl
  refine (comp_whiskerLeft_heq _ _ _).trans (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl ?_ ?_
    ((whisker_comp_heq _ _ _ _).trans h₂))
  · rw [E.word_append₃ hg.symm hw hp hx, Strict.assoc, Strict.assoc]
  · rw [E.word_append₃ hg.symm rfl hp hy, Strict.assoc, Strict.assoc]

variable [∀ a b : B, Preadditive (a ⟶ b)]

open scoped Classical in
/-- The 2-morphism of a list of layers, zero unless it is a diagram between the two words. -/
def evalList {y : List L} {a b : X} (hy : wordAct act y a = b) :
    ∀ {x : List L} (hx : wordAct act x a = b), List (Layer L G) → (E.word x hx ⟶ E.word y hy)
  | x, hx, [] => if h : x = y then eqToHom (E.word_congr h hx hy) else 0
  | x, hx, l :: d =>
      if h : reg l.2.1 = wordAct act l.2.2 a ∧
          wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1) ∧
          x = l.1 ++ dom l.2.1 ++ l.2.2 then
        eqToHom (E.word_congr h.2.2 hx (h.2.2 ▸ hx)) ≫
          E.layer h.1 h.2.1 (h.2.2 ▸ hx) (wordAct_step h hx) ≫
            evalList hy (wordAct_step h hx) d
      else 0

/-- The empty diagram is an identity. -/
@[simp] theorem evalList_nil {x : List L} {a b : X} (hx : wordAct act x a = b) :
    E.evalList hx hx [] = 𝟙 _ := by
  rw [evalList, dif_pos rfl, eqToHom_refl]

/-- The first layer of a diagram comes first. -/
theorem evalList_cons {y u v : List L} {g : G} {a b : X} (hy : wordAct act y a = b)
    (hg : reg g = wordAct act v a)
    (hw : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g))
    (hx : wordAct act (u ++ dom g ++ v) a = b) (hz : wordAct act (u ++ cod g ++ v) a = b)
    (d : List (Layer L G)) :
    E.evalList hy hx ((u, g, v) :: d) = E.layer hg hw hx hz ≫ E.evalList hy hz d := by
  rw [evalList, dif_pos ⟨hg, hw, rfl⟩, eqToHom_refl, Category.id_comp]

/-- Diagrams compose. -/
theorem evalList_append {x y z : List L} {a b : X} (hx : wordAct act x a = b)
    (hy : wordAct act y a = b) (hz : wordAct act z a = b) {d : List (Layer L G)}
    (e : List (Layer L G)) (hd : IsDiag act reg dom cod a x y d) :
    E.evalList hz hx (d ++ e) = E.evalList hy hx d ≫ E.evalList hz hy e := by
  induction d generalizing x with
  | nil => cases hd; simp
  | cons l d ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨hg, hw, rfl, hd⟩ := hd
    have hc := wordAct_step (l := (u, g, v)) ⟨hg, hw, rfl⟩ hx
    rw [List.cons_append, E.evalList_cons hz hg hw hx hc, E.evalList_cons hy hg hw hx hc,
      ih hc hd, Category.assoc]

/-- The 2-morphism of a diagram between equal words. -/
theorem evalList_congr {x x' y y' : List L} {a b : X} (h : x = x') (h' : y = y')
    (hx : wordAct act x a = b) (hx' : wordAct act x' a = b) (hy : wordAct act y a = b)
    (hy' : wordAct act y' a = b) (d : List (Layer L G)) :
    E.evalList hy hx d ≍ E.evalList hy' hx' d := by
  subst h h'
  rfl

/-- Diagrams with words on their sides. -/
theorem evalList_whisk {u v x y : List L} {a b c t : X} (hv : wordAct act v a = c)
    (hu : wordAct act u t = b) (hx : wordAct act x c = t) (hy : wordAct act y c = t)
    (hx' : wordAct act (u ++ x ++ v) a = b) (hy' : wordAct act (u ++ y ++ v) a = b)
    {d : List (Layer L G)} (hd : IsDiag act reg dom cod c x y d) :
    E.evalList hy' hx' (d.map fun l => (u ++ l.1, l.2.1, l.2.2 ++ v)) ≍
      E.word v hv ◁ (E.evalList hy hx d ▷ E.word u hu) := by
  induction d generalizing x with
  | nil =>
    cases hd
    rw [List.map_nil, evalList_nil, evalList_nil, id_whiskerRight, whiskerLeft_id]
    exact id_cell_heq rfl rfl (heq_of_eq (E.word_append₃ hv hx hu hx'))
  | cons l d ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨hg, hw, rfl, hd⟩ := hd
    have hc := wordAct_step (l := (p, g, q)) ⟨hg, hw, rfl⟩ hx
    have hs : u ++ (p ++ dom g ++ q) ++ v = (u ++ p) ++ dom g ++ (q ++ v) := by
      simp only [List.append_assoc]
    have ht : u ++ (p ++ cod g ++ q) ++ v = (u ++ p) ++ cod g ++ (q ++ v) := by
      simp only [List.append_assoc]
    have hx'' : wordAct act ((u ++ p) ++ dom g ++ (q ++ v)) a = b := hs ▸ hx'
    have hc₁ : wordAct act (u ++ (p ++ cod g ++ q) ++ v) a = b := by
      rw [wordAct_append, wordAct_append, hv]
      exact (congrArg (wordAct act u) hc).trans hu
    have hc'' : wordAct act ((u ++ p) ++ cod g ++ (q ++ v)) a = b := ht ▸ hc₁
    have hg' : reg g = wordAct act (q ++ v) a := by rw [wordAct_append, hv, hg]
    refine (E.evalList_congr hs rfl hx' hx'' hy' hy' _).trans ?_
    rw [List.map_cons, E.evalList_cons hy' hg' hw hx'' hc'', E.evalList_cons hy hg hw hx hc,
      comp_whiskerRight, whiskerLeft_comp]
    refine comp_cell_heq rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
      (E.layer_whisk hv hu hg hw hx hc hg' hx'' hc'')
      ((E.evalList_congr ht.symm rfl hc'' hc₁ hy' hy' _).trans (ih hc hc₁ hd))
    · rw [← E.word_append₃ hv hx hu hx', E.word_congr hs hx' hx'']
    · rw [← E.word_append₃ hv hc hu hc₁, E.word_congr ht hc₁ hc'']
    · exact E.word_append₃ hv hy hu hy'

variable {k : Type u₄} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]

/-- The 2-morphism of a combination of diagrams. -/
def eval {x y : List L} {a b : X} (hx : wordAct act x a = b) (hy : wordAct act y a = b) :
    PreCell k L G →ₗ[k] (E.word x hx ⟶ E.word y hy) :=
  Finsupp.linearCombination k (fun p => E.evalList hy hx (FreeMonoid.toList p)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer L G)).toLinearMap

/-- The 2-morphism of a combination of diagrams between equal words. -/
theorem eval_congr {x x' y y' : List L} {a b : X} (h : x = x') (h' : y = y')
    (hx : wordAct act x a = b) (hx' : wordAct act x' a = b) (hy : wordAct act y a = b)
    (hy' : wordAct act y' a = b) (m : PreCell k L G) : E.eval hx hy m ≍ E.eval hx' hy' m := by
  subst h h'
  rfl

/-- The 2-morphism of a product of layers. -/
theorem eval_prod {x y : List L} {a b : X} (hx : wordAct act x a = b) (hy : wordAct act y a = b)
    (d : List (Layer L G)) :
    E.eval hx hy (d.map (FreeAlgebra.ι k)).prod = E.evalList hy hx d := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer L G)
      (d.map (FreeAlgebra.ι k)).prod = MonoidAlgebra.single (FreeMonoid.ofList d) 1 := by
    induction d with
    | nil => simp [MonoidAlgebra.one_def]
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
  simp [eval, h]

/-- The unit of the algebra of diagrams is an identity. -/
@[simp] theorem eval_one {x : List L} {a b : X} (hx : wordAct act x a = b) :
    E.eval hx hx (1 : PreCell k L G) = 𝟙 _ := by
  simpa using E.eval_prod (k := k) hx hx []

/-- Stacking diagrams composes their 2-morphisms. -/
theorem eval_mul {x y z : List L} {a b : X} (hx : wordAct act x a = b) (hy : wordAct act y a = b)
    (hz : wordAct act z a = b) {m n : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y)
    (hn : n ∈ cells k act reg dom cod a y z) :
    E.eval hx hz (m * n) = E.eval hx hy m ≫ E.eval hy hz n := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add m m' _ _ h h' => simp [add_mul, h, h']
  | smul c m _ h => simp [h]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction hn using Submodule.span_induction with
    | zero => simp
    | add n n' _ _ h h' => simp [mul_add, h, h']
    | smul c n _ h => simp [h]
    | mem n hn =>
      obtain ⟨e, he, rfl⟩ := hn
      rw [← List.prod_append, ← List.map_append, eval_prod, eval_prod, eval_prod,
        E.evalList_append hx hy hz e hd]

/-- The 2-morphism of a single layer. -/
theorem eval_ι {u v : List L} {g : G} {x y : List L} {a b : X} (hx : wordAct act x a = b)
    (hy : wordAct act y a = b) (hg : reg g = wordAct act v a)
    (hw : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g))
    (h : u ++ dom g ++ v = x) (h' : u ++ cod g ++ v = y)
    (hu : wordAct act u (wordAct act (cod g) (reg g)) = b) :
    E.eval hx hy (FreeAlgebra.ι k (u, g, v)) ≍
      E.word v hg.symm ◁ E.cell g hw ▷ E.word u hu := by
  subst h h'
  rw [show FreeAlgebra.ι k (u, g, v) = ([(u, g, v)].map (FreeAlgebra.ι k)).prod by simp,
    eval_prod, E.evalList_cons hy hg hw hx hy, evalList_nil, Category.comp_id]
  exact E.layer_heq hg hw hx hy

variable [BicategoryLinear k B]

/-- Words on the sides of diagrams whisker their 2-morphisms. -/
theorem eval_whisk {u v x y : List L} {a b c t : X} (hv : wordAct act v a = c)
    (hu : wordAct act u t = b) (hx : wordAct act x c = t) (hy : wordAct act y c = t)
    (hx' : wordAct act (u ++ x ++ v) a = b) (hy' : wordAct act (u ++ y ++ v) a = b)
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod c x y) :
    E.eval hx' hy' (whisk k u v m) = eqToHom (E.word_append₃ hv hx hu hx') ≫
      (E.word v hv ◁ (E.eval hx hy m ▷ E.word u hu)) ≫
        eqToHom (E.word_append₃ hv hy hu hy').symm := by
  induction hm using Submodule.span_induction with
  | zero =>
    rw [map_zero, map_zero, map_zero, whisker_zero k, Limits.zero_comp, Limits.comp_zero]
  | add m m' _ _ h h' =>
    simp [h, h', BicategoryLinear.add_whiskerRight (k := k),
      BicategoryLinear.whiskerLeft_add (k := k)]
  | smul c m _ h =>
    simp [h, BicategoryLinear.smul_whiskerRight (k := k),
      BicategoryLinear.whiskerLeft_smul (k := k)]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [whisk_prod, eval_prod, eval_prod]
    exact eq_of_heq ((E.evalList_whisk hv hu hx hy hx' hy' hd).trans
      (eqToHom_conj_cell_heq _ _ _).symm)

omit [BicategoryLinear k B] in
/-- The interchange law holds for the values. -/
theorem eval_eq_zero_of_mem_exch {x y : List L} {a b : X} (hx : wordAct act x a = b)
    (hy : wordAct act y a = b) {m : PreCell k L G} (hm : m ∈ exch k act reg dom cod a x y) :
    E.eval hx hy m = 0 := by
  obtain ⟨p, g, q, g', r, h₁, h₂, rfl⟩ := hm
  obtain ⟨hg, hw, hx₁, hg', hw', hm, hy₁⟩ := h₁
  obtain ⟨-, -, hx₂, hgr, -, hm', hy₂⟩ := h₂
  simp only [isDiag_nil_iff] at hy₁ hy₂ hg hg' hgr hx₁ hx₂ hm hm' hw hw'
  have hq : wordAct act q (wordAct act (cod g') (reg g')) = reg g := by
    rw [hgr, wordAct_append, wordAct_append, ← hg']
  have hz₁ : wordAct act (p ++ cod g ++ (q ++ dom g' ++ r)) a = b := by
    rw [← hx, hx₁, wordAct_append, wordAct_append, ← hg, ← hw, hg, ← wordAct_append,
      ← wordAct_append]
  have hz₂ : wordAct act (p ++ dom g ++ (q ++ cod g' ++ r)) a = b := by
    rw [← hy, ← hy₂, wordAct_append, wordAct_append, ← hgr, hw, hgr, ← wordAct_append,
      ← wordAct_append]
  have hp : wordAct act p (wordAct act (cod g) (reg g)) = b := by
    rw [← hz₁, wordAct_append, wordAct_append, ← hg]
  have mem {l : Layer L G} {x y : List L} (h₁ : reg l.2.1 = wordAct act l.2.2 a)
      (h₂ : wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1))
      (h₃ : x = l.1 ++ dom l.2.1 ++ l.2.2) (h₄ : l.1 ++ cod l.2.1 ++ l.2.2 = y) :
      FreeAlgebra.ι k l ∈ cells k act reg dom cod a x y := by
    simpa using prod_mem_cells (k := k) (d := [l]) ⟨h₁, h₂, h₃, h₄⟩
  have key := whisker_exchange (E.word r hg'.symm ◁ E.cell g' hw' ▷ E.word q hq)
    (E.cell g hw ▷ E.word p hp)
  rw [map_sub, sub_eq_zero, E.eval_mul hx hz₁ hy (mem hg hw hx₁ rfl) (mem hg' hw' hm hy₁),
    E.eval_mul hx hz₂ hy (mem hg' hw' hx₂ hm') (mem hgr hw rfl hy₂)]
  have e₀ := E.word_append₃ hg'.symm hw' hq hg.symm
  have e₁ := E.word_append₃ hg'.symm rfl hq hgr.symm
  have hb : wordAct act (p ++ cod g ++ q) (wordAct act (cod g') (reg g')) = b := by
    rw [wordAct_append, hq, wordAct_append, hp]
  have hb' : wordAct act (p ++ dom g ++ q) (wordAct act (cod g') (reg g')) = b := by
    rw [wordAct_append, hq, wordAct_append, hw, hp]
  have a₀ := (E.word_congr hx₁ hx (hx₁ ▸ hx)).trans (E.word_append₃ hg.symm hw hp _)
  have a₁ := E.word_append₃ hg.symm rfl hp hz₁
  have a₂ := E.word_append₃ hgr.symm hw hp hz₂
  have a₃ := (E.word_congr hy₂.symm hy (hy₂.symm ▸ hy)).trans (E.word_append₃ hgr.symm rfl hp _)
  rw [e₀] at a₀ a₁
  rw [e₁] at a₂ a₃
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq key).trans (HEq.symm ?_)))
  · refine comp_cell_heq rfl rfl (heq_of_eq a₀) (heq_of_eq a₁) (heq_of_eq a₃)
      ((E.eval_ι hx hz₁ hg hw hx₁.symm rfl hp).trans (by rw [e₀]))
      ((E.eval_ι hz₁ hy hg' hw' hm.symm hy₁ hb).trans ?_)
    rw [E.word_append₃ hq rfl hp hb]
    exact whisker_comp_heq _ _ _ _
  · refine comp_cell_heq rfl rfl (heq_of_eq a₀) (heq_of_eq a₂) (heq_of_eq a₃)
      ((E.eval_ι hx hz₂ hg' hw' hx₂.symm hm' hb').trans ?_)
      ((E.eval_ι hz₂ hy hgr hw rfl hy₂ hp).trans (by rw [e₁]))
    rw [E.word_append₃ hq hw hp hb']
    exact whisker_comp_heq _ _ _ _

/-- The values satisfy the relations `R`. -/
def Satisfies (R : X → List L → List L → Set (PreCell k L G)) : Prop :=
  ∀ {a b : X} {x y : List L} (hx : wordAct act x a = b) (hy : wordAct act y a = b)
    {m : PreCell k L G}, m ∈ R a x y → m ∈ cells k act reg dom cod a x y → E.eval hx hy m = 0

variable {E} {R : X → List L → List L → Set (PreCell k L G)}

/-- If the values satisfy the given relations, they satisfy all relations of the 2-category. -/
theorem Satisfies.eval_eq_zero (hR : E.Satisfies R) {x y : List L} {a b : X}
    (hx : wordAct act x a = b) (hy : wordAct act y a = b) {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) : E.eval hx hy m = 0 := by
  induction hm using Submodule.span_induction with
  | zero => exact map_zero _
  | add m m' _ _ h h' => rw [map_add, h, h', add_zero]
  | smul c m _ h => rw [map_smul, h, smul_zero]
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    rcases eq_zero_or_wordAct_eq hα with rfl | h₁
    · simp
    rcases eq_zero_or_wordAct_eq hβ with rfl | h₂
    · simp
    rcases eq_zero_or_wordAct_eq hρ with rfl | h₃
    · simp
    rw [hx] at h₁
    rw [hy] at h₂
    have h₄ : wordAct act u (wordAct act y' (wordAct act v a)) = b := by
      rw [← wordAct_append, ← wordAct_append, h₂]
    have h₀ : E.eval h₃ rfl ρ = 0 := by
      rcases hρR with hρR | hρR
      · exact hR h₃ rfl hρR hρ
      · exact E.eval_eq_zero_of_mem_exch h₃ rfl hρR
    rw [E.eval_mul hx h₂ hy (mul_mem_cells hα (whisk_mem_cells u v hρ)) hβ,
      E.eval_mul hx h₁.symm h₂ hα (whisk_mem_cells u v hρ), E.eval_whisk rfl h₄ h₃ rfl _ _ hρ, h₀,
      whisker_zero k]
    simp

/-- The value of a 2-morphism. -/
def Satisfies.cell (hR : E.Satisfies R) {x y : List L} {a b : X} (hx : wordAct act x a = b)
    (hy : wordAct act y a = b) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] (E.word x hx ⟶ E.word y hy) :=
  Submodule.liftQ _ ((E.eval hx hy).comp (Submodule.subtype _)) fun _ hm => hR.eval_eq_zero hx hy hm

/-- The strict 2-functor with the given values. -/
def Satisfies.functor (hR : E.Satisfies R) :
    StrictPseudofunctor (PresentedBicategory k act reg dom cod R) B :=
  StrictPseudofunctor.mk''
    { obj := fun a => E.obj a.as
      map := fun f => E.word f.1 f.2
      map₂ := fun {_ _ f g} η => hR.cell f.2 g.2 η
      map₂_id := fun f => E.eval_one f.2
      map₂_comp := fun {_ _ f g h} η θ => by
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        obtain ⟨n, hn, rfl⟩ := exists_cell θ
        exact E.eval_mul f.2 g.2 h.2 hm hn
      map_id := fun _ => rfl
      map_comp := fun f g => wordHom_append E.map f.2 g.2 _
      map₂_whisker_left := fun f g h η => by
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        refine (E.eval_whisk (u := []) f.2 rfl g.2 h.2 (f ≫ g).2 (f ≫ h).2 hm).trans
          (eq_of_heq ((eqToHom_conj_cell_heq _ _ _).trans
            (HEq.trans ?_ (eqToHom_conj_cell_heq _ _ _).symm)))
        exact whiskerLeft_cell_heq rfl rfl rfl HEq.rfl (heq_of_eq (Strict.comp_id _))
          (heq_of_eq (Strict.comp_id _)) (whiskerRight_id_heq _)
      map₂_whisker_right := fun {a _ c f g} η h => by
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        have hf : wordAct act (h.1 ++ f.1 ++ []) a.as = c.as := by
          rw [List.append_nil]
          exact (f ≫ h).2
        have hg : wordAct act (h.1 ++ g.1 ++ []) a.as = c.as := by
          rw [List.append_nil]
          exact (g ≫ h).2
        refine eq_of_heq ((E.eval_congr (List.append_nil _).symm (List.append_nil _).symm
          (f ≫ h).2 hf (g ≫ h).2 hg (whisk k h.1 [] m)).trans ?_)
        rw [E.eval_whisk (v := []) rfl h.2 f.2 g.2 hf hg hm]
        exact (eqToHom_conj_cell_heq _ _ _).trans ((id_whiskerLeft_heq _).trans
          (eqToHom_conj_cell_heq _ _ _).symm) }

end Values

end PresentedBicategory
