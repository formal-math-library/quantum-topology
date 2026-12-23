/-
Evaluation of the diagrams of a presented 2-category in functors.
-/
import Canon.Bicategory.Presented.Diagram
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Functors for letters and morphisms for generators

A functor model of letters `L` and generators `g : G` with sources `dom g` and targets `cod g`
gives a linear endofunctor of a category `C` for every letter and, at every object of `C`, a
morphism for every generator. A layer `(u, g, v)` then acts at `M` by the functor of `u` at the
morphism of `g` at the image of `M` under `v`, and a combination of diagrams by linear
extension.

The objects of `C` carry weights, which letters move as in the presentation. If the morphisms
of the generators are natural on the objects of the weights of their regions and the given
relations act by zero, then all the relations of the presented 2-category act by zero.

## Main definitions

* `PresentedBicategory.FunctorModel`: the data.
* `PresentedBicategory.FunctorModel.eval`: the morphism of a combination of diagrams.
* `PresentedBicategory.FunctorModel.IsWeighted`: the compatibility with weights.

## Main statements

* `PresentedBicategory.FunctorModel.eval_mul`: stacking acts by composition.
* `PresentedBicategory.FunctorModel.eval_whisk`: words on the sides act by their functors.
* `PresentedBicategory.FunctorModel.IsWeighted.eval_natural`: the morphisms are natural.
* `PresentedBicategory.FunctorModel.IsWeighted.eval_eq_zero_of_mem_ideal`: relations act by zero.
-/

noncomputable section

open CategoryTheory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄ v w

variable {L : Type u₂} {C : Type v} [Category.{w} C]

/-- The image of an object under a word of functors, the last letter acting first. -/
def wordObj (F : L → C ⥤ C) : List L → C → C
  | [], M => M
  | l :: u, M => (F l).obj (wordObj F u M)

/-- A functor model: a linear endofunctor for every letter and, at every object, a morphism
for every generator, from the image of the object under its source to that under its target. -/
structure FunctorModel (k : Type u₄) [CommRing k] {G : Type u₃} (dom cod : G → List L)
    (C : Type v) [Category.{w} C] [Preadditive C] [Linear k C] where
  /-- The functor of a letter. -/
  map : L → C ⥤ C
  [additive (l : L) : (map l).Additive]
  [linear (l : L) : (map l).Linear k]
  /-- The morphism of a generator at an object. -/
  app (g : G) (M : C) : wordObj map (dom g) M ⟶ wordObj map (cod g) M

namespace FunctorModel

variable {k : Type u₄} [CommRing k] [Preadditive C] [Linear k C] {X : Type u₁} {G : Type u₃}
  {dom cod : G → List L} (E : FunctorModel k dom cod C)

instance (l : L) : (E.map l).Additive := E.additive l

instance (l : L) : (E.map l).Linear k := E.linear l

/-- The action of a word of functors on morphisms. -/
def wordMap : ∀ (u : List L) {M N : C}, (M ⟶ N) → (wordObj E.map u M ⟶ wordObj E.map u N)
  | [], _, _, f => f
  | l :: u, _, _, f => (E.map l).map (wordMap u f)

/-- The empty word is the identity on objects. -/
@[simp] theorem wordObj_nil (M : C) : wordObj E.map [] M = M := rfl

/-- The first letter acts last on objects. -/
@[simp] theorem wordObj_cons (l : L) (u : List L) (M : C) :
    wordObj E.map (l :: u) M = (E.map l).obj (wordObj E.map u M) := rfl

/-- The empty word is the identity on morphisms. -/
@[simp] theorem wordMap_nil {M N : C} (f : M ⟶ N) : E.wordMap [] f = f := rfl

/-- The first letter acts last on morphisms. -/
@[simp] theorem wordMap_cons (l : L) (u : List L) {M N : C} (f : M ⟶ N) :
    E.wordMap (l :: u) f = (E.map l).map (E.wordMap u f) := rfl

/-- A concatenation of words acts as the composite. -/
theorem wordObj_append (u v : List L) (M : C) :
    wordObj E.map (u ++ v) M = wordObj E.map u (wordObj E.map v M) := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih]

/-- Words act as functors: identities. -/
@[simp] theorem wordMap_id (u : List L) (M : C) : E.wordMap u (𝟙 M) = 𝟙 _ := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih]

/-- Words act as functors: composites. -/
@[simp] theorem wordMap_comp (u : List L) {M N P : C} (f : M ⟶ N) (g : N ⟶ P) :
    E.wordMap u (f ≫ g) = E.wordMap u f ≫ E.wordMap u g := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih]

/-- Words act additively. -/
@[simp] theorem wordMap_add (u : List L) {M N : C} (f g : M ⟶ N) :
    E.wordMap u (f + g) = E.wordMap u f + E.wordMap u g := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih]; rfl

/-- Words act linearly. -/
@[simp] theorem wordMap_smul (u : List L) {M N : C} (r : k) (f : M ⟶ N) :
    E.wordMap u (r • f) = r • E.wordMap u f := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih, Functor.map_smul]; rfl

/-- Words send zero to zero. -/
@[simp] theorem wordMap_zero (u : List L) (M N : C) : E.wordMap u (0 : M ⟶ N) = 0 := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih]; rfl

/-- Words carry casts to casts. -/
theorem wordMap_eqToHom (u : List L) {M N : C} (h : M = N) :
    E.wordMap u (eqToHom h) = eqToHom (congrArg (wordObj E.map u) h) := by
  subst h
  simp

omit [Preadditive C] in
/-- Composites of morphisms that agree up to casts agree up to casts. -/
theorem heq_comp {a b c a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Words preserve equality up to casts. -/
theorem wordMap_heq (u : List L) {M N M' N' : C} {f : M ⟶ N} {f' : M' ⟶ N'} (hM : M = M')
    (hN : N = N') (hf : f ≍ f') : E.wordMap u f ≍ E.wordMap u f' := by
  subst hM hN
  rw [eq_of_heq hf]

/-- A concatenation of words acts on morphisms as the composite, up to casts. -/
theorem wordMap_append (u v : List L) {M N : C} (f : M ⟶ N) :
    E.wordMap (u ++ v) f ≍ E.wordMap u (E.wordMap v f) := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    exact E.wordMap_heq [l] (E.wordObj_append u v M) (E.wordObj_append u v N) ih

variable (M : C)

/-- The morphism of a layer. -/
def layerApp (l : Layer L G) :
    wordObj E.map (l.1 ++ dom l.2.1 ++ l.2.2) M ⟶
      wordObj E.map (l.1 ++ cod l.2.1 ++ l.2.2) M :=
  eqToHom (by rw [wordObj_append, wordObj_append]) ≫
    E.wordMap l.1 (E.app l.2.1 (wordObj E.map l.2.2 M)) ≫
      eqToHom (by rw [wordObj_append, wordObj_append])

/-- The morphism of a layer, without casts. -/
theorem layerApp_heq (u : List L) (g : G) (v : List L) :
    E.layerApp M (u, g, v) ≍ E.wordMap u (E.app g (wordObj E.map v M)) :=
  (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

open scoped Classical in
/-- The morphism of a list of layers, zero unless the words match. -/
def evalList (y : List L) : ∀ x : List L, List (Layer L G) →
    (wordObj E.map x M ⟶ wordObj E.map y M)
  | x, [] => if h : x = y then eqToHom (congrArg (wordObj E.map · M) h) else 0
  | x, l :: d => if h : x = l.1 ++ dom l.2.1 ++ l.2.2 then
      eqToHom (congrArg (wordObj E.map · M) h) ≫ E.layerApp M l ≫
        evalList y (l.1 ++ cod l.2.1 ++ l.2.2) d
    else 0

/-- The morphism of the empty list of layers. -/
@[simp] theorem evalList_nil (x : List L) : E.evalList M x x [] = 𝟙 _ := by
  rw [evalList, dif_pos rfl, eqToHom_refl]

/-- The morphism of a list of layers that starts with a fitting layer. -/
theorem evalList_cons (y u : List L) (g : G) (v : List L) (d : List (Layer L G)) :
    E.evalList M y (u ++ dom g ++ v) ((u, g, v) :: d) =
      E.layerApp M (u, g, v) ≫ E.evalList M y (u ++ cod g ++ v) d := by
  rw [evalList, dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- The morphism of a combination of diagrams from `x` to `y` at an object. -/
def eval (x y : List L) : PreCell k L G →ₗ[k] (wordObj E.map x M ⟶ wordObj E.map y M) :=
  Finsupp.linearCombination k (fun p => E.evalList M y x (FreeMonoid.toList p)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer L G)).toLinearMap

/-- The morphism of a product of layers. -/
theorem eval_prod (x y : List L) (d : List (Layer L G)) :
    E.eval M x y (d.map (FreeAlgebra.ι k)).prod = E.evalList M y x d := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Layer L G)
      (d.map (FreeAlgebra.ι k)).prod = MonoidAlgebra.single (FreeMonoid.ofList d) 1 := by
    induction d with
    | nil => simp [MonoidAlgebra.one_def]
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
  simp [eval, h]

/-- The empty diagram acts by the identity. -/
@[simp] theorem eval_one (x : List L) : E.eval M x x 1 = 𝟙 _ := by
  simpa using E.eval_prod M x x []

/-- The morphism of a single layer, up to casts. -/
theorem eval_ι_heq (u : List L) (g : G) (v : List L) {x y : List L}
    (hx : u ++ dom g ++ v = x) (hy : u ++ cod g ++ v = y) :
    E.eval M x y (FreeAlgebra.ι k (u, g, v)) ≍
      E.wordMap u (E.app g (wordObj E.map v M)) := by
  subst hx hy
  rw [show FreeAlgebra.ι k (u, g, v) = ([(u, g, v)].map (FreeAlgebra.ι k)).prod by simp,
    eval_prod, evalList_cons, evalList_nil, Category.comp_id]
  exact E.layerApp_heq M u g v

variable {act : L → X → X} {reg : G → X} {a : X}

/-- Lists of layers that fit compose. -/
theorem evalList_append {x y z : List L} {d : List (Layer L G)} (e : List (Layer L G))
    (hd : IsDiag act reg dom cod a x y d) :
    E.evalList M z x (d ++ e) = E.evalList M y x d ≫ E.evalList M z y e := by
  induction d generalizing x with
  | nil => cases hd; simp
  | cons l d ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨-, -, rfl, hd⟩ := hd
    rw [List.cons_append, evalList_cons, evalList_cons, ih hd, Category.assoc]

/-- Stacking acts by composition. -/
theorem eval_mul {x y z : List L} {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (hn : n ∈ cells k act reg dom cod a y z) :
    E.eval M x z (m * n) = E.eval M x y m ≫ E.eval M y z n := by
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
        E.evalList_append M e hd]

/-- Lists of layers with words on their sides, up to casts. -/
theorem evalList_whisk (u v : List L) {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod (wordAct act v a) x y d) :
    E.evalList M (u ++ y ++ v) (u ++ x ++ v) (d.map fun l => (u ++ l.1, l.2.1, l.2.2 ++ v)) ≍
      E.wordMap u (E.evalList (wordObj E.map v M) y x d) := by
  induction d generalizing x with
  | nil =>
    cases hd
    rw [List.map_nil, evalList_nil, evalList_nil, wordMap_id, wordObj_append, wordObj_append]
  | cons l d ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨-, -, rfl, hd⟩ := hd
    have hs : u ++ (p ++ dom g ++ q) ++ v = (u ++ p) ++ dom g ++ (q ++ v) := by
      simp only [List.append_assoc]
    have ht : u ++ (p ++ cod g ++ q) ++ v = (u ++ p) ++ cod g ++ (q ++ v) := by
      simp only [List.append_assoc]
    have ih' := ih hd
    rw [ht] at ih'
    rw [List.map_cons, hs, evalList_cons, evalList_cons, wordMap_comp]
    refine heq_comp (by simp [wordObj_append]) (by simp [wordObj_append])
      (by simp [wordObj_append]) ?_ ih'
    refine (E.layerApp_heq M (u ++ p) g (q ++ v)).trans ((E.wordMap_append u p _).trans ?_)
    refine E.wordMap_heq u (by simp [wordObj_append]) (by simp [wordObj_append]) ?_
    refine HEq.trans ?_ (E.layerApp_heq (wordObj E.map v M) p g q).symm
    rw [wordObj_append]

/-- Words on the two sides act by their functors. -/
theorem eval_whisk (u v : List L) {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod (wordAct act v a) x y) :
    E.eval M (u ++ x ++ v) (u ++ y ++ v) (whisk k u v m) =
      eqToHom (by rw [wordObj_append, wordObj_append]) ≫
        E.wordMap u (E.eval (wordObj E.map v M) x y m) ≫
          eqToHom (by rw [wordObj_append, wordObj_append]) := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add m m' _ _ h h' => simp [h, h']
  | smul c m _ h => simp [h]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [whisk_prod, eval_prod, eval_prod]
    exact eq_of_heq ((E.evalList_whisk M u v hd).trans
      ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)).symm)

/-- Objects carry weights that the functors of the letters move as in the presentation, and the
morphisms of the generators are natural on the objects of the weights of their regions. -/
structure IsWeighted (act : L → X → X) (reg : G → X) (HasWeight : C → X → Prop) : Prop where
  map_weight : ∀ l {M x}, HasWeight M x → HasWeight ((E.map l).obj M) (act l x)
  natural : ∀ g {M N}, HasWeight M (reg g) → HasWeight N (reg g) → ∀ f : M ⟶ N,
    E.wordMap (dom g) f ≫ E.app g N = E.app g M ≫ E.wordMap (cod g) f

namespace IsWeighted

variable {E M} {HasWeight : C → X → Prop} (hE : E.IsWeighted act reg HasWeight)
include hE

/-- A word moves weights as in the presentation. -/
theorem wordObj_weight (hM : HasWeight M a) (u : List L) :
    HasWeight (wordObj E.map u M) (wordAct act u a) := by
  induction u with
  | nil => exact hM
  | cons l u ih => exact hE.map_weight l ih

/-- The morphism of a combination of diagrams is natural. -/
theorem eval_natural {N : C} (hM : HasWeight M a) (hN : HasWeight N a) (f : M ⟶ N)
    {x y : List L} {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    E.wordMap x f ≫ E.eval N x y m = E.eval M x y m ≫ E.wordMap y f := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add m m' _ _ h h' => simp [h, h']
  | smul c m _ h => simp [h]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [eval_prod, eval_prod]
    induction d generalizing x with
    | nil => cases hd; simp
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      obtain ⟨hreg, -, rfl, hd⟩ := hd
      rw [evalList_cons, evalList_cons, Category.assoc, ← ih hd, ← Category.assoc,
        ← Category.assoc]
      congr 1
      have key := congrArg (E.wordMap u) (hE.natural g (hreg ▸ hE.wordObj_weight hM v)
        (hreg ▸ hE.wordObj_weight hN v) (E.wordMap v f))
      rw [wordMap_comp, wordMap_comp] at key
      exact eq_of_heq (((heq_comp (by simp [wordObj_append]) (by simp [wordObj_append])
          (by simp [wordObj_append])
          ((E.wordMap_append (u ++ dom g) v f).trans (E.wordMap_append u (dom g) _))
          (E.layerApp_heq N u g v)).trans (heq_of_eq key)).trans
        (heq_comp (by simp [wordObj_append]) (by simp [wordObj_append])
          (by simp [wordObj_append]) (E.layerApp_heq M u g v)
          ((E.wordMap_append (u ++ cod g) v f).trans (E.wordMap_append u (cod g) _))).symm)

/-- The interchange law acts by zero. -/
theorem eval_eq_zero_of_mem_exch (hM : HasWeight M a) {x y : List L} {m : PreCell k L G}
    (hm : m ∈ exch k act reg dom cod a x y) : E.eval M x y m = 0 := by
  obtain ⟨p, g, q, g', r, h₁, h₂, rfl⟩ := hm
  obtain ⟨hg, hw, hx, hg', hw', hm, hy⟩ := h₁
  obtain ⟨-, -, hx', hgr, -, hm', hy'⟩ := h₂
  simp only [isDiag_nil_iff] at hy hy' hg hg' hgr hx hx' hm hm' hw hw'
  have hM₁ : HasWeight (wordObj E.map q (wordObj E.map (dom g') (wordObj E.map r M))) (reg g) := by
    rw [hg, ← wordObj_append, ← wordObj_append]
    exact hE.wordObj_weight hM _
  have hM₂ : HasWeight (wordObj E.map q (wordObj E.map (cod g') (wordObj E.map r M))) (reg g) := by
    rw [hgr, ← wordObj_append, ← wordObj_append]
    exact hE.wordObj_weight hM _
  have key := congrArg (E.wordMap p)
    (hE.natural g hM₁ hM₂ (E.wordMap q (E.app g' (wordObj E.map r M))))
  rw [wordMap_comp, wordMap_comp] at key
  have mem {l : Layer L G} {x y : List L} (h₁ : reg l.2.1 = wordAct act l.2.2 a)
      (h₂ : wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1))
      (h₃ : x = l.1 ++ dom l.2.1 ++ l.2.2) (h₄ : l.1 ++ cod l.2.1 ++ l.2.2 = y) :
      FreeAlgebra.ι k l ∈ cells k act reg dom cod a x y := by
    simpa using prod_mem_cells (k := k) (d := [l]) ⟨h₁, h₂, h₃, h₄⟩
  rw [map_sub, sub_eq_zero, E.eval_mul M (mem hg hw hx rfl) (mem hg' hw' hm hy),
    E.eval_mul M (mem hg' hw' hx' rfl) (mem hgr hw hm' hy')]
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq key.symm).trans ?_))
  · refine heq_comp (by simp [hx, wordObj_append]) (by simp [wordObj_append])
      (by simp [← hy, wordObj_append]) ((E.eval_ι_heq M p g _ hx.symm rfl).trans ?_)
      ((E.eval_ι_heq M _ g' r hm.symm hy).trans
        ((E.wordMap_append (p ++ cod g) q _).trans (E.wordMap_append p (cod g) _)))
    rw [wordObj_append, wordObj_append]
  · refine (heq_comp (by simp [hx, wordObj_append]) (by simp [wordObj_append])
      (by simp [← hy', wordObj_append])
      ((E.eval_ι_heq M _ g' r hx'.symm rfl).trans
        ((E.wordMap_append (p ++ dom g) q _).trans (E.wordMap_append p (dom g) _)))
      ((E.eval_ι_heq M p g _ hm'.symm hy').trans ?_)).symm
    rw [wordObj_append, wordObj_append]

/-- If the given relations act by zero on the objects of their weights, all relations do. -/
theorem eval_eq_zero_of_mem_ideal {R : X → List L → List L → Set (PreCell k L G)}
    (hR : ∀ {b x y ρ N}, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y → HasWeight N b →
      E.eval N x y ρ = 0)
    (hM : HasWeight M a) {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) : E.eval M x y m = 0 := by
  induction hm using Submodule.span_induction with
  | zero => exact map_zero _
  | add m m' _ _ h h' => rw [map_add, h, h', add_zero]
  | smul c m _ h => rw [map_smul, h, smul_zero]
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    have h₀ : E.eval (wordObj E.map v M) x' y' ρ = 0 := by
      rcases hρR with hρR | hρR
      · exact hR hρR hρ (hE.wordObj_weight hM v)
      · exact hE.eval_eq_zero_of_mem_exch (hE.wordObj_weight hM v) hρR
    rw [E.eval_mul M (mul_mem_cells hα (whisk_mem_cells u v hρ)) hβ,
      E.eval_mul M hα (whisk_mem_cells u v hρ), E.eval_whisk M u v hρ, h₀]
    simp

end IsWeighted

end FunctorModel

end PresentedBicategory
