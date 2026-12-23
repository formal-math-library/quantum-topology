/-
The shapes of modules over an algebra, of adjunctions and of the bar resolution.
-/
import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Shapes for relative tensor products

The walking adjunction and the walking monad with a left and a right module are small strict
2-categories whose 1-morphisms are words, finite ordinals of letters, and whose 2-morphisms are
monotone maps of letters. This file defines their nerves as 3-uple simplicial spaces, constant in
the third direction, the walking monad with its maps to both, and the category that indexes the
bar resolution.

## Main definitions

* `HigherFusion.FreeAdjunctionCell a b`: the cells of the free adjunction.
* `HigherFusion.MonadModulesCell a b`: the cells of the walking monad with two modules.
* `HigherFusion.moduleShape`: the walking monad with a left and a right module.
* `HigherFusion.adjunctionShape`: the walking adjunction.
* `HigherFusion.monadShape`: the walking monad, with its maps to the other two.
* `HigherFusion.BarIndex`: the opposite of the simplex category, as a category of intervals.
-/

namespace HigherFusion

open CategoryTheory Simplicial Opposite HigherCat

/-- A cell of multi-index `(a, b)` in the nerve of Schanuel and Street's free adjunction, with left
adjoint `1 ⟶ 2`: a string of `a + 1` objects, and over every segment of it a chain of `b`
2-morphisms. From `1` to `1` the 1-morphisms are all finite ordinals, from `1` to `2` those with
the last letter marked, from `2` to `1` with the first letter marked, from `2` to `2` the
intervals, which have both ends marked and may have one letter. The 2-morphisms are the monotone
maps that keep marked letters, and a sum at `2` identifies the two marked letters.

See more: grady-pavlov-geometric-cobordism-hypothesis p.11
Convention: Schanuel–Street's form of the free adjunction, + is `1` and − is `2`: hom categories are finite ordinals with monotone maps keeping a first letter out of −, a last letter into −; composites along the string are ordinal sums identifying the shared letter at −; cells are those of the levelwise nerve. -/
structure FreeAdjunctionCell (a b : ℕ) where
  /-- The objects. -/
  obj : Fin (a + 1) → Fin 3
  /-- The two objects are `1` and `2`. -/
  obj_ne_zero : ∀ i, obj i ≠ 0
  /-- The length of the `r`-th word over the segment from `i` to `j`. -/
  len : ∀ (_ : Fin (b + 1)) (i j : Fin (a + 1)), i ≤ j → ℕ
  /-- The map of words from the `r`-th to the `s`-th. -/
  map : ∀ (r s : Fin (b + 1)), r ≤ s → ∀ (i j : Fin (a + 1)) (h : i ≤ j),
    Fin (len r i j h) →o Fin (len s i j h)
  /-- The identities: the empty word at `1`, the word of one letter at `2`. -/
  len_self : ∀ r i, len r i i le_rfl = if obj i = 2 then 1 else 0
  /-- The length of a composite: at `2` the two marked letters are identified. -/
  len_add : ∀ r i j k (h : i ≤ j) (h' : j ≤ k), len r i j h + len r j k h' =
    len r i k (h.trans h') + if obj j = 2 then 1 else 0
  /-- The map from a word to itself is the identity. -/
  map_refl : ∀ r i j h x, map r r le_rfl i j h x = x
  /-- The maps of words compose. -/
  map_trans : ∀ r s t (h : r ≤ s) (h' : s ≤ t) i j hij x,
    map r t (h.trans h') i j hij x = map s t h' i j hij (map r s h i j hij x)
  /-- On the first part of a composite the map is the map of that part. -/
  map_fst : ∀ r s (h : r ≤ s) i j k (hij : i ≤ j) (hjk : j ≤ k) (x : Fin (len r i j hij))
    (y : Fin (len r i k (hij.trans hjk))), (x : ℕ) = y →
    (map r s h i j hij x : ℕ) = map r s h i k (hij.trans hjk) y
  /-- On the second part of a composite the map is the map of that part, shifted. -/
  map_snd : ∀ r s (h : r ≤ s) i j k (hij : i ≤ j) (hjk : j ≤ k) (x : Fin (len r j k hjk))
    (y : Fin (len r i k (hij.trans hjk))),
    (y : ℕ) + (if obj j = 2 then 1 else 0) = len r i j hij + x →
    (map r s h i k (hij.trans hjk) y : ℕ) + (if obj j = 2 then 1 else 0) =
      len s i j hij + map r s h j k hjk x
  /-- A word out of `2` has a first letter. -/
  first_pos : ∀ r i j h, obj i = 2 → 0 < len r i j h
  /-- The maps keep the first letter of a word out of `2`. -/
  map_first : ∀ r s (h : r ≤ s) i j (hij : i ≤ j) (x : Fin (len r i j hij)), obj i = 2 →
    (x : ℕ) = 0 → (map r s h i j hij x : ℕ) = 0
  /-- A word into `2` has a last letter. -/
  last_pos : ∀ r i j h, obj j = 2 → 0 < len r i j h
  /-- The maps keep the last letter of a word into `2`. -/
  map_last : ∀ r s (h : r ≤ s) i j (hij : i ≤ j) (x : Fin (len r i j hij)), obj j = 2 →
    (x : ℕ) + 1 = len r i j hij → (map r s h i j hij x : ℕ) + 1 = len s i j hij

namespace FreeAdjunctionCell

/-- Cells with the same objects, words and maps agree. -/
theorem ext_of_val {a b : ℕ} {w w' : FreeAdjunctionCell a b} (ho : w.obj = w'.obj)
    (hl : w.len = w'.len) (hm : ∀ r s h i j h' (x : Fin (w.len r i j h'))
      (y : Fin (w'.len r i j h')),
      (x : ℕ) = y → (w.map r s h i j h' x : ℕ) = w'.map r s h i j h' y) : w = w' := by
  obtain ⟨o, _, l, m⟩ := w
  obtain ⟨o', _, l', m'⟩ := w'
  obtain rfl : o = o' := ho
  obtain rfl : l = l' := hl
  obtain rfl : m = m' := by
    funext r s h i j h'
    exact OrderHom.ext _ _ (funext fun x => Fin.ext (hm r s h i j h' x x rfl))
  rfl

/-- Restriction of a cell along a map of strings and a map of chains. -/
def restrict {a b a' b' : SimplexCategory} (θ : a' ⟶ a) (φ : b' ⟶ b)
    (w : FreeAdjunctionCell a.len b.len) : FreeAdjunctionCell a'.len b'.len where
  obj := w.obj ∘ θ.toOrderHom
  obj_ne_zero _ := w.obj_ne_zero _
  len r _ _ h := w.len (φ.toOrderHom r) _ _ (θ.toOrderHom.monotone h)
  map _ _ h _ _ h' := w.map _ _ (φ.toOrderHom.monotone h) _ _ (θ.toOrderHom.monotone h')
  len_self _ _ := w.len_self _ _
  len_add _ _ _ _ _ _ := w.len_add _ _ _ _ _ _
  map_refl _ _ _ _ x := w.map_refl _ _ _ _ x
  map_trans _ _ _ _ _ _ _ _ x := w.map_trans _ _ _ _ _ _ _ _ x
  map_fst _ _ _ _ _ _ hij hjk x y e :=
    w.map_fst _ _ _ _ _ _ (θ.toOrderHom.monotone hij) (θ.toOrderHom.monotone hjk) x y e
  map_snd _ _ _ _ _ _ hij hjk x y e :=
    w.map_snd _ _ _ _ _ _ (θ.toOrderHom.monotone hij) (θ.toOrderHom.monotone hjk) x y e
  first_pos _ _ _ _ := w.first_pos _ _ _ _
  map_first _ _ _ _ _ _ x := w.map_first _ _ _ _ _ _ x
  last_pos _ _ _ _ := w.last_pos _ _ _ _
  map_last _ _ _ _ _ _ x := w.map_last _ _ _ _ _ _ x

/-- The left adjoint: one letter from `1` to `2`. -/
def leftAdjoint : FreeAdjunctionCell 1 0 where
  obj i := if i = 0 then 1 else 2
  obj_ne_zero i := by split_ifs <;> decide
  len _ _ j _ := if j = 0 then 0 else 1
  map _ _ _ _ _ _ := OrderHom.id
  len_self r i := by fin_cases i <;> simp
  len_add r i j k h h' := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  map_refl _ _ _ _ _ := rfl
  map_trans _ _ _ _ _ _ _ _ _ := rfl
  map_fst r s h i j k hij hjk x y e := e
  map_snd r s h i j k hij hjk x y e := e
  first_pos r i j h hi := by fin_cases i <;> fin_cases j <;> simp_all
  map_first r s h i j hij x _ hx := hx
  last_pos r i j h hj := by fin_cases j <;> simp_all
  map_last r s h i j hij x _ hx := hx

/-- The source `1` of the left adjoint. -/
def leftAdjointSource : FreeAdjunctionCell 0 0 :=
  restrict (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) leftAdjoint

end FreeAdjunctionCell

/-- A cell of multi-index `(a, b)` in the levelwise nerve of the free 2-category on a monad `T` on
`1`, a left `T`-module `M : 0 ⟶ 1` and a right `T`-module `N : 1 ⟶ 2`: a monotone string of
`a + 1` objects, and over every segment of it a chain of `b` 2-morphisms. The 1-morphisms of that
2-category are the composable words in `M`, `T` and `N`, counted by their letters: `Tⁿ` from `1`
to `1`, `M Tⁿ` from `0` to `1`, `Tⁿ N` from `1` to `2`, `M Tⁿ N` from `0` to `2`, and only
identities at `0` and at `2`. Composition is concatenation. The 2-morphisms, generated by the unit,
the product and the two actions, are the monotone maps of letters that send `M` to `M` and `N` to
`N`: from `1` to `1` they form the category of all finite ordinals, from `0` to `2` that of
intervals with distinct ends.

See more: standard notion (the free 2-category on a monad with modules, as for Mnd in Riehl–Verity, Homotopy coherent adjunctions and monads)
Original citation: Riehl (2014), Categorical homotopy theory, p.67.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §7
Convention: the monad lives on `1`, the left module runs `0 ⟶ 1`, the right `1 ⟶ 2`; 2-cells are given in normal form, monotone maps of letters fixing module letters, as for the free monad, whose category is that of finite ordinals; cells are those of the levelwise nerve. -/
structure MonadModulesCell (a b : ℕ) where
  /-- The objects. -/
  obj : Fin (a + 1) → Fin 3
  /-- The objects increase along the string. -/
  obj_monotone : Monotone obj
  /-- The length of the `r`-th word over the segment from `i` to `j`. -/
  len : ∀ (_ : Fin (b + 1)) (i j : Fin (a + 1)), i ≤ j → ℕ
  /-- The map of words from the `r`-th to the `s`-th. -/
  map : ∀ (r s : Fin (b + 1)), r ≤ s → ∀ (i j : Fin (a + 1)) (h : i ≤ j),
    Fin (len r i j h) →o Fin (len s i j h)
  /-- A composite is the concatenation of the words. -/
  len_add : ∀ r i j k (h : i ≤ j) (h' : j ≤ k),
    len r i j h + len r j k h' = len r i k (h.trans h')
  /-- The map from a word to itself is the identity. -/
  map_refl : ∀ r i j h x, map r r le_rfl i j h x = x
  /-- The maps of words compose. -/
  map_trans : ∀ r s t (h : r ≤ s) (h' : s ≤ t) i j hij x,
    map r t (h.trans h') i j hij x = map s t h' i j hij (map r s h i j hij x)
  /-- On the first part of a composite the map is the map of that part. -/
  map_fst : ∀ r s (h : r ≤ s) i j k (hij : i ≤ j) (hjk : j ≤ k) (x : Fin (len r i j hij))
    (y : Fin (len r i k (hij.trans hjk))), (x : ℕ) = y →
    (map r s h i j hij x : ℕ) = map r s h i k (hij.trans hjk) y
  /-- On the second part of a composite the map is the map of that part, shifted. -/
  map_snd : ∀ r s (h : r ≤ s) i j k (hij : i ≤ j) (hjk : j ≤ k) (x : Fin (len r j k hjk))
    (y : Fin (len r i k (hij.trans hjk))), (y : ℕ) = len r i j hij + x →
    (map r s h i k (hij.trans hjk) y : ℕ) = len s i j hij + map r s h j k hjk x
  /-- A word out of `0` to another object begins with the letter of the left module. -/
  first_pos : ∀ r i j h, obj i = 0 → obj j ≠ 0 → 0 < len r i j h
  /-- The maps keep the letter of the left module. -/
  map_first : ∀ r s (h : r ≤ s) i j (hij : i ≤ j) (x : Fin (len r i j hij)), obj i = 0 →
    obj j ≠ 0 → (x : ℕ) = 0 → (map r s h i j hij x : ℕ) = 0
  /-- A word into `2` from another object ends with the letter of the right module. -/
  last_pos : ∀ r i j h, obj i ≠ 2 → obj j = 2 → 0 < len r i j h
  /-- The maps keep the letter of the right module. -/
  map_last : ∀ r s (h : r ≤ s) i j (hij : i ≤ j) (x : Fin (len r i j hij)), obj i ≠ 2 →
    obj j = 2 → (x : ℕ) + 1 = len r i j hij → (map r s h i j hij x : ℕ) + 1 = len s i j hij
  /-- A word from `0` to `2` has both letters of modules. -/
  two_le : ∀ r i j h, obj i = 0 → obj j = 2 → 2 ≤ len r i j h
  /-- At `0` and at `2` there are only identities. -/
  len_idle : ∀ r i j h, obj i ≠ 1 → obj i = obj j → len r i j h = 0

namespace MonadModulesCell

/-- The identities are empty words. -/
theorem len_self {a b : ℕ} (w : MonadModulesCell a b) (r : Fin (b + 1)) (i : Fin (a + 1)) :
    w.len r i i le_rfl = 0 := by
  have := w.len_add r i i i le_rfl le_rfl
  omega

/-- Cells with the same objects, words and maps agree. -/
theorem ext_of_val {a b : ℕ} {w w' : MonadModulesCell a b} (ho : w.obj = w'.obj)
    (hl : w.len = w'.len) (hm : ∀ r s h i j h' (x : Fin (w.len r i j h'))
      (y : Fin (w'.len r i j h')),
      (x : ℕ) = y → (w.map r s h i j h' x : ℕ) = w'.map r s h i j h' y) : w = w' := by
  obtain ⟨o, _, l, m⟩ := w
  obtain ⟨o', _, l', m'⟩ := w'
  obtain rfl : o = o' := ho
  obtain rfl : l = l' := hl
  obtain rfl : m = m' := by
    funext r s h i j h'
    exact OrderHom.ext _ _ (funext fun x => Fin.ext (hm r s h i j h' x x rfl))
  rfl

/-- Restriction of a cell along a map of strings and a map of chains. -/
def restrict {a b a' b' : SimplexCategory} (θ : a' ⟶ a) (φ : b' ⟶ b)
    (w : MonadModulesCell a.len b.len) : MonadModulesCell a'.len b'.len where
  obj := w.obj ∘ θ.toOrderHom
  obj_monotone := w.obj_monotone.comp θ.toOrderHom.monotone
  len r _ _ h := w.len (φ.toOrderHom r) _ _ (θ.toOrderHom.monotone h)
  map _ _ h _ _ h' := w.map _ _ (φ.toOrderHom.monotone h) _ _ (θ.toOrderHom.monotone h')
  len_add _ _ _ _ _ _ := w.len_add _ _ _ _ _ _
  map_refl _ _ _ _ x := w.map_refl _ _ _ _ x
  map_trans _ _ _ _ _ _ _ _ x := w.map_trans _ _ _ _ _ _ _ _ x
  map_fst _ _ _ _ _ _ hij hjk x y e :=
    w.map_fst _ _ _ _ _ _ (θ.toOrderHom.monotone hij) (θ.toOrderHom.monotone hjk) x y e
  map_snd _ _ _ _ _ _ hij hjk x y e :=
    w.map_snd _ _ _ _ _ _ (θ.toOrderHom.monotone hij) (θ.toOrderHom.monotone hjk) x y e
  first_pos _ _ _ _ := w.first_pos _ _ _ _
  map_first _ _ _ _ _ _ x := w.map_first _ _ _ _ _ _ x
  last_pos _ _ _ _ := w.last_pos _ _ _ _
  map_last _ _ _ _ _ _ x := w.map_last _ _ _ _ _ _ x
  two_le _ _ _ _ := w.two_le _ _ _ _
  len_idle _ _ _ _ := w.len_idle _ _ _ _

/-- A cell all of whose objects are `1`, as a cell of the free adjunction. -/
def ofMonad {a b : ℕ} (w : MonadModulesCell a b) (h : ∀ i, w.obj i = 1) :
    FreeAdjunctionCell a b where
  obj := w.obj
  obj_ne_zero i := by rw [h i]; decide
  len := w.len
  map := w.map
  len_self r i := by rw [w.len_self]; simp [h]
  len_add r i j k hij hjk := by rw [w.len_add]; simp [h]
  map_refl := w.map_refl
  map_trans := w.map_trans
  map_fst := w.map_fst
  map_snd r s hrs i j k hij hjk x y e := by
    have := w.map_snd r s hrs i j k hij hjk x y (by simpa [h] using e)
    simpa [h] using this
  first_pos r i j hij hi := absurd ((h i).symm.trans hi) (by decide)
  map_first r s hrs i j hij x hi := absurd ((h i).symm.trans hi) (by decide)
  last_pos r i j hij hj := absurd ((h j).symm.trans hj) (by decide)
  map_last r s hrs i j hij x hj := absurd ((h j).symm.trans hj) (by decide)

end MonadModulesCell

/-- The multi-simplicial set of the cells of the walking monad with two modules whose objects all
lie in `S`. -/
def moduleCells (S : Set (Fin 3)) : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := {w : MonadModulesCell (K.unop 0).len (K.unop 1).len // ∀ i, w.obj i ∈ S}
  map f := ↾fun w => ⟨w.1.restrict (f.unop 0) (f.unop 1), fun i => by
    exact w.2 ((f.unop 0).toOrderHom i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The multi-simplicial set of the cells of the walking adjunction. -/
def adjunctionCells : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := FreeAdjunctionCell (K.unop 0).len (K.unop 1).len
  map f := ↾fun w => w.restrict (f.unop 0) (f.unop 1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The full sub-2-category on a set `S` of objects of the walking monad with two modules, as a
3-uple simplicial space with discrete levels, constant in the third direction. -/
abbrev moduleSubShape (S : Set (Fin 3)) : NUpleSimplicialSpace.{0} 3 :=
  moduleCells S ⋙ discrete

/-- The walking monad on `1` with a left module `0 ⟶ 1` and a right module `1 ⟶ 2`. Between `0`
and `2` its category of 1-morphisms indexes the bar resolution. -/
abbrev moduleShape : NUpleSimplicialSpace.{0} 3 :=
  moduleSubShape Set.univ

/-- The walking left module over a monad: its objects are `0` and `1`. -/
abbrev leftModuleShape : NUpleSimplicialSpace.{0} 3 :=
  moduleSubShape {2}ᶜ

/-- The walking right module over a monad: its objects are `1` and `2`. -/
abbrev rightModuleShape : NUpleSimplicialSpace.{0} 3 :=
  moduleSubShape {0}ᶜ

/-- The walking adjunction, with left adjoint `1 ⟶ 2`. -/
abbrev adjunctionShape : NUpleSimplicialSpace.{0} 3 :=
  adjunctionCells ⋙ discrete

/-- The walking monad, on the object `1`. -/
abbrev monadShape : NUpleSimplicialSpace.{0} 3 :=
  moduleSubShape {1}

/-- The inclusion of a smaller full sub-2-category. -/
def moduleSubShapeIncl {S T : Set (Fin 3)} (h : S ⊆ T) : moduleSubShape S ⟶ moduleSubShape T :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (w : {v : MonadModulesCell (K.unop 0).len (K.unop 1).len //
          ∀ i, v.obj i ∈ S}) => (⟨w.1, fun i => h (w.2 i)⟩ :
            {v : MonadModulesCell (K.unop 0).len (K.unop 1).len // ∀ i, v.obj i ∈ T})
       naturality := fun _ _ _ => rfl } : moduleCells S ⟶ moduleCells T) _

/-- The inclusion of the left module in the two modules. -/
def leftModuleIncl : leftModuleShape ⟶ moduleShape :=
  moduleSubShapeIncl (Set.subset_univ _)

/-- The inclusion of the right module in the two modules. -/
def rightModuleIncl : rightModuleShape ⟶ moduleShape :=
  moduleSubShapeIncl (Set.subset_univ _)

/-- The inclusion of the monad in the right module. -/
def monadToRightModule : monadShape ⟶ rightModuleShape :=
  moduleSubShapeIncl (by simp)

/-- The inclusion of the monad in the left module. -/
def monadToLeftModule : monadShape ⟶ leftModuleShape :=
  moduleSubShapeIncl (by simp)

/-- The monad of the walking adjunction. -/
def monadToAdjunction : monadShape ⟶ adjunctionShape :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (w : {v : MonadModulesCell (K.unop 0).len (K.unop 1).len //
          ∀ i, v.obj i ∈ ({1} : Set (Fin 3))}) => w.1.ofMonad w.2
       naturality := fun _ _ _ => rfl } : moduleCells {1} ⟶ adjunctionCells) _

/-- The index category of the bar resolution: the object `n` is the interval of `n + 2` letters,
the word `N ∘ Φⁿ ∘ M`, and a morphism is a monotone map that keeps both ends. It is the opposite
of the simplex category. -/
def BarIndex : Type :=
  ℕ

/-- The number of middle letters. -/
def BarIndex.n (X : BarIndex) : ℕ :=
  X

/-- The morphisms of finite intervals: the monotone maps from the interval of `m + 1` letters to
that of `n + 1` that send first letter to first and last to last. For `m = 0` or `n = 0` the
interval has one letter, which is both ends; the category `BarIndex` is the full one on the others.

Original citation: Riehl (2014), Categorical homotopy theory, p.67.
See more: lurie-ha p.574 ; Riehl, Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Observation 3.1.7
Convention: BarIndex has only the intervals with distinct ends, named by their inner elements, the levels of the bar construction: so that category is opposite to the simplex category, not to the augmented one, and has no one-point interval. A morphism is between any finite intervals. -/
@[ext]
structure BarIndex.Hom (m n : ℕ) where
  /-- The map of letters. -/
  toOrderHom : Fin (m + 1) →o Fin (n + 1)
  /-- It keeps the first letter. -/
  map_first : toOrderHom 0 = 0
  /-- It keeps the last letter. -/
  map_last : toOrderHom (Fin.last _) = Fin.last _

instance : SmallCategory BarIndex where
  Hom X Y := BarIndex.Hom (X.n + 1) (Y.n + 1)
  id _ := ⟨OrderHom.id, rfl, rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom,
    by simp [f.map_first, g.map_first], by simp [f.map_last, g.map_last]⟩

/-- The 2-uple simplicial space of chains of a small category: discrete, the chains in the first
direction and constant in the second. -/
def chainShape (J : Type) [SmallCategory J] : NUpleSimplicialSpace.{0} 2 :=
  (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve J ⋙ discrete

/-- The map of chains given by a functor. -/
def chainShapeMap {J J' : Type} [SmallCategory J] [SmallCategory J'] (F : J ⥤ J') :
    chainShape J ⟶ chainShape J' :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (Functor.whiskerRight (nerveMap F) _))

/-- The inclusion of the index category of the bar resolution in the index category of its
cocones. -/
abbrev barConeIncl : chainShape BarIndex ⟶ chainShape (WithTerminal BarIndex) :=
  chainShapeMap WithTerminal.incl

/-- The multi-index `(1, k₀, k₁)` of a multi-index `(k₀, k₁)`, as a functor. -/
def arrowIndexFunctor : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (Fin 3 → SimplexCategory)ᵒᵖ :=
  (Prod.sectR ⦋1⦌ _ ⋙ consFunctor 2).op

/-- The cell of the walking monad with two modules given by a chain of the bar index category:
one segment, from `0` to `2`. -/
def BarIndex.toModulesCell {b : ℕ} (σ : ComposableArrows BarIndex b) : MonadModulesCell 1 b where
  obj i := if i = 0 then 0 else 2
  obj_monotone i j h := by fin_cases i <;> fin_cases j <;> simp_all
  len r i j _ := if i < j then (σ.obj r).n + 2 else 0
  map r s h i j _ :=
    if hij : i < j then
      ⟨fun x => Fin.cast (if_pos hij).symm
          ((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hij) x)),
        fun _ _ hxy => (σ.map (homOfLE h)).toOrderHom.monotone hxy⟩
    else ⟨fun x => absurd x.isLt (by simp [hij]), fun x => absurd x.isLt (by simp [hij])⟩
  len_add r i j k h h' := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  map_refl r i j h x := by
    by_cases hij : i < j
    · refine Fin.ext ?_
      simp only [hij, dite_true, OrderHom.coe_mk, homOfLE_refl, Fin.val_cast]
      rw [σ.map_id]
      rfl
    · exact absurd x.isLt (by simp [hij])
  map_trans r s t h h' i j hij x := by
    by_cases hlt : i < j
    · refine Fin.ext ?_
      simp only [hlt, dite_true]
      rw [← homOfLE_comp h h', σ.map_comp]
      rfl
    · exact absurd x.isLt (by simp [hlt])
  map_fst r s h i j k hij hjk x y e := by
    have hx : i < j := by
      by_contra hc
      exact absurd x.isLt (by simp [hc])
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    obtain rfl : x = y := Fin.ext e
    rfl
  map_snd r s h i j k hij hjk x y e := by
    have hx : j < k := by
      by_contra hc
      exact absurd x.isLt (by simp [hc])
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    simp only [lt_self_iff_false, if_false, zero_add] at e ⊢
    obtain rfl : y = x := Fin.ext e
    rfl
  first_pos r i j h hi hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  map_first r s h i j hij x hi hne hx := by
    have hlt : i < j := by fin_cases i <;> fin_cases j <;> simp_all
    have hz : Fin.cast (if_pos hlt) x = 0 := Fin.ext hx
    simp only [hlt, dite_true]
    change ((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hlt) x) : ℕ) = 0
    rw [hz, (σ.map (homOfLE h)).map_first]
    rfl
  last_pos r i j h hi hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  map_last r s h i j hij x hi hne hx := by
    have hlt : i < j := by fin_cases i <;> fin_cases j <;> simp_all
    simp only [hlt, if_true] at hx
    have hz : Fin.cast (if_pos hlt) x = Fin.last _ := Fin.ext (by simpa using hx)
    simp only [hlt, dite_true, if_true]
    change ((σ.map (homOfLE h)).toOrderHom (Fin.cast (if_pos hlt) x) : ℕ) + 1 = _
    rw [hz, (σ.map (homOfLE h)).map_last]
    rfl
  two_le r i j h hi hj := by
    fin_cases i <;> fin_cases j <;> simp_all
  len_idle r i j h _ hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The inclusion of the index category of the bar resolution among the cells with first index
`1` of the walking monad with two modules. -/
def barIncl : chainShape BarIndex ⟶ arrowIndexFunctor ⋙ moduleShape :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (σ : ComposableArrows BarIndex (K.unop 0).len) =>
          (⟨BarIndex.toModulesCell σ, fun _ => trivial⟩ :
            {v : MonadModulesCell 1 (K.unop 0).len // ∀ i, v.obj i ∈ Set.univ})
       naturality := fun K K' f => by
        ext σ
        rfl } :
      (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve BarIndex ⟶
        arrowIndexFunctor ⋙ moduleCells Set.univ) discrete

end HigherFusion
