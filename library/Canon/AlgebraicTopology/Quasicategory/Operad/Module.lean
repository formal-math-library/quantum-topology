import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The bimodule operad

The category `BM^⊗` of the bimodule operad describes two algebras and a bimodule over them. A left
module and a right module have a product in it, so for an ∞-operad over `BM^⊗` the left modules in
it form an ∞-category over the operad of right modules.

## Main definitions

* `CategoryTheory.BM`, `SSet.bmNerve`: the bimodule operad.
* `CategoryTheory.BM.prFunctor`: the functor `Pr` of two variables.
* `SSet.relativeLeftModuleOperad`: the ∞-operad of left modules.
* `CategoryTheory.LM.CutApproximation`: left cuts, with their mapping cylinder.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- An object of the category `BM^⊗` of the bimodule operad: a triple `(⟨n⟩, c₋, c₊)` with `n ≥ 0`
and functions `c₋ = lo` and `c₊ = hi` from `⟨n⟩°` to `[1]` such that `c₋(i) ≤ c₊(i)` for every
`i`. The point `i` has the colour `a₋` when `(c₋(i), c₊(i)) = (0, 0)`, the colour `m` when it is
`(0, 1)` and the colour `a₊` when it is `(1, 1)`.

See more: lurie-ha p.537
See more: lurie-ha p.537 -/
structure BM : Type where
  /-- The number `n` of points. -/
  n : ℕ
  /-- The function `c₋`. -/
  lo : Fin n → Fin 2
  /-- The function `c₊`. -/
  hi : Fin n → Fin 2
  /-- The inequality `c₋ ≤ c₊`. -/
  lo_le_hi (i : Fin n) : lo i ≤ hi i

/-- Reads the pairs in the list `l` from the left, starting with `a`: each pair has to begin where
the one before it ends. The value is the end of the last pair. -/
def BM.chain (a : Fin 2) (l : List (Fin 2 × Fin 2)) : Option (Fin 2) :=
  l.foldlM (fun s p => if s = p.1 then some p.2 else none) a

/-- A morphism `(⟨n⟩, c₋, c₊) → (⟨n'⟩, c'₋, c'₊)` of `BM^⊗`: a morphism `α` of `Assoc^⊗`, that is
a map of finite pointed sets with a linear order on each fibre, such that for every `j`, with
fibre `i₁ ≺ ⋯ ≺ i_m`, one has `c'₋(j) = c₋(i₁)`, `c₊(i₁) = c₋(i₂)`, …, `c₊(i_m) = c'₊(j)`; for
an empty fibre this reads `c'₋(j) = c'₊(j)`. The condition is written with `BM.chain`, which runs
through the pairs `(c₋(i), c₊(i))` of the fibre starting from `c'₋(j)`, checks each link and
returns the last `c₊`. Composition and identities are those of `Assoc^⊗`.

See more: lurie-ha p.537
See more: lurie-ha p.537 -/
@[ext] structure BM.Hom (x y : BM) where
  /-- The morphism `α` of `Assoc^⊗`. -/
  toAss : Ass.Hom x.n y.n
  /-- The pairs of each fibre form a chain from `c'₋(j)` to `c'₊(j)`. -/
  chain (j : Fin y.n) :
    BM.chain (y.lo j) ((toAss.fibre j).map fun i => (x.lo i, x.hi i)) = some (y.hi j)

instance : Category BM where
  Hom := BM.Hom
  id x := ⟨𝟙 (show Assoc from x.n), fun j => by
    change BM.chain _ [(x.lo j, x.hi j)] = _
    simp only [BM.chain, List.foldlM_cons, List.foldlM_nil, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]⟩
  comp {x y z} f g := ⟨@CategoryStruct.comp Assoc _ x.n y.n z.n f.toAss g.toAss, fun k => by
    change BM.chain _ (((g.toAss.fibre k).flatMap f.toAss.fibre).map _) = _
    suffices ∀ (L : List (Fin y.n)) (a b : Fin 2),
        BM.chain a (L.map fun j => (y.lo j, y.hi j)) = some b →
        BM.chain a ((L.flatMap f.toAss.fibre).map fun i => (x.lo i, x.hi i)) = some b from
      this _ _ _ (g.chain k)
    intro L
    induction L with
    | nil => exact fun _ _ h => h
    | cons j L ih =>
      intro a b h
      have hf := f.chain j
      simp only [BM.chain, List.map_cons, List.foldlM_cons] at h hf
      split_ifs at h with ha
      · simp only [ha, BM.chain, List.flatMap_cons, List.map_append, List.foldlM_append, hf]
        exact ih _ _ h
      · simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h⟩
  id_comp f := BM.Hom.ext (Category.id_comp (obj := Assoc) f.toAss)
  comp_id f := BM.Hom.ext (Category.comp_id (obj := Assoc) f.toAss)
  assoc f g h := BM.Hom.ext (Category.assoc (obj := Assoc) f.toAss g.toAss h.toAss)

/-- The functor to `Assoc^⊗` that forgets the colours. -/
def BM.toAss : BM ⥤ Assoc where
  obj x := x.n
  map f := BM.Hom.toAss f

/-- The pairs of points of which at least one has the colour `m`. -/
def BM.prSupport (x y : LM) : List (Fin x.n × Fin y.n) :=
  (List.finRange x.n).flatMap fun i =>
    ((List.finRange y.n).filter fun j => x.col i = .m ∨ y.col j = .m).map (i, ·)

/-- The object `Pr(x, y)` of `BM^⊗`, whose points are the pairs of points of `x` and `y` of which at
least one has the colour `m`. -/
def BM.pr (x y : LM) : BM where
  n := (BM.prSupport x y).length
  lo k := if y.col ((BM.prSupport x y).get k).2 = .m then 0 else 1
  hi k := if x.col ((BM.prSupport x y).get k).1 = .m then 1 else 0
  lo_le_hi k := by
    have h := List.get_mem (BM.prSupport x y) k
    generalize (BM.prSupport x y).get k = p at h ⊢
    simp only [BM.prSupport, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at h
    obtain ⟨i, -, j, ⟨-, hij⟩, rfl⟩ := h
    rcases hij with h | h <;> split_ifs <;> decide


/-- The based map of a morphism of `Assoc^⊗` on a point. -/
abbrev Ass.Hom.toFun {m n : ℕ} (f : Ass.Hom m n) (i : Fin m) : Option (Fin n) :=
  f.toFinPointed.hom.toFun (some i)

namespace BM

/-- A point of `Pr(x, y)` as a pair of points. -/
abbrev prPoint {x y : LM} (k : Fin (BM.pr x y).n) : Fin x.n × Fin y.n :=
  (BM.prSupport x y).get k

/-- The point of `Pr(x, y)` that a pair of points gives, if there is one. -/
abbrev prIndex (x y : LM) (p : Fin x.n × Fin y.n) : Option (Fin (BM.pr x y).n) :=
  (BM.prSupport x y).finIdxOf? p

/-- The based map of `Pr(f, g)`. -/
def prFun {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') (k : Fin (BM.pr x y).n) :
    Option (Fin (BM.pr x' y').n) :=
  (f.toAss.toFun (prPoint k).1).bind fun i' =>
    (g.toAss.toFun (prPoint k).2).bind fun j' => prIndex x' y' (i', j')

/-- The fibres of `Pr(f, g)`, in their linear order. -/
def prFibre {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') (k' : Fin (BM.pr x' y').n) :
    List (Fin (BM.pr x y).n) :=
  ((f.toAss.fibre (prPoint k').1) ×ˢ (g.toAss.fibre (prPoint k').2).reverse).filterMap
    (prIndex x y)

/-- The colours of the points of `Pr(x, y)`, from those of `x` and `y`. -/
def prWord (cs ds : List LM.Color) : List (Fin 2 × Fin 2) :=
  cs.flatMap fun c => (ds.filter fun d => decide (c = .m ∨ d = .m)).map fun d =>
    ((if d = .m then 0 else 1 : Fin 2), (if c = .m then 1 else 0 : Fin 2))


section PrHomObligations


private theorem mem_prSupport {x y : LM} (p : Fin x.n × Fin y.n) :
    p ∈ BM.prSupport x y ↔ x.col p.1 = .m ∨ y.col p.2 = .m := by
  simp only [BM.prSupport, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact h
  · intro h; exact ⟨_, _, h, rfl⟩

private theorem nodup_prSupport (x y : LM) : (BM.prSupport x y).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => ((List.nodup_finRange _).filter _).map
    (fun _ _ h => (Prod.mk.inj h).2), ((List.nodup_finRange _).pairwise_of_forall_ne ?_)⟩
  intro i _ i' _ hne p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, -, rfl⟩ := hp
  obtain ⟨_, -, h⟩ := hp'
  exact hne (Prod.mk.inj h).1.symm

private theorem prIndex_eq_some {x y : LM} (p : Fin x.n × Fin y.n) (k : Fin (BM.pr x y).n) :
    prIndex x y p = some k ↔ prPoint k = p := by
  refine List.finIdxOf?_eq_some_iff.trans ?_
  refine ⟨fun h => h.1, fun h => ⟨h, fun j hj hp => ?_⟩⟩
  have := (nodup_prSupport x y).getElem_inj_iff.1 (hp.trans h.symm)
  exact absurd this (Nat.ne_of_lt hj)

private theorem prIndex_eq_none {x y : LM} (p : Fin x.n × Fin y.n) :
    prIndex x y p = none ↔ ¬ (x.col p.1 = .m ∨ y.col p.2 = .m) :=
  List.finIdxOf?_eq_none_iff.trans (not_congr (mem_prSupport p))

private theorem prIndex_prPoint {x y : LM} (k : Fin (BM.pr x y).n) :
    prIndex x y (prPoint k) = some k :=
  (prIndex_eq_some _ _).2 rfl

private theorem prPoint_mem {x y : LM} (k : Fin (BM.pr x y).n) :
    x.col (prPoint k).1 = .m ∨ y.col (prPoint k).2 = .m :=
  (mem_prSupport _).1 (List.get_mem _ _)

private theorem mem_prFibre {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') (k : Fin (BM.pr x y).n)
    (k' : Fin (BM.pr x' y').n) :
    k ∈ prFibre f g k' ↔ prFun f g k = some k' := by
  unfold prFibre
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, j⟩, hp, hk⟩
    rw [List.mem_product, List.mem_reverse, Ass.Hom.mem_fibre, Ass.Hom.mem_fibre] at hp
    rw [prIndex_eq_some] at hk
    unfold prFun
    rw [hk]
    simp only [hp.1, hp.2, Option.bind_some, Prod.mk.eta, prIndex_prPoint]
  · intro h
    unfold prFun at h
    simp only [Option.bind_eq_some_iff, prIndex_eq_some] at h
    obtain ⟨i', h1, j', h2, h3⟩ := h
    exact ⟨prPoint k, List.mem_product.2 ⟨(f.toAss.mem_fibre _ _).2 (h1.trans (by rw [h3])),
      List.mem_reverse.2 ((g.toAss.mem_fibre _ _).2 (h2.trans (by rw [h3])))⟩, prIndex_prPoint k⟩

private theorem map_filterMap_prIndex {β : Type} {x y : LM} (l : List (Fin x.n × Fin y.n))
    (F : Fin x.n × Fin y.n → β) :
    (l.filterMap (prIndex x y)).map (fun k => F (prPoint k)) =
      (l.filter fun p => decide (x.col p.1 = .m ∨ y.col p.2 = .m)).map F := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases h : prIndex x y p with
    | none =>
      rw [if_neg (by simp only [decide_eq_true_eq]; exact (prIndex_eq_none p).1 h)]
      exact ih
    | some k =>
      have hp := (prIndex_eq_some p k).1 h
      rw [if_pos (by rw [← hp]; exact decide_eq_true (prPoint_mem k)), List.map_cons,
        List.map_cons, hp, ih]

private theorem map_prFibre {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') (k' : Fin (BM.pr x' y').n) :
    (prFibre f g k').map (fun i => ((BM.pr x y).lo i, (BM.pr x y).hi i)) =
      prWord ((f.toAss.fibre (prPoint k').1).map x.col)
        ((g.toAss.fibre (prPoint k').2).reverse.map y.col) := by
  refine (map_filterMap_prIndex _ fun p : Fin x.n × Fin y.n =>
    ((if y.col p.2 = .m then 0 else 1 : Fin 2),
      (if x.col p.1 = .m then 1 else 0 : Fin 2))).trans ?_
  generalize f.toAss.fibre (prPoint k').1 = A
  generalize (g.toAss.fibre (prPoint k').2).reverse = B
  change List.map _ (List.filter _ (A.flatMap fun a => B.map (Prod.mk a))) = _
  simp only [prWord, List.filter_flatMap, List.map_flatMap, List.flatMap_map,
    List.filter_map, List.map_map, Function.comp_def]


private theorem chain_append (a : Fin 2) (l₁ l₂ : List (Fin 2 × Fin 2)) :
    BM.chain a (l₁ ++ l₂) = (BM.chain a l₁).bind fun b => BM.chain b l₂ := by
  unfold BM.chain
  rw [List.foldlM_append]
  rfl


private theorem chain_replicate (a : Fin 2) (p : ℕ) :
    BM.chain a (List.replicate p (a, a)) = some a := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, ← List.singleton_append, chain_append]
    have h1 : BM.chain a [(a, a)] = some a := by
      simp only [BM.chain, List.foldlM_cons, List.foldlM_nil, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    rw [h1, Option.bind_some, ih]

private theorem chain_prWord (p q : ℕ) (Y Z : LM.Color) (hYZ : Y = .m ∨ Z = .m) :
    BM.chain (if Z = .m then 0 else 1)
        (prWord (List.replicate p LM.Color.a ++ if Y = .m then [LM.Color.m] else [])
          (List.replicate q LM.Color.a ++ if Z = .m then [LM.Color.m] else []).reverse) =
      some (if Y = .m then 1 else 0) := by
  cases Y <;> cases Z
  · simp only [reduceCtorEq, or_self] at hYZ
  all_goals
    simp only [prWord, reduceCtorEq, ↓reduceIte, List.append_nil, List.reverse_append,
      List.reverse_replicate, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.flatMap_append, List.flatMap_replicate, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.filter_replicate, List.filter_cons, decide_true, decide_false,
      or_true, or_false, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, List.filter_nil, Bool.false_eq_true]
  all_goals
    simp only [List.flatten_replicate_singleton, List.flatten_replicate_nil, List.nil_append,
      chain_append, chain_replicate, Option.bind_some]
  exact chain_replicate 1 q

private theorem prFibre_chain {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y')
    (k' : Fin (BM.pr x' y').n) :
    BM.chain ((BM.pr x' y').lo k')
        ((prFibre f g k').map fun i => ((BM.pr x y).lo i, (BM.pr x y).hi i)) =
      some ((BM.pr x' y').hi k') := by
  rw [map_prFibre]
  obtain ⟨p, hp⟩ := f.colouring (prPoint k').1
  obtain ⟨q, hq⟩ := g.colouring (prPoint k').2
  rw [List.map_reverse, hp, hq]
  exact chain_prWord p q _ _ (prPoint_mem k')

end PrHomObligations

/-- The morphism `Pr(f, g)` in `Assoc^⊗`. -/
def prAss {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') :
    Ass.Hom (BM.pr x y).n (BM.pr x' y').n :=
  ⟨FinPointed.ofPartial (prFun f g), prFibre f g,
    fun _ => ((f.toAss.nodup _).product (List.nodup_reverse.2 (g.toAss.nodup _))).filterMap
      fun _ _ _ h h' => ((prIndex_eq_some _ _).1 h).symm.trans ((prIndex_eq_some _ _).1 h'),
    fun k k' => mem_prFibre f g k k'⟩

/-- The morphism `Pr(f, g)` of `BM^⊗`. -/
def prHom {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') : BM.pr x y ⟶ BM.pr x' y' :=
  ⟨prAss f g, prFibre_chain f g⟩

end BM


section PrFunctorObligations


private theorem Ass.Hom.toFun_comp {m n r : ℕ} (f : Ass.Hom m n) (g : Ass.Hom n r) (i : Fin m) :
    Ass.Hom.toFun (@CategoryStruct.comp Assoc _ m n r f g) i = (f.toFun i).bind g.toFun := by
  change g.toFinPointed.hom.toFun (f.toFun i) = (f.toFun i).bind g.toFun
  cases f.toFun i with
  | none => exact g.toFinPointed.hom.map_point
  | some j => rfl

private theorem LM.IsColouring.col_eq_a {I : Type} {X : I → LM.Color} {Y : LM.Color} {l : List I}
    (h : LM.IsColouring X Y l) :
    (∀ i ∈ l.dropLast, X i = .a) ∧ (Y = .a → ∀ i ∈ l, X i = .a) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun i hi => ?_, fun hY i hi => ?_⟩
  · have hm : X i ∈ (l.map X).dropLast := by
      rw [← List.map_dropLast]; exact List.mem_map_of_mem hi
    rw [hk] at hm
    split_ifs at hm
    · rw [List.dropLast_concat] at hm; exact List.eq_of_mem_replicate hm
    · rw [List.append_nil] at hm; exact List.eq_of_mem_replicate (List.dropLast_subset _ hm)
  · have hm : X i ∈ l.map X := List.mem_map_of_mem hi
    rw [hk, hY] at hm
    simp only [reduceCtorEq, ↓reduceIte, List.append_nil] at hm
    exact List.eq_of_mem_replicate hm

private theorem LM.Hom.col_eq_m_of_toFun {x x' : LM} (f : x ⟶ x') {i : Fin x.n} {i' : Fin x'.n}
    (h : f.toAss.toFun i = some i') (hi : x.col i = .m) : x'.col i' = .m := by
  by_contra hc
  have := (LM.IsColouring.col_eq_a (f.colouring i')).2
    (by cases hh : x'.col i' with | a => rfl | m => exact absurd hh hc)
    i ((f.toAss.mem_fibre i i').2 h)
  rw [hi] at this
  exact LM.Color.noConfusion this


private theorem LM.Hom.toFun_id {x : LM} (i : Fin x.n) : (𝟙 x : x ⟶ x).toAss.toFun i = some i := rfl


private theorem LM.Hom.toFun_comp {x x' x'' : LM} (f : x ⟶ x') (f' : x' ⟶ x'') (i : Fin x.n) :
    (f ≫ f').toAss.toFun i = (f.toAss.toFun i).bind f'.toAss.toFun :=
  Ass.Hom.toFun_comp _ _ _

namespace BM


private theorem flatMap_comm_of_corner {α β γ : Type} (A : List α) (B : List β) (M : α → β → List γ)
    (h : ∀ i ∈ A.dropLast, ∀ j ∈ B.tail, M i j = []) :
    A.flatMap (fun i => B.flatMap (M i)) = B.flatMap (fun j => A.flatMap (M · j)) := by
  cases B with
  | nil => simp only [List.flatMap_nil, List.flatMap_eq_nil_iff, implies_true]
  | cons b B₂ =>
    induction A using List.reverseRecOn with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.nil_eq,
        List.flatMap_eq_nil_iff, implies_true]
    | append_singleton A₁ y _ =>
      simp only [List.dropLast_concat, List.tail_cons] at h
      have h1 : ∀ i ∈ A₁, B₂.flatMap (M i) = [] := fun i hi =>
        List.flatMap_eq_nil_iff.2 fun j hj => h i hi j hj
      have h2 : ∀ j ∈ B₂, A₁.flatMap (M · j) = [] := fun j hj =>
        List.flatMap_eq_nil_iff.2 fun i hi => h i hi j hj
      have e1 : A₁.flatMap (fun i => M i b ++ B₂.flatMap (M i)) =
          A₁.flatMap (fun i => M i b) :=
        List.flatMap_congr fun i hi => by rw [h1 i hi, List.append_nil]
      have e2 : B₂.flatMap (fun j => A₁.flatMap (fun x => M x j) ++ M y j) =
          B₂.flatMap (M y) :=
        List.flatMap_congr fun j hj => by rw [h2 j hj, List.nil_append]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e1, e2, List.append_assoc]

private theorem filterMap_product {α β γ : Type} (A : List α) (B : List β) (h : α × β → Option γ) :
    (A ×ˢ B).filterMap h = A.flatMap fun i => B.flatMap fun j => (h (i, j)).toList := by
  change (A.flatMap fun a => B.map (Prod.mk a)).filterMap h = _
  rw [List.filterMap_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [List.map_cons, List.filterMap_cons, List.flatMap_cons, ih]
    cases h (i, b) <;> rfl

private theorem prAss_id (x y : LM) : prAss (𝟙 x) (𝟙 y) = 𝟙 (show Assoc from (BM.pr x y).n) := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun k' => ?_)
  · cases o with
    | none => rfl
    | some k =>
      change prFun (𝟙 x) (𝟙 y) k = some k
      simp only [prFun, LM.Hom.toFun_id, Option.bind_some, Prod.mk.eta, prIndex_prPoint]
  · change List.filterMap (prIndex x y) [((prPoint k').1, (prPoint k').2)] = [k']
    rw [Prod.mk.eta, List.filterMap_cons, prIndex_prPoint]
    rfl

private theorem prAss_comp {x x' x'' y y' y'' : LM} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') :
    prAss (f ≫ f') (g ≫ g') =
      @CategoryStruct.comp Assoc _ (BM.pr x y).n (BM.pr x' y').n (BM.pr x'' y'').n
        (prAss f g) (prAss f' g') := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
    (funext fun k'' => ?_)
  · cases o with
    | none => rfl
    | some k =>
      change prFun (f ≫ f') (g ≫ g') k = Ass.Hom.toFun
        (@CategoryStruct.comp Assoc _ _ _ (BM.pr x'' y'').n (prAss f g) (prAss f' g')) k
      rw [Ass.Hom.toFun_comp]
      change _ = (prFun f g k).bind (prFun f' g')
      unfold prFun
      rw [LM.Hom.toFun_comp, LM.Hom.toFun_comp]
      cases hf : f.toAss.toFun (prPoint k).1 with
      | none => rfl
      | some i' =>
        cases hg : g.toAss.toFun (prPoint k).2 with
        | none => simp only [Option.bind_some, Option.bind_none, Option.bind_fun_none]
        | some j' =>
          have hmem : x'.col i' = .m ∨ y'.col j' = .m := (prPoint_mem k).imp
            (LM.Hom.col_eq_m_of_toFun f hf) (LM.Hom.col_eq_m_of_toFun g hg)
          cases hk : prIndex x' y' (i', j') with
          | none => exact absurd hmem ((prIndex_eq_none _).1 hk)
          | some k' =>
            have hpt := (prIndex_eq_some _ _).1 hk
            simp only [Option.bind_some, hk, hpt]
  · change prFibre (f ≫ f') (g ≫ g') k'' = (prFibre f' g' k'').flatMap (prFibre f g)
    unfold prFibre
    change (((f'.toAss.fibre (prPoint k'').1).flatMap f.toAss.fibre) ×ˢ
        ((g'.toAss.fibre (prPoint k'').2).flatMap g.toAss.fibre).reverse).filterMap
          (prIndex x y) = _
    rw [List.reverse_flatMap, filterMap_product, filterMap_product]
    simp only [List.flatMap_assoc, Function.comp_def]
    refine List.flatMap_congr fun i' _ => ?_
    rw [List.flatMap_congr (g := fun j' => (f.toAss.fibre i').flatMap fun i =>
      (g.toAss.fibre j').reverse.flatMap fun j => (prIndex x y (i, j)).toList) fun j' _ => ?_]
    · refine flatMap_comm_of_corner _ _ _ fun i hi j' hj' => List.flatMap_eq_nil_iff.2
        fun j hj => ?_
      rw [List.tail_reverse, List.mem_reverse] at hj'
      have hyj' := (LM.IsColouring.col_eq_a (g'.colouring (prPoint k'').2)).1 j' hj'
      have hyj := (LM.IsColouring.col_eq_a (g.colouring j')).2 hyj' j (List.mem_reverse.1 hj)
      have hxi := (LM.IsColouring.col_eq_a (f.colouring i')).1 i hi
      rw [(prIndex_eq_none (i, j)).2 (by rw [hxi, hyj]; decide)]
      rfl
    · cases hk : prIndex x' y' (i', j') with
      | none =>
        have hc := (prIndex_eq_none _).1 hk
        have hx : x'.col i' = .a := by
          cases h : x'.col i' with | a => rfl | m => exact absurd (Or.inl h) hc
        have hy : y'.col j' = .a := by
          cases h : y'.col j' with | a => rfl | m => exact absurd (Or.inr h) hc
        refine (List.flatMap_eq_nil_iff.2 fun i hi => List.flatMap_eq_nil_iff.2
          fun j hj => ?_).symm
        have hxi := (LM.IsColouring.col_eq_a (f.colouring i')).2 hx i hi
        have hyj := (LM.IsColouring.col_eq_a (g.colouring j')).2 hy j (List.mem_reverse.1 hj)
        rw [(prIndex_eq_none (i, j)).2 (by rw [hxi, hyj]; decide)]
        rfl
      | some k' =>
        have hpt := (prIndex_eq_some _ _).1 hk
        change (List.flatMap _ [k']) = _
        rw [List.flatMap_singleton, hpt, filterMap_product]

end BM

end PrFunctorObligations

namespace BM

/-- The functor `Pr` from pairs of objects of `LM^⊗` to `BM^⊗`. -/
def prFunctor : LM × LM ⥤ BM where
  obj p := BM.pr p.1 p.2
  map fg := prHom fg.1 fg.2
  map_id p := BM.Hom.ext (prAss_id p.1 p.2)
  map_comp fg fg' := BM.Hom.ext (prAss_comp fg.1 fg'.1 fg.2 fg'.2)

end BM

/-- The isomorphism `RM^⊗ → LM^⊗` that keeps the objects and the maps of pointed finite sets and
reads the linear order of every fibre backwards: a fibre of `RM^⊗`, coloured `m, a, …, a` with the
module element first, becomes a fibre of `LM^⊗`, coloured `a, …, a, m` with the module element
last. -/
def RM.reverse : RM ⥤ LM where
  obj := RM.toLM
  map f := ⟨Ass.reverse.map f.toAss, fun j => by
    obtain ⟨g, hg⟩ := f.reverse_mem
    exact hg ▸ g.coloring j⟩
  map_id x := LM.Hom.ext (Ass.reverse.map_id (show Assoc from x.n))
  map_comp f g := LM.Hom.ext (Ass.reverse.map_comp f.toAss g.toAss)

/-- The functor `LCut : Δᵒᵖ → LM^⊗` of left cuts, with its natural transformation `γ` to the functor
of cuts. -/
structure LM.CutApproximation where
  /-- The functor `LCut`. -/
  lcut : SimplexCategoryᵒᵖ ⥤ LM
  /-- At `[n]` it has `n` points of colour `a`, followed by one of colour `m`. -/
  lcut_obj (a : SimplexCategoryᵒᵖ) : lcut.obj a = LM.tuple a.unop.len
  /-- A morphism of `Δ` acts on the cuts. -/
  lcut_map {a b : SimplexCategoryᵒᵖ} (α : a ⟶ b) (k : Fin (lcut.obj a).n) :
    ((LM.Hom.toAss (lcut.map α)).toFinPointed.hom.toFun (some k)).map Fin.val =
      if SimplexCategory.cutThreshold α.unop.toOrderHom (k.val + 1) = 0 then none
      else some (SimplexCategory.cutThreshold α.unop.toOrderHom (k.val + 1) - 1)
  /-- The fibres have their natural order. -/
  lcut_sorted {a b : SimplexCategoryᵒᵖ} (α : a ⟶ b) (j : Fin (lcut.obj b).n) :
    ((LM.Hom.toAss (lcut.map α)).fibre j).Pairwise (· < ·)
  /-- The natural transformation to the functor of cuts `Δᵒᵖ → Assoc^⊗`. -/
  γ : lcut ⟶ SimplexCategory.cutFunctor ⋙ Ass.toLM
  /-- It forgets the last point, of colour `m`. -/
  γ_app (a : SimplexCategoryᵒᵖ) (k : Fin (lcut.obj a).n) :
    ((LM.Hom.toAss (γ.app a)).toFinPointed.hom.toFun (some k)).map Fin.val =
      if k.val = a.unop.len then none else some k.val

/-- The mapping cylinder of a functor `r : A ⥤ B`: it consists of `A`, of `B` and of the morphisms
`b ⟶ r a` of `B` as morphisms from `b` to `a`. -/
abbrev Functor.mappingCylinder {A B : Type u} [Category.{v} A] [Category.{v} B] (r : A ⥤ B) :
    Type u :=
  (Grothendieck (ComposableArrows.mk₁ (r.op.toCatHom : Cat.of Aᵒᵖ ⟶ Cat.of Bᵒᵖ)))ᵒᵖ

namespace Functor.mappingCylinder

variable {A B : Type u} [Category.{v} A] [Category.{v} B] (r : A ⥤ B)

/-- The inclusion of `A`. -/
def ι₁ : A ⥤ r.mappingCylinder :=
  (Grothendieck.ι (ComposableArrows.mk₁ (r.op.toCatHom : Cat.of Aᵒᵖ ⟶ Cat.of Bᵒᵖ)) 0 :
    Aᵒᵖ ⥤ _).rightOp

/-- The inclusion of `B`. -/
def ι₂ : B ⥤ r.mappingCylinder :=
  (Grothendieck.ι (ComposableArrows.mk₁ (r.op.toCatHom : Cat.of Aᵒᵖ ⟶ Cat.of Bᵒᵖ)) 1 :
    Bᵒᵖ ⥤ _).rightOp

/-- The two parts of the retraction: the functor `r` and the identity of `B`. -/
def retractionFib (c : Fin 2) :
    (ComposableArrows.mk₁ (r.op.toCatHom : Cat.of Aᵒᵖ ⟶ Cat.of Bᵒᵖ)).obj c ⥤ Bᵒᵖ :=
  match c with
  | ⟨0, _⟩ => r.op
  | ⟨1, _⟩ => 𝟭 Bᵒᵖ


section RetractionObligations


private theorem retractionFib_eq {c c' : Fin 2} (f : c ⟶ c') : retractionFib r c =
    ((ComposableArrows.mk₁ (r.op.toCatHom : Cat.of Aᵒᵖ ⟶ Cat.of Bᵒᵖ)).map f).toFunctor ⋙
      retractionFib r c' :=
  match c, c', f with
  | ⟨0, _⟩, ⟨0, _⟩, f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [Functor.map_id]; rfl
  | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨0, _⟩, f => absurd (Fin.le_def.1 (leOfHom f)) (Nat.not_succ_le_zero 0)
  | ⟨1, _⟩, ⟨1, _⟩, f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [Functor.map_id]; rfl

end RetractionObligations

/-- The retraction of the mapping cylinder to `B`. -/
def retraction : r.mappingCylinder ⥤ B :=
  (Grothendieck.functorFrom (retractionFib r) (fun f => eqToHom (retractionFib_eq r f))
    (fun _ => rfl) (fun _ _ _ _ _ => by
      ext
      simp only [Nat.reduceAdd, Functor.comp_obj, eqToHom_app, NatTrans.comp_app,
        Functor.whiskerLeft_app, eqToHom_trans])).leftOp

end Functor.mappingCylinder

/-- The mapping cylinder of the functor `Δᵒᵖ × [1] ⥤ LM^⊗` that `γ` is. -/
abbrev LM.CutApproximation.cylinder (A : LM.CutApproximation) : Type :=
  (Functor.uncurry.obj (ComposableArrows.mk₁ A.γ).flip).mappingCylinder

/-- Its retraction to `LM^⊗`. -/
abbrev LM.CutApproximation.cylinderRetraction (A : LM.CutApproximation) : A.cylinder ⥤ LM :=
  Functor.mappingCylinder.retraction _

end CategoryTheory

namespace SSet

/-- The bimodule ∞-operad, the nerve of `BM^⊗`. -/
abbrev bmNerve : SSet.{u} := uliftFunctor.obj (nerve BM)

/-- Its projection to the finite pointed sets. -/
def bmProj : bmNerve.{u} ⟶ finPointedNerve.{u} := uliftFunctor.map (nerveMap BM.toAss) ≫ assProj

/-- The vertex of the nerve of `RM^⊗` at an object of `RM^⊗`. -/
abbrev rmVertex (x : RM) : rmNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)

/-- The product functor `Pr : LM^⊗ × RM^⊗ → BM^⊗`, on nerves: a simplex is a pair of chains `s`
of `LM^⊗` and `t` of `RM^⊗`, and its image is the chain `i ↦ Pr(s i, t i)` of `BM^⊗`.

On objects, `Pr((⟨m⟩, S), (⟨n⟩, T)) = (X_∗, c₋, c₊)` is `BM.pr`: `X` is the set of the pairs
`(i, j)` with `i ∈ S` or `j ∈ T`, in lexicographic order, `c₋(i, j) = 0` exactly when `j ∈ T` and
`c₊(i, j) = 1` exactly when `i ∈ S`. On morphisms, `Pr(α, β)` sends `(i, j)` to `(α(i), β(j))`,
or to the base point when `α(i)` or `β(j)` is the base point; its fibre over `(i', j')` consists
of the pairs of `X` in `α⁻¹{i'} × β⁻¹{j'}`, ordered lexicographically by the orders that `α` and
`β` give to their fibres. In a fibre of `α` the element of `S` comes last and in a fibre of `β`
the element of `T` comes first, so the pairs `(i, j)` with `j ∈ T` precede the pairs with `i ∈ S`
and the two kinds meet in one pair. The functor is written through the isomorphism `RM.reverse`
and the functor `BM.prFunctor` on `LM^⊗ × LM^⊗`, which reads the fibres of its second argument
backwards.

See more: lurie-ha p.540
See more: lurie-ha p.541
See more: lurie-ha p.540 -/
def prNerveMap : lmNerve.{u} ⊗ rmNerve.{u} ⟶ bmNerve.{u} where
  app k := TypeCat.ofHom fun s : (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}).obj k =>
    ULift.up (s.1.down.prod' (s.2.down ⋙ RM.reverse) ⋙ BM.prFunctor)
  naturality _ _ _ := by ext; rfl

/-- The vertex of the nerve of `LM^⊗` at the module colour `m = (⟨1⟩, {1})`. -/
abbrev lmModuleVertex : lmNerve.{u} _⦋0⦌ := lmVertex (LM.ofColor .m)

/-- The map `RM^⊗ ≅ {m} × RM^⊗ ⊆ LM^⊗ × RM^⊗ → BM^⊗`, `X ↦ Pr(m, X)`, by which `RM^⊗` is a
simplicial set over `BM^⊗`. -/
abbrev prModuleSlice : rmNerve.{u} ⟶ bmNerve.{u} :=
  lift (const lmModuleVertex) (𝟙 _) ≫ prNerveMap

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- The simplicial set `P` over `RM^⊗` attached to a map `q : C^⊗ → BM^⊗`: maps `K → P` over
`RM^⊗` correspond to maps `LM^⊗ × K → C^⊗` over `BM^⊗`, where `LM^⊗ × K` lies over `BM^⊗`
through `Pr`. It is the fibre product of the function complex `Fun(LM^⊗, C^⊗)` with `RM^⊗` over
`Fun(LM^⊗, BM^⊗)`; its map to `RM^⊗` is the second projection. -/
abbrev leftModuleFamily : SSet.{u} := pullback ((ihom lmNerve.{u}).map q) (curry prNerveMap)

/-- `LMod(C_m)^⊗` for a map `q : C^⊗ → BM^⊗`: the full simplicial subset of `leftModuleFamily q`
on the vertices `(X, F)`, where `X` is a vertex of `RM^⊗` and `F : LM^⊗ → C^⊗` lies over
`Pr(-, X)`, such that `F` sends inert morphisms of `LM^⊗` to inert morphisms of `C^⊗`. The source
takes `q` to be a fibration of `∞`-operads; the definition is stated for every map `q`, an edge of
`C^⊗` being inert when its image in `N(Fin_∗)` is inert and it is coCartesian over `N(Fin_∗)`.

See more: lurie-ha p.541
See more: lurie-ha p.541 -/
def relativeLeftModuleOperad : (leftModuleFamily q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e : lmNerve.{u} _⦋1⦌, IsInertOver lmProj e →
    IsInertOver (q ≫ bmProj)
      ((mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _ v)).app _ e)

/-- The structure map `LMod(C_m)^⊗ → RM^⊗`, `(X, F) ↦ X`: the restriction of the map
`P → RM^⊗`.

See more: lurie-ha p.541
See more: lurie-ha p.541 -/
def relativeLeftModuleOperad.proj : (relativeLeftModuleOperad q : SSet.{u}) ⟶ rmNerve.{u} :=
  (relativeLeftModuleOperad q).ι ≫ pullback.snd _ _

/-- The forgetful functor `θ : LMod(C_m)^⊗ → C^⊗ ×_{BM^⊗} RM^⊗`, `(X, F) ↦ (F(m), X)`: the map
`F : LM^⊗ → C^⊗` is evaluated at the module colour `m`, and `RM^⊗` lies over `BM^⊗` by
`X ↦ Pr(m, X)`.

See more: lurie-ha p.542
See more: lurie-ha p.542 -/
def relativeLeftModuleOperad.forget :
    (relativeLeftModuleOperad q : SSet.{u}) ⟶ pullback q prModuleSlice :=
  pullback.lift ((relativeLeftModuleOperad q).ι ≫ pullback.fst _ _ ≫
      lift (const lmModuleVertex) (𝟙 _) ≫ (ihom.ev lmNerve.{u}).app C)
    (relativeLeftModuleOperad.proj q) (by
      have h : lift (const lmModuleVertex) (curry prNerveMap) ≫
          (ihom.ev lmNerve.{u}).app bmNerve.{u} = prModuleSlice := by
        rw [← Category.id_comp (curry prNerveMap), ← lift_whiskerLeft, Category.assoc,
          whiskerLeft_curry_ihom_ev_app]
      simp only [relativeLeftModuleOperad.proj, Category.assoc, ← ihom.ev_naturality]
      rw [← Category.assoc (lift _ _), lift_whiskerLeft, Category.id_comp,
        ← Category.assoc (pullback.fst _ _), comp_lift, comp_const, pullback.condition, ← h,
        ← Category.assoc (pullback.snd _ _), comp_lift, comp_const])

/-- The forgetful functor `θ` is a map over `RM^⊗`: followed by the projection of
`C^⊗ ×_{BM^⊗} RM^⊗` to `RM^⊗` it is the structure map of `LMod(C_m)^⊗`. -/
theorem relativeLeftModuleOperad.forget_snd :
    relativeLeftModuleOperad.forget q ≫ pullback.snd _ _ = relativeLeftModuleOperad.proj q :=
  pullback.lift_snd _ _ _

end SSet

/-- The group `O(k) × O(d)`. -/
abbrev Matrix.flagOrthogonalGroup (k d : ℕ) : Type :=
  Matrix.orthogonalGroup (Fin k) ℝ × Matrix.orthogonalGroup (Fin d) ℝ
