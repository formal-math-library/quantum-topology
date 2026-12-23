import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Widening.multimorphism
import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Lemmas.AdditionalLemmas.LoopFamilies
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.LMInert
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityTwo.ReflectsVertices
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Tests for the category of operators `LM^⊗`

The colours `LM.Color`, the objects `LM` (pairs `(⟨n⟩, S)`) and the morphisms `LM.Hom`
(morphisms of `Assoc^⊗` subject to two conditions on the subsets `S`) are tested against the
description of `LM^⊗` in Lurie, *Higher Algebra*, Notation 4.2.1.6; the colored operad
`LM.operad` and its forgetful map `LM.Mul.toAssoc` against Definition 4.2.1.1 and Remarks 4.2.1.3
and 4.2.1.5 there. The section after these tests the forgetful map `SSet.lmToAss` of the nerves
`N(LM^⊗) → N(Assoc^⊗)` on vertices and edges.

The last section tests `SSet.IsFibrationOfOperads` (Lurie, *Higher Algebra*, Definition 2.1.2.10):
it is a map of ∞-operads that is a categorical fibration; identities and composites are
fibrations; over the commutative ∞-operad nothing but the fibration condition is asked. The
inclusions `Triv^⊗ → N(Fin∗)` and `Triv^⊗ → E₀^⊗` and the left module `ℤ` over the monoid `ℤ`,
over `LM^⊗`, are fibrations of ∞-operads. Three near misses fail one condition each: a map from
the empty simplicial set (the source is no ∞-operad), the inclusion of an ∞-operad `O` into
`O × J` for the contractible groupoid `J` on two objects (a map of ∞-operads and an inner
fibration, but no categorical fibration), and the inclusion of `Triv^⊗` into a larger nerve in
which the inert map `⟨1⟩ → ⟨0⟩` is not coCartesian (a categorical fibration that does not preserve
inert morphisms).

The section after that tests `SSet.leftModuleObjectsOver`, the simplicial set `LMod_A(M)` of left
modules over an algebra `A` (Lurie, *Higher Algebra*, Definition 4.2.1.13): its objects are the
left module objects, that is the sections of `q` carrying inert edges to inert edges, whose
restriction along `Assoc^⊗ ⟶ LM^⊗` is `A`. Examples: the identity of `LM^⊗`, and the monoid `ℤ`
acting on itself by addition, where every integer is a left module over the one algebra `0`,
different integers are different modules, and no module has the label `1` at the algebra place;
the one-object monoidal category `Bℤ` acting on itself, with an algebra for each integer `m`
whose module acts by the translation by `m`, is a module over no other of these algebras, and has
an edge of `LMod_m` from it to itself for every translation.
Two further tests concern weak enrichments: the total space has a vertex, and the comparisons of the
module part with `M` and of the algebra part with `C` match isomorphism classes of objects.

The next section tests `SSet.MorphismObject`, `SSet.ExponentialObject`, `SSet.IsEnriched` and
`SSet.IsCotensored` (Lurie, *Higher Algebra*, Definition 4.2.1.28). The monoid `ℤ` acting on itself
by addition is enriched and cotensored: the morphism object of `a` and `b` and the exponential
object of `b` by `a` are both `b - a`. The monoid `ℕ` acting on itself is pseudo-enriched, but
neither enriched nor cotensored. In a product with `K(ℤ/2, 2)` the mapping spaces have a loop that
composition with an evaluation misses, so neither kind of object exists there.

The section at the end tests `SSet.ExponentialFunctor` and `SSet.MorphismObjectFunctor` (Lurie,
*Higher Algebra*, Remark 4.2.1.31). If the group `ℤ`, as a monoidal category with one object, acts
on itself, then every exponential functor carries the arrow `t` of the algebra part to the arrow
`t`, and every morphism object functor carries the arrow `t` of the module part to the arrow `t`: a
functor that has the right values but is constant is neither.
-/

namespace CategoryTheory.LMTests

/-! ### Plumbing: values that hold by unfolding the definitions -/

/-- The two colours `a` and `m` are different. -/
theorem color_a_ne_m : LM.Color.a ≠ LM.Color.m := by decide

/-- The forgetful functor to `Assoc^⊗` sends `(⟨n⟩, S)` to `⟨n⟩`. -/
theorem toAss_obj (x : LM) : LM.toAss.obj x = x.n :=
  rfl

/-- The identity of `(⟨n⟩, S)` has the one-point fibres of the identity of `⟨n⟩`. -/
theorem id_fibre (x : LM) (j : Fin x.n) : (LM.Hom.toAss (𝟙 x)).fibre j = [j] :=
  rfl

/-- The action `a ⊗ ⋯ ⊗ a ⊗ m → m` multiplies in the order `1 < 2 < ⋯ < n + 1`. -/
theorem act_fibre (n : ℕ) :
    (LM.act n).toAss.fibre (0 : Fin 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] :=
  rfl

/-- The forgetful map sends identity operations to the one-point ordering, the identity of
`Assoc`. -/
theorem toAssoc_id (X : LM.Color) : (LM.Mul.toAssoc (LM.operad.str.id X)).1 = [PUnit.unit] :=
  rfl

/-- The identity operation of a colour is the ordering of its one input. -/
theorem operad_id_val (X : LM.Color) : (LM.operad.str.id X).1 = [PUnit.unit] :=
  rfl

/-! ### The colours -/

/-- Every colour is `a` or `m`. -/
theorem color_eq_a_or_eq_m (c : LM.Color) : c = .a ∨ c = .m := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- There are exactly two colours. -/
theorem card_color : Nat.card LM.Color = 2 :=
  Nat.card_eq_two_iff.2 ⟨.a, .m, color_a_ne_m, Set.eq_univ_of_forall fun c => by
    rcases color_eq_a_or_eq_m c with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl⟩

/-! ### The objects -/

/-- The subset `S ⊆ ⟨n⟩°` of an object `(⟨n⟩, S)`: the places coloured `m`. -/
def moduleSet (x : LM) : Set (Fin x.n) := {i | x.col i = .m}

/-- The pair `(⟨n⟩, S)` that an object stands for. -/
def toPair (x : LM) : Σ n : ℕ, Set (Fin n) := ⟨x.n, moduleSet x⟩

/-- The objects of `LM^⊗` are exactly the pairs `(⟨n⟩, S)` with `n ≥ 0` and `S ⊆ ⟨n⟩°`: every
pair comes from one and only one object. -/
theorem bijective_toPair : Function.Bijective toPair := by
  constructor
  · rintro ⟨n, c⟩ ⟨n', c'⟩ h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    have hS : {i | c i = LM.Color.m} = {i | c' i = LM.Color.m} := eq_of_heq h'
    congr 1
    funext i
    have hi : c i = LM.Color.m ↔ c' i = LM.Color.m := Set.ext_iff.1 hS i
    rcases color_eq_a_or_eq_m (c i) with h₁ | h₁ <;> rcases color_eq_a_or_eq_m (c' i) with h₂ | h₂
    · rw [h₁, h₂]
    · exact absurd (h₁.symm.trans (hi.2 h₂)) color_a_ne_m
    · exact absurd (h₂.symm.trans (hi.1 h₁)) color_a_ne_m
    · rw [h₁, h₂]
  · rintro ⟨n, S⟩
    classical
    refine ⟨⟨n, fun i => if i ∈ S then .m else .a⟩, ?_⟩
    refine congrArg (Sigma.mk n) (Set.ext fun i => ?_)
    change (if i ∈ S then LM.Color.m else LM.Color.a) = LM.Color.m ↔ i ∈ S
    by_cases h : i ∈ S
    · simp only [h, if_true]
    · simp only [h, if_false, color_a_ne_m]

/-- The colour `a` is the object `(⟨1⟩, ∅)`. -/
theorem toPair_ofColor_a : toPair (LM.ofColor .a) = ⟨1, ∅⟩ :=
  congrArg (Sigma.mk 1) (Set.eq_empty_of_forall_notMem fun _ h => color_a_ne_m h)

/-- The colour `m` is the object `(⟨1⟩, ⟨1⟩°) = (⟨1⟩, {1})`. -/
theorem toPair_ofColor_m : toPair (LM.ofColor .m) = ⟨1, Set.univ⟩ :=
  congrArg (Sigma.mk 1) (Set.eq_univ_of_forall fun _ => rfl)

/-- The object `LM.tuple n` is `(⟨n + 1⟩, {n + 1})`: `n` algebra places followed by one module
place. -/
theorem toPair_tuple (n : ℕ) : toPair (LM.tuple n) = ⟨n + 1, {Fin.last n}⟩ := by
  refine congrArg (Sigma.mk (n + 1)) (Set.ext fun i => ?_)
  change (if i = Fin.last n then LM.Color.m else LM.Color.a) = LM.Color.m ↔ i = Fin.last n
  by_cases h : i = Fin.last n
  · simp only [h, if_true]
  · simp only [h, if_false, color_a_ne_m]

/-- The object `Ass.toLM.obj n` is `(⟨n⟩, ∅)`: `n` algebra places. -/
theorem toPair_toLM (n : ℕ) : toPair (Ass.toLM.obj n) = ⟨n, ∅⟩ :=
  congrArg (Sigma.mk n) (Set.eq_empty_of_forall_notMem fun _ h => color_a_ne_m h)

/-- The subset `S` may have several elements: `(⟨2⟩, {1, 2})` is an object. -/
theorem exists_two_module_places : ∃ x : LM, x.n = 2 ∧ ∀ i, x.col i = .m :=
  ⟨⟨2, fun _ => .m⟩, rfl, fun _ => rfl⟩

/-- The two colours are different objects. -/
theorem ofColor_a_ne_ofColor_m : LM.ofColor .a ≠ LM.ofColor .m := fun h =>
  color_a_ne_m (congrFun (eq_of_heq (LM.mk.inj h).2) 0)

/-- The case `n = 0` is allowed: there is an object over `⟨0⟩`. -/
theorem exists_n_eq_zero : ∃ x : LM, x.n = 0 :=
  ⟨⟨0, Fin.elim0⟩, rfl⟩

/-- There is only one object over `⟨0⟩`, the pair `(⟨0⟩, ∅)`. -/
theorem eq_of_n_eq_zero (x y : LM) (hx : x.n = 0) (hy : y.n = 0) : x = y := by
  obtain ⟨n, c⟩ := x
  obtain ⟨n', c'⟩ := y
  obtain rfl : n = 0 := hx
  obtain rfl : n' = 0 := hy
  congr 1
  funext i
  exact i.elim0

/-! ### The morphisms -/

/-- The condition on a fibre in the words of the source. Let `l` list a fibre in its linear order,
the sources being coloured by `X` and the target by `Y`. The fibre is admitted exactly when
(i) a source in `S` (colour `m`) forces the target to be in `S'` (colour `m`), and (ii) if the
target is in `S'`, then precisely one member of the fibre is in `S`, and it is the greatest
element of the fibre. -/
theorem isColoring_iff {I : Type} (X : I → LM.Color) (Y : LM.Color) {l : List I} (hl : l.Nodup) :
    LM.IsColoring X Y l ↔ (∀ i ∈ l, X i = .m → Y = .m) ∧
      (Y = .m → ∃ i, l.getLast? = some i ∧ X i = .m ∧ ∀ i' ∈ l, X i' = .m → i' = i) := by
  have hrep : ∀ (k : ℕ) (l' : List I), l'.map X = List.replicate k LM.Color.a →
      ∀ i ∈ l', X i ≠ .m := fun k l' h i hi hm => by
    have hmem : X i ∈ List.replicate k LM.Color.a := h ▸ List.mem_map_of_mem hi
    exact color_a_ne_m ((List.eq_of_mem_replicate hmem).symm.trans hm)
  have hall : ∀ l' : List I, (∀ i ∈ l', X i ≠ .m) →
      l'.map X = List.replicate l'.length LM.Color.a := fun l' h =>
    List.eq_replicate_iff.2 ⟨List.length_map _, fun c hc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      exact (color_eq_a_or_eq_m (X i)).resolve_right (h i hi)⟩
  constructor
  · rintro ⟨k, hk⟩
    by_cases hY : Y = .m
    · rw [if_pos hY] at hk
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hk
      obtain ⟨i, rfl, hi⟩ : ∃ i, l₂ = [i] ∧ X i = .m := by
        obtain ⟨i, l₃, rfl, hi, h₃⟩ := List.map_eq_cons_iff.1 h₂
        exact ⟨i, by rw [List.map_eq_nil_iff.1 h₃], hi⟩
      refine ⟨fun _ _ _ => hY, fun _ => ⟨i, List.getLast?_concat .., hi, fun i' hi' hm => ?_⟩⟩
      rcases List.mem_append.1 hi' with h | h
      · exact absurd hm (hrep k l₁ h₁ i' h)
      · exact List.mem_singleton.1 h
    · rw [if_neg hY, List.append_nil] at hk
      exact ⟨fun i hi hm => absurd hm (hrep k l hk i hi), fun h => absurd h hY⟩
  · rintro ⟨h₁, h₂⟩
    by_cases hY : Y = .m
    · obtain ⟨i, hlast, hi, huniq⟩ := h₂ hY
      have hl' : l.dropLast ++ [i] = l := List.dropLast_append_getLast? i hlast
      refine ⟨l.dropLast.length, ?_⟩
      rw [if_pos hY, ← hall, ← hi, ← List.map_singleton, ← List.map_append, hl']
      intro i' hi' hm
      obtain rfl : i' = i := huniq i' (List.mem_of_mem_dropLast hi') hm
      rw [← hl'] at hl
      exact List.disjoint_of_nodup_append hl hi' (List.mem_singleton_self _)
    · refine ⟨l.length, ?_⟩
      rw [if_neg hY, List.append_nil]
      exact hall l fun i hi hm => hY (h₁ i hi hm)

/-- The morphisms `(⟨n⟩, S) → (⟨n'⟩, S')` of `LM^⊗` are the morphisms `α` of `Assoc^⊗` such that
(i) `α` carries `S ∪ {∗}` into `S' ∪ {∗}`, and (ii) for each `s' ∈ S'` precisely one member of `S`
lies in `α⁻¹{s'}`, and it is the greatest element of that fibre. -/
theorem exists_toAss_eq_iff (x y : LM) (α : Ass.Hom x.n y.n) :
    (∃ f : x ⟶ y, f.toAss = α) ↔
      (∀ i j, α.toFinPointed.hom.toFun (some i) = some j → x.col i = .m → y.col j = .m) ∧
      ∀ j, y.col j = .m → ∃ i, (α.fibre j).getLast? = some i ∧ x.col i = .m ∧
        ∀ i', α.toFinPointed.hom.toFun (some i') = some j → x.col i' = .m → i' = i := by
  have key : (∃ f : x ⟶ y, f.toAss = α) ↔ ∀ j, LM.IsColoring x.col (y.col j) (α.fibre j) :=
    ⟨by rintro ⟨f, rfl⟩; exact f.coloring, fun h => ⟨⟨α, h⟩, rfl⟩⟩
  rw [key]
  simp only [fun j => isColoring_iff x.col (y.col j) (α.nodup j), α.mem_fibre, forall_and]
  exact ⟨fun h => ⟨fun i j => h.1 j i, h.2⟩, fun h => ⟨fun j i => h.1 i j, h.2⟩⟩

/-- Both conditions hold for the fibre of a morphism over each place of its target. -/
theorem hom_fibre_conditions {x y : LM} (f : x ⟶ y) (j : Fin y.n) :
    (∀ i ∈ f.toAss.fibre j, x.col i = .m → y.col j = .m) ∧
      (y.col j = .m → ∃ i, (f.toAss.fibre j).getLast? = some i ∧ x.col i = .m ∧
        ∀ i' ∈ f.toAss.fibre j, x.col i' = .m → i' = i) :=
  (isColoring_iff _ _ (f.toAss.nodup j)).1 (f.coloring j)

/-- The forgetful functor to `Assoc^⊗` sends a morphism to its underlying morphism. -/
theorem toAss_map {x y : LM} (f : x ⟶ y) : LM.toAss.map f = f.toAss :=
  rfl

/-- A morphism of `LM^⊗` is determined by its underlying morphism of `Assoc^⊗`, and identities
and composition are those of `Assoc^⊗`: the forgetful functor is faithful. -/
theorem faithful_toAss : LM.toAss.Faithful :=
  ⟨fun h => LM.Hom.ext h⟩

/-- The fibres of a composite are those of `Assoc^⊗`: the fibre of `g` over `k`, with each of its
points replaced, in order, by its fibre under `f`. -/
theorem comp_fibre {x y z : LM} (f : x ⟶ y) (g : y ⟶ z) (k : Fin z.n) :
    (LM.Hom.toAss (f ≫ g)).fibre k = (g.toAss.fibre k).flatMap f.toAss.fibre :=
  rfl

/-- On the objects `(⟨n⟩, ∅)` the category `LM^⊗` is `Assoc^⊗`: the inclusion is fully
faithful. -/
theorem bijective_toLM_map (m n : Assoc) :
    Function.Bijective (Ass.toLM.map : (m ⟶ n) → (Ass.toLM.obj m ⟶ Ass.toLM.obj n)) :=
  ⟨fun _ _ h => congrArg LM.Hom.toAss h, fun f => ⟨f.toAss, LM.Hom.ext rfl⟩⟩

/-- There is no morphism from the colour `a` to the colour `m`: by (ii) the fibre over the module
place would contain a module place. -/
theorem isEmpty_hom_a_m : IsEmpty (LM.ofColor .a ⟶ LM.ofColor .m) :=
  ⟨fun f => by
    obtain ⟨i, -, hi, -⟩ := (hom_fibre_conditions f (0 : Fin 1)).2 rfl
    exact color_a_ne_m hi⟩

/-- A morphism from the colour `m` to the colour `a` sends the module place to the base point:
by (i) it cannot go to an algebra place. -/
theorem fibre_eq_nil_of_hom_m_a (f : LM.ofColor .m ⟶ LM.ofColor .a) :
    f.toAss.fibre (0 : Fin 1) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun i hi =>
    color_a_ne_m ((hom_fibre_conditions f (0 : Fin 1)).1 i hi rfl)

/-- The morphism from the colour `m` to the colour `a` that forgets the module place exists. -/
theorem exists_hom_m_a : ∃ f : LM.ofColor .m ⟶ LM.ofColor .a, f.toAss.fibre (0 : Fin 1) = [] :=
  ⟨⟨Ass.ofOrdering [] List.nodup_nil, fun _ => ⟨0, rfl⟩⟩, rfl⟩

/-- The action `a ⊗ m → m`: a morphism `(⟨2⟩, {2}) → (⟨1⟩, {1})` whose fibre is `1 < 2`, the
module place being the greatest. -/
theorem exists_hom_fibre_act :
    ∃ f : LM.tuple 1 ⟶ LM.ofColor .m, f.toAss.fibre (0 : Fin 1) = [0, 1] :=
  ⟨LM.act 1, rfl⟩

/-- There is no morphism `(⟨2⟩, {2}) → (⟨1⟩, {1})` whose fibre is ordered `2 < 1`: the module
place must be the greatest element of the fibre. -/
theorem not_exists_hom_fibre_swap :
    ¬∃ f : LM.tuple 1 ⟶ LM.ofColor .m, f.toAss.fibre (0 : Fin 1) = [1, 0] := by
  rintro ⟨f, hf⟩
  obtain ⟨i, hi, hm, -⟩ := (hom_fibre_conditions f (0 : Fin 1)).2 rfl
  rw [hf] at hi
  obtain rfl : (0 : Fin 2) = i := Option.some_injective _ hi
  exact color_a_ne_m hm

/-- The algebra colour is not commutative: the two orders of two algebra places give different
multiplications `(⟨2⟩, ∅) → (⟨1⟩, ∅)`. -/
theorem exists_mul_ne : ∃ f g : Ass.toLM.obj (2 : ℕ) ⟶ LM.ofColor .a,
    f.toAss.fibre (0 : Fin 1) = ([0, 1] : List (Fin 2)) ∧
      g.toAss.fibre (0 : Fin 1) = ([1, 0] : List (Fin 2)) ∧ f ≠ g :=
  ⟨⟨Ass.ofOrdering (m := 2) [0, 1] (by decide), fun _ => LM.IsColoring.const _⟩,
    ⟨Ass.ofOrdering (m := 2) [1, 0] (by decide), fun _ => LM.IsColoring.const _⟩, rfl, rfl,
    fun h => absurd (congrArg (fun f => (LM.Hom.toAss f).fibre (0 : Fin 1)) h) (by decide)⟩

/-- A morphism of `LM^⊗` is determined by its fibres with their linear orderings. -/
theorem hom_ext_fibre {x y : LM} {f g : x ⟶ y} (h : f.toAss.fibre = g.toAss.fibre) : f = g := by
  have key : ∀ p, f.toAss.toFinPointed.hom.toFun p = g.toAss.toFinPointed.hom.toFun p := by
    rintro (_ | i)
    · exact f.toAss.toFinPointed.hom.map_point.trans g.toAss.toFinPointed.hom.map_point.symm
    · cases hf : f.toAss.toFinPointed.hom.toFun (some i) with
      | none =>
        cases hg : g.toAss.toFinPointed.hom.toFun (some i) with
        | none => rfl
        | some j =>
          have hj := (g.toAss.mem_fibre i j).2 hg
          rw [← h, f.toAss.mem_fibre, hf] at hj
          exact absurd hj (Option.some_ne_none j).symm
      | some j =>
        have hj := (f.toAss.mem_fibre i j).2 hf
        rw [h, g.toAss.mem_fibre] at hj
        exact hj.symm
  refine LM.Hom.ext (Ass.Hom.ext ?_ h)
  ext p a
  change f.toAss.toFinPointed.hom.toFun p = some a ↔ g.toAss.toFinPointed.hom.toFun p = some a
  rw [key]

/-- There is exactly one morphism from the colour `m` to the colour `a`. -/
theorem subsingleton_hom_m_a : Subsingleton (LM.ofColor .m ⟶ LM.ofColor .a) :=
  ⟨fun f g => hom_ext_fibre (funext fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (fibre_eq_nil_of_hom_m_a f).trans (fibre_eq_nil_of_hom_m_a g).symm)⟩

/-- The action is associative: acting first with the second algebra place on the module place,
`(a, a, m) → (a, m)` with fibres `{1}` and `2 < 3`, and then with the remaining algebra place, is
the action `a ⊗ a ⊗ m → m` of both places at once. -/
theorem exists_comp_act_eq_act : ∃ f : LM.tuple 2 ⟶ LM.tuple 1,
    f.toAss.fibre 0 = [0] ∧ f.toAss.fibre 1 = [1, 2] ∧ f ≫ LM.act 1 = LM.act 2 :=
  ⟨⟨⟨FinPointed.ofPartial fun i => some (if i = 0 then 0 else 1),
      fun j => if j = 0 then [0] else [1, 2], by decide, by decide⟩, fun (j : Fin 2) => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact LM.IsColoring.singleton (LM.tuple 2).col 0
      · exact ⟨1, rfl⟩⟩, rfl, rfl, hom_ext_fibre (funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl)⟩

/-! ### The colored operad `LM` and its forgetful map to `Assoc` -/

section Operad

variable {I : Type} [Finite I]

/-- The forgetful map sends an operation to the linear ordering that it carries. -/
theorem toAssoc_val {X : I → LM.Color} {Y : LM.Color} (φ : LM.Mul I X Y) :
    (LM.Mul.toAssoc φ).1 = φ.1 :=
  rfl

/-- The multiplication `x₁ x₂` of two algebra inputs goes to the multiplication `x₁ x₂` of
`Assoc`, not to `x₂ x₁`. -/
theorem toAssoc_mul : ∃ φ : LM.Mul (Fin 2) (fun _ => LM.Color.a) .a,
    φ.1 = [0, 1] ∧ (LM.Mul.toAssoc φ).1 = [0, 1] :=
  ⟨⟨[0, 1], by decide, by decide, LM.IsColoring.const _⟩, rfl, rfl⟩

/-- An operation is determined by its linear ordering: the forgetful map is injective on every
set of operations. -/
theorem injective_toAssoc (X : I → LM.Color) (Y : LM.Color) :
    Function.Injective (LM.Mul.toAssoc : LM.Mul I X Y → {l : List I // l.Nodup ∧ ∀ i, i ∈ l}) :=
  fun φ ψ h => Subtype.ext
    (show (LM.Mul.toAssoc φ).1 = (LM.Mul.toAssoc ψ).1 from congrArg Subtype.val h)

/-- The forgetful map is compatible with composition: the ordering of a composite in `LM` is the
composite, in `Assoc`, of the orderings. -/
theorem toAssoc_comp {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
    {X : ∀ j, I j → LM.Color} {Y : J → LM.Color} {Z : LM.Color}
    (φ : ∀ j, LM.Mul (I j) (X j) (Y j)) (ω : LM.Mul J Y Z) :
    (LM.Mul.toAssoc (LM.operad.str.comp φ ω)).1 =
      (LM.Mul.toAssoc ω).1.flatMap fun j => (LM.Mul.toAssoc (φ j)).1.map (Sigma.mk j) :=
  rfl

/-- When every input has colour `a`, the operations with output `a` are all the linear orderings
of the inputs: the forgetful map is a bijection onto the operations of `Assoc`. -/
theorem bijective_toAssoc_a : Function.Bijective
    (LM.Mul.toAssoc : LM.Mul I (fun _ => LM.Color.a) .a → {l : List I // l.Nodup ∧ ∀ i, i ∈ l}) :=
  ⟨fun φ ψ h => Subtype.ext
      (show (LM.Mul.toAssoc φ).1 = (LM.Mul.toAssoc ψ).1 from congrArg Subtype.val h),
    fun l => ⟨⟨l.1, l.2.1, l.2.2, LM.IsColoring.const _⟩, rfl⟩⟩

/-- There is no operation with output `a` as soon as some input has colour `m`. -/
theorem isEmpty_mul_a {X : I → LM.Color} (i : I) (hi : X i = .m) : IsEmpty (LM.Mul I X .a) :=
  ⟨fun φ => color_a_ne_m (((isColoring_iff X .a φ.2.1).1 φ.2.2.2).1 i (φ.2.2.1 i) hi)⟩

/-- The operations with output `m` are the linear orderings `i₁ < ⋯ < iₙ` of the inputs whose
last element has colour `m` and whose other elements have colour `a`. -/
theorem exists_mul_m_iff {X : I → LM.Color} (l : List I) :
    (∃ φ : LM.Mul I X .m, φ.1 = l) ↔ l.Nodup ∧ (∀ i, i ∈ l) ∧
      ∃ i, l.getLast? = some i ∧ X i = .m ∧ ∀ i', i' ≠ i → X i' = .a := by
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨i, hlast, hi, huniq⟩ := ((isColoring_iff X .m φ.2.1).1 φ.2.2.2).2 rfl
    exact ⟨φ.2.1, φ.2.2.1, i, hlast, hi, fun i' hne =>
      (color_eq_a_or_eq_m (X i')).resolve_right fun hm => hne (huniq i' (φ.2.2.1 i') hm)⟩
  · rintro ⟨hnd, hall, i, hlast, hi, hrest⟩
    exact ⟨⟨l, hnd, hall, (isColoring_iff X .m hnd).2 ⟨fun _ _ _ => rfl, fun _ =>
      ⟨i, hlast, hi, fun i' _ hm => by_contra fun hne =>
        color_a_ne_m ((hrest i' hne).symm.trans hm)⟩⟩⟩, rfl⟩

/-- With no input at all there is no operation with output `m`. -/
theorem isEmpty_mul_m_empty (X : PEmpty → LM.Color) : IsEmpty (LM.Mul PEmpty X .m) :=
  ⟨fun φ => by
    obtain ⟨i, -⟩ := ((isColoring_iff X .m φ.2.1).1 φ.2.2.2).2 rfl
    exact i.elim⟩

/-- With no input at all there is an operation with output `a`, the empty ordering. -/
theorem exists_mul_a_empty (X : PEmpty → LM.Color) : ∃ φ : LM.Mul PEmpty X .a, φ.1 = [] :=
  ⟨⟨[], List.nodup_nil, fun i => i.elim, 0, rfl⟩, rfl⟩

/-- In an operation `a ⊗ ⋯ ⊗ a ⊗ m → m` the module input is the last one. -/
theorem mul_tuple_getLast (n : ℕ) (φ : LM.Mul (Fin (n + 1)) (LM.tuple n).col .m) :
    φ.1.getLast? = some (Fin.last n) := by
  obtain ⟨i, hlast, hi, -⟩ := ((isColoring_iff _ .m φ.2.1).1 φ.2.2.2).2 rfl
  rw [hlast]
  by_contra hne
  have ha : (LM.tuple n).col i = LM.Color.a := if_neg fun h => hne (congrArg some h)
  exact color_a_ne_m (ha.symm.trans hi)

/-- The operation `a ⊗ m → m` exists: the ordering `1 < 2` of the inputs `(a, m)`. -/
theorem exists_mul_tuple : ∃ φ : LM.Mul (Fin 2) (LM.tuple 1).col .m, φ.1 = [0, 1] :=
  ⟨⟨[0, 1], by decide, by decide, 1, rfl⟩, rfl⟩

/-- It is the unique operation in `Mul_LM({a, m}, m)`: every operation with inputs `(a, m)` and
output `m` is the ordering `1 < 2`. -/
theorem mul_tuple_one_val (φ : LM.Mul (Fin 2) (LM.tuple 1).col .m) : φ.1 = [0, 1] := by
  have hlast := mul_tuple_getLast 1 φ
  obtain ⟨l, hnd, hall, _⟩ := φ
  change l.getLast? = some 1 at hlast
  change l = [0, 1]
  have h3 : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by decide
  match l, hnd, hall, hlast with
  | [], _, hall, _ => exact absurd (hall 0) List.not_mem_nil
  | [x], _, hall, _ =>
    exact absurd ((List.mem_singleton.1 (hall 0)).trans (List.mem_singleton.1 (hall 1)).symm)
      (by decide)
  | [x, y], hnd, _, hlast =>
    obtain rfl : y = 1 := Option.some_injective _ hlast
    have hx : x ≠ 1 := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_singleton_self _)
    obtain rfl : x = 0 := by omega
    rfl
  | x :: y :: z :: l, hnd, _, _ =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    exact (h3 x y z (fun h => hnd.1 (h ▸ List.mem_cons_self))
      (fun h => hnd.1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      (fun h => hnd.2.1 (h ▸ List.mem_cons_self))).elim

/-- The colours of the operad are the two colours `a` and `m`, and its operations are the
coloured linear orderings. -/
theorem operad_mul {X : I → LM.Color} {Y : LM.Color} :
    LM.operad.Mul I X Y = {l : List I // l.Nodup ∧ (∀ i, i ∈ l) ∧ LM.IsColoring X Y l} :=
  rfl

/-- A bijection of the inputs acts by transport of the ordering. -/
theorem operad_relabel_val {I' : Type} [Finite I'] {X : I' → LM.Color} {Y : LM.Color}
    (e : I ≃ I') (φ : LM.operad.Mul I' X Y) :
    (LM.operad.str.relabel e φ).1 = φ.1.map e.symm :=
  rfl

/-- Composition is that of `Assoc`: the composite ordering of `Σ j, I j` is lexicographic, first
by the ordering `ω` of `J`, then by the ordering `φ j` within the fibre over `j`. -/
theorem operad_comp_val {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
    {X : ∀ j, I j → LM.Color} {Y : J → LM.Color} {Z : LM.Color}
    (φ : ∀ j, LM.operad.Mul (I j) (X j) (Y j)) (ω : LM.operad.Mul J Y Z) :
    (LM.operad.str.comp φ ω).1 = ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j) :=
  rfl

end Operad

end CategoryTheory.LMTests

/-! ### The forgetful map of nerves `N(LM^⊗) → N(Assoc^⊗)` -/

namespace SSet.LMToAssTests

open CategoryTheory Simplicial Opposite

universe u

/-! ### Plumbing: the forgetful map on vertices and on `Assoc^⊗`, by unfolding -/

/-- On vertices the forgetful map keeps the number of places of `(⟨n⟩, S)` and forgets `S`. -/
theorem lmToAss_app_lmVertex (x : LM) : lmToAss.{u}.app _ (lmVertex x) = assVertex x.n :=
  rfl

/-- Both colours `a` and `m` of `LM` go to the one colour of `Assoc`. -/
theorem lmToAss_app_lmVertex_ofColor (c : LM.Color) :
    lmToAss.{u}.app _ (lmVertex (LM.ofColor c)) = assVertex 1 :=
  rfl

/-- Restricted to `Assoc^⊗ ⊆ LM^⊗` (the objects with no place coloured `m`) the forgetful map
is the identity. -/
theorem assToLM_comp_lmToAss : assToLM.{u} ≫ lmToAss = 𝟙 assNerve.{u} :=
  rfl

/-- Over `N(Fin∗)` a vertex `(⟨n⟩, S)` lies over `⟨n⟩`. -/
theorem lmProj_app_lmVertex (x : LM) : lmProj.{u}.app _ (lmVertex x) = finStarVertex x.n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-! ### Edges, the two colours and the section `N(Assoc^⊗) ⟶ N(LM^⊗)` -/

/-- On edges the forgetful map is the underlying morphism of `Assoc^⊗`: an operation goes to the
linear orderings of its fibres. -/
theorem lmToAss_app_lmEdge {x y : LM} (f : x ⟶ y) :
    lmToAss.{u}.app _ (lmEdge f) = assEdge f.toAss :=
  ULift.ext _ _ (nerveMap_app_mk₁ LM.toAss f)

/-- An edge of `N(LM^⊗)` starts and ends at the vertices of its source and target. -/
theorem lmNerve_δ_lmEdge {x y : LM} (f : x ⟶ y) :
    lmNerve.{u}.δ 1 (lmEdge f) = lmVertex x ∧ lmNerve.{u}.δ 0 (lmEdge f) = lmVertex y :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- The two colours are different vertices of `N(LM^⊗)`. -/
theorem lmVertex_ofColor_a_ne_m :
    lmVertex.{u} (LM.ofColor .a) ≠ lmVertex (LM.ofColor .m) := fun h =>
  LMTests.ofColor_a_ne_ofColor_m (congrArg (fun v : lmNerve.{u} _⦋0⦌ => v.down.obj 0) h)

/-- The forgetful map identifies the two colours, so it is not injective on vertices. -/
theorem not_injective_lmToAss_app :
    ¬ Function.Injective (lmToAss.{u}.app (op ⦋0⦌)) := fun h =>
  lmVertex_ofColor_a_ne_m (h rfl)

/-- The forgetful map is onto in every dimension: every simplex of `N(Assoc^⊗)` comes from
the algebra colour alone. -/
theorem surjective_lmToAss_app (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (lmToAss.{u}.app n) := fun v =>
  ⟨assToLM.app n v, congrArg (fun φ : assNerve.{u} ⟶ assNerve.{u} => φ.app n v)
    assToLM_comp_lmToAss⟩

/-- The action `a ⊗ ⋯ ⊗ a ⊗ m → m` goes to the `(n + 1)`-fold multiplication in its standard
order: under the forgetful map the module is the algebra acting on itself from the left. -/
theorem lmToAss_app_lmEdge_act (n : ℕ) :
    lmToAss.{u}.app _ (lmEdge (LM.act n)) =
      assEdge (Ass.ofOrdering (List.finRange (n + 1)) (List.nodup_finRange _)) := by
  rw [lmToAss_app_lmEdge]
  have h : (List.finRange n).map Fin.castSucc ++ [Fin.last n] = List.finRange (n + 1) :=
    (List.finRange_succ_last).symm
  change assEdge (Ass.ofOrdering ((List.finRange n).map Fin.castSucc ++ [Fin.last n]) _) = _
  congr 2

/-- Two operations between the same objects with the same image are equal: the forgetful map
only forgets the colours, the linear orderings are kept. -/
theorem lmEdge_eq_of_lmToAss_app_eq {x y : LM} {f g : x ⟶ y}
    (h : lmToAss.{u}.app _ (lmEdge f) = lmToAss.app _ (lmEdge g)) : f = g := by
  rw [lmToAss_app_lmEdge, lmToAss_app_lmEdge] at h
  have h1 : ComposableArrows.mk₁ (X₀ := show Assoc from x.n) (X₁ := show Assoc from y.n) f.toAss =
      ComposableArrows.mk₁ (X₀ := show Assoc from x.n) (X₁ := show Assoc from y.n) g.toAss :=
    congrArg (fun e : assNerve.{u} _⦋1⦌ => e.down) h
  have h2 : (⟨x.n, y.n, f.toAss⟩ : Σ a b : Assoc, (a ⟶ b)) = ⟨x.n, y.n, g.toAss⟩ :=
    congrArg (fun F : ComposableArrows Assoc 1 =>
      (⟨F.left, F.right, F.hom⟩ : Σ a b : Assoc, (a ⟶ b))) h1
  exact LM.Hom.ext (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2)

/-! ### The simplices of `N(LM^⊗)`: which orderings are edges, and how edges compose -/

/-- The ordering `2 < 1` of the places of `(⟨2⟩, {2})`, in which the module acts from the left, is
not the image of an edge of `N(LM^⊗)` from `(⟨2⟩, {2})` to the colour `m`. -/
theorem lmNerve_not_exists_edge_right_action :
    ¬ ∃ f : LM.tuple 1 ⟶ LM.ofColor .m, lmToAss.{u}.app _ (lmEdge f) =
      assEdge (Ass.ofOrdering (m := 2) [1, 0] (by decide)) := by
  rintro ⟨f, h⟩
  refine LMTests.not_exists_hom_fibre_swap ⟨f, ?_⟩
  rw [lmToAss_app_lmEdge] at h
  have h2 : (⟨show Assoc from (2 : ℕ), show Assoc from (1 : ℕ), f.toAss⟩ :
      Σ a b : Assoc, (a ⟶ b)) = ⟨show Assoc from (2 : ℕ), show Assoc from (1 : ℕ),
        Ass.ofOrdering (m := 2) [1, 0] (by decide)⟩ :=
    congrArg (fun e : assNerve.{u} _⦋1⦌ =>
      (⟨e.down.left, e.down.right, e.down.hom⟩ : Σ a b : Assoc, (a ⟶ b))) h
  exact congrArg (fun k : Ass.Hom 2 1 => k.fibre 0)
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2)

/-- The colour `m` has no nullary operation: no edge of `N(LM^⊗)` starts at `(⟨0⟩, ∅)` and ends
at the colour `m`. -/
theorem lmNerve_not_exists_edge_nullary :
    ¬ ∃ e : lmNerve.{u} _⦋1⦌, lmNerve.δ 1 e = lmVertex (Ass.toLM.obj (0 : ℕ)) ∧
      lmNerve.δ 0 e = lmVertex (LM.ofColor .m) := by
  rintro ⟨e, h1, h0⟩
  have hl : e.down.left = Ass.toLM.obj (0 : ℕ) :=
    congrArg (fun v : lmNerve.{u} _⦋0⦌ => v.down.obj 0) h1
  have hr : e.down.right = LM.ofColor .m :=
    congrArg (fun v : lmNerve.{u} _⦋0⦌ => v.down.obj 0) h0
  have f : Ass.toLM.obj (0 : ℕ) ⟶ LM.ofColor .m := eqToHom hl.symm ≫ e.down.hom ≫ eqToHom hr
  obtain ⟨i, -, -⟩ := (LMTests.hom_fibre_conditions f (0 : Fin 1)).2 rfl
  exact (show Fin 0 from i).elim0

/-- The colouring is seen by the simplicial set alone: not every two vertices are joined by an
edge, since nothing maps `(⟨0⟩, ∅)` to the colour `m`. In `N(Assoc^⊗)`, where the colours are
forgotten, every vertex has an edge to every vertex. -/
theorem lmNerve_exists_no_edge : ∃ v w : lmNerve.{u} _⦋0⦌,
    ¬ ∃ e : lmNerve.{u} _⦋1⦌, lmNerve.δ 1 e = v ∧ lmNerve.δ 0 e = w :=
  ⟨lmVertex (Ass.toLM.obj (0 : ℕ)), lmVertex (LM.ofColor .m), lmNerve_not_exists_edge_nullary⟩

/-- The two ways to act twice on a module are different triangles of `N(LM^⊗)`: multiplying two
algebra places in the order `1 < 2` and then acting gives the long edge `a ⊗ a ⊗ m → m` of the
action, multiplying them in the order `2 < 1` and then acting does not. -/
theorem lmNerve_triangle_act : ∃ σ σ' : lmNerve.{u} _⦋2⦌,
    lmNerve.δ 0 σ = lmEdge (LM.act 1) ∧ lmNerve.δ 0 σ' = lmEdge (LM.act 1) ∧
      lmNerve.δ 1 σ = lmEdge (LM.act 2) ∧ lmNerve.δ 1 σ' ≠ lmEdge (LM.act 2) := by
  let f : LM.tuple 2 ⟶ LM.tuple 1 :=
    ⟨⟨FinPointed.ofPartial fun i => some (if i = Fin.last 2 then 1 else 0),
      fun j => if j = 0 then [0, 1] else [2], by decide, by decide⟩, fun (j : Fin 2) => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩⟩
  let f' : LM.tuple 2 ⟶ LM.tuple 1 :=
    ⟨⟨FinPointed.ofPartial fun i => some (if i = Fin.last 2 then 1 else 0),
      fun j => if j = 0 then [1, 0] else [2], by decide, by decide⟩, fun (j : Fin 2) => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩⟩
  refine ⟨ULift.up (ComposableArrows.mk₂ f (LM.act 1)),
    ULift.up (ComposableArrows.mk₂ f' (LM.act 1)),
    ULift.ext _ _ (nerve.δ₀_mk₂_eq f (LM.act 1)), ULift.ext _ _ (nerve.δ₀_mk₂_eq f' (LM.act 1)),
    ULift.ext _ _ ?_, fun h => ?_⟩
  · have hc : f ≫ LM.act 1 = LM.act 2 := LMTests.hom_ext_fibre (funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl)
    exact (nerve.δ₁_mk₂_eq f (LM.act 1)).trans (congrArg ComposableArrows.mk₁ hc)
  · have h' : ComposableArrows.mk₁ (f' ≫ LM.act 1) = ComposableArrows.mk₁ (LM.act 2) :=
      (nerve.δ₁_mk₂_eq f' (LM.act 1)).symm.trans (congrArg ULift.down h)
    have h2 : (⟨LM.tuple 2, LM.ofColor .m, f' ≫ LM.act 1⟩ : Σ a b : LM, (a ⟶ b)) =
        ⟨LM.tuple 2, LM.ofColor .m, LM.act 2⟩ :=
      congrArg (fun F : ComposableArrows LM 1 =>
        (⟨F.left, F.right, F.hom⟩ : Σ a b : LM, (a ⟶ b))) h'
    exact absurd (congrArg (fun k => (LM.Hom.toAss k).fibre (0 : Fin 1))
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2)) (by decide)

/-- `LM^⊗` is a category of operators, not the two colours alone: it has infinitely many
objects, among them `(⟨n⟩, ∅)` for every `n`. -/
theorem lmNerve_infinite_vertices : Infinite (lmNerve.{u} _⦋0⦌) :=
  Infinite.of_injective (fun n : ℕ => lmVertex.{u} (Ass.toLM.obj n)) fun _ _ h =>
    congrArg (fun v : lmNerve.{u} _⦋0⦌ => (v.down.obj 0).n) h

/-- Every place may be forgotten: there is a vertex, `(⟨0⟩, ∅)`, to which every vertex of
`N(LM^⊗)` has an edge. -/
theorem lmNerve_exists_final_vertex : ∃ z : lmNerve.{u} _⦋0⦌, ∀ v : lmNerve.{u} _⦋0⦌,
    ∃ e : lmNerve.{u} _⦋1⦌, lmNerve.δ 1 e = v ∧ lmNerve.δ 0 e = z := by
  refine ⟨lmVertex (Ass.toLM.obj (0 : ℕ)), fun v => ?_⟩
  let f : v.down.obj' 0 ⟶ Ass.toLM.obj (0 : ℕ) :=
    ⟨⟨FinPointed.ofPartial fun _ => none, fun j => j.elim0, fun j => j.elim0,
      fun _ j => j.elim0⟩, fun j => j.elim0⟩
  exact ⟨lmEdge f, ULift.ext _ _ (ComposableArrows.ext₀ rfl),
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-! ### The projection to `N(Fin∗)` on edges and on `Assoc^⊗` -/

/-- Over `N(Fin∗)` the edge of a morphism of `LM^⊗` lies over the edge of its map of pointed
sets: the projection forgets the colours and the linear orderings of the fibres. -/
theorem lmProj_app_lmEdge {x y : LM} (f : x ⟶ y) :
    lmProj.{u}.app _ (lmEdge f) = finStarEdge f.toAss.toFinPointed :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- On `Assoc^⊗ ⊆ LM^⊗` (the objects with no place coloured `m`) the projection is the
projection of `Assoc^⊗`. -/
theorem assToLM_comp_lmProj : assToLM.{u} ≫ lmProj = assProj :=
  rfl

/-- The action `a ⊗ ⋯ ⊗ a ⊗ m → m` lies over the active map `⟨n + 1⟩ → ⟨1⟩` which sends every
place to the place `1` of `⟨1⟩`. -/
theorem lmProj_app_lmEdge_act (n : ℕ) :
    lmProj.{u}.app _ (lmEdge (LM.act n)) = finStarEdge (FinPointed.fold (n + 1)) := by
  rw [lmProj_app_lmEdge]
  have h : ∀ i : Fin (n + 1), i ∈ (List.finRange n).map Fin.castSucc ++ [Fin.last n] := fun i => by
    rw [← List.finRange_succ_last]
    exact List.mem_finRange i
  exact congrArg finStarEdge (congrArg FinPointed.ofPartial (funext fun i => if_pos (h i)))

/-- The inert map `(a, m) → m` which forgets the algebra place lies over the inert map
`⟨2⟩ → ⟨1⟩` sending the place `2` to the place `1` and the place `1` to the base point. -/
theorem lmProj_app_lmEdge_inertM :
    lmProj.{u}.app _ (lmEdge LM.inertM) =
      finStarEdge (FinPointed.ofPartial fun i : Fin 2 =>
        if i = 1 then some (0 : Fin 1) else none) := by
  rw [lmProj_app_lmEdge]
  exact congrArg finStarEdge (congrArg FinPointed.ofPartial (funext fun i => by
    fin_cases i <;> rfl))

/-- The projection does not see the colours: the two colours `a` and `m` lie over the same
vertex `⟨1⟩`, while objects with different numbers of places lie over different vertices. -/
theorem lmProj_app_lmVertex_ofColor (c : LM.Color) :
    lmProj.{u}.app _ (lmVertex (LM.ofColor c)) = finStarVertex 1 ∧
      lmProj.{u}.app _ (lmVertex (LM.tuple 1)) ≠ finStarVertex 1 := by
  refine ⟨lmProj_app_lmVertex _, fun h => ?_⟩
  rw [lmProj_app_lmVertex] at h
  exact absurd (congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => (v.down.obj 0 : FinPointed)) h)
    (fun h2 => absurd (show (2 : ℕ) = 1 from h2) (by decide))

/-- Through the projection, `LM^⊗` is an ∞-operad: an inert map `⟨n⟩ → ⟨n'⟩` lifts to the
coCartesian morphism out of `(⟨n⟩, S)` whose fibres are single places, an object `(⟨n⟩, S)` is
the product, relative to the projection, of its `n` colours, and every family of `n` colours is
that of an object over `⟨n⟩`. -/
theorem isInfinityOperad_lmProj : IsInfinityOperad lmProj.{0} :=
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad.isInfinityOperad_lmProj

end SSet.LMToAssTests

/-! ### Fibrations of ∞-operads -/

namespace SSet.FibrationOfOperadsTests

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

universe u

variable {C O P : SSet.{u}}

/-- The identity of a simplicial set is an isofibration. -/
theorem isIsofibration_id (X : SSet.{u}) : IsIsofibration (𝟙 X) :=
  ⟨MorphismProperty.id_mem _ _, fun _ e he hinv => ⟨e, he, rfl, hinv⟩⟩

/-- Isofibrations are closed under composition. -/
theorem isIsofibration_comp {r : C ⟶ O} {q : O ⟶ P} (hr : IsIsofibration r)
    (hq : IsIsofibration q) : IsIsofibration (r ≫ q) :=
  ⟨MorphismProperty.comp_mem _ _ _ hr.1 hq.1, fun x e he hinv => by
    obtain ⟨e₁, h₁, h₂, h₃⟩ := hq.2 (r.app _ x) e he hinv
    obtain ⟨e₂, k₁, k₂, k₃⟩ := hr.2 x e₁ h₁ h₃
    exact ⟨e₂, k₁, (congrArg (q.app _) k₂).trans h₂, k₃⟩⟩

/-- The source's notion is given back: over an ∞-operad `O`, a map `q : C → O` is a fibration of
∞-operads exactly when `C`, with the composite structure map to `N(Fin∗)`, is an ∞-operad, `q` is
a map of ∞-operads (it lies over `N(Fin∗)` and sends inert
edges to inert edges) and `q` is a categorical fibration. -/
theorem isFibrationOfOperads_iff_isOperadMap {pO : O ⟶ finPointedNerve.{u}}
    (hO : IsInfinityOperad pO) (q : C ⟶ O) :
    IsFibrationOfOperads pO q ↔
      IsInfinityOperad (q ≫ pO) ∧ IsOperadMap (q ≫ pO) pO q ∧ IsIsofibration q :=
  ⟨fun h => ⟨h.2.1, ⟨rfl, h.2.2.1⟩, h.1⟩,
    fun h => ⟨h.2.2, h.1, h.2.1.2, quasicategory_of_innerFibrations_finPointedNerve pO hO.1⟩⟩

/-- The notion in the setting of the source, where the source `C` comes with its own structure
map `pC`, and both it and `O` are ∞-operads: a map `q : C → O` is a fibration of ∞-operads lying over `N(Fin∗)`
exactly when it is a map of ∞-operads from `C` to `O` and a categorical fibration. -/
theorem isFibrationOfOperads_and_comp_eq_iff {pO : O ⟶ finPointedNerve.{u}}
    {pC : C ⟶ finPointedNerve.{u}} (hC : IsInfinityOperad pC) (hO : IsInfinityOperad pO)
    (q : C ⟶ O) :
    IsFibrationOfOperads pO q ∧ q ≫ pO = pC ↔ IsOperadMap pC pO q ∧ IsIsofibration q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨rfl, h.2.2.1⟩, h.1⟩
  · rintro ⟨⟨rfl, hin⟩, hq⟩
    exact ⟨⟨hq, hC, hin, quasicategory_of_innerFibrations_finPointedNerve pO hO.1⟩, rfl⟩

/-- The identity of `O` is a fibration of ∞-operads exactly when `O` is an ∞-operad. -/
theorem isFibrationOfOperads_id_iff (pO : O ⟶ finPointedNerve.{u}) :
    IsFibrationOfOperads pO (𝟙 O) ↔ IsInfinityOperad pO := by
  rw [IsFibrationOfOperads, Category.id_comp]
  exact ⟨fun h => h.2.1, fun h => ⟨isIsofibration_id O, h, fun _ he => he,
    quasicategory_of_innerFibrations_finPointedNerve pO h.1⟩⟩

/-- Fibrations of ∞-operads compose: if `q : O → P` is one over `P`, and `r : C → O` is one over
`O` with the structure map that `q` gives it, then `r ≫ q` is one over `P`. -/
theorem isFibrationOfOperads_comp {pP : P ⟶ finPointedNerve.{u}} {q : O ⟶ P} {r : C ⟶ O}
    (hq : IsFibrationOfOperads pP q) (hr : IsFibrationOfOperads (q ≫ pP) r) :
    IsFibrationOfOperads pP (r ≫ q) :=
  ⟨isIsofibration_comp hr.1 hq.1, by rw [Category.assoc]; exact hr.2.1,
    fun e he => hq.2.2.1 _ (hr.2.2.1 e (by rw [← Category.assoc]; exact he)), hq.2.2.2⟩

/-- Over the commutative ∞-operad `N(Fin∗)` every edge is coCartesian, so a map into it preserves
inert edges for free: the fibrations of ∞-operads with target `N(Fin∗)` are the ∞-operads whose
structure map is a categorical fibration. -/
theorem isFibrationOfOperads_comm_iff (p : C ⟶ finPointedNerve.{u}) :
    IsFibrationOfOperads (𝟙 finPointedNerve.{u}) p ↔ IsIsofibration p ∧ IsInfinityOperad p := by
  rw [IsFibrationOfOperads, Category.comp_id]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e he =>
    ⟨he.1, OperadMultimorphismWidening.isCocartesianEdge_id _⟩,
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)⟩⟩

/-- The trivial ∞-operad over the commutative one: the inclusion `Triv^⊗ → N(Fin∗)` of the nerve
of the inert maps is a fibration of ∞-operads. -/
theorem isFibrationOfOperads_triv_comm :
    IsFibrationOfOperads (𝟙 finPointedNerve.{u}) (arrowsSubcomplex.{u} FinPointed.inert).ι :=
  (isFibrationOfOperads_comm_iff _).2
    ⟨arrowsSubcomplex.isIsofibration_ι FinPointed.inert_id FinPointed.inert_comp
      fun f _ => FinPointed.inert_of_isIso f, arrowsSubcomplex.isInfinityOperad_ι_inert⟩

/-- The trivial ∞-operad over `E₀^⊗`: the inclusion of the nerve of the inert maps into the nerve
of the maps under which every point other than the base point has at most one preimage is a
fibration of ∞-operads. Here inert edges are preserved because such maps can be cancelled along
inert ones. -/
theorem isFibrationOfOperads_triv_ezero :
    IsFibrationOfOperads (arrowsSubcomplex.{u} FinPointed.idle).ι
      (Subcomplex.homOfLE (arrowsSubcomplex.mono FinPointed.idle_of_inert)) := by
  refine ⟨arrowsSubcomplex.isIsofibration_homOfLE FinPointed.inert_id FinPointed.inert_comp
    (fun f _ => FinPointed.inert_of_isIso f) _, ?_, fun e he => ⟨he.1, ?_⟩,
    quasicategory_of_innerFibrations_finPointedNerve _
      (arrowsSubcomplex.innerFibrations_ι FinPointed.idle_id FinPointed.idle_comp)⟩
  · rw [Subcomplex.homOfLE_ι]
    exact arrowsSubcomplex.isInfinityOperad_ι_inert
  · exact arrowsSubcomplex.isCocartesianEdge_ι FinPointed.idle_id _
      (arrowsSubcomplex.cancel_of_simplex FinPointed.idle_of_comp e.1 he.1)

/-- A fibration of ∞-operads with colours, over `LM^⊗`: the monoid `ℤ` under addition acting on
itself. The source is the nerve of the category of elements of the functor `LM^⊗ → Set` that
sends `(⟨n⟩, S)` to `ℤⁿ` and an operation to the sums over its fibres; the map forgets the
integers, so the vertices over `(⟨n⟩, S)` are the families of `n` integers. -/
theorem isFibrationOfOperads_integers :
    IsFibrationOfOperads lmProj.{0} qZ ∧
      ∀ (x : LM) (s : Fin x.n → ℤ), qZ.app _ (vx x s) = lmVertex x :=
  ⟨isFibrationOfOperads_qZ, qZ_vx⟩

/-- `LM^⊗` over itself: the identity of `N(LM^⊗)` is a fibration of ∞-operads, as `LM^⊗` is an
∞-operad through its projection to `N(Fin∗)`. -/
theorem isFibrationOfOperads_id_lmNerve : IsFibrationOfOperads lmProj.{0} (𝟙 lmNerve.{0}) :=
  (isFibrationOfOperads_id_iff lmProj.{0}).2 LMToAssTests.isInfinityOperad_lmProj

/-- A map from a simplicial set without vertices is not a fibration of ∞-operads: its source is
not an ∞-operad, since nothing lies over `⟨0⟩`. -/
theorem not_isFibrationOfOperads_of_isEmpty (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    [IsEmpty (C _⦋0⦌)] : ¬ IsFibrationOfOperads pO q := fun h => by
  obtain ⟨x, -⟩ := h.2.1.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact IsEmpty.false x

/-- The inclusion `x ↦ (x, b)` of an ∞-operad `O` into `O × J`, for `J` the contractible groupoid
on a set `B` and `b` in `B`, is an inner fibration and a map of ∞-operads whose source is an
∞-operad. -/
theorem isOperadMap_lift_id_const {pO : O ⟶ finPointedNerve.{u}} (hO : IsInfinityOperad pO)
    {B : Type u} (b : B) :
    innerFibrations (lift (𝟙 O) (const (ComposableArrows.mk₀ (Codiscrete.mk b))) :
      O ⟶ O ⊗ nerve (Codiscrete B)) ∧
    IsInfinityOperad (lift (𝟙 O) (const (ComposableArrows.mk₀ (Codiscrete.mk b))) ≫
      fst O (nerve (Codiscrete B)) ≫ pO) ∧
    IsOperadMap pO (fst O (nerve (Codiscrete B)) ≫ pO)
      (lift (𝟙 O) (const (ComposableArrows.mk₀ (Codiscrete.mk b)))) := by
  refine ⟨innerFibrations_lift_id_const O _, ?_, lift_fst_assoc _ _ _,
    fun e he => isInertOver_lift_id_const pO _ e he⟩
  rw [lift_fst_assoc, Category.id_comp]
  exact hO

/-- But it is not a fibration of ∞-operads when `B` has a second point `b'`: it is not a
categorical fibration, since the isomorphism from `(x, b)` to `(x, b')` does not lift. So "inner
fibration" cannot replace "categorical fibration" in the definition. -/
theorem not_isFibrationOfOperads_lift_id_const {pO : O ⟶ finPointedNerve.{u}}
    (hO : IsInfinityOperad pO) {B : Type u} {b b' : B} (hb : b ≠ b') :
    ¬ IsFibrationOfOperads (fst O (nerve (Codiscrete B)) ≫ pO)
      (lift (𝟙 O) (const (ComposableArrows.mk₀ (Codiscrete.mk b)))) := fun h => by
  obtain ⟨x, -⟩ := hO.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact not_isIsofibration_lift_id_const x hb h.1

/-- The inclusion of `Triv^⊗` into the nerve of the maps of `Fin∗` under which every point other
than the base point has at most one preimage, without the maps from `⟨0⟩` to a non-zero object,
is a categorical fibration whose source is an ∞-operad. -/
theorem isIsofibration_triv_idleAwayFromZero :
    IsIsofibration (Subcomplex.homOfLE
      (arrowsSubcomplex.mono.{u} FinPointed.idleAwayFromZero_of_inert)) ∧
    IsInfinityOperad (Subcomplex.homOfLE
      (arrowsSubcomplex.mono.{u} FinPointed.idleAwayFromZero_of_inert) ≫
        (arrowsSubcomplex.{u} FinPointed.idleAwayFromZero).ι) := by
  refine ⟨arrowsSubcomplex.isIsofibration_homOfLE FinPointed.inert_id FinPointed.inert_comp
    (fun f _ => FinPointed.inert_of_isIso f) _, ?_⟩
  rw [Subcomplex.homOfLE_ι]
  exact arrowsSubcomplex.isInfinityOperad_ι_inert

/-- But it is not a fibration of ∞-operads: the inert edge `⟨1⟩ → ⟨0⟩` of `Triv^⊗` is sent to an
edge over an inert map that is not coCartesian in the target, where the zero map of `⟨1⟩` does
not factor through it. So it is not enough that inert edges go to edges over inert maps. -/
theorem not_isFibrationOfOperads_triv_idleAwayFromZero :
    ¬ IsFibrationOfOperads (arrowsSubcomplex.{u} FinPointed.idleAwayFromZero).ι
      (Subcomplex.homOfLE (arrowsSubcomplex.mono FinPointed.idleAwayFromZero_of_inert)) := by
  intro h
  let g : FinPointed.of 1 ⟶ FinPointed.of 0 :=
    FinPointed.ofPartial fun _ : Fin 1 => (none : Option (Fin 0))
  let e : (arrowsSubcomplex.{u} FinPointed.inert : SSet.{u}) _⦋1⦌ :=
    ⟨finStarEdge g, (arrowsSubcomplex.mem_one_iff FinPointed.inert_id _).2
      FinPointed.inert_not_isActive_toZero.1⟩
  have he : IsInertOver (Subcomplex.homOfLE
      (arrowsSubcomplex.mono.{u} FinPointed.idleAwayFromZero_of_inert) ≫
        (arrowsSubcomplex.{u} FinPointed.idleAwayFromZero).ι) e := by
    rw [Subcomplex.homOfLE_ι]
    exact ⟨FinPointed.inert_not_isActive_toZero.1,
      arrowsSubcomplex.isCocartesianEdge_ι FinPointed.inert_id _
        (arrowsSubcomplex.cancel_of_simplex FinPointed.inert_of_comp e.1
          FinPointed.inert_not_isActive_toZero.1)⟩
  let z : FinPointed.of 0 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun i : Fin 0 => i.elim0
  exact FinPointed.not_idleAwayFromZero_zeroTo z
    (arrowsSubcomplex.cancel_of_isCocartesianEdge FinPointed.idleAwayFromZero_id g _ rfl
      (h.2.2.1 e he).2 z (FinPointed.idleAwayFromZero_toZero_comp z))

end SSet.FibrationOfOperadsTests

/-! ### Left module objects over an algebra -/

namespace SSet.LeftModuleObjectsTests

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

variable {C : SSet.{u}} (q : C ⟶ lmNerve.{u})

/-- Vertices of a pullback with the same two components are equal. -/
theorem pullback_vertex_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {v w : (pullback f g) _⦋0⦌} (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w :=
  yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₁])
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₂]))

/-- The vertex of a pullback with given components. -/
noncomputable def pullbackVertex {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X _⦋0⦌)
    (y : Y _⦋0⦌) (h : f.app _ x = g.app _ y) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]))

theorem pullbackVertex_fst {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (x : X _⦋0⦌)
    (y : Y _⦋0⦌) (h : f.app _ x = g.app _ y) :
    (pullback.fst f g).app _ (pullbackVertex x y h) = x := by
  rw [pullbackVertex, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- A vertex of the simplicial set of sections is determined by its section. -/
theorem toHom_injective {A S : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} :
    Function.Injective (relativeFunctorSpace.toHom (f := f) (q := p)) := by
  intro v w h
  refine pullback_vertex_ext ?_ (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex] at h
  have hiso : IsIso (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)) :=
    ⟨fst A Δ[0], lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact yonedaEquiv.symm.injective (uncurry_injective ((cancel_epi _).1 h))

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := sq.w.symm.trans (Category.comp_id _)
        fac_right := Category.comp_id _ }⟩⟩

/-- A `q`-coCartesian edge over a `p`-coCartesian edge is `q ≫ p`-coCartesian. -/
theorem isCocartesianEdge_comp {C D B : SSet.{u}} (q : C ⟶ D) (p : D ⟶ B) (x : C _⦋1⦌)
    (hq : IsCocartesianEdge q x) (hp : IsCocartesianEdge p (q.app _ x)) :
    IsCocartesianEdge (q ≫ p) x := by
  intro n σ τ hσ sq
  have sq₁ : CommSq (σ ≫ q) Λ[n + 2, 0].ι p τ := ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨⟨l₁⟩⟩ := hp n (σ ≫ q) τ (by rw [← hσ]; rfl) sq₁
  obtain ⟨⟨l⟩⟩ := hq n σ l₁.l hσ ⟨l₁.fac_left.symm⟩
  exact ⟨⟨⟨l.l, l.fac_left, by rw [← Category.assoc, l.fac_right, l₁.fac_right]⟩⟩⟩

/-- An edge of `X ×_Z Y` with `f`-coCartesian first component is coCartesian over `Y`. -/
theorem isCocartesianEdge_pullback_snd {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {w : (pullback f g) _⦋1⦌} (h : IsCocartesianEdge f ((pullback.fst f g).app _ w)) :
    IsCocartesianEdge (pullback.snd f g) w := by
  intro n σ τ hσ sq
  obtain ⟨⟨l₁⟩⟩ := h n (σ ≫ pullback.fst f g) (τ ≫ g) (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨⟨pullback.lift l₁.l τ l₁.fac_right, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, l₁.fac_left]
  · rw [Category.assoc, pullback.lift_snd, sq.w]

/-! #### Left module objects over an algebra: general facts -/

/-- The restriction of a left module object to `Assoc^⊗` is its composite with
`Assoc^⊗ ⟶ LM^⊗`: the section of the restriction, followed by the projection
`O ×_{LM} Assoc ⟶ O`, is the section of the module along `Assoc^⊗ ⟶ LM^⊗`. -/
theorem toHom_leftModuleRestriction (v : (leftModuleObjects q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((leftModuleRestriction q).app _ v) ≫ pullback.fst q assToLM =
      assToLM ≫ relativeFunctorSpace.toHom v.1 := by
  have hv : v.1 = (leftModuleObjects q).ι.app _ v := rfl
  rw [hv, relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex]
  simp only [← yonedaEquiv_symm_comp, Category.assoc]
  have key : ∀ {X : SSet.{u}} (g : X ⟶ (ihom lmNerve.{u}).obj C),
      uncurry (g ≫ (pre assToLM).app C) = assToLM ▷ X ≫ uncurry g := fun g => by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
      ← uncurry_eq]
  have key3 : ∀ {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
      (c : Z ⟶ (ihom lmNerve.{u}).obj C),
      uncurry (a ≫ b ≫ c ≫ (pre assToLM).app C) = assToLM ▷ X ≫ uncurry (a ≫ b ≫ c) :=
    fun a b c => by rw [← key]; simp only [Category.assoc]
  rw [leftModuleRestriction, pullback.lift_fst, uncurry_natural_left, uncurry_curry,
    Category.assoc, pullback.lift_fst, ← uncurry_natural_left, key3, ← Category.assoc,
    lift_whiskerRight, ← Category.assoc assToLM, comp_lift, Category.id_comp,
    Category.comp_id assToLM]
  congr 2

variable {q}

/-- An object of `LMod_A(M)` is a left module object whose restriction to `Assoc^⊗` is `A`. -/
theorem leftModuleRestriction_app_fst {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (N : (leftModuleObjectsOver q A) _⦋0⦌) :
    (leftModuleRestriction q).app _
      ((pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N) = A.1 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := leftModuleRestriction q) (g := const (X := Δ[0]) A.1))
      (op ⦋0⦌)) N).trans (SSet.AssociativeSanity.const_app_zero _ _)

/-- The objects of `LMod_A(M)` are exactly the left module objects whose restriction to
`Assoc^⊗` is `A`: such a module object comes from exactly one object of `LMod_A(M)`, and no
other module object comes from one. -/
theorem existsUnique_fst_eq_iff {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (M : (leftModuleObjects q : SSet.{u}) _⦋0⦌) :
    (∃! N : (leftModuleObjectsOver q A) _⦋0⦌,
      (pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N = M) ↔
      (leftModuleRestriction q).app _ M = A.1 := by
  refine ⟨fun ⟨N, hN, _⟩ => hN ▸ leftModuleRestriction_app_fst N, fun h => ?_⟩
  refine ⟨pullbackVertex M (stdSimplex.obj₀Equiv.symm 0)
    (h.trans (SSet.AssociativeSanity.const_app_zero _ _).symm), pullbackVertex_fst _ _ _,
    fun N hN => pullback_vertex_ext (hN.trans (pullbackVertex_fst _ _ _).symm)
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))⟩

variable (q) in
/-- For every map `q : C^⊗ ⟶ LM^⊗`, with no assumption on it, the restriction to `Assoc^⊗` of a
left module object is an algebra object: it carries inert edges to inert edges. So every left
module object is a module over exactly one algebra. -/
theorem leftModuleRestriction_isAlgebra (M : (leftModuleObjects q : SSet.{u}) _⦋0⦌) :
    (leftModuleRestriction q).app _ M ∈ (assocAlgebras (lmAlgebraProj q)).obj (op ⦋0⦌) :=
  SSet.AssociativeSanity.mem_largestWith_zero fun e he => by
    have hs : (lmAlgebraProj q).app _ ((relativeFunctorSpace.toHom
        ((leftModuleRestriction q).app _ M)).app _ e) = e :=
      congrArg (fun φ => φ.app _ e)
        (SSet.AssociativeSanity.toHom_comp' ((leftModuleRestriction q).app _ M))
    have hfst : (pullback.fst q assToLM).app _ ((relativeFunctorSpace.toHom
        ((leftModuleRestriction q).app _ M)).app _ e) =
          (relativeFunctorSpace.toHom M.1).app _ (assToLM.app _ e) :=
      congrArg (fun φ => φ.app _ e) (toHom_leftModuleRestriction q M)
    refine ⟨?_, isCocartesianEdge_comp _ assProj _ (isCocartesianEdge_pullback_snd ?_)
      (by rw [hs]; exact he.2)⟩
    · change FinPointed.inert (assProj.app _ ((lmAlgebraProj q).app _ _)).down.hom
      rw [hs]
      exact he.1
    · rw [hfst]
      exact isCocartesianEdge_app_assToLM q _ (SSet.AssociativeSanity.toHom_comp' M.1)
        (SSet.AssociativeSanity.of_mem_largestWith M.2) he

variable (q) in
/-- A left module object is a module over an algebra, its restriction to `Assoc^⊗`, for every
map `q` to `LM^⊗`. -/
theorem exists_leftModuleObjectsOver (M : (leftModuleObjects q : SSet.{u}) _⦋0⦌) :
    ∃ (A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌)
      (N : (leftModuleObjectsOver q A) _⦋0⦌),
      (pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N = M := by
  let A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌ :=
    ⟨_, leftModuleRestriction_isAlgebra q M⟩
  obtain ⟨N, hN, -⟩ := (existsUnique_fst_eq_iff (A := A) M).2 rfl
  exact ⟨A, N, hN⟩

/-- The left module object underlying an object of `LMod_A(M)` is a section of `q`. -/
theorem toHom_fst_comp {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (N : (leftModuleObjectsOver q A) _⦋0⦌) :
    relativeFunctorSpace.toHom
      ((pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N).1 ≫ q = 𝟙 _ :=
  SSet.AssociativeSanity.toHom_comp' _

/-- The section underlying an object of `LMod_A(M)` carries inert edges of `LM^⊗` to inert
edges. -/
theorem isInertOver_toHom_fst_app {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (N : (leftModuleObjectsOver q A) _⦋0⦌) (e : lmNerve.{u} _⦋1⦌) (he : IsInertOver lmProj e) :
    IsInertOver (q ≫ lmProj) ((relativeFunctorSpace.toHom
      ((pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N).1).app _ e) :=
  SSet.AssociativeSanity.of_mem_largestWith
    ((pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N).2 e he

/-- The section underlying an object of `LMod_A(M)` restricts, along `Assoc^⊗ ⟶ LM^⊗`, to the
section of the algebra `A`. -/
theorem assToLM_comp_toHom_fst {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (N : (leftModuleObjectsOver q A) _⦋0⦌) :
    assToLM ≫ relativeFunctorSpace.toHom
        ((pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N).1 =
      relativeFunctorSpace.toHom A.1 ≫ pullback.fst q assToLM := by
  rw [← toHom_leftModuleRestriction, leftModuleRestriction_app_fst]

/-! #### Examples: discrete opfibrations over `LM^⊗` -/

variable (q) in
/-- If every edge of `O^⊗` is `q`-coCartesian, the restriction to `Assoc^⊗` of a left module
object is an associative algebra object. -/
theorem leftModuleRestriction_mem_assocAlgebras (hq : ∀ e, IsCocartesianEdge q e)
    (M : (leftModuleObjects q : SSet.{u}) _⦋0⦌) :
    (leftModuleRestriction q).app _ M ∈ (assocAlgebras (lmAlgebraProj q)).obj (op ⦋0⦌) :=
  SSet.AssociativeSanity.mem_largestWith_zero fun e he => by
    have hs : (lmAlgebraProj q).app _ ((relativeFunctorSpace.toHom
        ((leftModuleRestriction q).app _ M)).app _ e) = e :=
      congrArg (fun φ => φ.app _ e)
        (SSet.AssociativeSanity.toHom_comp' ((leftModuleRestriction q).app _ M))
    refine ⟨?_, isCocartesianEdge_comp _ assProj _ (isCocartesianEdge_pullback_snd (hq _))
      (by rw [hs]; exact he.2)⟩
    change FinPointed.inert (assProj.app _ ((lmAlgebraProj q).app _ _)).down.hom
    rw [hs]
    exact he.1

variable (q) in
/-- A section of `q` is a left module object as soon as every edge of `O^⊗` is
`q`-coCartesian. -/
noncomputable def moduleOfSection (hq : ∀ e, IsCocartesianEdge q e) (s : lmNerve.{u} ⟶ C)
    (hs : s ≫ q = 𝟙 _) : (leftModuleObjects q : SSet.{u}) _⦋0⦌ :=
  ⟨relativeFunctorSpace.vertexOfHom s hs, SSet.AssociativeSanity.mem_largestWith_zero
    fun e he => by
      rw [SSet.AssociativeSanity.toHom_vertexOfHom]
      have h : q.app _ (s.app _ e) = e := congrArg (fun φ => φ.app _ e) hs
      exact ⟨by rw [NatTrans.comp_app_apply, h]; exact he.1,
        isCocartesianEdge_comp q lmProj _ (hq _) (by rw [h]; exact he.2)⟩⟩

/-- The section underlying `moduleOfSection` is the given section. -/
theorem toHom_moduleOfSection (hq : ∀ e, IsCocartesianEdge q e) (s : lmNerve.{u} ⟶ C)
    (hs : s ≫ q = 𝟙 _) : relativeFunctorSpace.toHom (moduleOfSection q hq s hs).1 = s :=
  SSet.AssociativeSanity.toHom_vertexOfHom s hs

/-- `LM^⊗` over itself: the identity is a left module object over its restriction to
`Assoc^⊗`. -/
theorem exists_leftModuleObjectsOver_id :
    ∃ (A : (assocAlgebras (lmAlgebraProj (𝟙 lmNerve.{u})) : SSet.{u}) _⦋0⦌)
      (N : (leftModuleObjectsOver (𝟙 lmNerve.{u}) A) _⦋0⦌),
      relativeFunctorSpace.toHom
        ((pullback.fst _ _ : leftModuleObjectsOver (𝟙 lmNerve.{u}) A ⟶ _).app _ N).1 = 𝟙 _ := by
  let M := moduleOfSection (𝟙 lmNerve.{u}) isCocartesianEdge_id (𝟙 _) (Category.id_comp _)
  let A : (assocAlgebras (lmAlgebraProj (𝟙 lmNerve.{u})) : SSet.{u}) _⦋0⦌ :=
    ⟨_, leftModuleRestriction_mem_assocAlgebras _ isCocartesianEdge_id M⟩
  obtain ⟨N, hN, -⟩ := (existsUnique_fst_eq_iff (A := A) M).2 rfl
  exact ⟨A, N, by rw [hN]; exact toHom_moduleOfSection _ _ _⟩

/-! #### Example: the monoid `ℤ` acting on itself by addition -/

section Integers

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

/-- The labels `0` at the algebra places and `m` at the module place. -/
def lab (m : ℤ) (x : LM) : Fin x.n → ℤ := fun i => if x.col i = .m then m else 0

/-- Summing the labels `lab m` along a morphism of `LM^⊗` gives the labels `lab m`: `0` is the
unit of `(ℤ, +)` and acts trivially. -/
theorem push_lab (m : ℤ) {x y : LM} (f : x ⟶ y) : push f.toAss (lab m x) = lab m y := by
  funext j
  obtain ⟨k, hk⟩ := f.coloring j
  have h : (f.toAss.fibre j).map (lab m x) =
      ((f.toAss.fibre j).map x.col).map fun c => if c = .m then m else 0 := by
    rw [List.map_map]
    rfl
  change ((f.toAss.fibre j).map (lab m x)).sum = lab m y j
  rw [h, hk, lab]
  cases y.col j <;> simp

/-- The section `x ↦ (x, lab m x)` of `∫ modF ⟶ LM^⊗`. -/
def secZ (m : ℤ) : LM ⥤ Ob where
  obj x := modF.elementsMk x (lab m x)
  map f := CategoryOfElements.homMk _ _ f (push_lab m f)

/-- The section `x ↦ (x, lab m x)` on nerves. -/
def sZ (m : ℤ) : lmNerve.{0} ⟶ nerve Ob := down (nerve LM) ≫ nerveMap (secZ m)

theorem sZ_comp_qZ (m : ℤ) : sZ m ≫ qZ = 𝟙 _ := rfl

/-- Every edge of `N(∫ modF)` is `qZ`-coCartesian: `∫ modF ⟶ LM^⊗` is a discrete
opfibration. -/
theorem isCocartesianEdge_qZ (e : (nerve Ob) _⦋1⦌) : IsCocartesianEdge qZ e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ fun {z} g β hβ => ?_)
  have hb : modF.map β y.2 = z.2 := by
    have e0 : modF.map β y.2 = modF.map β (modF.map f.1 x.2) := congrArg (modF.map β) f.2.symm
    have e1 : modF.map β (modF.map f.1 x.2) = modF.map (f.1 ≫ β) x.2 :=
      (Functor.map_comp_apply modF f.1 β x.2).symm
    have e2 : modF.map (f.1 ≫ β) x.2 = modF.map g.1 x.2 :=
      congrArg (fun φ => modF.map φ x.2) hβ
    exact e0.trans (e1.trans (e2.trans g.2))
  exact ⟨⟨β, hb⟩, ⟨CategoryOfElements.ext _ _ _ hβ, rfl⟩,
    fun h ⟨_, hh⟩ => CategoryOfElements.ext _ _ _ hh⟩

/-- The integer `m` as a left module object of `ℤ`. -/
noncomputable def moduleZ (m : ℤ) : (leftModuleObjects qZ : SSet.{0}) _⦋0⦌ :=
  moduleOfSection qZ isCocartesianEdge_qZ (sZ m) (sZ_comp_qZ m)

/-- The algebra object `0` of `(ℤ, +)`: the restriction of the module `0` to `Assoc^⊗`. -/
noncomputable def algebraZ : (assocAlgebras (lmAlgebraProj qZ) : SSet.{0}) _⦋0⦌ :=
  ⟨_, leftModuleRestriction_mem_assocAlgebras qZ isCocartesianEdge_qZ (moduleZ 0)⟩

/-- On `Assoc^⊗` the sections `sZ m` do not depend on `m`: all the labels are `0`. -/
theorem assToLM_comp_sZ (m : ℤ) : assToLM ≫ sZ m = assToLM ≫ sZ 0 := rfl

/-- Every integer `m` is a left module over the algebra `0`: `LMod_0(ℤ)` has an object whose
section carries the labels `0` at the algebra places and `m` at the module place. -/
theorem exists_leftModuleObjectsOver_integers (m : ℤ) :
    ∃ N : (leftModuleObjectsOver qZ algebraZ) _⦋0⦌, relativeFunctorSpace.toHom
      ((pullback.fst _ _ : leftModuleObjectsOver qZ algebraZ ⟶ _).app _ N).1 = sZ m := by
  have h : (leftModuleRestriction qZ).app _ (moduleZ m) = algebraZ.1 := by
    change _ = (leftModuleRestriction qZ).app _ (moduleZ 0)
    refine toHom_injective (pullback.hom_ext ?_ ?_)
    · rw [toHom_leftModuleRestriction, toHom_leftModuleRestriction, moduleZ, moduleZ,
        toHom_moduleOfSection, toHom_moduleOfSection, assToLM_comp_sZ]
    · exact (SSet.AssociativeSanity.toHom_comp' _).trans
        (SSet.AssociativeSanity.toHom_comp' _).symm
  obtain ⟨N, hN, -⟩ := (existsUnique_fst_eq_iff (moduleZ m)).2 h
  exact ⟨N, by rw [hN]; exact toHom_moduleOfSection _ _ _⟩

/-- The object of `M = ℤ` underlying the module `sZ m` is the integer `m`. -/
theorem sZ_app_lmVertex_m (m : ℤ) :
    (sZ m).app _ (lmVertex (LM.ofColor .m)) = vx (LM.ofColor .m) fun _ => m :=
  rfl

/-- The algebra object underlying the module `sZ m` is `0`, whatever `m` is. -/
theorem sZ_app_lmVertex_a (m : ℤ) :
    (sZ m).app _ (lmVertex (LM.ofColor .a)) = vx (LM.ofColor .a) fun _ => 0 :=
  rfl

/-- Different integers give different module objects. -/
theorem sZ_injective : Function.Injective sZ := fun m m' h => by
  have h' := (sZ_app_lmVertex_m m).symm.trans
    ((congrArg (fun φ => φ.app _ (lmVertex (LM.ofColor .m))) h).trans (sZ_app_lmVertex_m m'))
  have h'' : modF.elementsMk (LM.ofColor .m) (fun _ => m) =
      modF.elementsMk (LM.ofColor .m) fun _ => m' := nerveEquiv.symm.injective h'
  exact congrFun (eq_of_heq (Sigma.mk.inj h'').2) (0 : Fin 1)

/-- The unit `⟨0⟩ → a` of `LM^⊗`. -/
def unitA : lm0 ⟶ LM.ofColor .a :=
  ⟨Ass.ofOrdering [] List.nodup_nil, fun _ => ⟨0, rfl⟩⟩

/-- A morphism of `∫ modF` from an object over `⟨0⟩` carries the labels of its target to `0`:
the unit of `(ℤ, +)` is `0`. -/
theorem snd_eq_zero_of_hom {X Y : Ob} (φ : X ⟶ Y) (hX : X.1.n = 0) (j : Fin Y.1.n) :
    Y.2 j = 0 := by
  have h : (φ.1.toAss.fibre j) = [] := by
    cases hl : φ.1.toAss.fibre j with
    | nil => rfl
    | cons i l => exact (Fin.cast hX i).elim0
  have h' := congrFun φ.2 j
  change ((φ.1.toAss.fibre j).map X.2).sum = Y.2 j at h'
  rw [← h', h]
  rfl

/-- Non-instance: `1` is not an algebra object of `(ℤ, +)`, and no left module object of `ℤ`
has the label `1` at the algebra place. -/
theorem not_exists_leftModuleObjectsOver_integers_one :
    ¬ ∃ (A : (assocAlgebras (lmAlgebraProj qZ) : SSet.{0}) _⦋0⦌)
      (N : (leftModuleObjectsOver qZ A) _⦋0⦌),
      (relativeFunctorSpace.toHom
        ((pullback.fst _ _ : leftModuleObjectsOver qZ A ⟶ _).app _ N).1).app _
          (lmVertex (LM.ofColor .a)) = vx (LM.ofColor .a) fun _ => 1 := by
  rintro ⟨A, N, hN⟩
  set s := relativeFunctorSpace.toHom
    ((pullback.fst _ _ : leftModuleObjectsOver qZ A ⟶ _).app _ N).1 with hs
  have hsq : s ≫ qZ = 𝟙 _ := toHom_fst_comp N
  let e : ComposableArrows Ob 1 := s.app (op ⦋1⦌) (lmEdge unitA)
  have hδ₀ : lmNerve.{0}.δ 0 (lmEdge unitA) = lmVertex (LM.ofColor .a) :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have hδ₁ : lmNerve.{0}.δ 1 (lmEdge unitA) = lmVertex lm0 :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have h1 : (nerve Ob).δ 0 e = vx (LM.ofColor .a) fun _ => 1 :=
    (SSet.δ_naturality_apply s 0 (lmEdge unitA)).symm.trans ((congrArg (s.app _) hδ₀).trans hN)
  have h0 : qZ.app _ ((nerve Ob).δ 1 e) = lmVertex lm0 :=
    (congrArg (qZ.app _) ((SSet.δ_naturality_apply s 1 (lmEdge unitA)).symm.trans
      (congrArg (s.app _) hδ₁))).trans (congrArg (fun φ => φ.app _ (lmVertex lm0)) hsq)
  have hX : (e.obj 0).1.n = 0 := congrArg (fun v => (v.down.obj 0).n) h0
  have hY : e.obj 1 = modF.elementsMk (LM.ofColor .a) fun _ => 1 :=
    congrArg (fun v : ComposableArrows Ob 0 => v.obj 0) h1
  have key : ∀ Y : Ob, Y = modF.elementsMk (LM.ofColor .a) (fun _ => 1) →
      (∀ j, Y.2 j = 0) → False := by
    rintro _ rfl h
    exact one_ne_zero (h (0 : Fin 1))
  exact key _ hY (snd_eq_zero_of_hom e.hom hX)

/-- The monoid `ℤ` acting on itself by addition exhibits `ℤ` as weakly enriched over `ℤ`. -/
theorem nonempty_weakEnrichment_integers :
    Nonempty (WeakEnrichment (lmAlgebraProj qZ) (lmModuleFiber qZ)) :=
  ⟨weakEnrichmentZ⟩

end Integers

/-! #### Example: modules with a non-trivial action, and maps between them

The one-object monoidal category with endomorphism monoid `(ℤ, +)` acting on itself. An
algebra is given by an integer `m`, the label of the multiplication, with unit labelled `-m`;
the translation by `m` is a left module over it, with action labelled `m`; the endomorphisms
of this module are all the translations `c`. -/

section Translations

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

/-- Pushing labels forward respects sums. -/
theorem push_add {x y : ℕ} (f : Ass.Hom x y) (a b : Fin x → ℤ) :
    push f (a + b) = push f a + push f b :=
  funext fun j => List.sum_map_add (l := f.fibre j) (f := a) (g := b)

/-- Pushing zero labels forward gives zero. -/
theorem push_zero {x y : ℕ} (f : Ass.Hom x y) : push f 0 = 0 :=
  funext fun j => List.sum_eq_zero fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    rfl

/-- An object of `LM^⊗`, regarded as an object of the one-object monoidal category `Bℤ` with the
one module colour on which it acts. -/
structure Trans : Type where
  base : LM

/-- A morphism is a morphism of `LM^⊗` with an integer at each place of its target. -/
@[ext] structure Trans.Hom (x y : Trans) where
  map : x.base ⟶ y.base
  label : Fin y.base.n → ℤ

instance : Category Trans where
  Hom := Trans.Hom
  id x := ⟨𝟙 _, 0⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, ψ.label + push ψ.map.toAss φ.label⟩
  id_comp φ := Trans.Hom.ext (Category.id_comp φ.map) (by
    change φ.label + push φ.map.toAss 0 = φ.label
    rw [push_zero, add_zero])
  comp_id {_ y} φ := Trans.Hom.ext (Category.comp_id φ.map) (by
    change 0 + push (LM.Hom.toAss (𝟙 y.base)) φ.label = φ.label
    rw [zero_add]
    exact ConcreteCategory.congr_hom (modF.map_id y.base) φ.label)
  assoc φ ψ χ := Trans.Hom.ext (Category.assoc φ.map ψ.map χ.map) (by
    change χ.label + push χ.map.toAss (ψ.label + push ψ.map.toAss φ.label) =
      (χ.label + push χ.map.toAss ψ.label) + push (ψ.map ≫ χ.map).toAss φ.label
    rw [push_add, add_assoc]
    exact congrArg (fun t => χ.label + (push χ.map.toAss ψ.label + t))
      (ConcreteCategory.congr_hom (modF.map_comp ψ.map χ.map) φ.label).symm)

/-- The projection to `LM^⊗`. -/
def Trans.forget : Trans ⥤ LM where
  obj := Trans.base
  map := Trans.Hom.map

/-- The projection on nerves. -/
def qT : nerve Trans ⟶ lmNerve.{0} := nerveMap Trans.forget ≫ up (nerve LM)

/-- The projection is a fibration in groupoids: every edge is coCartesian. -/
theorem isCocartesianEdge_qT (e : (nerve Trans) _⦋1⦌) : IsCocartesianEdge qT e := by
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ fun {z} g β hβ => ?_)
  change y.base ⟶ z.base at β
  refine ⟨(⟨β, g.label - push β.toAss φ.label⟩ : Trans.Hom y z),
    ⟨Trans.Hom.ext hβ (sub_add_cancel _ _), rfl⟩, fun h hh => ?_⟩
  obtain ⟨h1, rfl⟩ := hh
  exact Trans.Hom.ext rfl (eq_sub_of_add_eq (congrArg Trans.Hom.label h1))

/-- The labels of the algebra and module `m`: a morphism is labelled `(l - 1) m` at a place over
which it has `l` inputs. -/
def mulLabel (m : ℤ) {x y : LM} (f : x ⟶ y) : Fin y.n → ℤ :=
  fun j => (((f.toAss.fibre j).length : ℤ) - 1) * m

/-- The labels `mulLabel m` compose. -/
theorem mulLabel_comp (m : ℤ) {x y z : LM} (f : x ⟶ y) (g : y ⟶ z) :
    mulLabel m g + push g.toAss (mulLabel m f) = mulLabel m (f ≫ g) := by
  funext k
  change (((g.toAss.fibre k).length : ℤ) - 1) * m + ((g.toAss.fibre k).map (mulLabel m f)).sum =
    ((((g.toAss.fibre k).flatMap f.toAss.fibre).length : ℤ) - 1) * m
  induction g.toAss.fibre k with
  | nil => simp
  | cons j l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append, Nat.cast_add, Nat.cast_one, mulLabel] at ih ⊢
    linear_combination ih

/-- From time `0` to time `1` the morphisms are followed by the translation by `c` at the module
places. -/
def transFun (m c : ℤ) : LM × ULift.{0} (Fin 2) ⥤ Trans where
  obj p := ⟨p.1⟩
  map {p p'} φ := ⟨φ.1, mulLabel m φ.1 +
    lab (((p'.2.down : ℕ) : ℤ) * c - ((p.2.down : ℕ) : ℤ) * c) p'.1⟩
  map_id p := Trans.Hom.ext rfl (funext fun j => by
    change ((([j] : List _).length : ℤ) - 1) * m + lab _ p.1 j = (0 : ℤ)
    simp [lab])
  map_comp {p p' p''} φ ψ := Trans.Hom.ext rfl (by
    change mulLabel m (φ.1 ≫ ψ.1) + lab _ p''.1 =
      (mulLabel m ψ.1 + lab _ p''.1) + push ψ.1.toAss (mulLabel m φ.1 + lab _ p'.1)
    rw [push_add, push_lab, ← mulLabel_comp]
    funext j
    simp only [Pi.add_apply, lab]
    split_ifs <;> ring)

/-- The functor `transFun m c` on nerves: a map over `LM^⊗` parametrised by an interval. -/
def transHtpy (m c : ℤ) : lmNerve.{0} ⊗ Δ[1] ⟶ nerve Trans where
  app n := ↾fun p => Functor.prod' p.1.down ((stdSimplex.isoNerve.{0} 1).hom.app n p.2) ⋙
    transFun m c

/-- The interval of maps lies over `LM^⊗`. -/
theorem transHtpy_comp_qT (m c : ℤ) : transHtpy m c ≫ qT = fst _ _ := rfl

/-- The section `x ↦ x` with labels `mulLabel m`: the module `m`. -/
def sT (m : ℤ) : lmNerve.{0} ⟶ nerve Trans :=
  lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transHtpy m 0

/-- The module `m` is a section. -/
theorem sT_comp_qT (m : ℤ) : sT m ≫ qT = 𝟙 _ := rfl

/-- The translation by `m` as a left module object. -/
noncomputable def moduleT (m : ℤ) : (leftModuleObjects qT : SSet.{0}) _⦋0⦌ :=
  moduleOfSection qT isCocartesianEdge_qT (sT m) (sT_comp_qT m)

/-- The algebra `m`: the restriction of the module `m`. -/
noncomputable def algebraT (m : ℤ) : (assocAlgebras (lmAlgebraProj qT) : SSet.{0}) _⦋0⦌ :=
  ⟨_, leftModuleRestriction_mem_assocAlgebras qT isCocartesianEdge_qT (moduleT m)⟩

/-- The action of the algebra `m` on its module is the translation by `m`, so it is not trivial
for `m ≠ 0`, and so is the multiplication of the algebra. -/
theorem sT_label_act (m : ℤ) :
    (((sT m).app _ (lmEdge (LM.act 1)) : ComposableArrows Trans 1).hom).label = fun _ => m := by
  funext j
  change (((((List.finRange 1).map Fin.castSucc ++ [Fin.last 1]).length : ℤ) - 1) * m +
    lab (((0 : ℕ) : ℤ) * 0 - ((0 : ℕ) : ℤ) * 0) (LM.ofColor .m) j = m)
  simp [lab, LM.ofColor]

/-- The translation by `m` is a left module over the algebra `m`. -/
theorem exists_leftModuleObjectsOver_translations (m : ℤ) :
    ∃ N : (leftModuleObjectsOver qT (algebraT m)) _⦋0⦌, relativeFunctorSpace.toHom
      ((pullback.fst _ _ : leftModuleObjectsOver qT (algebraT m) ⟶ _).app _ N).1 = sT m := by
  obtain ⟨N, hN, -⟩ := (existsUnique_fst_eq_iff (A := algebraT m) (moduleT m)).2 rfl
  exact ⟨N, by rw [hN]; exact toHom_moduleOfSection _ _ _⟩

/-- The multiplication `a ⊗ a → a` of `LM^⊗`. -/
def assMul : (Ass.toLM.obj (2 : ℕ)) ⟶ Ass.toLM.obj (1 : ℕ) :=
  Ass.toLM.map (Ass.ofOrdering [0, 1] (by decide))

/-- The translation by `m` is no module over the algebra `m'` for `m' ≠ m`. -/
theorem not_exists_leftModuleObjectsOver_translations {m m' : ℤ} (h : m ≠ m') :
    ¬ ∃ N : (leftModuleObjectsOver qT (algebraT m')) _⦋0⦌, relativeFunctorSpace.toHom
      ((pullback.fst _ _ : leftModuleObjectsOver qT (algebraT m') ⟶ _).app _ N).1 = sT m := by
  rintro ⟨N, hN⟩
  have h1 : assToLM ≫ sT m = assToLM ≫ sT m' := by
    have hA : relativeFunctorSpace.toHom (algebraT m').1 ≫ pullback.fst qT assToLM =
        assToLM ≫ sT m' := by
      rw [algebraT, toHom_leftModuleRestriction, moduleT, toHom_moduleOfSection]
    exact hN ▸ (assToLM_comp_toHom_fst N).trans hA
  have h2 := congrArg (fun φ : assNerve.{0} ⟶ nerve Trans =>
    (⟨_, ((φ.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁
      (Ass.ofOrdering [0, 1] (by decide) : (show Assoc from (2 : ℕ)) ⟶ (1 : ℕ)))) :
        ComposableArrows Trans 1).hom).label⟩ : Σ n, Fin n → ℤ)) h1
  have h3 : mulLabel m assMul + lab (((0 : ℕ) : ℤ) * 0 - ((0 : ℕ) : ℤ) * 0) _ =
      mulLabel m' assMul + lab (((0 : ℕ) : ℤ) * 0 - ((0 : ℕ) : ℤ) * 0) _ :=
    eq_of_heq (Sigma.mk.inj h2).2
  have h4 := congrFun h3 (0 : Fin 1)
  change ((([(0 : Fin 2), 1]).length : ℤ) - 1) * m + _ =
    ((([(0 : Fin 2), 1]).length : ℤ) - 1) * m' + _ at h4
  simp [lab, Ass.toLM] at h4
  exact h h4

/-- A map to the sections of `q` all of whose edges are coCartesian lands in the left module
objects. -/
theorem range_le_leftModuleObjects {C : SSet.{u}} {q : C ⟶ lmNerve.{u}} (hq : ∀ e, IsCocartesianEdge q e) {X : SSet.{u}}
    (φ : X ⟶ relativeFunctorSpace (𝟙 lmNerve.{u}) q) :
    Subcomplex.range φ ≤ leftModuleObjects q :=
  le_sSup fun v _ e he => by
    have h : q.app _ ((relativeFunctorSpace.toHom v).app _ e) = e :=
      congrArg (fun ψ => ψ.app _ e) (SSet.AssociativeSanity.toHom_comp' v)
    exact ⟨by rw [NatTrans.comp_app_apply, h]; exact he.1,
      isCocartesianEdge_comp q lmProj _ (hq _) (by rw [h]; exact he.2)⟩

/-- The translation by `c` as a map from the interval to the left module objects. -/
noncomputable def transMap (m c : ℤ) : Δ[1] ⟶ (leftModuleObjects qT : SSet.{0}) :=
  Subcomplex.lift (pullback.lift (curry (transHtpy m c)) (stdSimplex.isTerminalObj₀.from _) (by
    rw [← curry_natural_right, transHtpy_comp_qT, ← yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc, Category.comp_id]))
    (range_le_leftModuleObjects isCocartesianEdge_qT _)

/-- The restriction of a family of left module objects to `Assoc^⊗`, as a map of the product. -/
theorem uncurry_leftModuleRestriction {C : SSet.{u}} (q : C ⟶ lmNerve.{u}) {X : SSet.{u}}
    (φ : X ⟶ (leftModuleObjects q : SSet.{u})) :
    uncurry ((φ ≫ leftModuleRestriction q) ≫ pullback.fst _ _) ≫ pullback.fst q assToLM =
      assToLM ▷ X ≫ uncurry (φ ≫ (leftModuleObjects q).ι ≫ pullback.fst _ _) := by
  have key : ∀ g : X ⟶ (ihom lmNerve.{u}).obj C,
      uncurry (g ≫ (pre assToLM).app C) = assToLM ▷ X ≫ uncurry g := fun g => by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
      ← uncurry_eq]
  rw [Category.assoc, leftModuleRestriction, pullback.lift_fst, uncurry_natural_left,
    uncurry_curry, Category.assoc, pullback.lift_fst, ← uncurry_natural_left, ← key]
  simp only [Category.assoc]

/-- The second component of the restriction is the projection. -/
theorem uncurry_leftModuleRestriction_snd {C : SSet.{u}} (q : C ⟶ lmNerve.{u}) {X : SSet.{u}}
    (φ : X ⟶ (leftModuleObjects q : SSet.{u})) :
    uncurry ((φ ≫ leftModuleRestriction q) ≫ pullback.fst _ _) ≫ pullback.snd q assToLM =
      fst _ _ := by
  rw [Category.assoc, leftModuleRestriction, pullback.lift_fst, uncurry_natural_left,
    uncurry_curry, Category.assoc, pullback.lift_snd, whiskerLeft_fst]

/-- On `Assoc^⊗` the translations are trivial. -/
theorem assToLM_whiskerRight_transHtpy (m c : ℤ) :
    assToLM ▷ Δ[1] ≫ transHtpy m c = fst _ _ ≫ assToLM ≫ sT m := by
  ext n p
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j φ => ?_
  refine Eq.trans (Trans.Hom.ext rfl (funext fun k => ?_))
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  change mulLabel m _ k + lab _ (Ass.toLM.obj _) k = mulLabel m _ k + lab _ (Ass.toLM.obj _) k
  simp [lab, Ass.toLM]

/-- The map from the interval named by the translation by `c` lies over the algebra `m`. -/
theorem transMap_comp_leftModuleRestriction (m c : ℤ) :
    transMap m c ≫ leftModuleRestriction qT = const (algebraT m).1 := by
  have hA : const (X := Δ[1]) (algebraT m).1 =
      (stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm (moduleT m)) ≫
        leftModuleRestriction qT := by
    rw [Category.assoc, yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, comp_const]
    rfl
  have hM : uncurry ((stdSimplex.isTerminalObj₀.from Δ[1] ≫ yonedaEquiv.symm (moduleT m)) ≫
      (leftModuleObjects qT).ι ≫ pullback.fst _ _) = fst _ _ ≫ sT m := by
    have h : (leftModuleObjects qT).ι.app _ (moduleT m) =
        relativeFunctorSpace.vertexOfHom (sT m) (sT_comp_qT m) := rfl
    rw [Category.assoc, ← Category.assoc (yonedaEquiv.symm _), yonedaEquiv_symm_comp, h,
      relativeFunctorSpace.vertexOfHom, Equiv.symm_apply_apply, pullback.lift_fst,
      uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]
  rw [hA]
  apply pullback.hom_ext
  · apply uncurry_injective
    apply pullback.hom_ext
    · rw [uncurry_leftModuleRestriction, uncurry_leftModuleRestriction, hM, transMap,
        Subcomplex.lift_ι_assoc, pullback.lift_fst, uncurry_curry,
        assToLM_whiskerRight_transHtpy, whiskerRight_fst_assoc]
    · rw [uncurry_leftModuleRestriction_snd, uncurry_leftModuleRestriction_snd]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The translations give pairwise different edges of `LMod_m`, one for each integer `c`: maps
of the module `m` to itself over the identity of the algebra. -/
theorem exists_edges_leftModuleObjectsOver_translations (m : ℤ) :
    ∃ e : ℤ → (Δ[1] ⟶ leftModuleObjectsOver qT (algebraT m)), Function.Injective e := by
  refine ⟨fun c => pullback.lift (transMap m c) (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
  · rw [transMap_comp_leftModuleRestriction, comp_const]
  · intro c c' h
    have h1 : transMap m c = transMap m c' := by
      have := congrArg (fun φ => φ ≫ pullback.fst _ _) h
      simpa only [pullback.lift_fst] using this
    have h2 : transHtpy m c = transHtpy m c' := by
      have := congrArg (fun φ => uncurry (φ ≫ (leftModuleObjects qT).ι ≫ pullback.fst _ _)) h1
      simpa only [transMap, Subcomplex.lift_ι_assoc, pullback.lift_fst, uncurry_curry] using this
    have h3 := congrArg (fun φ : lmNerve.{0} ⊗ Δ[1] ⟶ nerve Trans =>
      (⟨_, ((φ.app (op ⦋1⦌) (lmEdge (𝟙 (LM.ofColor .m)), yonedaEquiv (𝟙 Δ[1])) :
        ComposableArrows Trans 1).hom).label⟩ : Σ n, Fin n → ℤ)) h2
    have h4 : mulLabel m (𝟙 (LM.ofColor .m)) + lab (((1 : ℕ) : ℤ) * c - ((0 : ℕ) : ℤ) * c) _ =
        mulLabel m (𝟙 (LM.ofColor .m)) + lab (((1 : ℕ) : ℤ) * c' - ((0 : ℕ) : ℤ) * c') _ :=
      eq_of_heq (Sigma.mk.inj h3).2
    simpa [lab, LM.ofColor] using congrFun (add_left_cancel h4) (0 : Fin 1)

end Translations

/-- The total space of a weak enrichment has a vertex: it is an ∞-operad, which has an object
over `⟨0⟩`. -/
theorem nonempty_total_of_weakEnrichment {M : SSet.{u}} {p : C ⟶ assNerve.{u}}
    (W : WeakEnrichment p M) : Nonempty (W.total _⦋0⦌) := by
  by_contra h
  have : IsEmpty (W.total _⦋0⦌) := not_nonempty_iff.1 h
  exact FibrationOfOperadsTests.not_isFibrationOfOperads_of_isEmpty lmProj W.q W.isFibration

/-- **The comparisons are equivalences.**  If `M` is weakly enriched over `C`, then the isomorphism
classes of objects of `M` are those of the objects over `m`, and the isomorphism classes of objects
of `C` are those of the objects of the algebra part. -/
theorem vertexIso_of_weakEnrichment {M : SSet.{u}} {p : C ⟶ assNerve.{u}}
    (W : WeakEnrichment p M) :
    (∀ y, ∃ x, VertexIso M (W.toModule.app _ x) y) ∧
      (∀ x x', VertexIso M (W.toModule.app _ x) (W.toModule.app _ x') → VertexIso _ x x') ∧
      (∀ y, ∃ x, VertexIso C (W.toAlgebra.app _ x) y) ∧
      ∀ x x', VertexIso C (W.toAlgebra.app _ x) (W.toAlgebra.app _ x') → VertexIso _ x x' := by
  have h := W.isEquivalence_toModule Δ[0]
  have h' := W.isEquivalence_toAlgebra Δ[0]
  exact ⟨exists_hoIso_of_isEquivalence_hoEHomMap _ h,
    fun _ _ => AdditionalLemmas.nonempty_hoIso_of_fullyFaithful _ h.full h.faithful,
    exists_hoIso_of_isEquivalence_hoEHomMap _ h',
    fun _ _ => AdditionalLemmas.nonempty_hoIso_of_fullyFaithful _ h'.full h'.faithful⟩

end SSet.LeftModuleObjectsTests

/-! ### Morphism objects and exponential objects -/

namespace SSet.EvaluationTests

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad AdditionalLemmas.LoopFamilies

/-! ### Plumbing: functors from `LM^⊗` to sets and their categories of elements -/

section Elements

variable (F : LM ⥤ Type)

/-- The nerve of the category of elements of a functor on `LM^⊗`, over `N(LM^⊗)`. -/
abbrev elementsProj : nerve F.Elements ⟶ lmNerve.{0} :=
  nerveMap (CategoryOfElements.π F) ≫ up (nerve LM)

/-- The forgetful functor from the category of elements to pointed sets. -/
abbrev elementsToFin : F.Elements ⥤ FinPointed :=
  CategoryOfElements.π F ⋙ LM.toAss ⋙ Ass.toFinPointed

/-- The morphism from a tuple to its member at the `i`-th place. -/
def elementsMember (X : F.Elements) (i : Fin X.1.n) :
    X ⟶ F.elementsMk (LM.ofColor (X.1.col i)) (F.map (lmLeg X.1 i) X.2) :=
  CategoryOfElements.homMk X _ (lmLeg X.1 i) rfl

/-- Tuples are the same as families of members. -/
def IsSegal : Prop :=
  ∀ x : LM, Function.Bijective fun (s : F.obj x) (i : Fin x.n) => F.map (lmLeg x i) s

variable {F}

/-- The edge of a morphism of the category of elements lies over the edge of its image. -/
theorem elementsProj_edgeMk {X Y : F.Elements} (φ : X ⟶ Y) :
    (elementsProj F).app _ (nerve.edgeMk φ).edge = lmEdge φ.1 :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π F) φ)

/-- The same over pointed sets. -/
theorem elementsProj_lmProj_mk₁ {X Y : F.Elements} (φ : X ⟶ Y) :
    (elementsProj F ≫ lmProj.{0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ φ : (nerve F.Elements) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ ((elementsToFin F).map φ)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- Morphisms of the category of elements with the same image are equal. -/
theorem elements_hom_ext {X Y : F.Elements} {φ ψ : X ⟶ Y} (h : φ.1 = ψ.1) : φ = ψ :=
  CategoryOfElements.ext _ _ _ h

/-- Isomorphisms of `LM^⊗` lift to the category of elements. -/
theorem isIsofibration_elementsProj : IsIsofibration (elementsProj F) := by
  refine ⟨innerFibrations_nerveMap _, fun x e he hinv => ?_⟩
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨e⟩ := e
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hb : b = X.1 := congrArg (fun z : lmNerve.{0} _⦋0⦌ => z.down.obj 0) he
  subst hb
  obtain ⟨I⟩ := hinv
  have : IsIso α := isIso_of_invStruct α ((I.map (down (nerve LM))).ofEq rfl)
  let α' : X ⟶ F.elementsMk c (F.map α X.2) := CategoryOfElements.homMk _ _ α rfl
  let β' : F.elementsMk c (F.map α X.2) ⟶ X := CategoryOfElements.homMk _ _ (inv α) (by
    change (F.map α ≫ F.map (inv α)) X.2 = X.2
    rw [← Functor.map_comp, IsIso.hom_inv_id]
    simp)
  have : IsIso α' :=
    ⟨⟨β', elements_hom_ext (IsIso.hom_inv_id α), elements_hom_ext (IsIso.inv_hom_id α)⟩⟩
  exact ⟨ComposableArrows.mk₁ α', ComposableArrows.ext₀ rfl, elementsProj_edgeMk α',
    isInvertibleEdge_mk₁ α'⟩

/-- The projection to `N(LM^⊗)` preserves inert edges. -/
theorem isInertOver_elementsProj (e : (nerve F.Elements) _⦋1⦌)
    (he : IsInertOver (elementsProj F ≫ lmProj.{0}) e) :
    IsInertOver lmProj.{0} ((elementsProj F).app _ e) := by
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hin : FinPointed.inert φ.1.toAss.toFinPointed := he.1
  obtain ⟨s, hs⟩ := exists_inert_section _ hin
  rw [show (elementsProj F).app (op ⦋1⦌) (ComposableArrows.mk₁ φ : (nerve F.Elements) _⦋1⦌) =
    lmEdge φ.1 from elementsProj_edgeMk φ]
  refine ⟨hin, ?_⟩
  change IsCocartesianEdge (down (nerve LM) ≫ nerveMap (LM.toAss ⋙ Ass.toFinPointed) ≫
    up (nerve FinPointed)) _
  refine isCocartesianEdge_down_comp _ _ (isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap _ φ.1 (isStrongCocart_lm_of_fibre φ.1 s fun j => ?_)))
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (φ.1.toAss.nodup j)
    (List.nodup_singleton _)).2 fun l => ?_)
  rw [φ.1.toAss.mem_fibre, hs, List.mem_singleton]

/-- A tuple is the product of its members, over pointed sets. -/
theorem isRelProd_elementsMember (hF : IsSegal F) (X : F.Elements) :
    IsRelProd (elementsToFin F) (elementsMember F X) := by
  intro Y β g hg
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := lmRelProd X.1 Y.1 β (fun i => (g i).1) hg
  refine ⟨CategoryOfElements.homMk Y X h ((hF X.1).1 (funext fun i => ?_)),
    ⟨h₁, fun i => elements_hom_ext (h₂ i)⟩, fun k hk => elements_hom_ext
      (hu k.1 ⟨hk.1, fun i => congrArg Subtype.val (hk.2 i)⟩)⟩
  have h₃ := congrArg (fun φ : Y.1 ⟶ LM.ofColor (X.1.col i) => F.map φ Y.2) (h₂ i)
  exact ((congrArg (fun f => f Y.2) (F.map_comp h (lmLeg X.1 i))).symm.trans h₃).trans (g i).2

/-- If tuples are the same as families of members, the category of elements is an ∞-operad. -/
theorem isInfinityOperad_elementsProj (hF : IsSegal F) :
    IsInfinityOperad (elementsProj F ≫ lmProj.{0}) := by
  refine ⟨innerFibrations_nerveMap (elementsToFin F), ?_, ?_, ?_⟩
  · intro x g hg hx
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    have hb : b = X.1.n := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hb
    obtain ⟨s, hs⟩ := exists_inert_section φ hg
    let y : LM := ⟨show ℕ from c, fun j => X.1.col (s j)⟩
    let α : X.1 ⟶ y := ⟨inertLift φ s hs, fun j => LM.IsColoring.singleton X.1.col (s j)⟩
    let α' : X ⟶ F.elementsMk y (F.map α X.2) := CategoryOfElements.homMk _ _ α rfl
    exact ⟨ComposableArrows.mk₁ α', ComposableArrows.ext₀ rfl,
      (elementsProj_lmProj_mk₁ α').trans rfl,
      isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
        (isStrongCocart_elements _ F α (isStrongCocart_lm_of_fibre α s fun _ => rfl) X.2))⟩
  · intro m x e hx he
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    have hX : X.1.n = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hX
    have he' : e = fun i => ComposableArrows.mk₁ (elementsMember F X i) := funext fun i => by
      obtain ⟨h₁, h₂, -⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hφ] at h₁ h₂ ⊢
      have hb : b = X := congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0) h₁
      subst hb
      have h₃ := mk₁_eq_lmLeg b.1 i φ.1
        ((congrArg (lmProj.{0}.app _) (elementsProj_edgeMk φ)).symm.trans h₂)
      exact simplex_eq _ _ ((nerveMap_app_mk₁ (CategoryOfElements.π F) φ).trans
        (h₃.trans (nerveMap_app_mk₁ (CategoryOfElements.π F) (elementsMember F b i)).symm)) rfl
    rw [he']
    exact isDiscreteRelativeLimit_nerve _ _ (isRelProd_elementsMember hF X)
  · intro m c hc
    have hn : ∀ i, ∃ (k : LM.Color) (a : F.obj (LM.ofColor k)),
        (c i).obj 0 = F.elementsMk _ a := by
      intro i
      have hi : ((c i).obj 0).1.n = 1 :=
        congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)
      generalize (c i).obj 0 = y at hi ⊢
      obtain ⟨y, b⟩ := y
      obtain ⟨k, rfl⟩ := lm_eq_ofColor y hi
      exact ⟨k, b, rfl⟩
    choose col lab hcl using hn
    obtain ⟨s, hs⟩ := (hF ⟨m, col⟩).2 lab
    let X : F.Elements := F.elementsMk ⟨m, col⟩ s
    refine ⟨ComposableArrows.mk₀ X, fun i => ComposableArrows.mk₁ (elementsMember F X i), rfl,
      fun i => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ ?_,
        (elementsProj_lmProj_mk₁ _).trans rfl, isCocartesianEdge_comp_up _ _
          (isCocartesianEdge_nerveMap _ _ (isStrongCocart_elements _ F (lmLeg ⟨m, col⟩ i)
            (isStrongCocart_lm_of_fibre _ (fun _ => i) fun _ => rfl) s))⟩⟩
    exact (congrArg (F.elementsMk _) (congrFun hs i)).trans (hcl i).symm

/-- Left horns lift against the projection of a category of elements. -/
theorem hasLift_elementsProj {n : ℕ} {σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve F.Elements}
    {τ : Δ[n + 2] ⟶ lmNerve.{0}} (sq : CommSq σ Λ[n + 2, 0].ι (elementsProj F) τ) :
    sq.HasLift := by
  obtain ⟨l, h₁, h₂⟩ := InfinityCat.exists_lift_horn_nerveMap_π F 0 Fin.last_pos σ
    (τ ≫ down (nerve LM)) (congrArg (· ≫ down (nerve LM)) sq.w)
  exact ⟨⟨⟨l, h₁, congrArg (· ≫ up (nerve LM)) h₂⟩⟩⟩

/-- Edges of `N(LM^⊗)` lift to the category of elements, with any source over their source. -/
theorem exists_edge_elementsProj (x : (nerve F.Elements) _⦋0⦌) (g : lmNerve.{0} _⦋1⦌)
    (h : lmNerve.δ 1 g = (elementsProj F).app _ x) :
    ∃ e, (nerve F.Elements).δ 1 e = x ∧ (elementsProj F).app _ e = g := by
  obtain ⟨e, h₁, h₂, -⟩ := (InfinityCat.isCoCartesianFibration_nerveMap_π F).2 x g.down
    (congrArg ULift.down h)
  exact ⟨e, h₁, congrArg ULift.up h₂⟩

/-- The algebra part of a category of elements is a coCartesian fibration. -/
theorem isCocartesianFibration_elementsProj :
    IsCocartesianFibration (lmAlgebraProj (elementsProj F)) := by
  refine ⟨MorphismProperty.pullback_snd _ _ (innerFibrations_nerveMap _), fun x g h => ?_⟩
  obtain ⟨e, h₁, h₂⟩ := exists_edge_elementsProj
    ((pullback.fst (elementsProj F) assToLM).app _ x) (assToLM.app _ g)
    ((δ_naturality_apply assToLM 1 g).symm.trans ((congrArg (assToLM.app _) h).trans
      (congrArg (fun φ : lmAlgebraPart (elementsProj F) ⟶ lmNerve.{0} => φ.app _ x)
        pullback.condition).symm))
  let w : Δ[1] ⟶ pullback (elementsProj F) assToLM :=
    pullback.lift (yonedaEquiv.symm e) (yonedaEquiv.symm g) (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₂]))
  have hw₁ : (pullback.fst (elementsProj F) assToLM).app _ (yonedaEquiv w) = e := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hw₂ : (pullback.snd (elementsProj F) assToLM).app _ (yonedaEquiv w) = g := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨yonedaEquiv w, LeftModuleObjectsTests.pullback_vertex_ext ?_ ?_, hw₂,
    fun n σ τ _ sq => ?_⟩
  · rw [δ_naturality_apply, hw₁, h₁]
  · rw [δ_naturality_apply, hw₂, h]
  · obtain ⟨⟨l⟩⟩ := hasLift_elementsProj (σ := σ ≫ pullback.fst (elementsProj F) assToLM)
      (τ := τ ≫ assToLM)
      ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨⟨pullback.lift l.l τ l.fac_right, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩⟩⟩
    · rw [Category.assoc, pullback.lift_fst, l.fac_left]
    · rw [Category.assoc, pullback.lift_snd, sq.w]

/-- If tuples are the same as families of members, the category of elements is pseudo-enriched. -/
theorem isPseudoEnriched_elementsProj (hF : IsSegal F) : IsPseudoEnriched (elementsProj F) := by
  refine ⟨⟨isIsofibration_elementsProj, isInfinityOperad_elementsProj hF, isInertOver_elementsProj,
    inferInstanceAs (Quasicategory ((SSet.uliftFunctor.{0, 0}).obj (nerve LM)))⟩,
    isCocartesianFibration_elementsProj, fun n β x _ _ hx => ?_⟩
  obtain ⟨e, h₁, h₂⟩ := exists_edge_elementsProj x (lmEdge β)
    ((LMToAssTests.lmNerve_δ_lmEdge β).1.trans hx.symm)
  exact ⟨e, h₁, h₂, fun _ _ _ _ _ sq => hasLift_elementsProj sq⟩

end Elements

/-! ### The integers acting on themselves -/

/-- A tuple of integers is the family of its members. -/
theorem isSegal_integers : IsSegal modF := fun x =>
  ⟨fun s t h => funext fun i => by
    have h' := congrFun (congrFun h i) (0 : Fin 1)
    exact List.sum_singleton.symm.trans (h'.trans List.sum_singleton), fun t =>
      ⟨fun i => (show Fin 1 → ℤ from t i) 0, funext fun i => (push_lmLeg ⟨x, _⟩ i).trans
        (funext fun j => congrArg (t i) (Subsingleton.elim (α := Fin 1) _ _))⟩⟩

/-- In `ℤ` acting on itself by addition, an action `s ⊗ t → r` exists only for `r = s + t`. -/
theorem exists_labels {o m n p : (nerve Ob) _⦋0⦌} {f : Edge p o} {g : Edge p m} {h : Edge p n}
    (hf : qZ.app _ f.edge = lmEdge (LM.inertA 0)) (hg : qZ.app _ g.edge = lmEdge LM.inertM)
    (hh : qZ.app _ h.edge = lmEdge (LM.act 1)) :
    ∃ s t : ℤ, o = vx (LM.ofColor .a) (fun _ => s) ∧ m = vx (LM.ofColor .m) (fun _ => t) ∧
      n = vx (LM.ofColor .m) fun _ => s + t := by
  obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective o
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective m
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective n
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective p
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨ψ, rfl⟩ := nerve.edgeMk_surjective g
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective h
  obtain ⟨hp, ho, hφ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ φ _ hf)
  obtain ⟨_, hm, hψ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ ψ _ hg)
  obtain ⟨_, hn, hχ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ χ _ hh)
  obtain ⟨s, rfl⟩ := ob_tuple hp
  obtain ⟨_, rfl⟩ := ob_color ho
  obtain ⟨_, rfl⟩ := ob_color hm
  obtain ⟨_, rfl⟩ := ob_color hn
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ hψ hχ
  obtain rfl := (push_inertA s).symm.trans (push_of_hom φ hφ)
  obtain rfl := (push_inertM s).symm.trans (push_of_hom ψ hψ)
  obtain rfl := (push_act_one s).symm.trans (push_of_hom χ hχ)
  exact ⟨s 0, s 1, rfl, rfl, rfl⟩

/-- Different labels are different objects. -/
theorem label_injective {c : LM.Color} {s t : ℤ}
    (h : vx (LM.ofColor c) (fun _ => s) = vx (LM.ofColor c) fun _ => t) : s = t := by
  have h' := nerveEquiv.symm.injective h
  exact congrFun (eq_of_heq (Sigma.mk.inj h').2) (0 : Fin 1)

/-- For `ℤ` acting on itself by addition the morphism object of `a` and `b` is `b - a`, the solution
`x` of `x + a = b`, and it is the only one. -/
theorem range_obj_morphismObject_integers (a b : ℤ) :
    Set.range (fun W : MorphismObject qZ (vx (LM.ofColor .m) fun _ => a)
      (vx (LM.ofColor .m) fun _ => b) => W.obj) = {vx (LM.ofColor .a) fun _ => b - a} :=
  (Set.range_eq_iff _ _).2 ⟨fun W => by
    obtain ⟨s, t, hs, ht, h⟩ := exists_labels W.inert.1.1 W.inert.2.1 W.ev_over
    have h' : b - a = s := by
      rw [label_injective ht, label_injective h, add_sub_cancel_right]
    exact h' ▸ hs, fun _ h => ⟨morObj a b, h.symm⟩⟩

/-- For `ℤ` acting on itself by addition the exponential object of `b` by `c` is `b - c`, the
solution `x` of `c + x = b`, and it is the only one. -/
theorem range_obj_exponentialObject_integers (c b : ℤ) :
    Set.range (fun W : ExponentialObject qZ (vx (LM.ofColor .a) fun _ => c)
      (vx (LM.ofColor .m) fun _ => b) => W.obj) = {vx (LM.ofColor .m) fun _ => b - c} :=
  (Set.range_eq_iff _ _).2 ⟨fun W => by
    obtain ⟨s, t, hs, ht, h⟩ := exists_labels W.inert.1.1 W.inert.2.1 W.ev_over
    have h' : b - c = t := by
      rw [label_injective hs, label_injective h, add_sub_cancel_left]
    exact h' ▸ ht, fun _ h => ⟨expObj c b, h.symm⟩⟩

/-- An object of `ℤ` acting on itself over one of the two colours is given by an integer. -/
theorem exists_label {x : (nerve Ob) _⦋0⦌} {c : LM.Color}
    (h : qZ.app _ x = lmVertex (LM.ofColor c)) : ∃ a : ℤ, x = vx (LM.ofColor c) fun _ => a := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨s, rfl⟩ := ob_color (c := c)
    (congrArg (fun v : lmNerve.{0} _⦋0⦌ => (v.down : ComposableArrows LM 0).obj 0) h)
  exact ⟨s 0, congrArg (fun s => vx (LM.ofColor c) s) (funext fun i : Fin 1 => by
    rw [Subsingleton.elim i 0])⟩

/-- `ℤ` acting on itself by addition is enriched over `ℤ`. -/
theorem isEnriched_integers : IsEnriched qZ :=
  ⟨isPseudoEnriched_elementsProj isSegal_integers, fun M N hM hN => by
    obtain ⟨a, rfl⟩ := exists_label hM
    obtain ⟨b, rfl⟩ := exists_label hN
    exact ⟨morObj a b⟩⟩

/-- `ℤ` acting on itself by addition is cotensored over `ℤ`. -/
theorem isCotensored_integers : IsCotensored qZ :=
  ⟨isPseudoEnriched_elementsProj isSegal_integers, fun c N hc hN => by
    obtain ⟨a, rfl⟩ := exists_label hc
    obtain ⟨b, rfl⟩ := exists_label hN
    exact ⟨expObj a b⟩⟩

/-! ### The natural numbers acting on themselves -/

/-- The natural numbers acting on themselves by addition, inside the integers. -/
def naturals : Subfunctor modF where
  obj x := {s | ∀ i : Fin x.n, 0 ≤ (s : Fin x.n → ℤ) i}
  map α s hs _ := List.sum_nonneg fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact hs i

/-- The projection of the natural numbers to `N(LM^⊗)`. -/
abbrev naturalsProj : nerve naturals.toFunctor.Elements ⟶ lmNerve.{0} :=
  elementsProj naturals.toFunctor

/-- The inclusion of the natural numbers into the integers. -/
abbrev naturalsι : nerve naturals.toFunctor.Elements ⟶ nerve Ob :=
  nerveMap (CategoryOfElements.map naturals.ι)

/-- The object given by a colour and a natural number. -/
abbrev natVertex (c : LM.Color) (k : ℕ) : (nerve naturals.toFunctor.Elements) _⦋0⦌ :=
  nerveEquiv.symm
    (naturals.toFunctor.elementsMk (LM.ofColor c) ⟨fun _ => k, fun _ => k.cast_nonneg⟩)

/-- The labels of the natural numbers are not negative. -/
theorem nonneg_of_naturalsι {v : (nerve naturals.toFunctor.Elements) _⦋0⦌} {c : LM.Color} {s : ℤ}
    (h : naturalsι.app _ v = vx (LM.ofColor c) fun _ => s) : 0 ≤ s := by
  obtain ⟨⟨y, b⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have h' : (⟨y, b.1⟩ : Ob) = modF.elementsMk (LM.ofColor c) fun _ => s :=
    congrArg (fun z : (nerve Ob) _⦋0⦌ => (z : ComposableArrows Ob 0).obj 0) h
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj h'
  exact (b.2 (0 : Fin 1)).trans_eq (congrFun (eq_of_heq h'') (0 : Fin 1))

/-- `ℕ` acting on itself by addition is pseudo-enriched. -/
theorem isPseudoEnriched_naturals : IsPseudoEnriched naturalsProj :=
  isPseudoEnriched_elementsProj fun x =>
    ⟨fun s t h => Subtype.ext ((isSegal_integers x).1 (funext fun i =>
      congrArg Subtype.val (congrFun h i))), fun t => by
        obtain ⟨s, hs⟩ := (isSegal_integers x).2 fun i => (t i).1
        refine ⟨⟨s, fun i => ?_⟩, funext fun i => Subtype.ext (congrFun hs i)⟩
        have h := (t i).2 (0 : Fin 1)
        rw [← congrFun hs i] at h
        exact h.trans_eq List.sum_singleton⟩

/-- `ℕ` acting on itself by addition is not enriched: no natural number `x` has `x + 1 = 0`. -/
theorem not_isEnriched_naturals : ¬ IsEnriched naturalsProj := fun h => by
  obtain ⟨W⟩ := h.2 (natVertex .m 1) (natVertex .m 0) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  obtain ⟨s, t, hs, ht, h⟩ := exists_labels (f := W.toObj.map naturalsι)
    (g := W.toM.map naturalsι) (h := W.ev.map naturalsι) W.inert.1.1 W.inert.2.1 W.ev_over
  have h₁ : (1 : ℤ) = t := label_injective ht
  have h₀ : (0 : ℤ) = s + t := label_injective h
  have := nonneg_of_naturalsι hs
  omega

/-- `ℕ` acting on itself by addition is not cotensored: no natural number `x` has `1 + x = 0`. -/
theorem not_isCotensored_naturals : ¬ IsCotensored naturalsProj := fun h => by
  obtain ⟨W⟩ := h.2 (natVertex .a 1) (natVertex .m 0) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  obtain ⟨s, t, hs, ht, h⟩ := exists_labels (f := W.toC.map naturalsι)
    (g := W.toObj.map naturalsι) (h := W.ev.map naturalsι) W.inert.1.1 W.inert.2.1 W.ev_over
  have h₁ : (1 : ℤ) = s := label_injective hs
  have h₀ : (0 : ℤ) = s + t := label_injective h
  have := nonneg_of_naturalsι ht
  omega

/-! ### Mapping spaces with a loop that evaluations miss -/

variable {C : SSet.{0}} (q : C ⟶ lmNerve.{0})

/-- The mapping spaces of a product with `K(ℤ/2, 2)` have loops that no morphism object sees: no
two objects have one. -/
theorem isEmpty_morphismObject_prod (M N : (C ⊗ (twoCocycles : SSet.{0}) : SSet.{0}) _⦋0⦌) :
    IsEmpty (MorphismObject (fst C (twoCocycles : SSet.{0}) ≫ q) M N) :=
  ⟨fun W => by
    obtain ⟨f, ⟨g, -, h₁, h₂⟩, -⟩ := W.families (nerve Circle) W.universal W.obj W.pair W.toObj
      W.toM (twist W.ev) W.obj_over W.inert.1 W.inert.2
        ((map_twist q W.ev).trans (congrArg _ W.ev_over))
    exact ne_cls_twist W.toM W.toM W.ev W.ev g h₁ h₂⟩

/-- In a product with `K(ℤ/2, 2)` an object `N` has no exponential object by `c` as soon as there is
a morphism `{c, c'} ⊗ M → N`. -/
theorem isEmpty_exponentialObject_prod {c N y t : (C ⊗ (twoCocycles : SSet.{0}) : SSet.{0}) _⦋0⦌}
    (tc : Edge t c) (ty : Edge t y) (δ : LM.tuple 2 ⟶ LM.tuple 1) (h : Edge t N)
    (h₀ : (LM.Hom.toAss δ).fibre 0 = [1]) (h₁ : (LM.Hom.toAss δ).fibre 1 = [2])
    (hy : (fst C (twoCocycles : SSet.{0}) ≫ q).app _ y = lmVertex (LM.tuple 1))
    (htc : IsInertOverLM (fst C (twoCocycles : SSet.{0}) ≫ q) (LM.inertA 1) tc.edge)
    (hty : IsInertOverLM (fst C (twoCocycles : SSet.{0}) ≫ q) δ ty.edge)
    (hh : (fst C (twoCocycles : SSet.{0}) ≫ q).app _ h.edge = lmEdge (LM.act 2)) :
    IsEmpty (ExponentialObject (fst C (twoCocycles : SSet.{0}) ≫ q) c N) :=
  ⟨fun W => by
    obtain ⟨f, ⟨g, k₁, -, k₂⟩, -⟩ := W.families (nerve Circle) W.universal y t tc ty δ (twist h)
      h₀ h₁ hy htc hty ((map_twist q h).trans (congrArg _ hh))
    exact ne_cls_twist W.toC tc W.ev h g k₁ k₂⟩

end SSet.EvaluationTests

/-! ### Exponential functors and morphism object functors -/

namespace SSet.ExponentialFunctorTests

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  LeftModuleObjectsTests AdditionalLemmas.DiscreteFibres AdditionalLemmas.Exponential
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

universe u

/-- For `ℤ` acting on itself by addition there is an exponential functor. -/
theorem nonempty_exponentialFunctor_integers : Nonempty (ExponentialFunctor qZ) :=
  ⟨expFunctorZ⟩

/-- For `ℤ` acting on itself by addition there is a morphism object functor. -/
theorem nonempty_morphismObjectFunctor_integers : Nonempty (MorphismObjectFunctor qZ) :=
  ⟨morFunctorZ⟩

/-- The two triangles of the square that a homotopy draws over an edge. -/
theorem exists_triangles_homotopy {K X : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g)
    (k : K _⦋1⦌) : ∃ σ τ : X _⦋2⦌, X.δ 1 σ = X.δ 1 τ ∧ X.δ 2 σ = f.app _ k ∧
      X.δ 0 σ = homotopyEdge H (K.δ 0 k) ∧ X.δ 2 τ = homotopyEdge H (K.δ 1 k) ∧
      X.δ 0 τ = g.app _ k := by
  let s : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (K.σ 1 k, stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
  let t : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (K.σ 0 k, stdSimplex.objEquiv.symm (SimplexCategory.σ 1))
  have key (a b : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌) (h : a.1 = b.1)
    (h' : stdSimplex.objEquiv a.2 = stdSimplex.objEquiv b.2) : H.h.app _ a = H.h.app _ b :=
    congrArg _ (Prod.ext h (stdSimplex.objEquiv.injective h'))
  refine ⟨H.h.app _ s, H.h.app _ t, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← SSet.δ_naturality_apply]
  · exact key _ _ ((SSet.δ_comp_σ_self_apply (1 : Fin 2) k).trans
      (SSet.δ_comp_σ_succ_apply (0 : Fin 2) k).symm) (by ext i; fin_cases i <;> rfl)
  · exact (key _ _ (SSet.δ_comp_σ_succ_apply (1 : Fin 2) k) (by ext i; fin_cases i <;> rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋1⦌)) k)
  · exact key _ _ (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl k)
      (by ext i; fin_cases i <;> rfl)
  · exact key _ _ (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) k)
      (by ext i; fin_cases i <;> rfl)
  · exact (key _ _ (SSet.δ_comp_σ_self_apply (0 : Fin 2) k) (by ext i; fin_cases i <;> rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋1⦌)) k)

/-- Two triangles of the simplex that a map to twisted arrows draws over an edge. -/
theorem exists_triangles_twisted {K X : SSet.{u}} (φ : K ⟶ edgewiseSubdivision.obj X)
    (k : K _⦋1⦌) : ∃ σ τ : X _⦋2⦌, X.δ 1 σ = X.δ 2 τ ∧
      X.δ 2 σ = (opFunctor.map φ ≫ twistedSource X).app _ (opObjEquiv.symm k) ∧
      X.δ 0 σ = φ.app _ (K.δ 1 k) ∧ X.δ 0 τ = (φ ≫ twistedTarget X).app _ k ∧
      X.δ 1 τ = φ.app _ (K.δ 0 k) := by
  let s : X _⦋3⦌ := φ.app _ k
  refine ⟨X.δ 3 s, X.δ 1 s, SSet.δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) s,
    ?_, ?_, ?_, ?_⟩ <;> try rw [SSet.δ_naturality_apply]
  all_goals
    simp only [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌ => X.map f.op s) ?_
    ext i; fin_cases i <;> rfl

/-- The morphism over `f` with labels `l`, as an edge. -/
def edgeT {x y : LM} (f : x ⟶ y) (l : Fin y.n → ℤ) : (nerve Trans) _⦋1⦌ :=
  ComposableArrows.mk₁ (⟨f, l⟩ : (⟨x⟩ : Trans) ⟶ ⟨y⟩)

/-- Equal arrows have equal ends. -/
theorem arrow_inj {D : Type*} [Category D] {F F' : ComposableArrows D 1} (h : F = F') :
    F.left = F'.left ∧ F.right = F'.right ∧ F.hom ≍ F'.hom := by
  subst h
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- Every edge over `f` is given by labels. -/
theorem exists_eq_edgeT {x y : LM} {f : x ⟶ y} {e : (nerve Trans) _⦋1⦌}
    (h : qT.app _ e = lmEdge f) : ∃ l, e = edgeT f l := by
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨f', l⟩ := φ
  obtain ⟨h₀, h₁, h⟩ := arrow_inj (congrArg ULift.down h)
  change X = x at h₀
  change Y = y at h₁
  subst h₀ h₁
  obtain rfl : f' = f := eq_of_heq h
  exact ⟨l, rfl⟩

/-- The labels of the sides of a triangle. -/
theorem δ_one_eq_edgeT {x y z : LM} {f : x ⟶ y} {g : y ⟶ z} {l : Fin y.n → ℤ} {k : Fin z.n → ℤ}
    {σ : (nerve Trans) _⦋2⦌} (h₂ : (nerve Trans).δ 2 σ = edgeT f l)
    (h₀ : (nerve Trans).δ 0 σ = edgeT g k) :
    (nerve Trans).δ 1 σ = edgeT (f ≫ g) (k + push g.toAss l) := by
  obtain ⟨X, Y, Z, φ, ψ, rfl⟩ := ComposableArrows.mk₂_surjective σ
  obtain ⟨a₁, a₂, a₃⟩ := arrow_inj h₂
  obtain ⟨b₁, b₂, b₃⟩ := arrow_inj h₀
  change X = ⟨x⟩ at a₁
  change Y = ⟨y⟩ at a₂
  change Z = ⟨z⟩ at b₂
  subst a₁ a₂ b₂
  obtain rfl : φ = ⟨f, l⟩ := eq_of_heq a₃
  obtain rfl : ψ = ⟨g, k⟩ := eq_of_heq b₃
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The sum of the labels of an edge. -/
def total (e : (nerve Trans) _⦋1⦌) : ℤ :=
  ∑ j, (show ComposableArrows Trans 1 from e).hom.label j

theorem total_edgeT {x y : LM} (f : x ⟶ y) (l : Fin y.n → ℤ) : total (edgeT f l) = ∑ j, l j := rfl

variable {K : SSet.{0}} {c : K.op ⟶ lmAlgebraFiber qT} {m : K.op ⟶ lmModuleFiber qT}
  {n : K ⟶ lmModuleFiber qT}

/-- The edges of a fibre lie over the identity. -/
theorem exists_eq_edgeT_fiber (x : LM) (e : (fiber qT (lmVertex x)) _⦋1⦌) :
    ∃ l, (pullback.fst _ _ : fiber qT (lmVertex x) ⟶ nerve Trans).app _ e = edgeT (𝟙 x) l := by
  refine exists_eq_edgeT ?_
  refine (congrArg (fun f => f.app (op ⦋1⦌) e) (pullback.condition
      (f := qT) (g := const (X := Δ[0]) (lmVertex x)))).trans ?_
  exact congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The maps of a family lie over the action. -/
theorem exists_act_eq_edgeT (G : ActionFamily qT K c m n) (k : K _⦋0⦌) :
    ∃ l, G.act.app _ k = edgeT (LM.act 1) l := by
  refine exists_eq_edgeT ?_
  refine (congrArg (fun f => f.app (op ⦋0⦌) k) G.act_over).trans ?_
  exact firstVertex_eq (K := edgewiseSubdivision.obj lmNerve.{0}) (lmEdge (LM.act 1))

/-- The arrows between the sources of a family lie over the identity. -/
theorem exists_source_eq_edgeT (G : ActionFamily qT K c m n) (k : K.op _⦋1⦌) :
    ∃ l, (opFunctor.map G.act ≫ twistedSource (nerve Trans)).app _ k =
      edgeT (𝟙 (LM.tuple 1)) l := by
  refine exists_eq_edgeT ?_
  have h : (opFunctor.map G.act ≫ twistedSource (nerve Trans)) ≫ qT =
      opFunctor.map (G.act ≫ edgewiseSubdivision.map qT) ≫ twistedSource lmNerve.{0} := rfl
  refine (congrArg (fun f => f.app (op ⦋1⦌) k) h).trans ?_
  rw [G.act_over]
  exact congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Pushing labels forward along the identity changes nothing. -/
theorem push_id (x : LM) (l : Fin x.n → ℤ) : push (LM.Hom.toAss (𝟙 x)) l = l :=
  ConcreteCategory.congr_hom (modF.map_id x) l

/-- The labels at the source of a family change with the labels of the objects there. -/
theorem total_homotopyEdge {x : LM} (i : Fin 2) {f g : K.op ⟶ nerve Trans} (H : SSet.Homotopy f g)
    (p : LM.tuple 1 ⟶ x) (hx : ∀ l : Fin 2 → ℤ, ∑ j, push p.toAss l j = l i)
    (hp : ∀ k, qT.app _ (homotopyEdge H k) = lmEdge p) (k : K _⦋1⦌) {u : Fin 2 → ℤ}
    (hf : f.app _ (opObjEquiv.symm k) = edgeT (𝟙 (LM.tuple 1)) u)
    (hg : ∃ l, g.app _ (opObjEquiv.symm k) = edgeT (𝟙 x) l) :
    u i = total (g.app _ (opObjEquiv.symm k)) +
      total (homotopyEdge H (opObjEquiv.symm (K.δ 0 k))) -
      total (homotopyEdge H (opObjEquiv.symm (K.δ 1 k))) := by
  obtain ⟨σ, τ, h₁, h₂, h₃, h₄, h₅⟩ := exists_triangles_homotopy H (opObjEquiv.symm k)
  replace h₃ := h₃.trans (congrArg (homotopyEdge H) (K.op_δ 0 (opObjEquiv.symm k)))
  replace h₄ := h₄.trans (congrArg (homotopyEdge H) (K.op_δ 1 (opObjEquiv.symm k)))
  obtain ⟨a, ha⟩ := exists_eq_edgeT (hp (opObjEquiv.symm (K.δ 1 k)))
  obtain ⟨b, hb⟩ := exists_eq_edgeT (hp (opObjEquiv.symm (K.δ 0 k)))
  obtain ⟨l, hl⟩ := hg
  have e₁ := δ_one_eq_edgeT (h₂.trans hf) (h₃.trans ha)
  have e₂ := δ_one_eq_edgeT (h₄.trans hb) (h₅.trans hl)
  have e := congrArg total (e₁.symm.trans (h₁.trans e₂))
  rw [ha, hb, hl]
  simp only [total_edgeT, Pi.add_apply, Finset.sum_add_distrib, hx, push_id] at e ⊢
  linear_combination e

/-- In a family over `K` the labels of the maps change with the labels of the objects. -/
theorem exists_potential (G : ActionFamily qT K c m n) : ∃ φ : K _⦋0⦌ → ℤ, ∀ k : K _⦋1⦌,
    φ (K.δ 0 k) - φ (K.δ 1 k) = total ((moduleι qT).app _ (n.app _ k)) +
      total ((algebraι qT).app _ (c.app _ (opObjEquiv.symm k))) +
      total ((moduleι qT).app _ (m.app _ (opObjEquiv.symm k))) := by
  refine ⟨fun k => total (G.act.app _ k) - total (homotopyEdge G.toC (opObjEquiv.symm k)) -
    total (homotopyEdge G.toM (opObjEquiv.symm k)), fun k => ?_⟩
  obtain ⟨u, hu⟩ := exists_source_eq_edgeT G (opObjEquiv.symm k)
  have h₀ := total_homotopyEdge 0 G.toC (LM.inertA 0)
    (fun _ => (Fin.sum_univ_one _).trans List.sum_singleton)
    (fun k => (G.toC_inert k).1) k hu (exists_eq_edgeT_fiber _ _)
  have h₁ := total_homotopyEdge 1 G.toM LM.inertM
    (fun _ => (Fin.sum_univ_one _).trans List.sum_singleton)
    (fun k => (G.toM_inert k).1) k hu (exists_eq_edgeT_fiber _ _)
  obtain ⟨σ, τ, h, e₁, e₂, e₃, e₄⟩ := exists_triangles_twisted G.act k
  rw [G.act_target] at e₃
  obtain ⟨a, ha⟩ := exists_act_eq_edgeT G (K.δ 1 k)
  obtain ⟨b, hb⟩ := exists_act_eq_edgeT G (K.δ 0 k)
  obtain ⟨l, hl⟩ := exists_eq_edgeT_fiber _ (n.app _ k)
  have f₁ := δ_one_eq_edgeT (e₁.trans hu) (e₂.trans ha)
  have f₂ := δ_one_eq_edgeT (h.symm.trans f₁) (e₃.trans hl)
  have f := congrArg total (e₄.symm.trans f₂)
  have hs : ∑ j, push (LM.act 1).toAss u j = u 0 + u 1 :=
    (Fin.sum_univ_one _).trans (congrArg (u 0 + ·) List.sum_singleton)
  rw [total_edgeT, push_id] at f
  simp only [Pi.add_apply, Finset.sum_add_distrib, hs] at f
  have h₂ : ∑ j, a j = total (G.act.app _ (K.δ 1 k)) := (congrArg total ha).symm
  have h₃ : ∑ j, l j = total ((moduleι qT).app _ (n.app _ k)) := (congrArg total hl).symm
  change total (G.act.app _ (K.δ 0 k)) - _ - _ - (total (G.act.app _ (K.δ 1 k)) - _ - _) = _
  change u 0 = total ((algebraι qT).app _ (c.app _ (opObjEquiv.symm k))) + _ - _ at h₀
  change u 1 = total ((moduleι qT).app _ (m.app _ (opObjEquiv.symm k))) + _ - _ at h₁
  linear_combination f + h₀ + h₁ + h₂ + h₃

/-- A colour has only one object. -/
theorem fiber_vertex_eq (x : LM) (v w : (fiber qT (lmVertex x)) _⦋0⦌) : v = w := by
  have h (v : (fiber qT (lmVertex x)) _⦋0⦌) :
      (pullback.fst _ _ : fiber qT (lmVertex x) ⟶ nerve Trans).app _ v =
        ComposableArrows.mk₀ (⟨x⟩ : Trans) := by
    have hv := congrArg (fun f => f.app (op ⦋0⦌) v) (pullback.condition
      (f := qT) (g := const (X := Δ[0]) (lmVertex x)))
    exact ComposableArrows.ext₀ (congrArg LeftModuleObjectsTests.Trans.mk
      (Functor.congr_obj (congrArg ULift.down hv) 0))
  exact fiber_ext ((h v).trans (h w).symm)

/-- Degenerate edges are labelled by zero. -/
theorem total_σ (v : (nerve Trans) _⦋0⦌) : total ((nerve Trans).σ 0 v) = 0 := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective v
  exact Finset.sum_eq_zero fun _ _ => rfl

/-- Let the change of a function `φ` of twisted arrows along a map of them be `f s t`, where `s` is
the map between the sources and `t` the map between the targets. Then `f 1 t = f t 1` for every
loop `t`: both are the change of `φ` from the identity to `t`. -/
theorem eq_of_twisted_potential {X : SSet.{u}} {φ : (edgewiseSubdivision.obj X) _⦋0⦌ → ℤ}
    (f : X _⦋1⦌ → X _⦋1⦌ → ℤ) (h : ∀ k, φ ((edgewiseSubdivision.obj X).δ 0 k) -
      φ ((edgewiseSubdivision.obj X).δ 1 k) =
        f ((twistedSource X).app _ (opObjEquiv.symm k)) ((twistedTarget X).app _ k))
    (t : X _⦋1⦌) (ht : X.δ 0 t = X.δ 1 t) : f (X.σ 0 (X.δ 1 t)) t = f t (X.σ 0 (X.δ 0 t)) := by
  have key {n : ℕ} {f : (⦋n⦌ : SimplexCategory) ⟶ ⦋3⦌} {g : (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌}
      {h : (⦋n⦌ : SimplexCategory) ⟶ ⦋1⦌} (e : f ≫ g = h) :
      X.map f.op (X.map g.op t) = X.map h.op t :=
    (Functor.map_comp_apply X _ _ _).symm.trans (congrArg (fun f => X.map (Quiver.Hom.op f) t) e)
  have hv (i : Fin 2) : X.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ i).op t =
      X.σ 0 (X.δ i t) := Functor.map_comp_apply X _ _ _
  have h₁ := h (X.map (SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) :
      (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌).op t)
  have h₂ := h (X.map (SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) :
      (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌).op t)
  refine (congrArg₂ f ?_ ?_).trans (h₁.symm.trans ((congrArg₂ (fun a b => φ a - φ b) ?_ ?_).trans
    (h₂.trans (congrArg₂ f ?_ ?_))))
  · exact ((key (by ext i; fin_cases i <;> rfl)).trans (hv 1)).symm
  · exact ((key (h := 𝟙 _) (by ext i; fin_cases i <;> rfl)).trans
      (Functor.map_id_apply X _ _)).symm
  · refine (key (h := 𝟙 _) ?_).trans (key (h := 𝟙 _) ?_).symm <;> ext i <;> fin_cases i <;> rfl
  · refine (key (h := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ 1) ?_).trans
      (((hv 1).trans ((congrArg _ ht.symm).trans (hv 0).symm)).trans
        (key (h := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ 0) ?_).symm) <;>
      ext i <;> fin_cases i <;> rfl
  · exact (key (h := 𝟙 _) (by ext i; fin_cases i <;> rfl)).trans (Functor.map_id_apply X _ _)
  · exact (key (by ext i; fin_cases i <;> rfl)).trans (hv 0)

/-- Degenerate edges of a colour are labelled by zero. -/
theorem total_fiber_σ (x : LM) (v : (fiber qT (lmVertex x)) _⦋0⦌) :
    total ((pullback.fst _ _ : fiber qT (lmVertex x) ⟶ nerve Trans).app _
      ((fiber qT (lmVertex x)).σ 0 v)) = 0 := by
  rw [SSet.σ_naturality_apply]
  exact total_σ _

/-- A functor of two variables carries two identities to an arrow labelled by zero. -/
theorem total_app_σ {A M : SSet.{0}} {x : LM} (E : A.op ⊗ M ⟶ fiber qT (lmVertex x))
    (a : A _⦋0⦌) (m : M _⦋0⦌) :
    total ((pullback.fst _ _ : fiber qT (lmVertex x) ⟶ nerve Trans).app _
      (E.app _ (opObjEquiv.symm (A.σ 0 a), M.σ 0 m))) = 0 := by
  have h : (opObjEquiv.symm (A.σ 0 a), M.σ 0 m) = (A.op ⊗ M : SSet.{0}).σ 0
    (opObjEquiv.symm a, m) := Prod.ext (A.op_σ 0 (opObjEquiv.symm a)).symm rfl
  exact (congrArg (fun v => total ((pullback.fst _ _ : fiber qT (lmVertex x) ⟶ nerve Trans).app _ v))
    ((congrArg _ h).trans (SSet.σ_naturality_apply E 0 _))).trans (total_fiber_σ x _)

/-- Every exponential functor for the group `ℤ`, seen as a monoidal category with one object that
acts on itself, carries the arrow `t` of the algebra part to the arrow `t`. -/
theorem total_exponentialFunctor (E : ExponentialFunctor qT) (t : (lmAlgebraFiber qT) _⦋1⦌)
    (N : (lmModuleFiber qT) _⦋0⦌) :
    total ((moduleι qT).app _ (E.exp.app _ (opObjEquiv.symm t, (lmModuleFiber qT).σ 0 N))) =
      total ((algebraι qT).app _ t) := by
  obtain ⟨G, -⟩ := E.hasEvaluation
  obtain ⟨φ, hφ⟩ := exists_potential G
  have h := eq_of_twisted_potential (X := lmAlgebraFiber qT ⊗ lmModuleFiber qT)
    (fun s t => total ((moduleι qT).app _ t.2) + total ((algebraι qT).app _ s.1) +
      total ((moduleι qT).app _ (E.exp.app _ (opObjEquiv.symm t.1, s.2)))) hφ
    (t, (lmModuleFiber qT).σ 0 N) (Prod.ext (fiber_vertex_eq _ _ _) (fiber_vertex_eq _ _ _))
  have h₁ := (congrArg₂ (· + ·) (congrArg₂ (· + ·) (total_fiber_σ _ N) (total_fiber_σ _ _))
    (congrArg (fun n => total ((moduleι qT).app _ (E.exp.app _ (opObjEquiv.symm t,
      (lmModuleFiber qT).σ 0 n)))) (fiber_vertex_eq _ _ N))).symm.trans (h.trans
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) (total_fiber_σ _ _) rfl) (total_app_σ E.exp _ N)))
  simpa only [zero_add, add_zero] using h₁

/-- Every morphism object functor for the group `ℤ`, seen as a monoidal category with one object
that acts on itself, carries the arrow `t` of the module part to the arrow `t`. -/
theorem total_morphismObjectFunctor (E : MorphismObjectFunctor qT) (M : (lmModuleFiber qT) _⦋0⦌)
    (t : (lmModuleFiber qT) _⦋1⦌) :
    total ((algebraι qT).app _ (E.mor.app _ (opObjEquiv.symm ((lmModuleFiber qT).σ 0 M), t))) =
      total ((moduleι qT).app _ t) := by
  obtain ⟨G, -⟩ := E.hasEvaluation
  obtain ⟨φ, hφ⟩ := exists_potential G
  have h := eq_of_twisted_potential (X := lmModuleFiber qT ⊗ lmModuleFiber qT)
    (fun s t => total ((moduleι qT).app _ t.2) +
      total ((algebraι qT).app _ (E.mor.app _ (opObjEquiv.symm t.1, s.2))) +
      total ((moduleι qT).app _ s.1)) hφ
    ((lmModuleFiber qT).σ 0 M, t) (Prod.ext (fiber_vertex_eq _ _ _) (fiber_vertex_eq _ _ _))
  have h₁ := (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (total_app_σ E.mor M _))
    (total_fiber_σ _ _)).symm.trans (h.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (total_fiber_σ _ _) (congrArg (fun m => total ((algebraι qT).app _ (E.mor.app _
        (opObjEquiv.symm ((lmModuleFiber qT).σ 0 m), t)))) (fiber_vertex_eq _ _ M)))
          (total_fiber_σ _ _)))
  simpa only [zero_add, add_zero] using h₁.symm

end SSet.ExponentialFunctorTests
