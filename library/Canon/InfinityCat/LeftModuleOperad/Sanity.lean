import Canon.InfinityCat.LeftModuleOperad
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad
import Canon.Lemmas.FoundationalLemmas.LMOperad.NerveComparison
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for the ∞-operad of left modules

The objects over `⟨n⟩` are the `2 ^ n` subsets of `⟨n⟩°`; the objects `a = (⟨1⟩, ∅)` and
`m = (⟨1⟩, ⟨1⟩°)` are different.  A morphism is determined by its ordered fibres, and the
conditions on a morphism are those of the source: the map carries `S ∪ {*}` into `T ∪ {*}`, and
over every point of `T` exactly one point of `S` lies, the last of its fibre.

Examples of morphisms: the action of `n` algebras on a module, the two multiplications of two
algebras, the morphism from `m` to `a` through the base point, which is the only one.  There is
no morphism from `a` to `m`, none with the module before the algebra, and none that multiplies
two modules.  Composites: multiplying two algebras and then acting is acting with both, and the
fibres of a composite are ordered lexicographically.

The map to the nerve of the category of pointed finite sets sends the vertex `(⟨n⟩, S)` to `⟨n⟩`
and the edge of a morphism to the edge of its underlying map; over `⟨n⟩` lie `2 ^ n` vertices,
and a morphism over an identity is an identity.  Over the map `ρⁱ : ⟨n⟩ → ⟨1⟩` the object
`(⟨n⟩, S)` is sent to `m` when `i` is in `S` and to `a` when it is not, and to nothing else.  The
simplicial set is an ∞-category, and with its map to the nerve of the category of pointed finite
sets it is an ∞-operad.

The category of pairs is the category `CategoryTheory.LM`, whose objects record the subset as a
colouring: objects and morphisms correspond, compatibly with identities, composites, the maps of
pointed sets and the ordered fibres, and the vertices of `SSet.lmNerve` correspond to the
vertices of the nerve of the category of pairs.
-/

namespace InfinityCat

namespace LeftModuleOperadSanity

open CategoryTheory Simplicial leftModuleOperad leftModuleOperad.Pair

/-! ### Objects -/

/-- The object `a = (⟨1⟩, ∅)`: one algebra. -/
abbrev algebraObj : Pair :=
  mk 1 ∅

/-- The object `m = (⟨1⟩, ⟨1⟩°)`: one module. -/
abbrev moduleObj : Pair :=
  mk 1 Set.univ

/-- The object `(⟨n⟩, ∅)`: `n` algebras. -/
abbrev algebras (n : ℕ) : Pair :=
  mk n ∅

/-- The object `(⟨n + 1⟩, {n + 1})`: `n` algebras followed by one module. -/
abbrev tuple (n : ℕ) : Pair :=
  mk (n + 1) {Fin.last n}

/-- The objects `a` and `m` are different. -/
theorem algebraObj_ne_moduleObj : algebraObj ≠ moduleObj := fun h => by
  have h' : (∅ : Set (Fin 1)) = Set.univ := eq_of_heq (Sigma.mk.inj h).2
  exact Set.empty_ne_univ h'

/-- An object over `⟨n⟩` is a subset of `⟨n⟩°`: there are `2 ^ n` of them. -/
theorem natCard_fst_eq (n : ℕ) : Nat.card {x : Pair // x.1 = n} = 2 ^ n := by
  have e : {x : Pair // x.1 = n} ≃ Set (Fin n) :=
    { toFun := fun x => x.2 ▸ x.1.2
      invFun := fun S => ⟨⟨n, S⟩, rfl⟩
      left_inv := by rintro ⟨⟨m, S⟩, rfl⟩; rfl
      right_inv := fun S => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

/-! ### Morphisms -/

/-- The action of `n` algebras on a module: the morphism `(⟨n + 1⟩, {n + 1}) → m` all of whose
points lie over the point of `m`, in their order. -/
def act (n : ℕ) : tuple n ⟶ moduleObj :=
  ⟨(fun _ => some 0, fun _ => List.finRange (n + 1)), fun _ => List.nodup_finRange _,
    fun i j => by simp [Subsingleton.elim j 0], fun _ _ _ _ => Set.mem_univ _,
    fun _ _ => ⟨(List.finRange n).map Fin.castSucc, Fin.last n, List.finRange_succ_last,
      rfl, fun i hi => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
        exact fun h => Fin.castSucc_ne_last k h⟩⟩

/-- A module followed by an algebra: there is an action of algebras on the left of a module. -/
theorem exists_hom_act (n : ℕ) :
    ∃ f : mk (n + 1) {Fin.last n} ⟶ mk 1 Set.univ, Hom.fibre f 0 = List.finRange (n + 1) :=
  ⟨act n, rfl⟩

/-- A morphism is determined by its ordered fibres. -/
theorem hom_ext_fibre {x y : Pair} {f g : x ⟶ y} (h : Hom.fibre f = Hom.fibre g) : f = g := by
  refine Hom.ext (funext fun i => ?_) h
  have key : ∀ j, Hom.map f i = some j ↔ Hom.map g i = some j := fun j => by
    rw [← Hom.mem_fibre, ← Hom.mem_fibre, h]
  cases hf : Hom.map f i with
  | none =>
    cases hg : Hom.map g i with
    | none => rfl
    | some j => exact absurd ((key j).2 hg) (by rw [hf]; exact fun h => nomatch h)
  | some j => exact ((key j).1 hf).symm

/-- The morphisms in the words of the source: a map of pointed sets with linearly ordered
fibres is a morphism `(⟨m⟩, S) → (⟨n⟩, T)` exactly when it carries `S ∪ {*}` into `T ∪ {*}` and,
over every point of `T`, exactly one point of `S` lies, and it is the last point of the
fibre. -/
theorem exists_hom_iff (x y : Pair) (α : Fin x.1 → Option (Fin y.1))
    (φ : Fin y.1 → List (Fin x.1)) (hφ : ∀ j, (φ j).Nodup) (hα : ∀ i j, i ∈ φ j ↔ α i = some j) :
    (∃ f : x ⟶ y, Hom.map f = α ∧ Hom.fibre f = φ) ↔
      (∀ i ∈ x.2, ∀ j, α i = some j → j ∈ y.2) ∧
        ∀ j ∈ y.2, ∃ s ∈ x.2, (∀ i ∈ x.2, α i = some j → i = s) ∧ (φ j).getLast? = some s := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    refine ⟨fun i hi j h => Hom.mem_of_map_eq f hi h, fun j hj => ?_⟩
    obtain ⟨l, s, hl, hs, hls⟩ := Hom.exists_fibre_eq f hj
    refine ⟨s, hs, fun i hi h => ?_, by rw [hl, List.getLast?_concat]⟩
    have hi' : i ∈ l ++ [s] := hl ▸ (Hom.mem_fibre f i j).2 h
    rcases List.mem_append.1 hi' with h' | h'
    · exact absurd hi (hls i h')
    · exact List.mem_singleton.1 h'
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨(α, φ), hφ, hα, h₁, fun j hj => ?_⟩, rfl, rfl⟩
    obtain ⟨s, hs, huniq, hlast⟩ := h₂ j hj
    have hl : (φ j).dropLast ++ [s] = φ j := List.dropLast_append_getLast? s hlast
    refine ⟨(φ j).dropLast, s, hl.symm, hs, fun i hi his => ?_⟩
    obtain rfl : i = s := huniq i his ((hα i j).1 (List.mem_of_mem_dropLast hi))
    have hnd := hφ j
    rw [← hl] at hnd
    exact List.disjoint_of_nodup_append hnd hi (List.mem_singleton_self _)

/-- There is no morphism from the algebra `a` to the module `m`. -/
theorem isEmpty_hom_algebra_module : IsEmpty (mk 1 ∅ ⟶ mk 1 Set.univ) :=
  ⟨fun f => by
    obtain ⟨l, s, -, hs, -⟩ := Hom.exists_fibre_eq f (j := 0) (Set.mem_univ _)
    exact hs⟩

/-- From the module `m` to the algebra `a` there is the morphism that sends the point to the
base point. -/
theorem exists_hom_module_algebra : ∃ f : mk 1 Set.univ ⟶ mk 1 ∅, Hom.map f 0 = none :=
  ⟨⟨(fun _ => none, fun _ => []), fun _ => List.nodup_nil, fun i j => by simp,
    fun _ _ _ h => (nomatch h), fun _ h => absurd h (Set.notMem_empty _)⟩, rfl⟩

/-- The morphism from the module `m` to the algebra `a` is the only one. -/
theorem subsingleton_hom_module_algebra : Subsingleton (mk 1 Set.univ ⟶ mk 1 ∅) :=
  ⟨fun f g => by
    have key : ∀ h : mk 1 Set.univ ⟶ mk 1 ∅, Hom.fibre h = fun _ => [] := fun h =>
      funext fun j => List.eq_nil_iff_forall_not_mem.2 fun i hi =>
        Set.notMem_empty j (Hom.mem_of_map_eq h (Set.mem_univ i) ((Hom.mem_fibre h i j).1 hi))
    exact hom_ext_fibre ((key f).trans (key g).symm)⟩

/-- The module is the last point of a fibre: with the module before the algebra there is no
morphism to `m`. -/
theorem not_exists_hom_module_first :
    ¬ ∃ f : mk 2 {0} ⟶ mk 1 Set.univ, Hom.fibre f 0 = [0, 1] := by
  rintro ⟨f, hf⟩
  obtain ⟨l, s, hl, hs, -⟩ := Hom.exists_fibre_eq f (j := 0) (Set.mem_univ _)
  rw [hf] at hl
  have h := congrArg List.getLast? hl
  rw [List.getLast?_concat] at h
  obtain rfl : s = 0 := hs
  exact absurd (Option.some_inj.1 h) (by decide)

/-- Two modules cannot be multiplied: there is no morphism from two modules to `m` with both
points in the fibre. -/
theorem not_exists_hom_two_modules :
    ¬ ∃ f : mk 2 Set.univ ⟶ mk 1 Set.univ, Hom.fibre f 0 = [0, 1] := by
  rintro ⟨f, hf⟩
  obtain ⟨l, s, hl, -, hls⟩ := Hom.exists_fibre_eq f (j := 0) (Set.mem_univ _)
  rw [hf] at hl
  have h0 : (0 : Fin 2) ∈ l := by
    have h := congrArg List.dropLast hl
    rw [List.dropLast_concat] at h
    rw [← h]
    decide
  exact hls 0 h0 (Set.mem_univ _)

/-- The two multiplications of two algebras: the two orders of the fibre give two morphisms. -/
theorem exists_hom_mul :
    ∃ f g : mk 2 ∅ ⟶ mk 1 ∅, Hom.fibre f 0 = [0, 1] ∧ Hom.fibre g 0 = [1, 0] :=
  ⟨⟨(fun _ => some 0, fun _ => [0, 1]), fun _ => show ([0, 1] : List (Fin 2)).Nodup by decide,
      fun i j => by rw [Subsingleton.elim j 0]; revert i; decide,
      fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩,
    ⟨(fun _ => some 0, fun _ => [1, 0]), fun _ => show ([1, 0] : List (Fin 2)).Nodup by decide,
      fun i j => by rw [Subsingleton.elim j 0]; revert i; decide,
      fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩,
    rfl, rfl⟩

/-- A morphism from two algebras to `a` with both points in the fibre is one of the two
multiplications: the fibre lists every point that is sent to its place, once. -/
theorem fibre_eq_of_map_eq_some (f : mk 2 ∅ ⟶ mk 1 ∅) (h : ∀ i, Hom.map f i = some 0) :
    Hom.fibre f 0 = [0, 1] ∨ Hom.fibre f 0 = [1, 0] := by
  have hnd := Hom.nodup_fibre f 0
  have h0 : (0 : Fin 2) ∈ Hom.fibre f 0 := (Hom.mem_fibre f 0 0).2 (h 0)
  have h1 : (1 : Fin 2) ∈ Hom.fibre f 0 := (Hom.mem_fibre f 1 0).2 (h 1)
  have hlen := hnd.length_le_card
  rw [Fintype.card_fin] at hlen
  generalize Hom.fibre f 0 = l at hnd h0 h1 hlen
  match l, hnd, h0, h1, hlen with
  | [], _, h0, _, _ => exact absurd h0 List.not_mem_nil
  | [a], _, h0, h1, _ =>
    exact absurd ((List.mem_singleton.1 h0).trans (List.mem_singleton.1 h1).symm) (by decide)
  | [a, b], hnd, h0, h1, _ =>
    revert a b
    decide
  | _ :: _ :: _ :: _, _, _, _, hlen => exact absurd hlen (by simp)

/-! ### Composition -/

/-- Multiplying two algebras and then acting on the module is acting with both algebras: the
composite of `(a, a, m) → (a, m)` and of the action `(a, m) → m` has the fibre `1 < 2 < 3`. -/
theorem exists_comp_act :
    ∃ (f : mk 3 {2} ⟶ mk 2 {1}) (g : mk 2 {1} ⟶ mk 1 Set.univ),
      Hom.fibre f 0 = [0, 1] ∧ Hom.fibre f 1 = [2] ∧ Hom.fibre g 0 = [0, 1] ∧
        Hom.fibre (f ≫ g) 0 = [0, 1, 2] := by
  refine ⟨⟨(![some 0, some 0, some 1], ![[0, 1], [2]]), by decide, by decide, ?_, ?_⟩,
    act 1, rfl, rfl, rfl, rfl⟩
  · intro i hi j hj
    obtain rfl : i = 2 := hi
    obtain rfl : j = 1 := (Option.some_inj.1 hj).symm
    rfl
  · intro j hj
    obtain rfl : j = 1 := hj
    exact ⟨[], 2, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩

/-- The fibres of a composite are ordered lexicographically, first by the order of the images:
for `f` with fibres `3 < 1` and `2`, and `g` the multiplication in the order `2 < 1`, the
composite has the fibre `2 < 3 < 1`. -/
theorem exists_comp_lexicographic :
    ∃ (f : mk 3 ∅ ⟶ mk 2 ∅) (g : mk 2 ∅ ⟶ mk 1 ∅),
      Hom.fibre f 0 = [2, 0] ∧ Hom.fibre f 1 = [1] ∧ Hom.fibre g 0 = [1, 0] ∧
        Hom.fibre (f ≫ g) 0 = [1, 2, 0] :=
  ⟨⟨(![some 0, some 1, some 0], ![[2, 0], [1]]), by decide, by decide,
      fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩,
    ⟨(fun _ => some 0, fun _ => [1, 0]), fun _ => show ([1, 0] : List (Fin 2)).Nodup by decide,
      fun i j => by rw [Subsingleton.elim j 0]; revert i; decide,
      fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩,
    rfl, rfl, rfl, rfl⟩

/-! ### The fibres of the forgetful functor -/

/-- The forgetful functor sends `(⟨n⟩, S)` to `⟨n⟩`. -/
theorem forget_obj (n : ℕ) (S : Set (Fin n)) : forget.obj (mk n S) = FinPtd.of n :=
  rfl

/-- A morphism over the identity of `⟨n⟩` joins equal objects: the categories of objects over
`⟨n⟩` are discrete. -/
theorem eq_of_map_eq_some {n : ℕ} {S T : Set (Fin n)} (f : mk n S ⟶ mk n T)
    (h : Hom.map f = some) : S = T := by
  refine Set.Subset.antisymm (fun i hi => Hom.mem_of_map_eq f hi (congrFun h i)) fun j hj => ?_
  obtain ⟨l, s, hl, hs, -⟩ := Hom.exists_fibre_eq f hj
  have hsj : s ∈ Hom.fibre f j := hl ▸ List.mem_append_right l (List.mem_singleton_self s)
  have h' := (Hom.mem_fibre f s j).1 hsj
  rw [h] at h'
  exact Option.some_inj.1 h' ▸ hs

/-- A morphism over an identity is an identity. -/
theorem eq_id_of_map_eq_some {x : Pair} (f : x ⟶ x) (h : Hom.map f = some) : f = 𝟙 x := by
  refine hom_ext_fibre (funext fun j => ?_)
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (Hom.nodup_fibre f j)
    (List.nodup_singleton j)).2 fun i => ?_)
  rw [Hom.mem_fibre, h, Option.some_inj, List.mem_singleton]

/-- Over the map `ρⁱ : ⟨n⟩ → ⟨1⟩`, which sends `i` to the point of `⟨1⟩°` and the other points
to the base point, there is a morphism from `(⟨n⟩, S)` to the module `m` when `i` is in `S`, and
to the algebra `a` when it is not. -/
theorem exists_hom_rho (x : Pair) (i : Fin x.1) :
    ∃ f : x ⟶ mk 1 {_j | i ∈ x.2}, ∀ i', Hom.map f i' = if i' = i then some 0 else none := by
  refine ⟨⟨(fun i' => if i' = i then some 0 else none, fun _ => [i]),
    fun _ => List.nodup_singleton _, fun i' j => ?_, fun i' hi' j h => ?_, fun j hj => ?_⟩,
    fun _ => rfl⟩
  · rw [Subsingleton.elim j 0, List.mem_singleton]
    by_cases h : i' = i <;> simp [h]
  · by_cases h' : i' = i
    · exact h' ▸ hi'
    · have h'' : (if i' = i then some (0 : Fin 1) else none) = some j := h
      rw [if_neg h'] at h''
      exact nomatch h''
  · exact ⟨[], i, rfl, hj, fun _ h => absurd h List.not_mem_nil⟩

/-- The target of a morphism over `ρⁱ` is determined by the source: an object `(⟨n⟩, S)` is the
sequence of the `n` objects `a` or `m` to which it is sent over the maps `ρⁱ`. -/
theorem eq_of_map_eq_rho (x : Pair) (i : Fin x.1) (T : Set (Fin 1)) (f : x ⟶ mk 1 T)
    (hf : ∀ i', Hom.map f i' = if i' = i then some 0 else none) : T = {_j | i ∈ x.2} := by
  ext j
  rw [Subsingleton.elim j 0]
  constructor
  · intro hj
    obtain ⟨l, s, hl, hs, -⟩ := Hom.exists_fibre_eq f hj
    have hsj : s ∈ Hom.fibre f 0 := hl ▸ List.mem_append_right l (List.mem_singleton_self s)
    have h' := (Hom.mem_fibre f s 0).1 hsj
    rw [hf] at h'
    by_cases hsi : s = i
    · exact hsi ▸ hs
    · rw [if_neg hsi] at h'
      exact nomatch h'
  · intro hi
    exact Hom.mem_of_map_eq f hi ((hf i).trans (if_pos rfl))

/-! ### The nerve and its map to the nerve of pointed finite sets -/

/-- The map to the nerve of the category of pointed finite sets sends the vertex `(⟨n⟩, S)` to
the vertex `⟨n⟩`. -/
theorem leftModuleOperad_app_vertex (x : Pair) :
    leftModuleOperad.app (Opposite.op ⦋0⦌) (nerveEquiv.symm x) = NFin.pt x.1 :=
  rfl

/-- The map to the nerve of the category of pointed finite sets sends the edge of a morphism
to the edge of its underlying map of pointed sets. -/
theorem homEquiv_map_leftModuleOperad {x y : Pair} (f : x ⟶ y) :
    nerve.homEquiv (C := FinPtd.{0}) ((nerve.edgeMk f).map leftModuleOperad) = Hom.map f :=
  nerve.homEquiv_edgeMk_map_nerveMap f forget

/-- The simplicial set `LM^⊗` is an ∞-category. -/
theorem quasicategory : SSet.Quasicategory (nerve Pair) :=
  inferInstance

/-- The map of the nerves makes `LM^⊗` an ∞-operad. -/
theorem isInfinityOperad : IsInfinityOperad leftModuleOperad :=
  FoundationalLemmas.LMOperad.isInfinityOperad_leftModuleOperad_iff.2
    HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad.isInfinityOperad_lmProj

/-- Over the vertex `⟨n⟩` lie `2 ^ n` vertices, one for each subset of `⟨n⟩°`. -/
theorem natCard_vertex_over (n : ℕ) :
    Nat.card {v : (nerve Pair) _⦋0⦌ //
      leftModuleOperad.app (Opposite.op ⦋0⦌) v = NFin.pt n} = 2 ^ n := by
  rw [← natCard_fst_eq n]
  refine Nat.card_congr (nerveEquiv.subtypeEquiv fun v => ?_)
  have h : nerveEquiv (leftModuleOperad.app (Opposite.op ⦋0⦌) v)
      = FinPtd.of (nerveEquiv v).1 := rfl
  constructor
  · intro hv
    rw [hv] at h
    exact (congrArg ULift.down h).symm
  · intro hv
    apply nerveEquiv.injective
    rw [h, hv]
    rfl

/-! ### The category of pairs with coloured points -/

/-- In a fibre coloured `a, …, a` or `a, …, a, m`, a point of the colour `m` occurs only over a
point of the colour `m`. -/
theorem eq_m_of_isColoring {I : Type} {X : I → LM.Color} {Y : LM.Color} {l : List I}
    (h : LM.IsColoring X Y l) {i : I} (hi : i ∈ l) (hm : X i = .m) : Y = .m := by
  obtain ⟨k, hk⟩ := h
  have hmem : LM.Color.m ∈ l.map X := List.mem_map.2 ⟨i, hi, hm⟩
  rw [hk] at hmem
  rcases List.mem_append.1 hmem with h' | h'
  · exact absurd (List.eq_of_mem_replicate h') (by decide)
  · by_contra hY
    rw [if_neg hY] at h'
    exact absurd h' List.not_mem_nil

/-- A fibre coloured `a, …, a, m` ends with a point of the colour `m` and has no other. -/
theorem exists_eq_append_of_isColoring {I : Type} {X : I → LM.Color} {l : List I}
    (h : LM.IsColoring X .m l) : ∃ l₁ s, l = l₁ ++ [s] ∧ X s = .m ∧ ∀ i ∈ l₁, X i ≠ .m := by
  obtain ⟨k, hk⟩ := h
  rw [if_pos rfl] at hk
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := List.map_eq_append_iff.1 hk
  obtain ⟨s, rfl, hs⟩ := List.map_eq_singleton_iff.1 h₂
  refine ⟨l₁, s, hl, hs, fun i hi his => ?_⟩
  have hmem : X i ∈ List.replicate k LM.Color.a := h₁ ▸ List.mem_map_of_mem hi
  exact absurd ((List.eq_of_mem_replicate hmem).symm.trans his) (by decide)

/-- A list without points of the colour `m` is coloured `a, …, a`. -/
theorem map_eq_replicate {I : Type} {X : I → LM.Color} {l : List I} (h : ∀ i ∈ l, X i ≠ .m) :
    l.map X = List.replicate l.length .a :=
  List.eq_replicate_iff.2 ⟨List.length_map _, fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    have := h i hi
    cases hX : X i with
    | a => rfl
    | m => exact absurd hX this⟩

/-- The pair `(⟨n⟩, S)` of an object of the category `CategoryTheory.LM`, which records the
subset `S` as a colouring of `⟨n⟩°`: the points of `S` are those of the colour `m`. -/
abbrev ofLM (x : LM) : Pair :=
  mk x.n {i | x.col i = .m}

/-- The morphism of pairs of a morphism of the category `CategoryTheory.LM`: the same map of
pointed sets and the same ordered fibres. -/
def ofLMHom {x y : LM} (f : x ⟶ y) : ofLM x ⟶ ofLM y :=
  ⟨(fun i => (LM.Hom.toAss f).toFinPointed.hom.toFun (some i), (LM.Hom.toAss f).fibre),
    (LM.Hom.toAss f).nodup, (LM.Hom.toAss f).mem_fibre,
    fun i hi j h => eq_m_of_isColoring (LM.Hom.coloring f j)
      (((LM.Hom.toAss f).mem_fibre i j).2 h) hi,
    fun j hj => by
      have hc := LM.Hom.coloring f j
      rw [show y.col j = .m from hj] at hc
      exact exists_eq_append_of_isColoring hc⟩

/-- The objects of the two categories correspond. -/
theorem bijective_ofLM : Function.Bijective ofLM := by
  classical
  refine ⟨fun x y h => ?_, fun p => ?_⟩
  · obtain ⟨n, c⟩ := x
    obtain ⟨n', c'⟩ := y
    obtain rfl : n = n' := congrArg Sigma.fst h
    have hS : {i | c i = LM.Color.m} = {i | c' i = LM.Color.m} := eq_of_heq (Sigma.mk.inj h).2
    have : c = c' := funext fun i => by
      have hi : c i = .m ↔ c' i = .m := Set.ext_iff.1 hS i
      cases hc : c i <;> cases hc' : c' i <;> simp_all
    rw [this]
  · obtain ⟨n, S⟩ := p
    refine ⟨⟨n, fun i => if i ∈ S then .m else .a⟩, ?_⟩
    show mk n {i | (if i ∈ S then LM.Color.m else LM.Color.a) = LM.Color.m} = mk n S
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [hi]

/-- The morphisms of the two categories correspond. -/
theorem bijective_ofLMHom (x y : LM) :
    Function.Bijective (ofLMHom : (x ⟶ y) → (ofLM x ⟶ ofLM y)) := by
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · refine LM.Hom.ext (Ass.Hom.ext ?_ (congrArg Hom.fibre h))
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    cases o with
    | none =>
      exact (LM.Hom.toAss f).toFinPointed.hom.map_point.trans
        (LM.Hom.toAss g).toFinPointed.hom.map_point.symm
    | some i => exact congrFun (congrArg Hom.map h) i
  · have hc : ∀ j, LM.IsColoring x.col (y.col j) (Hom.fibre φ j) := fun j => by
      by_cases hy : y.col j = .m
      · obtain ⟨l, s, hl, hs, hls⟩ := Hom.exists_fibre_eq φ (j := j) hy
        refine ⟨l.length, ?_⟩
        rw [hl, List.map_append, map_eq_replicate hls, List.map_singleton,
          show x.col s = .m from hs, if_pos hy]
      · refine ⟨(Hom.fibre φ j).length, ?_⟩
        rw [map_eq_replicate fun i hi hm =>
          hy (Hom.mem_of_map_eq φ hm ((Hom.mem_fibre φ i j).1 hi)), if_neg hy, List.append_nil]
    exact ⟨⟨⟨FinPointed.ofPartial (Hom.map φ), Hom.fibre φ, Hom.nodup_fibre φ,
      Hom.mem_fibre φ⟩, hc⟩, hom_ext_fibre rfl⟩

/-- The correspondence of the morphisms takes identities to identities. -/
theorem ofLMHom_id (x : LM) : ofLMHom (𝟙 x) = 𝟙 (ofLM x) :=
  hom_ext_fibre rfl

/-- The correspondence of the morphisms takes composites to composites. -/
theorem ofLMHom_comp {x y z : LM} (f : x ⟶ y) (g : y ⟶ z) :
    ofLMHom (f ≫ g) = ofLMHom f ≫ ofLMHom g :=
  hom_ext_fibre rfl

/-- The correspondence is over the pointed finite sets: it keeps `⟨n⟩`, the underlying maps of
pointed sets and the ordered fibres. -/
theorem ofLMHom_map_fibre {x y : LM} (f : x ⟶ y) :
    (ofLM x).1 = x.n ∧ (ofLM y).1 = y.n ∧
      (∀ i, Hom.map (ofLMHom f) i = (LM.Hom.toAss f).toFinPointed.hom.toFun (some i)) ∧
        Hom.fibre (ofLMHom f) = (LM.Hom.toAss f).fibre :=
  ⟨rfl, rfl, fun _ => rfl, rfl⟩

/-- The vertices of the simplicial set `SSet.lmNerve`, the nerve of the category
`CategoryTheory.LM`, correspond to the vertices of the nerve of the category of pairs. -/
theorem bijective_lmNerve_vertex :
    Function.Bijective fun v : SSet.lmNerve.{0} _⦋0⦌ =>
      (nerveEquiv.symm (ofLM (nerveEquiv v.down)) : (nerve Pair) _⦋0⦌) :=
  nerveEquiv.symm.bijective.comp
    (bijective_ofLM.comp (nerveEquiv.bijective.comp ULift.down_bijective))

end LeftModuleOperadSanity

end InfinityCat
