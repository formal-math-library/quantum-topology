import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.Lemmas.InfinityCat.LeftModuleHeight
import Canon.Lemmas.SSet.ArrowTriangle

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

namespace OperadModuleSanity

/-- The colour `a₋ = (⟨1⟩, 0, 0)`. -/
abbrev aMinus : BM := ⟨1, ![0], ![0], by decide⟩

/-- The colour `m = (⟨1⟩, 0, 1)`, the module colour in the source's notation
(`a₋ = (⟨1⟩,0,0)`, `m = (⟨1⟩,0,1)`, `a₊ = (⟨1⟩,1,1)`, Lurie, Higher Algebra, Notation 4.3.1.5). -/
abbrev modObj : BM := ⟨1, ![0], ![1], by decide⟩

/-- The empty object `⟨0⟩`. -/
abbrev emptyObj : BM := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0⟩

/-- `(a₋, m)` over `⟨2⟩`. -/
abbrev leftPair : BM := ⟨2, ![0, 0], ![0, 1], by decide⟩

/-- Every point of an object of `BM^⊗` has colour `a₋ = (0, 0)`, `m = (0, 1)` or
`a₊ = (1, 1)`; `(1, 0)` never occurs. -/
theorem bm_colour_cases (x : BM) (i : Fin x.n) :
    (x.lo i, x.hi i) = (0, 0) ∨ (x.lo i, x.hi i) = (0, 1) ∨ (x.lo i, x.hi i) = (1, 1) := by
  have h := x.lo_le_hi i
  revert h
  generalize x.lo i = a
  generalize x.hi i = b
  revert a b
  decide

/-- Degenerate: `a₋` has a unit `⟨0⟩ → a₋` (empty fibre). -/
theorem nonempty_unit_aMinus : Nonempty (emptyObj ⟶ aMinus) :=
  ⟨⟨⟨FinPointed.ofPartial Fin.elim0, fun _ => [], fun _ => List.nodup_nil, fun i => i.elim0⟩,
    fun _ => rfl⟩⟩

/-- Non-instance: `m` has no unit: no map `⟨0⟩ → m`. -/
theorem isEmpty_unit_modObj : IsEmpty (emptyObj ⟶ modObj) := ⟨fun f => by
  have h := f.chain (0 : Fin 1)
  have hnil : f.toAss.fibre (0 : Fin 1) = [] := List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0
  rw [hnil] at h
  revert h
  decide⟩

/-- The left action `a₋ ⊗ m → m` exists in the order `(a₋, m)` …
Catalogue: qt-def-the-category-bm-tensor-concretely. -/
theorem nonempty_leftAction :
    ∃ f : leftPair ⟶ modObj, f.toAss.fibre (0 : Fin 1) = [(0 : Fin 2), 1] :=
  ⟨⟨Ass.ofOrdering [(0 : Fin 2), 1] (by decide), fun j => by revert j; decide⟩, rfl⟩

/-- The left action `a₋ ⊗ m → m` of `BM^⊗`: the active `⟨2⟩ → ⟨1⟩` with fibre ordered `(a₋, m)`,
whose chain `0 = c₋(a₋) ≤ c₊(a₋) = c₋(m) ≤ c₊(m) = 1` is the one Lurie, Higher Algebra,
Notation 4.3.1.5 requires. -/
def leftActionHom : BM.Hom leftPair modObj :=
  ⟨Ass.ofOrdering [(0 : Fin 2), 1] (by decide), fun j => by revert j; decide⟩

/-- … and not in the order `(m, a₋)`. -/
theorem leftAction_fibre_ne (f : leftPair ⟶ modObj) :
    f.toAss.fibre (0 : Fin 1) ≠ [(1 : Fin 2), 0] := fun hf => by
  have h := f.chain (0 : Fin 1)
  rw [hf] at h
  revert h
  decide

/-- The colour `a₊ = (⟨1⟩, 1, 1)`. -/
abbrev aPlus : BM := ⟨1, ![1], ![1], by decide⟩

/-- `(m, a₊)` over `⟨2⟩`. -/
abbrev rightPair : BM := ⟨2, ![0, 1], ![1, 1], by decide⟩

/-- `(a₋, a₋, m)` over `⟨3⟩`. -/
abbrev leftTriple : BM := ⟨3, ![0, 0, 0], ![0, 0, 1], by decide⟩

/-- The right action `m ⊗ a₊ → m` exists in the order `(m, a₊)`: its chain is
`0 = c₋(m) ≤ c₊(m) = c₋(a₊) ≤ c₊(a₊) = 1`. -/
theorem nonempty_rightAction :
    ∃ f : rightPair ⟶ modObj, f.toAss.fibre (0 : Fin 1) = [(0 : Fin 2), 1] :=
  ⟨⟨Ass.ofOrdering [(0 : Fin 2), 1] (by decide), fun j => by revert j; decide⟩, rfl⟩

/-- … and not in the order `(a₊, m)`: `a₊` acts on the right only. -/
theorem rightAction_fibre_ne (f : rightPair ⟶ modObj) :
    f.toAss.fibre (0 : Fin 1) ≠ [(1 : Fin 2), 0] := fun hf => by
  have h := f.chain (0 : Fin 1)
  rw [hf] at h
  revert h
  decide

/-- A list of points of `⟨1⟩°` without repetition is `[]` or `[1]`. -/
theorem eq_nil_or_singleton_of_nodup {l : List (Fin 1)} (h : l.Nodup) : l = [] ∨ l = [0] := by
  match l, h with
  | [], _ => exact Or.inl rfl
  | [a], _ => exact Or.inr (by rw [Subsingleton.elim a 0])
  | a :: b :: l, h =>
    rw [Subsingleton.elim a b] at h
    exact absurd (List.mem_cons_self) (List.nodup_cons.1 h).1

/-- Non-instance: `BM` has no operation from `a₋` to `a₊`: the only maps `a₋ → a₊` of `BM^⊗`
forget the point and insert the unit of `a₊` (empty fibre). -/
theorem aMinus_aPlus_fibre (f : aMinus ⟶ aPlus) : f.toAss.fibre (0 : Fin 1) = [] := by
  rcases eq_nil_or_singleton_of_nodup (f.toAss.nodup 0) with h | h
  · exact h
  · have hc := f.chain (0 : Fin 1)
    rw [h] at hc
    exact absurd hc (by decide)

/-- The map `(a₋, a₋, m) → (a₋, m)` of `BM^⊗` multiplying the two points of colour `a₋`
in the order `(2, 1)` and keeping the module point. -/
def swapMulHom : BM.Hom leftTriple leftPair :=
  ⟨⟨FinPointed.ofPartial ![some 0, some 0, some 1], ![[1, 0], [2]],
    fun j => by revert j; decide, fun i j => by revert i j; decide⟩, fun j => by revert j; decide⟩

/-- Composition orders a fibre first by the order of the indices and then inside each fibre:
the composite of `(a₋, a₋, m) → (a₋, m)`, with fibres `(2, 1)` and `(3)`, and the left action
`(a₋, m) → m`, with fibre `(1, 2)`, has fibre `(2, 1, 3)`. -/
theorem swapMul_comp_leftAction_fibre :
    (CategoryStruct.comp (obj := BM) swapMulHom leftActionHom).toAss.fibre (0 : Fin 1) =
      [(1 : Fin 3), 0, 2] := by
  decide

/-- `BM.chain a l = some b` says that `a`, the pairs of `l` and `b` link up: the second
entry of each is the first entry of the next. -/
theorem chain_eq_some_iff (a b : Fin 2) (l : List (Fin 2 × Fin 2)) :
    BM.chain a l = some b ↔
      List.IsChain (fun p q : Fin 2 × Fin 2 => p.2 = q.1) ((a, a) :: (l ++ [(b, b)])) := by
  induction l generalizing a with
  | nil =>
    change some a = some b ↔ _
    rw [List.nil_append, List.isChain_pair, Option.some_inj]
  | cons p l ih =>
    have hstep : BM.chain a (p :: l) = if a = p.1 then BM.chain p.2 l else none := by
      simp only [BM.chain, List.foldlM_cons]
      split_ifs <;> rfl
    rw [hstep, List.cons_append, List.isChain_cons_cons]
    split_ifs with h
    · rw [ih, List.isChain_cons, List.isChain_cons (x := p)]
      exact (and_iff_right h).symm
    · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.1 h⟩

/-- Characterisation, in the source's display: a map `α` of `Assoc^⊗` underlies a map
`(⟨n⟩, c₋, c₊) → (⟨n'⟩, c'₋, c'₊)` of `BM^⊗` iff for every `j`, with fibre `i₁ ≺ ⋯ ≺ i_m`,
`c'₋(j) = c₋(i₁)`, `c₊(i₁) = c₋(i₂)`, …, `c₊(i_m) = c'₊(j)`; for `m = 0` this reads
`c'₋(j) = c'₊(j)`. -/
theorem exists_hom_toAss_iff (x y : BM) (φ : Ass.Hom x.n y.n) :
    (∃ f : x ⟶ y, f.toAss = φ) ↔ ∀ j, List.IsChain (fun p q : Fin 2 × Fin 2 => p.2 = q.1)
      ((y.lo j, y.lo j) ::
        ((φ.fibre j).map (fun i => (x.lo i, x.hi i)) ++ [(y.hi j, y.hi j)])) := by
  constructor
  · rintro ⟨f, rfl⟩ j
    exact (chain_eq_some_iff _ _ _).1 (f.chain j)
  · exact fun h => ⟨⟨φ, fun j => (chain_eq_some_iff _ _ _).2 (h j)⟩, rfl⟩

/-- A map of `BM^⊗` is determined by its map of `Assoc^⊗`: composition and identities are those of
`Assoc^⊗`. -/
theorem toAss_faithful : (BM.toAss).Faithful :=
  ⟨fun h => BM.Hom.ext h⟩

/-- On colours, `Pr(a, m) = a₋`, `Pr(m, m) = m`, `Pr(m, a) = a₊`, `Pr(a, a) = ⟨0⟩`. -/
theorem pr_ofColor :
    List.ofFn (BM.pr (LM.ofColor .a) (LM.ofColor .m)).lo = [0] ∧
      List.ofFn (BM.pr (LM.ofColor .a) (LM.ofColor .m)).hi = [0] ∧
    List.ofFn (BM.pr (LM.ofColor .m) (LM.ofColor .m)).lo = [0] ∧
      List.ofFn (BM.pr (LM.ofColor .m) (LM.ofColor .m)).hi = [1] ∧
    List.ofFn (BM.pr (LM.ofColor .m) (LM.ofColor .a)).lo = [1] ∧
      List.ofFn (BM.pr (LM.ofColor .m) (LM.ofColor .a)).hi = [1] ∧
    (BM.pr (LM.ofColor .a) (LM.ofColor .a)).n = 0 := by
  decide

/-- Characterisation: `Pr((⟨2⟩, {1}), (⟨2⟩, {1}))` has `X = {(1,1), (1,2), (2,1)}` in lexicographic
order, coloured `m, a₊, a₋`. -/
theorem pr_lex :
    List.ofFn (BM.pr ⟨2, ![.m, .a]⟩ ⟨2, ![.m, .a]⟩).lo = [0, 1, 0] ∧
      List.ofFn (BM.pr ⟨2, ![.m, .a]⟩ ⟨2, ![.m, .a]⟩).hi = [1, 1, 0] := by
  decide

/-- `Pr` sends `(a, m)` to `a₋` (the left-module colour times the right-module colour of `RM` is
the left algebra). -/
theorem prFunctor_obj_a_m :
    List.ofFn (BM.prFunctor.obj (LM.ofColor .a, LM.ofColor .m)).lo = [0] ∧
      List.ofFn (BM.prFunctor.obj (LM.ofColor .a, LM.ofColor .m)).hi = [0] := by
  decide

/-- The edge of `N(RM^⊗)` at a morphism. -/
abbrev rmEdge {x y : RM} (f : x ⟶ y) : rmNerve.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- On nerves, `Pr` sends the vertex `(x, y)` of `LM^⊗ × RM^⊗` to the vertex `Pr(x, y)` (not
`Pr(y, x)`): the triple on the pairs `(i, j)` with `i` in the module part of `x` or `j` in the
module part of `y`. -/
theorem prNerveMap_vertex (x : LM) (y : RM) :
    (prNerveMap.app _
        ((lmVertex x, rmVertex y) : (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌)).down.obj 0 =
      BM.pr x y.toLM :=
  rfl

/-- `Pr` on maps, the left action: `Pr(act, id) : Pr((a, m), m) → Pr(m, m) = m` is the left action
`a₋ ⊗ m → m` of `BM^⊗`, its fibre ordered `(a₋, m)` (HA 4.3.2.1(2)(ii)). -/
theorem prFunctor_map_act_fibre :
    ((BM.prFunctor.map ((LM.act 1, 𝟙 (LM.ofColor .m)) :
        ((LM.tuple 1, LM.ofColor .m) : LM × LM) ⟶ (LM.ofColor .m, LM.ofColor .m))).toAss.fibre
        ⟨0, by decide⟩).map (fun i => ((BM.pr (LM.tuple 1) (LM.ofColor .m)).lo i,
          (BM.pr (LM.tuple 1) (LM.ofColor .m)).hi i)) = [(0, 0), (0, 1)] := by
  decide

/-- `Pr` on maps, the right action: `LM.act 1` read in `RM^⊗` (fibres reversed) gives
`Pr(id, act) : Pr(m, (a, m)) → m`, the right action `m ⊗ a₊ → m`, its fibre ordered `(m, a₊)`
(HA 4.3.2.1(2)(iii)); without the reversal it would be `(a₊, m)`, which is no map of `BM^⊗`. -/
theorem prFunctor_map_right_act_fibre :
    ((BM.prFunctor.map ((𝟙 (LM.ofColor .m), LM.act 1) :
        ((LM.ofColor .m, LM.tuple 1) : LM × LM) ⟶ (LM.ofColor .m, LM.ofColor .m))).toAss.fibre
        ⟨0, by decide⟩).map (fun i => ((BM.pr (LM.ofColor .m) (LM.tuple 1)).lo i,
          (BM.pr (LM.ofColor .m) (LM.tuple 1)).hi i)) = [(0, 1), (1, 1)] := by
  decide

/-- The same fibre read off the list `BM.prFibre` itself: the pairs over the point `(1, 1)` of
`Pr(m, m)` are `(1, 2)` and `(1, 1)`, in this order, of colours `m` and `a₊`: the fibre of the
second factor is run through backwards. -/
theorem prFibre_right_act :
    (BM.prFibre (𝟙 (LM.ofColor .m)) (LM.act 1) ⟨0, by decide⟩).map
      (fun i => ((BM.pr (LM.ofColor .m) (LM.tuple 1)).lo i,
        (BM.pr (LM.ofColor .m) (LM.tuple 1)).hi i)) = [(0, 1), (1, 1)] := by
  decide

/-- A vertex lies in `largestWith _ 0 R` iff it satisfies `R`. -/
private lemma mem_largestWith_zero_iff {X : SSet.{u}} {R : X _⦋0⦌ → Prop} (x : X _⦋0⦌) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) ↔ R x := by
  constructor
  · intro hx
    simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
      Set.mem_sUnion] at hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
    exact hB x hxB
  · intro hx
    have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact hx
    exact hle _ (Subcomplex.mem_ofSimplex_obj x)

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- Characterisation: a vertex `(X, F)` lies in `LMod(C_m)^⊗` iff `F : LM^⊗ → C^⊗` carries inert
edges to inert edges of `C^⊗`. -/
theorem mem_relativeLeftModuleOperad_iff (v : (leftModuleFamily q) _⦋0⦌) :
    v ∈ (relativeLeftModuleOperad q).obj (op ⦋0⦌) ↔
      ∀ e : lmNerve.{u} _⦋1⦌, IsInertOver lmProj e → IsInertOver (q ≫ bmProj)
        ((mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _ v)).app _ e) := by
  rw [relativeLeftModuleOperad, mem_largestWith_zero_iff]

/-- Characterisation (the universal property at `K = Δ⁰`): the functor `F` of a vertex `(X, F)`
lies over `Pr(-, X) : LM^⊗ → BM^⊗`. -/
theorem mapOfVertex_comp (v : (leftModuleFamily q) _⦋0⦌) :
    mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _ v) ≫ q =
      lift (𝟙 _) (const ((pullback.snd _ _ : leftModuleFamily q ⟶ _).app _ v)) ≫
        prNerveMap := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ)
    (pullback.condition (f := (ihom lmNerve.{u}).map q) (g := curry prNerveMap))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp] at hc
  rw [mapOfVertex, Category.assoc, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hc,
    ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry, ← Category.assoc,
    lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, comp_const]

/-- Degenerate: if `C^⊗` has no vertices, `LMod(C_m)^⊗` has none (a vertex carries a functor
`LM^⊗ → C^⊗`, and `LM^⊗` has the vertex `m`). -/
theorem isEmpty_relativeLeftModuleOperad [IsEmpty (C _⦋0⦌)] :
    IsEmpty ((relativeLeftModuleOperad q : SSet.{u}) _⦋0⦌) :=
  ⟨fun v => isEmptyElim ((mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _
    ((relativeLeftModuleOperad q).ι.app _ v))).app _ lmModuleVertex)⟩

/-- The functor `F` of a vertex `(X, F)` of `LMod(C_m)^⊗` lies over `Pr(-, X)` at every object
of `LM^⊗`, not only at `m`: for every object `l` of `LM^⊗`, `C^⊗` has a vertex over `Pr(l, X)`,
namely `F(l)`. -/
theorem exists_vertex_over_pr (v : (relativeLeftModuleOperad q : SSet.{u}) _⦋0⦌) (l : LM) :
    ∃ c : C _⦋0⦌, (q.app _ c).down.obj 0 =
      BM.pr l (((relativeLeftModuleOperad.proj q).app _ v).down.obj 0).toLM := by
  refine ⟨(mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _
    ((relativeLeftModuleOperad q).ι.app _ v))).app _ (lmVertex l), ?_⟩
  exact congrArg (fun φ : lmNerve.{u} ⟶ bmNerve.{u} => (φ.app _ (lmVertex l)).down.obj 0)
    (mapOfVertex_comp q ((relativeLeftModuleOperad q).ι.app _ v))

/-- Characterisation at `q = 𝟙 N(BM^⊗)`: the vertex over `X` lies in `LMod(BM_m)^⊗` iff
`Pr(-, X) : LM^⊗ → BM^⊗` carries inert edges of `LM^⊗` to inert edges of `BM^⊗`. -/
theorem mem_relativeLeftModuleOperad_id_iff (v : (leftModuleFamily (𝟙 bmNerve.{u})) _⦋0⦌) :
    v ∈ (relativeLeftModuleOperad (𝟙 bmNerve.{u})).obj (op ⦋0⦌) ↔
      ∀ e : lmNerve.{u} _⦋1⦌, IsInertOver lmProj e → IsInertOver bmProj
        ((lift (𝟙 _) (const ((pullback.snd _ _ : leftModuleFamily (𝟙 bmNerve.{u}) ⟶ _).app _ v)) ≫
          prNerveMap).app _ e) := by
  rw [relativeLeftModuleOperad, mem_largestWith_zero_iff, ← mapOfVertex_comp, Category.comp_id,
    Category.id_comp]

/-- `θ(X, F) = (F(m), X)` lies over `Pr(m, X)`: its `C^⊗`-component composed with `q` is
`Pr(m, -)` on the `RM^⊗`-component. -/
theorem forget_fst_comp :
    (relativeLeftModuleOperad.forget q ≫ pullback.fst _ _) ≫ q =
      relativeLeftModuleOperad.proj q ≫
        lift (const (lmVertex (LM.ofColor .m))) (𝟙 _) ≫ prNerveMap := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, relativeLeftModuleOperad.forget,
    pullback.lift_snd]

/-- The `RM^⊗`-component of `θ` is the projection `LMod(C_m)^⊗ → RM^⊗`. -/
theorem forget_snd :
    relativeLeftModuleOperad.forget q ≫ pullback.snd _ _ = relativeLeftModuleOperad.proj q :=
  relativeLeftModuleOperad.forget_snd q

/-- `θ` restricts along `{m} ↪ LM^⊗`: the `C^⊗`-component of `θ(v)` is the functor of `v`
evaluated at the vertex `m = lmModuleVertex`. -/
theorem forget_fst_app (v : (relativeLeftModuleOperad q : SSet.{u}) _⦋0⦌) :
    (relativeLeftModuleOperad.forget q ≫ pullback.fst _ _).app _ v =
      (mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _
        ((relativeLeftModuleOperad q).ι.app _ v))).app _ (lmVertex (LM.ofColor .m)) := by
  rw [relativeLeftModuleOperad.forget, pullback.lift_fst]
  simp only [NatTrans.comp_app_apply, mapOfVertex, SSet.yonedaEquiv_symm_zero,
    MonoidalClosed.uncurry_eq]
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  · have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    simp [h0]
    rfl

/-- Over `X ∈ RM^⊗`, `θ(v)` lies over `Pr(m, X)` (evaluation at `m`, not at `a`). -/
theorem forget_fst_obj (v : (relativeLeftModuleOperad q : SSet.{u}) _⦋0⦌) :
    (q.app _ ((relativeLeftModuleOperad.forget q ≫ pullback.fst _ _).app _ v)).down.obj 0 =
      BM.pr (LM.ofColor .m) (((relativeLeftModuleOperad.proj q).app _ v).down.obj 0).toLM := by
  have h : (relativeLeftModuleOperad.forget q ≫ pullback.fst _ _) ≫ q =
      relativeLeftModuleOperad.proj q ≫ lift (const (lmVertex (LM.ofColor .m))) (𝟙 _) ≫
        prNerveMap := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, relativeLeftModuleOperad.forget,
      pullback.lift_snd]
  exact congrArg (fun φ => (φ.app (op ⦋0⦌) v).down.obj 0) h

/-- `θ` separates `m` from `a`: over `X = m`, `θ(v)` does not lie over `Pr(a, m) = a₋`. -/
theorem forget_fst_obj_ne (v : (relativeLeftModuleOperad q : SSet.{u}) _⦋0⦌)
    (hv : ((relativeLeftModuleOperad.proj q).app _ v).down.obj 0 = ⟨1, fun _ => .m⟩) :
    (q.app _ ((relativeLeftModuleOperad.forget q ≫ pullback.fst _ _).app _ v)).down.obj 0 ≠
      BM.pr (LM.ofColor .a) (LM.ofColor .m) := by
  rw [forget_fst_obj, hv]
  exact fun h => absurd (congrArg (fun b : BM => List.ofFn b.hi) h) (by decide)

/-- `γ_[n]` sends the module point `n + 1` of `LCut([n])` to `∗`. -/
theorem gamma_module_point (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ)
    (k : Fin (A.lcut.obj a).n) (hk : k.val = a.unop.len) :
    (LM.Hom.toAss (A.γ.app a)).toFinPointed.hom.toFun (some k) = none := by
  simpa [hk] using A.γ_app a k

/-- `LCut([1]) = (⟨2⟩, {2})`, the sequence `(a, m)`. -/
theorem lcut_obj_one (A : LM.CutApproximation) : A.lcut.obj (op ⦋1⦌) = ⟨2, ![.a, .m]⟩ := by
  rw [A.lcut_obj]
  refine congrArg (LM.mk 2) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- `LCut(α)` sends the module point to the module point (`α⁻¹[n] = [m]`). -/
theorem lcut_map_module_point (A : LM.CutApproximation) {a b : SimplexCategoryᵒᵖ} (α : a ⟶ b)
    (k : Fin (A.lcut.obj a).n) (hk : k.val = a.unop.len) :
    ((LM.Hom.toAss (A.lcut.map α)).toFinPointed.hom.toFun (some k)).map Fin.val =
      some b.unop.len := by
  have hall : (Finset.univ.filter fun x : Fin (b.unop.len + 1) =>
      (α.unop.toOrderHom x).val < a.unop.len + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ => (α.unop.toOrderHom x).isLt
  rw [A.lcut_map, SimplexCategory.cutThreshold, hk, hall, Finset.card_univ, Fintype.card_fin]
  simp

/-- Degenerate `[0]`: `LCut([0]) = (⟨1⟩, {1})`, the colour `m`. -/
theorem lcut_obj_zero (A : LM.CutApproximation) : A.lcut.obj (op ⦋0⦌) = LM.ofColor .m := by
  rw [A.lcut_obj]
  refine congrArg (LM.mk 1) (funext fun i => ?_)
  fin_cases i; rfl

/-- Degenerate `[0]`: `γ_[0] : LCut([0]) = m → Cut([0]) = ⟨0⟩` sends the module point to `∗`. -/
theorem gamma_zero (A : LM.CutApproximation) (k : Fin (A.lcut.obj (op ⦋0⦌)).n) :
    (LM.Hom.toAss (A.γ.app (op ⦋0⦌))).toFinPointed.hom.toFun (some k) = none := by
  have h := A.γ_app (op ⦋0⦌) k
  have hk : k.val = 0 := by
    have := k.isLt
    have hn : (A.lcut.obj (op ⦋0⦌)).n = 1 := congrArg LM.n (A.lcut_obj (op ⦋0⦌))
    omega
  rw [if_pos (by simpa using hk)] at h
  exact Option.map_eq_none_iff.1 h

/-- Maps of `Assoc^⊗` with increasing fibres agree once their maps of `Fin∗` agree. -/
theorem assHom_ext_of_sorted {p r : ℕ} (f g : Ass.Hom p r) (h : f.toFinPointed = g.toFinPointed)
    (hf : ∀ j, (f.fibre j).Pairwise (· < ·)) (hg : ∀ j, (g.fibre j).Pairwise (· < ·)) : f = g :=
  Ass.Hom.ext h (funext fun j => List.Perm.eq_of_sortedLE
    ((hf j).imp le_of_lt).sortedLE ((hg j).imp le_of_lt).sortedLE
    ((List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
      rw [f.mem_fibre, g.mem_fibre, h]))

/-- Maps of `LM^⊗` between equal objects, with the same values on points (read in `ℕ`)
and increasing fibres, are equal. -/
theorem lmHom_heq {x x' y y' : LM} (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y')
    (hfg : ∀ (k : Fin x.n) (k' : Fin x'.n), k.val = k'.val →
      (f.toAss.toFun k).map Fin.val = (g.toAss.toFun k').map Fin.val)
    (hf : ∀ j, (f.toAss.fibre j).Pairwise (· < ·))
    (hg : ∀ j, (g.toAss.fibre j).Pairwise (· < ·)) : f ≍ g := by
  subst hx hy
  refine heq_of_eq (LM.Hom.ext (assHom_ext_of_sorted _ _ ?_ hf hg))
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  cases o with
  | none => exact f.toAss.toFinPointed.hom.map_point.trans g.toAss.toFinPointed.hom.map_point.symm
  | some k => exact Option.map_injective Fin.val_injective (hfg k k rfl)

/-- The fibres of `γ_[n]` have at most one point, so they are increasing. -/
theorem gamma_fibre_sorted (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ) (j) :
    ((LM.Hom.toAss (A.γ.app a)).fibre j).Pairwise (· < ·) := by
  have hval : ∀ i ∈ (LM.Hom.toAss (A.γ.app a)).fibre j, i.val = j.val := fun i hi => by
    have h := A.γ_app a i
    rw [((LM.Hom.toAss (A.γ.app a)).mem_fibre i j).1 hi] at h
    split_ifs at h
    · exact absurd h (by simp)
    · exact (Option.some_injective _ h).symm
  exact ((LM.Hom.toAss (A.γ.app a)).nodup j).imp_of_mem fun hi hi' hne =>
    absurd (Fin.ext ((hval _ hi).trans (hval _ hi').symm)) hne

/-- The laws pin `LCut` and `γ`: `LM.CutApproximation` has at most one element (and the witness
module inhabits it), so it is the source's data and not a family. -/
instance instSubsingletonCutApproximation : Subsingleton LM.CutApproximation :=
  ⟨fun A B => by
  have hl : A.lcut = B.lcut := Functor.hext (fun a => (A.lcut_obj a).trans (B.lcut_obj a).symm)
    fun a b α => lmHom_heq ((A.lcut_obj a).trans (B.lcut_obj a).symm)
      ((A.lcut_obj b).trans (B.lcut_obj b).symm) _ _
      (fun k k' hk => by rw [A.lcut_map α k, B.lcut_map α k', hk]) (A.lcut_sorted α)
      (B.lcut_sorted α)
  obtain ⟨l, lo, lm, ls, γ, γa⟩ := A
  obtain ⟨l', lo', lm', ls', γ', γa'⟩ := B
  obtain rfl : l = l' := hl
  obtain rfl : γ = γ' := NatTrans.ext (funext fun a => eq_of_heq (lmHom_heq rfl rfl _ _
    (fun k k' hk => by rw [γa a k, γa' a k', hk])
    (gamma_fibre_sorted ⟨l, lo, lm, ls, γ, γa⟩ a)
    (gamma_fibre_sorted ⟨l, lo', lm', ls', γ', γa'⟩ a)))
  rfl⟩

section CutPrepSection

open SimplexCategory

namespace CutPrep

/-- The right cone `α⁺ : [m + 1] → [n + 1]` of `α : [m] → [n]`, `m + 1 ↦ n + 1`. -/
def coneFun {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last _) fun i => (α i).castSucc

/-- `α⁺` as an order map. -/
def coneHom {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) where
  toFun := coneFun α
  monotone' x y h := by
    induction y using Fin.lastCases with
    | last => simp only [coneFun, Fin.lastCases_last]; exact Fin.le_last _
    | cast j =>
      induction x using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [coneFun, Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff]
        exact α.monotone (Fin.castSucc_le_castSucc_iff.1 h)

/-- `α⁺` sends the cone point `Fin.last` to the cone point. -/
@[simp] theorem coneHom_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    coneHom α (Fin.last _) = Fin.last _ := by
  show coneFun α (Fin.last _) = _
  simp [coneFun]

/-- `α⁺` extends `α`. -/
@[simp] theorem coneHom_castSucc {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    coneHom α i.castSucc = (α i).castSucc := by
  show coneFun α i.castSucc = _
  simp [coneFun]

/-- The right cone `[n] ↦ [n + 1]` as a functor `Δ ⥤ Δ`. -/
def rightCone : SimplexCategory ⥤ SimplexCategory where
  obj x := ⦋x.len + 1⦌
  map f := mkHom (coneHom f.toOrderHom)
  map_id x := by
    ext i : 3
    change coneHom _ i = i
    induction i using Fin.lastCases <;> simp
  map_comp f g := by
    ext i : 3
    change coneHom _ i = coneHom _ (coneHom _ i)
    induction i using Fin.lastCases <;> simp

/-- On `i ≤ n + 1`, the cut thresholds of `α⁺` and `α` agree. -/
theorem cutThreshold_coneHom {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ)
    (hi : i ≤ n + 1) : cutThreshold (coneHom α) i = cutThreshold α i := by
  unfold cutThreshold
  refine Eq.trans (congrArg Finset.card (Finset.ext fun x => ?_ : _ = Finset.map Fin.castSuccEmb
    (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < i))) (Finset.card_map _)
  induction x using Fin.lastCases with
  | last =>
    simp only [coneHom_last, Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro h; omega
    · rintro ⟨y, -, hy⟩; exact absurd hy (Fin.castSucc_ne_last y)
  | cast j =>
    simp only [coneHom_castSucc, Fin.val_castSucc, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]

/-- A cut threshold is at most `m + 1`. -/
theorem cutThreshold_le {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ) :
    cutThreshold α i ≤ m + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The threshold at `n + 1` is everything. -/
theorem cutThreshold_top {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutThreshold α (n + 1) = m + 1 := by
  unfold cutThreshold
  rw [Finset.filter_true_of_mem fun x _ => (α x).isLt, Finset.card_univ, Fintype.card_fin]

/-- `LCut(α)` on points, in values. -/
theorem cutMap_coneHom_val {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin (n + 1)) :
    (cutMap (coneHom α) k).map Fin.val =
      if cutThreshold α (k.val + 1) = 0 then none else some (cutThreshold α (k.val + 1) - 1) := by
  have h1 := cutThreshold_coneHom α (k.val + 1) (by omega)
  have h2 := cutThreshold_le α (k.val + 1)
  unfold cutMap
  split_ifs with h h' h' <;> simp_all; omega

/-- `LCut(α)` sends the module point to the module point. -/
theorem cutMap_coneHom_last {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutMap (coneHom α) (Fin.last n) = some (Fin.last m) := by
  refine Option.map_injective Fin.val_injective ?_
  rw [cutMap_coneHom_val, Fin.val_last, cutThreshold_top]
  simp

/-- The colouring of the fibres of `LCut(α)`: `a ⋯ a` over `j < m`, `a ⋯ a m` over `m`. -/
theorem cone_colouring {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    ∃ k, ((List.finRange (n + 1)).filter fun x => decide (cutMap (coneHom α) x = some j)).map
        (fun i : Fin (n + 1) => if i = Fin.last n then LM.Color.m else .a) =
      List.replicate k .a ++
        if (if j = Fin.last m then LM.Color.m else .a) = .m then [.m] else [] := by
  rw [List.finRange_succ_last, List.filter_append, List.map_append, List.filter_map,
    List.map_map]
  refine ⟨_, congrArg₂ _ ((List.map_congr_left fun x hx => ?_).trans List.map_const') ?_⟩
  · exact (if_neg (Fin.castSucc_ne_last x) : _ = LM.Color.a)
  · rw [List.filter_singleton, cutMap_coneHom_last]
    by_cases hj : j = Fin.last _
    · simp [hj]
    · simp [hj, Ne.symm hj]

/-- The colouring of the fibres of `LCut(α)`. -/
theorem lcut_colouring {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (j : Fin (b.unop.len + 1)) :
    LM.IsColouring (LM.tuple a.unop.len).col ((LM.tuple b.unop.len).col j)
      ((cutFunctor.map (rightCone.map f.unop).op : Ass.Hom _ _).fibre j) :=
  cone_colouring f.unop.toOrderHom j

/-- `LCut : Δᵒᵖ → LM^⊗`, `[n] ↦ (a, …, a, m)`, `LCut(α) = Cut(α⁺)`. -/
def lcut : SimplexCategoryᵒᵖ ⥤ LM where
  obj a := LM.tuple a.unop.len
  map f := ⟨cutFunctor.map (rightCone.map f.unop).op, lcut_colouring f⟩
  map_id a := LM.Hom.ext (by
    change cutFunctor.map (rightCone.map (𝟙 a.unop)).op = 𝟙 _
    rw [rightCone.map_id, op_id, cutFunctor.map_id])
  map_comp f g := LM.Hom.ext (by
    change cutFunctor.map (rightCone.map (g.unop ≫ f.unop)).op =
      cutFunctor.map (rightCone.map f.unop).op ≫ cutFunctor.map (rightCone.map g.unop).op
    rw [rightCone.map_comp, op_comp, cutFunctor.map_comp])

/-- `θ : ⟨n + 1⟩ → ⟨n⟩`, the module point `n + 1 ↦ ∗`, `k ↦ k`. -/
def thetaFun (n : ℕ) (k : Fin (n + 1)) : Option (Fin n) :=
  if h : k.val < n then some ⟨k.val, h⟩ else none

/-- `θ` as a map of `Assoc^⊗` (singleton fibres). -/
def thetaAss (n : ℕ) : Ass.Hom (n + 1) n :=
  ⟨FinPointed.ofPartial (thetaFun n), fun j => [j.castSucc], fun _ => List.nodup_singleton _,
    fun i j => by
      change i ∈ [j.castSucc] ↔ thetaFun n i = some j
      unfold thetaFun
      split_ifs with h
      · simp [Fin.ext_iff]
      · simp only [List.mem_singleton, iff_false]
        rintro rfl; exact h j.isLt⟩

/-- `γ_[n] = θ : LCut([n]) → Cut([n])`. -/
def gammaApp (n : ℕ) : LM.tuple n ⟶ (⟨n, fun _ => .a⟩ : LM) :=
  ⟨thetaAss n, fun j => ⟨1, by
    change List.map (fun i : Fin (n + 1) => if i = Fin.last n then LM.Color.m else LM.Color.a)
      [j.castSucc] = List.replicate 1 LM.Color.a ++
        if LM.Color.a = LM.Color.m then [LM.Color.m] else []
    simp [Fin.castSucc_ne_last]⟩⟩

/-- `θ` is natural: `LCut(α) ≫ θ = θ ≫ Cut(α)` in `Assoc^⊗`. -/
theorem theta_natural {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    @CategoryStruct.comp Assoc _ (n + 1) (m + 1) m (cutFunctor.map (mkHom (coneHom α)).op)
        (thetaAss m) =
      @CategoryStruct.comp Assoc _ (n + 1) n m (thetaAss n) (cutFunctor.map (mkHom α).op) := by
  refine assHom_ext_of_sorted _ _
    (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) (fun j => ?_) (fun j => ?_)
  · cases o with
    | none => rfl
    | some k =>
      change (cutMap (coneHom α) k).bind (thetaFun m) = (thetaFun n k).bind (cutMap α)
      induction k using Fin.lastCases with
      | last =>
        rw [cutMap_coneHom_last]
        simp [thetaFun]
      | cast k =>
        have hk : thetaFun n k.castSucc = some k := by simp [thetaFun]
        have hv := cutMap_coneHom_val α k.castSucc
        have hle := cutThreshold_le α (k.val + 1)
        rw [hk]
        change _ = cutMap α k
        simp only [Fin.val_castSucc] at hv
        cases hc : cutMap (coneHom α) k.castSucc with
        | none =>
          rw [hc] at hv
          split_ifs at hv with h0
          · unfold cutMap
            rw [dif_neg (by omega)]
            rfl
          · simp at hv
        | some x =>
          rw [hc] at hv
          split_ifs at hv with h0
          · simp at hv
          · simp only [Option.map_some, Option.some.injEq] at hv
            change thetaFun m x = cutMap α k
            unfold thetaFun cutMap
            split_ifs with h1 h2 h2
            · exact congrArg some (Fin.ext (by simp; omega))
            · omega
            · omega
            · rfl
  · change (List.flatMap _ [j.castSucc]).Pairwise _
    rw [List.flatMap_singleton]
    exact ((List.sortedLT_finRange _).pairwise).filter _
  · change (List.flatMap (fun k : Fin n => [k.castSucc])
      (List.filter _ (List.finRange n))).Pairwise _
    refine List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_singleton _ _,
      (((List.sortedLT_finRange _).pairwise).filter _).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
    rw [List.mem_singleton] at hx hy
    subst hx hy
    exact Fin.castSucc_lt_castSucc_iff.2 hj

/-- `γ : LCut → Cut`, `γ_[n] = θ`. -/
def gamma : lcut ⟶ cutFunctor ⋙ Ass.toLM where
  app a := gammaApp a.unop.len
  naturality _ _ f := LM.Hom.ext (theta_natural f.unop.toOrderHom)

end CutPrep

/-- The structure's laws pin it (`Subsingleton`), so this
is the source's data, with `LCut([n])` of length `n + 1` and `γ_[n]` a genuine non-identity.
Catalogue: qt-con-the-approximation-lcut-cut-to-the-infinity-operad-lm. -/
def cutApproximation_prepWitness : LM.CutApproximation where
  lcut := CutPrep.lcut
  lcut_obj _ := rfl
  lcut_map α k := CutPrep.cutMap_coneHom_val α.unop.toOrderHom k
  lcut_sorted _ _ := ((List.sortedLT_finRange _).pairwise).filter _
  γ := CutPrep.gamma
  γ_app a k := by
    change (CutPrep.thetaFun _ k).map Fin.val = _
    unfold CutPrep.thetaFun
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rfl
    · exact absurd (lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) h2) h1

/-- Existence: the laws of `LM.CutApproximation` can be met; with the `Subsingleton` instance
above they determine `LCut` and `γ`. -/
theorem nonempty_cutApproximation : Nonempty LM.CutApproximation :=
  ⟨cutApproximation_prepWitness⟩

end CutPrepSection

/-- The object `a` of `Δᵒᵖ × [1]` in the cylinder. -/
def cylIn (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ × Fin 2) : A.cylinder :=
  op ⟨0, op a⟩

/-- The object `b` of `LM^⊗` in the cylinder. -/
def cylLM (A : LM.CutApproximation) (b : LM) : A.cylinder := op ⟨1, op b⟩

/-- `Hom_I(([n], i), (⟨m⟩, T)) = ∅`. -/
theorem isEmpty_cylIn_cylLM (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ × Fin 2) (b : LM) :
    IsEmpty (cylIn A a ⟶ cylLM A b) :=
  ⟨fun f => absurd (leOfHom f.unop.base : (1 : Fin 2) ≤ 0) (by decide)⟩

/-- `Hom_I(r(a), a) ∋ id_{r(a)}`: `Hom_I(b, a) = Hom_{LM^⊗}(b, r(a))` with `r = γ` read on
`Δᵒᵖ × [1]`. -/
theorem nonempty_cylLM_cylIn (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ × Fin 2) :
    Nonempty (cylLM A ((Functor.uncurry.obj (ComposableArrows.mk₁ A.γ).flip).obj a) ⟶
      cylIn A a) :=
  ⟨Quiver.Hom.op ⟨homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 _⟩⟩

/-- The retraction `r : I → LM^⊗` on `Δᵒᵖ × {0}` is `LCut`: `r([n], 0) = LCut([n])`. -/
theorem cylinderRetraction_obj_zero (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ) :
    A.cylinderRetraction.obj (cylIn A (a, 0)) = A.lcut.obj a :=
  rfl

/-- … and on `Δᵒᵖ × {1}` it is `Cut`: `r([n], 1) = Cut([n])`. -/
theorem cylinderRetraction_obj_one (A : LM.CutApproximation) (a : SimplexCategoryᵒᵖ) :
    A.cylinderRetraction.obj (cylIn A (a, 1)) =
      Ass.toLM.obj (SimplexCategory.cutFunctor.obj a) :=
  rfl

/-- `r` restricts to the identity on `LM^⊗`. -/
theorem cylinderRetraction_obj_cylLM (A : LM.CutApproximation) (b : LM) :
    A.cylinderRetraction.obj (cylLM A b) = b :=
  rfl

/-- In general `r ∘ ι₁ = r` and `r ∘ ι₂ = id` on objects. -/
theorem retraction_obj_ι {A B : Type u} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) (a : A)
    (b : B) :
    (Functor.mappingCylinder.retraction F).obj ((Functor.mappingCylinder.ι₁ F).obj a) =
        F.obj a ∧
      (Functor.mappingCylinder.retraction F).obj ((Functor.mappingCylinder.ι₂ F).obj b) = b :=
  ⟨rfl, rfl⟩

/-- The inclusion `ι₁ : Δᵒᵖ × [1] → I` of the mapping cylinder of `γ` lands over `0`, in the copy
of `Δᵒᵖ × [1]`: `ι₁([1], 0)` is the object `([1], 0)` of `I`, not the object `r([1], 0) = LCut([1])`
of `LM^⊗` (over `1`). Catches an `ι₁` that factors through `r` (`a ↦ r(a)` in `LM^⊗`).
Catalogue: qt-con-categorical-mapping-cylinder-i-of-the-functor-op-1-lm. -/
theorem mappingCylinder_ι₁_obj_base :
    ((Functor.mappingCylinder.ι₁ (Functor.uncurry.obj
      (ComposableArrows.mk₁ cutApproximation_prepWitness.γ).flip)).obj
        (op ⦋1⦌, (0 : Fin 2))).unop.base = 0 :=
  rfl

/-- `O(1⊂2) = O(1) × O(1)` (codimension `1`, `d = 1`) is abelian (unlike `O(2)`). -/
theorem flagOrthogonalGroup_one_two_comm (a b : Matrix.flagOrthogonalGroup 1 1) :
    a * b = b * a := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]

/-- Degenerate `d = n` (codimension `0`): the normal factor `O(0)` of `O(n⊂n)` is trivial. -/
theorem flagOrthogonalGroup_self_fst (n : ℕ) (a : Matrix.flagOrthogonalGroup 0 n) : a.1 = 1 :=
  Subtype.ext (Matrix.ext fun i _ => absurd i.isLt (by simp))

end OperadModuleSanity

namespace OperadModuleSanity

/-- a pair lies in the support `X` of `Pr(x, y)` iff `i ∈ S` or `j ∈ T`. -/
theorem mem_prSupport_iff {x y : LM} (p : Fin x.n × Fin y.n) :
    p ∈ BM.prSupport x y ↔ x.col p.1 = .m ∨ y.col p.2 = .m := by
  simp only [BM.prSupport, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact h
  · intro h; exact ⟨_, _, h, rfl⟩

/-- Reading pairs through `prIndex` and back through `prPoint` keeps exactly the pairs
that lie in `X`, in their order. -/
theorem filterMap_prIndex_map_prPoint {x y : LM} (l : List (Fin x.n × Fin y.n)) :
    (l.filterMap (BM.prIndex x y)).map BM.prPoint =
      l.filter fun p => x.col p.1 = .m ∨ y.col p.2 = .m := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases h : BM.prIndex x y p with
    | none =>
      have hp : ¬ (x.col p.1 = .m ∨ y.col p.2 = .m) :=
        fun hp => (List.finIdxOf?_eq_none_iff.1 h) ((mem_prSupport_iff p).2 hp)
      rw [if_neg (by simpa using hp)]
      exact ih
    | some k =>
      have hk : BM.prPoint k = p := (List.finIdxOf?_eq_some_iff.1 h).1
      have hp : x.col p.1 = .m ∨ y.col p.2 = .m :=
        hk ▸ (mem_prSupport_iff _).1 (List.get_mem (BM.prSupport x y) k)
      rw [if_pos (by simpa using hp), List.map_cons, hk, ih]

/-- A map of `LM^⊗` sends a surviving point of colour `m` to a point of colour `m`. -/
theorem col_eq_m_of_toFun {x x' : LM} (f : x ⟶ x') {i : Fin x.n} {i' : Fin x'.n}
    (h : f.toAss.toFun i = some i') (hi : x.col i = .m) : x'.col i' = .m := by
  obtain ⟨p, hp⟩ := f.coloring i'
  have hmem : x.col i ∈ (f.toAss.fibre i').map x.col :=
    List.mem_map_of_mem ((f.toAss.mem_fibre i i').2 h)
  rw [hp, hi] at hmem
  cases hc : x'.col i' with
  | a => rw [hc] at hmem; simp at hmem
  | m => rfl

/-- The support of `Pr(m, y)` is `{0} × ⟨n⟩°`, in order. -/
theorem prSupport_ofColor_m_left (y : LM) :
    BM.prSupport (LM.ofColor .m) y = (List.finRange y.n).map fun j => ((0 : Fin 1), j) := by
  simp [BM.prSupport, LM.ofColor]
  rw [show List.finRange 1 = [(0 : Fin 1)] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- The support of `Pr(x, m)` is `⟨m⟩° × {0}`, in order. -/
theorem prSupport_ofColor_m_right (x : LM) :
    BM.prSupport x (LM.ofColor .m) = (List.finRange x.n).map fun i => (i, (0 : Fin 1)) := by
  simp [BM.prSupport, LM.ofColor]
  generalize List.finRange x.n = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, ih]; rfl

/-- The fibre of `Pr(α, β)` over `k'`, read as pairs, is `α⁻¹(i') × β⁻¹(j')` cut down to `X`, in
lexicographic order, with the fibre of `β` (the `LM` presentation of a map of `RM^⊗`) reversed
(HA Construction 4.3.2.1(2)(ii)–(iv), Variant 4.2.1.36).
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem prFibre_map_prPoint {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y')
    (k' : Fin (BM.pr x' y').n) :
    (BM.prFibre f g k').map BM.prPoint =
      ((f.toAss.fibre (BM.prPoint k').1) ×ˢ (g.toAss.fibre (BM.prPoint k').2).reverse).filter
        fun p => x.col p.1 = .m ∨ y.col p.2 = .m :=
  filterMap_prIndex_map_prPoint _

/-- The fibres of the `Assoc^⊗` map `Pr(α, β)` are those of `prFibre`.
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem prAss_fibre {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') (k' : Fin (BM.pr x' y').n) :
    (BM.prAss f g).fibre k' = BM.prFibre f g k' :=
  rfl

/-- The map of `Fin∗` under `Pr(α, β)` is `prFun`, `∗` off the points it names.
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem prAss_toFinPointed {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') :
    (BM.prAss f g).toFinPointed = FinPointed.ofPartial (BM.prFun f g) :=
  rfl

/-- The `BM^⊗` map `Pr(α, β)` lies over the `Assoc^⊗` map `Pr(α, β)`.
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem prHom_toAss {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') :
    (BM.prHom f g).toAss = BM.prAss f g :=
  rfl

/-- `γ(i, j) = ∗` exactly when `α i = ∗` or `β j = ∗` (HA Construction 4.3.2.1(2)(i)): the branch
off `X` is never reached, since maps of `LM^⊗` send surviving module points to module points.
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem prFun_eq_none_iff {x x' y y' : LM} (f : x ⟶ x') (g : y ⟶ y') (k : Fin (BM.pr x y).n) :
    BM.prFun f g k = none ↔
      f.toAss.toFun (BM.prPoint k).1 = none ∨ g.toAss.toFun (BM.prPoint k).2 = none := by
  unfold BM.prFun
  cases hf : f.toAss.toFun (BM.prPoint k).1 with
  | none => simp
  | some i' =>
    cases hg : g.toAss.toFun (BM.prPoint k).2 with
    | none => simp
    | some j' =>
      have hmem : x'.col i' = .m ∨ y'.col j' = .m :=
        ((mem_prSupport_iff _).1 (List.get_mem (BM.prSupport x y) k)).imp
          (col_eq_m_of_toFun f hf) (col_eq_m_of_toFun g hg)
      simp only [Option.bind_some, reduceCtorEq, or_self, iff_false]
      exact fun h => List.finIdxOf?_eq_none_iff.1 h ((mem_prSupport_iff (i', j')).2 hmem)

/-- `Pr(act, act) : Pr((a, a, m), (a, a, m)) → Pr(m, m) = m`: its fibre, read as pairs, is
`(0,2), (1,2), (2,2), (2,1), (2,0)`: the `a₋`-points, then `(m, m)`, then the `a₊`-points with
the second factor's order reversed; this fixes the order of two right-acting points
(HA Construction 4.3.2.1(2), Variant 4.2.1.36).
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem prFunctor_map_act_act_fibre :
    ((BM.prFunctor.map ((LM.act 2, LM.act 2) :
        ((LM.tuple 2, LM.tuple 2) : LM × LM) ⟶ (LM.ofColor .m, LM.ofColor .m))).toAss.fibre
        (0 : Fin 1)).map BM.prPoint = [(0, 2), (1, 2), (2, 2), (2, 1), (2, 0)] := by
  decide

/-- `c₋` of `Pr(m, y)` reads the colours of `y`;
Catalogue: qt-con-forgetful-functor-from-the-relative-left-module-operad-to-th. -/
theorem pr_module_left (y : LM) :
    List.ofFn (BM.pr (LM.ofColor .m) y).lo =
      (List.ofFn y.col).map fun c => if c = .m then 0 else 1 := by
  refine (List.ofFn_getElem_eq_map (BM.prSupport (LM.ofColor .m) y)
    fun p => (if y.col p.2 = .m then 0 else 1 : Fin 2)).trans ?_
  rw [prSupport_ofColor_m_left, List.ofFn_eq_map]
  generalize List.finRange y.n = l
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (List.cons _) ih

/-- `c₊` of `Pr(x, m)` reads the colours of `x`;
Catalogue: qt-con-the-product-functor-pr-lm-tensor-x-rm-tensor-bm-tensor. -/
theorem pr_module_right (x : LM) :
    List.ofFn (BM.pr x (LM.ofColor .m)).hi =
      (List.ofFn x.col).map fun c => if c = .m then 1 else 0 := by
  refine (List.ofFn_getElem_eq_map (BM.prSupport x (LM.ofColor .m))
    fun p => (if x.col p.1 = .m then 1 else 0 : Fin 2)).trans ?_
  rw [prSupport_ofColor_m_right, List.ofFn_eq_map]
  generalize List.finRange x.n = l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (List.cons _) ih

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- The universal property of the mapping object over `RM^⊗`: a map `K → RM^⊗` and a map
`LM^⊗ × K → C^⊗` over `Pr` give exactly one map `K → leftModuleFamily q` (HA Construction 4.3.2.2).
Catalogue: qt-con-relative-infinity-operad-of-left-module-objects. -/
theorem leftModuleFamily_existsUnique {K : SSet.{u}} (f : K ⟶ rmNerve.{u})
    (g : lmNerve.{u} ⊗ K ⟶ C) (hg : g ≫ q = (lmNerve.{u} ◁ f) ≫ prNerveMap) :
    ∃! h : K ⟶ leftModuleFamily q,
      h ≫ pullback.snd _ _ = f ∧ uncurry (h ≫ pullback.fst _ _) = g := by
  refine ⟨pullback.lift (curry g) f ?_, ⟨pullback.lift_snd _ _ _, ?_⟩, ?_⟩
  · rw [← curry_natural_right, hg, curry_natural_left]
  · rw [pullback.lift_fst, uncurry_curry]
  · rintro h ⟨h2, h1⟩
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← h1, curry_uncurry]
    · rw [pullback.lift_snd, h2]

/-- The vertex `lmModuleVertex` is the module colour `m` of `LM^⊗`, not the algebra colour: paired
by `Pr` with the algebra colour it gives the colour `a₊ = (⟨1⟩, 1, 1)` of `BM^⊗`, and paired with
itself the bimodule colour `m = (⟨1⟩, 0, 1)`; the algebra colour paired with itself would give
`⟨0⟩` (`pr_ofColor`). -/
theorem lmModuleVertex_pr :
    List.ofFn (BM.pr (lmModuleVertex.{u}.down.obj 0) (LM.ofColor .a)).lo = [1] ∧
      List.ofFn (BM.pr (lmModuleVertex.{u}.down.obj 0) (LM.ofColor .a)).hi = [1] ∧
    List.ofFn (BM.pr (lmModuleVertex.{u}.down.obj 0) (lmModuleVertex.{u}.down.obj 0)).lo = [0] ∧
      List.ofFn (BM.pr (lmModuleVertex.{u}.down.obj 0) (lmModuleVertex.{u}.down.obj 0)).hi = [1] :=
  ⟨pr_ofColor.2.2.2.2.1, pr_ofColor.2.2.2.2.2.1, pr_ofColor.2.2.1, pr_ofColor.2.2.2.1⟩

end OperadModuleSanity

namespace OperadModuleSanity

/-- The object `(⟨0⟩, ∅)` of `RM^⊗`. -/
abbrev rmNil : RM := ⟨0, Fin.elim0⟩

/-- `Pr(x, (⟨0⟩, ∅))` is the object `⟨0⟩` of `BM^⊗`, for every `x`. -/
theorem pr_rmNil_n (x : LM) : (BM.pr x rmNil.toLM).n = 0 := by
  simp [BM.pr, BM.prSupport]

/-- A morphism between objects `⟨0⟩` of `BM^⊗` is coCartesian over `Fin_∗`, in the sense of
ordinary category theory. -/
theorem bm_isCoCartesian_of_n_eq_zero {a b : BM} (f : a ⟶ b) (ha : a.n = 0) (hb : b.n = 0)
    ⦃z : BM⦄ (g : a ⟶ z)
    (w : (BM.toAss ⋙ Ass.toFinPointed).obj b ⟶ (BM.toAss ⋙ Ass.toFinPointed).obj z)
    (hw : (BM.toAss ⋙ Ass.toFinPointed).map f ≫ w = (BM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : b ⟶ z, (BM.toAss ⋙ Ass.toFinPointed).map h = w ∧ f ≫ h = g := by
  have hnil (l : List (Fin a.n)) : l = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun i _ => (Fin.cast ha i).elim0
  have hnil' (l : List (Fin b.n)) : l = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun i _ => (Fin.cast hb i).elim0
  refine ⟨⟨⟨w, fun _ => [], fun _ => List.nodup_nil, fun i _ => (Fin.cast hb i).elim0⟩,
    fun k => ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · have hg := g.chain k
    rwa [hnil (g.toAss.fibre k)] at hg
  · exact BM.Hom.ext (Ass.Hom.ext hw (funext fun k => (hnil _).trans (hnil _).symm))
  · rintro h ⟨hh, -⟩
    exact BM.Hom.ext (Ass.Hom.ext hh (funext fun k => hnil' _))

/-- Over the object `(⟨0⟩, ∅)` of `RM^⊗`, `Pr(-, (⟨0⟩, ∅)) : LM^⊗ → BM^⊗` sends every edge to an
inert edge of `BM^⊗`: an edge between objects `⟨0⟩`. -/
theorem isInertOver_bmProj_pr_rmNil (e : lmNerve.{u} _⦋1⦌) :
    IsInertOver bmProj
      ((lift (𝟙 _) (const (rmVertex rmNil)) ≫ prNerveMap).app _ e) := by
  have he : (lift (𝟙 _) (const (rmVertex.{u} rmNil)) ≫ prNerveMap).app _ e =
      ULift.up (ComposableArrows.mk₁ (BM.prFunctor.map
        ((e.down.map' 0 1, 𝟙 rmNil.toLM) : (e.down.obj 0, rmNil.toLM) ⟶ (e.down.obj 1, _)))) := by
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    change BM.prFunctor.map ((e.down.map' 0 1, RM.reverse.map (𝟙 rmNil)) :
      ((e.down.obj 0, rmNil.toLM) : LM × LM) ⟶ (e.down.obj 1, rmNil.toLM)) = _
    rw [RM.reverse.map_id]
    rfl
  rw [he]
  refine ⟨fun j => (Fin.cast (pr_rmNil_n _) j).elim0, ?_⟩
  exact isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) _
    (bm_isCoCartesian_of_n_eq_zero _ (pr_rmNil_n _) (pr_rmNil_n _))

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- The vertex `(X, G)` of `P` given by an object `X` of `RM^⊗` and a map `G : LM^⊗ → C^⊗` over
`Pr(-, X)`. -/
def familyVertex (X : RM) (G : lmNerve.{u} ⟶ C)
    (hG : G ≫ q = lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap) : (leftModuleFamily q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst _ _ ≫ G)) (yonedaEquiv.symm (rmVertex X)) (by
    rw [← curry_natural_right, ← curry_natural_left, Category.assoc, hG, ← Category.assoc,
      comp_lift, Category.comp_id, comp_const, SSet.yonedaEquiv_symm_zero]
    congr 2))

/-- The map of the vertex `(X, G)` is `G`. -/
theorem mapOfVertex_familyVertex (X : RM) (G : lmNerve.{u} ⟶ C)
    (hG : G ≫ q = lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap) :
    mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _ (familyVertex q X G hG)) =
      G := by
  rw [familyVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst, mapOfVertex,
    Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc, lift_fst, Category.id_comp]

/-- The vertex `(X, G)` lies over `X`. -/
theorem snd_familyVertex (X : RM) (G : lmNerve.{u} ⟶ C)
    (hG : G ≫ q = lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap) :
    (pullback.snd _ _ : leftModuleFamily q ⟶ _).app _ (familyVertex q X G hG) = rmVertex X := by
  rw [familyVertex, ← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The vertex `((⟨0⟩, ∅), Pr(-, (⟨0⟩, ∅)))` of `P` for the identity of `BM^⊗`. -/
def nilVertex : (leftModuleFamily (𝟙 bmNerve.{u})) _⦋0⦌ :=
  familyVertex (𝟙 bmNerve.{u}) rmNil (lift (𝟙 _) (const (rmVertex rmNil)) ≫ prNerveMap)
    (Category.comp_id _)

/-- An example: for the identity of `BM^⊗`, the vertex over `(⟨0⟩, ∅)` lies in `LMod(BM_m)^⊗`. -/
theorem mapOfVertex_nilVertex :
    mapOfVertex ((pullback.fst _ _ : leftModuleFamily (𝟙 bmNerve.{u}) ⟶ _).app _ nilVertex) =
      lift (𝟙 _) (const (rmVertex rmNil)) ≫ prNerveMap :=
  mapOfVertex_familyVertex _ _ _ _

/-- An example: for the identity of `BM^⊗`, the vertex over `(⟨0⟩, ∅)` lies in `LMod(BM_m)^⊗`. -/
theorem nilVertex_mem :
    nilVertex.{u} ∈ (relativeLeftModuleOperad (𝟙 bmNerve.{u})).obj (op ⦋0⦌) := by
  rw [mem_relativeLeftModuleOperad_iff]
  intro e _
  rw [mapOfVertex_nilVertex, Category.id_comp]
  exact isInertOver_bmProj_pr_rmNil e

/-- The map `LM^⊗ → Δ[1] × BM^⊗` over `Pr(-, (⟨0⟩, ∅))` whose first component is the height: it
sends the inert map `m → (⟨0⟩, ∅)` to an edge over the edge `0 → 1` of `Δ[1]`. -/
def tiltedMap : lmNerve.{u} ⟶ (Δ[1] ⊗ bmNerve.{u} : SSet.{u}) :=
  lift lmHeight (lift (𝟙 _) (const (rmVertex rmNil)) ≫ prNerveMap)

/-- The vertex `((⟨0⟩, ∅), tiltedMap)` of `P` for the projection `Δ[1] × BM^⊗ → BM^⊗`. -/
def tiltedVertex : (leftModuleFamily (snd (Δ[1] : SSet.{u}) bmNerve.{u})) _⦋0⦌ :=
  familyVertex (snd (Δ[1] : SSet.{u}) bmNerve.{u}) rmNil tiltedMap (lift_snd _ _)

/-- A vertex of `P` outside `LMod(C_m)^⊗`, for `C^⊗ = Δ[1] × BM^⊗` over `BM^⊗`: the map
`tiltedMap` lies over `Pr(-, (⟨0⟩, ∅))`, all of whose edges are inert in `BM^⊗`, but it sends the
inert map `m → (⟨0⟩, ∅)` of `LM^⊗` to an edge over `0 → 1`, which is not coCartesian in
`Δ[1] × BM^⊗`. So inertness is asked in `C^⊗`, not of the image in `BM^⊗`. -/
theorem mapOfVertex_tiltedVertex :
    mapOfVertex ((pullback.fst _ _ :
      leftModuleFamily (snd (Δ[1] : SSet.{u}) bmNerve.{u}) ⟶ _).app _ tiltedVertex) = tiltedMap :=
  mapOfVertex_familyVertex _ _ _ _

theorem tiltedVertex_not_mem :
    tiltedVertex.{u} ∉
      (relativeLeftModuleOperad (snd (Δ[1] : SSet.{u}) bmNerve.{u})).obj (op ⦋0⦌) := by
  rw [mem_relativeLeftModuleOperad_iff]
  intro h
  have h2 := (h _ isInertOver_lmProj_forgetModule).2
  rw [mapOfVertex_tiltedVertex, tiltedMap, lift_lmHeight_app_forgetModule] at h2
  exact not_isCocartesianEdge_snd_comp _ _ h2

/-- The image in `BM^⊗` of every edge under `tiltedMap` is inert. -/
theorem tiltedMap_snd_isInertOver (e : lmNerve.{u} _⦋1⦌) :
    IsInertOver bmProj ((snd (Δ[1] : SSet.{u}) bmNerve.{u}).app _ (tiltedMap.app _ e)) := by
  have h := isInertOver_bmProj_pr_rmNil e
  rwa [← show tiltedMap ≫ snd (Δ[1] : SSet.{u}) bmNerve.{u} = _ from lift_snd _ _] at h

/-- The vertex `((⟨0⟩, ∅), Pr(-, (⟨0⟩, ∅)))` of `LMod(BM_m)^⊗`. -/
def nilPoint : (relativeLeftModuleOperad (𝟙 bmNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨nilVertex, nilVertex_mem⟩

/-- The structure map sends the vertex `((⟨0⟩, ∅), F)` to `(⟨0⟩, ∅)`. -/
theorem proj_nilPoint :
    (relativeLeftModuleOperad.proj (𝟙 bmNerve.{u})).app _ nilPoint = rmVertex rmNil :=
  snd_familyVertex (𝟙 bmNerve.{u}) rmNil _ (Category.comp_id _)

/-- `θ` sends the vertex `((⟨0⟩, ∅), F)` to the pair of `F(m) = Pr(m, (⟨0⟩, ∅))` and
`(⟨0⟩, ∅)`. -/
theorem forget_nilPoint :
    (relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.fst _ _).app _ nilPoint =
        prNerveMap.app _ (lmVertex (LM.ofColor .m), rmVertex rmNil) ∧
      (relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.snd _ _).app _ nilPoint =
        rmVertex rmNil := by
  refine ⟨?_, ?_⟩
  · rw [forget_fst_app]
    exact congrArg (fun φ : lmNerve.{u} ⟶ bmNerve.{u} => φ.app _ (lmVertex (LM.ofColor .m)))
      mapOfVertex_nilVertex
  · rw [forget_snd]
    exact proj_nilPoint

/-- A list without repetition whose only possible element is `i` and which contains `i` is
`[i]`. -/
theorem eq_singleton_of_nodup {α : Type} {l : List α} (hl : l.Nodup) (i : α)
    (h : ∀ x, x ∈ l ↔ x = i) : l = [i] := by
  match l, hl with
  | [], _ => exact absurd ((h i).2 rfl) (by simp)
  | [a], _ => rw [(h a).1 (by simp)]
  | a :: b :: l, hl =>
    obtain rfl := (h a).1 (by simp)
    obtain rfl := (h b).1 (by simp)
    simp at hl

/-- Over an inert map of `Fin_∗`, every fibre of a morphism of `BM^⊗` is a single point, of the
same colour as its image. -/
theorem fibre_eq_singleton_of_inert {a b : BM} (f : a ⟶ b)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f)) (j : Fin b.n) :
    ∃ i, f.toAss.fibre j = [i] ∧ f.toAss.toFun i = some j ∧ b.lo j = a.lo i ∧ b.hi j = a.hi i := by
  obtain ⟨i₀, hi₀, hu⟩ := hf j
  change Option (Fin a.n) at i₀
  cases i₀ with
  | none =>
    exact absurd (f.toAss.toFinPointed.hom.map_point.symm.trans hi₀)
      (by simp only [reduceCtorEq, not_false_eq_true])
  | some i =>
    have hfib : f.toAss.fibre j = [i] :=
      eq_singleton_of_nodup (f.toAss.nodup j) i fun x =>
        ⟨fun hx => Option.some_injective _ (hu (some x) ((f.toAss.mem_fibre x j).1 hx)),
          fun hx => hx ▸ (f.toAss.mem_fibre i j).2 hi₀⟩
    have hc := f.chain j
    rw [hfib] at hc
    simp only [BM.chain, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil] at hc
    split_ifs at hc with h
    · exact ⟨i, hfib, hi₀, h, by simpa using hc.symm⟩
    · simp at hc


theorem map_filterMap_eq_map {α β γ : Type} (φ : α → Option β) (cb : β → γ) (ca : α → γ)
    (l : List α) (h : ∀ i ∈ l, ∃ j, φ i = some j ∧ cb j = ca i) :
    (l.filterMap φ).map cb = l.map ca := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j, hj, hc⟩ := h i (by simp)
    rw [List.filterMap_cons_some hj, List.map_cons, List.map_cons, hc,
      ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]

theorem flatMap_filterMap_eq {α β : Type} (φ : α → Option β) (fib : β → List α)
    (l : List α) (h : ∀ i ∈ l, ∃ j, φ i = some j ∧ fib j = [i]) :
    (l.filterMap φ).flatMap fib = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j, hj, hc⟩ := h i (by simp)
    rw [List.filterMap_cons_some hj, List.flatMap_cons, hc,
      ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]
    rfl

theorem filterMap_flatMap_eq {α β : Type} (φ : α → Option β) (fib : β → List α)
    (l : List β) (h : ∀ j ∈ l, ∃ i, fib j = [i] ∧ φ i = some j) :
    (l.flatMap fib).filterMap φ = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨i, hi, hc⟩ := h j (by simp)
    rw [List.flatMap_cons, hi, List.singleton_append, List.filterMap_cons_some hc,
      ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]

/-- A morphism of `BM^⊗` over an inert map of `Fin_∗` is coCartesian over `Fin_∗`, in the sense
of ordinary category theory. -/
theorem bm_isCoCartesian_of_inert {a b : BM} (f : a ⟶ b)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f))
    ⦃z : BM⦄ (g : a ⟶ z)
    (w : (BM.toAss ⋙ Ass.toFinPointed).obj b ⟶ (BM.toAss ⋙ Ass.toFinPointed).obj z)
    (hw : (BM.toAss ⋙ Ass.toFinPointed).map f ≫ w = (BM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : b ⟶ z, (BM.toAss ⋙ Ass.toFinPointed).map h = w ∧ f ≫ h = g := by
  have hsing := fibre_eq_singleton_of_inert f hf
  have hgw (i : Fin a.n) : g.toAss.toFun i = w.hom.toFun (f.toAss.toFun i) :=
    (congrArg (fun φ : FinPointed.of a.n ⟶ FinPointed.of z.n => φ.hom.toFun (some i)) hw).symm
  have hinj (i i' : Fin a.n) (j : Fin b.n) (h : f.toAss.toFun i = some j)
      (h' : f.toAss.toFun i' = some j) : i = i' := by
    obtain ⟨i₀, -, hu⟩ := hf j
    exact Option.some_injective _ ((hu (some i) h).trans (hu (some i') h').symm)
  have hmem (k : Fin z.n) (i : Fin a.n) (hi : i ∈ g.toAss.fibre k) :
      ∃ j, f.toAss.toFun i = some j ∧ f.toAss.fibre j = [i] ∧ b.lo j = a.lo i ∧
        b.hi j = a.hi i ∧ w.hom.toFun (some j) = some k := by
    have h1 : w.hom.toFun (f.toAss.toFun i) = some k :=
      (hgw i).symm.trans ((g.toAss.mem_fibre i k).1 hi)
    cases hfi : f.toAss.toFun i with
    | none =>
      rw [hfi] at h1
      exact absurd (w.hom.map_point.symm.trans h1) (by simp only [reduceCtorEq, not_false_eq_true])
    | some j =>
      obtain ⟨i', h2, h3, h4, h5⟩ := hsing j
      obtain rfl := hinj i i' j hfi h3
      exact ⟨j, rfl, h2, h4, h5, by rwa [hfi] at h1⟩
  refine ⟨⟨⟨w, fun k => (g.toAss.fibre k).filterMap f.toAss.toFun, fun k =>
      (g.toAss.nodup k).filterMap fun i i' j h h' =>
        hinj i i' j (Option.mem_def.1 h) (Option.mem_def.1 h'), fun j k => ?_⟩, fun k => ?_⟩,
    ⟨rfl, ?_⟩, ?_⟩
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, hij⟩
      obtain ⟨j', h1, -, -, -, h5⟩ := hmem k i hi
      obtain rfl := Option.some_injective _ (hij.symm.trans h1)
      exact h5
    · intro h
      obtain ⟨i, -, h3, -, -⟩ := hsing j
      refine ⟨i, (g.toAss.mem_fibre i k).2 ((hgw i).trans ?_), h3⟩
      rw [h3]
      exact h
  · have hg := g.chain k
    rwa [← map_filterMap_eq_map f.toAss.toFun (fun j => (b.lo j, b.hi j))
      (fun i => (a.lo i, a.hi i)) (g.toAss.fibre k) fun i hi => by
        obtain ⟨j, h1, -, h4, h5, -⟩ := hmem k i hi
        exact ⟨j, h1, by rw [h4, h5]⟩] at hg
  · refine BM.Hom.ext (Ass.Hom.ext hw (funext fun k => ?_))
    exact flatMap_filterMap_eq f.toAss.toFun f.toAss.fibre (g.toAss.fibre k) fun i hi => by
      obtain ⟨j, h1, h2, -⟩ := hmem k i hi
      exact ⟨j, h1, h2⟩
  · rintro h ⟨hh, hfh⟩
    refine BM.Hom.ext (Ass.Hom.ext hh (funext fun k => ?_))
    have hk : g.toAss.fibre k = (h.toAss.fibre k).flatMap f.toAss.fibre := by
      rw [← hfh]
      rfl
    change h.toAss.fibre k = (g.toAss.fibre k).filterMap f.toAss.toFun
    rw [hk]
    exact (filterMap_flatMap_eq f.toAss.toFun f.toAss.fibre (h.toAss.fibre k) fun j _ => by
      obtain ⟨i, h2, h3, -⟩ := hsing j
      exact ⟨i, h2, h3⟩).symm


/-- The support of `Pr(x, y)` lists each of its pairs once. -/
theorem nodup_prSupport (x y : LM) : (BM.prSupport x y).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => ((List.nodup_finRange _).filter _).map
    (fun _ _ h => (Prod.mk.inj h).2), ((List.nodup_finRange _).pairwise_of_forall_ne ?_)⟩
  intro i _ i' _ hne p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, -, rfl⟩ := hp
  obtain ⟨_, -, h⟩ := hp'
  exact hne (Prod.mk.inj h).1.symm

/-- `prIndex` is the inverse of `prPoint`. -/
theorem prIndex_eq_some_iff {x y : LM} (p : Fin x.n × Fin y.n) (k : Fin (BM.pr x y).n) :
    BM.prIndex x y p = some k ↔ BM.prPoint k = p := by
  refine List.finIdxOf?_eq_some_iff.trans ?_
  refine ⟨fun h => h.1, fun h => ⟨h, fun j hj hp => ?_⟩⟩
  have := (nodup_prSupport x y).getElem_inj_iff.1 (hp.trans h.symm)
  exact absurd this (Nat.ne_of_lt hj)

/-- `Pr(α, id)` lies over an inert map of `Fin_∗` when `α` does: the point `(i', j)` of
`Pr(x', y)` has the one preimage `(i, j)`, where `i` is the preimage of `i'`. -/
theorem inert_prAss_id {x x' : LM} (α : x ⟶ x') (hα : FinPointed.inert α.toAss.toFinPointed)
    (y : LM) : FinPointed.inert (BM.prAss α (𝟙 y)).toFinPointed := by
  intro k'
  obtain ⟨o, ho, hu⟩ := hα (BM.prPoint k').1
  change Option (Fin x.n) at o
  cases o with
  | none =>
    exact absurd (α.toAss.toFinPointed.hom.map_point.symm.trans ho)
      (by simp only [reduceCtorEq, not_false_eq_true])
  | some i =>
    have hfib : α.toAss.fibre (BM.prPoint k').1 = [i] :=
      eq_singleton_of_nodup (α.toAss.nodup _) i fun t =>
        ⟨fun ht => Option.some_injective _ (hu (some t) ((α.toAss.mem_fibre t _).1 ht)),
          fun ht => ht ▸ (α.toAss.mem_fibre i _).2 ho⟩
    have hmem : x.col i = .m ∨ y.col (BM.prPoint k').2 = .m := by
      rcases (mem_prSupport_iff _).1 (List.get_mem (BM.prSupport x' y) k') with h | h
      · left
        obtain ⟨c, hc⟩ := α.coloring (BM.prPoint k').1
        rw [hfib, h] at hc
        cases c with
        | zero => simpa using hc
        | succ c => exact absurd (congrArg List.length hc) (by simp)
      · exact Or.inr h
    obtain ⟨k, hk⟩ : ∃ k, BM.prIndex x y (i, (BM.prPoint k').2) = some k := by
      cases h : BM.prIndex x y (i, (BM.prPoint k').2) with
      | none => exact absurd ((mem_prSupport_iff _).2 hmem) (List.finIdxOf?_eq_none_iff.1 h)
      | some k => exact ⟨k, rfl⟩
    have hkp : BM.prPoint k = (i, (BM.prPoint k').2) := (prIndex_eq_some_iff _ _).1 hk
    have hval (k₂ : Fin (BM.pr x y).n) (i₂ : Fin x'.n)
        (h : α.toAss.toFun (BM.prPoint k₂).1 = some i₂) :
        BM.prFun α (𝟙 y) k₂ = BM.prIndex x' y (i₂, (BM.prPoint k₂).2) := by
      rw [BM.prFun, h]
      rfl
    refine ⟨some k, ?_, ?_⟩
    · change BM.prFun α (𝟙 y) k = some k'
      rw [hval k (BM.prPoint k').1 (by rw [hkp]; exact ho), hkp]
      exact (prIndex_eq_some_iff _ _).2 rfl
    · intro o' ho'
      change Option (Fin (BM.pr x y).n) at o'
      cases o' with
      | none => exact absurd ho' (by simp [FinPointed.ofPartial, BM.prAss])
      | some k₂ =>
        change BM.prFun α (𝟙 y) k₂ = some k' at ho'
        cases hα₂ : α.toAss.toFun (BM.prPoint k₂).1 with
        | none =>
          rw [BM.prFun, hα₂] at ho'
          exact absurd ho' (by simp)
        | some i₂ =>
          rw [hval k₂ i₂ hα₂] at ho'
          have h2 := (prIndex_eq_some_iff _ _).1 ho'
          have h3 : i₂ = (BM.prPoint k').1 := (congrArg Prod.fst h2).symm
          have h4 : (BM.prPoint k₂).2 = (BM.prPoint k').2 := (congrArg Prod.snd h2).symm
          have h5 : (BM.prPoint k₂).1 = i :=
            Option.some_injective _ (hu (some (BM.prPoint k₂).1) (h3 ▸ hα₂))
          have h6 : BM.prPoint k₂ = BM.prPoint k := by
            rw [hkp]
            exact Prod.ext h5 h4
          have h7 := (prIndex_eq_some_iff (BM.prPoint k) k₂).2 h6
          rw [(prIndex_eq_some_iff (BM.prPoint k) k).2 rfl] at h7
          exact congrArg some (Option.some_injective _ h7).symm


/-- `Pr(-, X) : LM^⊗ → BM^⊗` sends inert edges of `LM^⊗` to inert edges of `BM^⊗`, for every
object `X` of `RM^⊗`. -/
theorem isInertOver_bmProj_pr (X : RM) (e : lmNerve.{u} _⦋1⦌) (he : IsInertOver lmProj e) :
    IsInertOver bmProj ((lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap).app _ e) := by
  have heq : (lift (𝟙 _) (const (rmVertex.{u} X)) ≫ prNerveMap).app _ e =
      ULift.up (ComposableArrows.mk₁ (BM.prFunctor.map
        ((e.down.map' 0 1, 𝟙 X.toLM) : (e.down.obj 0, X.toLM) ⟶ (e.down.obj 1, _)))) := by
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    change BM.prFunctor.map ((e.down.map' 0 1, RM.reverse.map (𝟙 X)) :
      ((e.down.obj 0, X.toLM) : LM × LM) ⟶ (e.down.obj 1, X.toLM)) = _
    rw [RM.reverse.map_id]
    rfl
  have hin : FinPointed.inert (BM.prAss (e.down.map' 0 1) (𝟙 X.toLM)).toFinPointed :=
    inert_prAss_id _ he.1 _
  rw [heq]
  exact ⟨hin, isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) _
    (bm_isCoCartesian_of_inert _ hin)⟩

/-- The vertex `(X, Pr(-, X))` of `P` for the identity of `BM^⊗`. -/
def prVertex (X : RM) : (leftModuleFamily (𝟙 bmNerve.{u})) _⦋0⦌ :=
  familyVertex (𝟙 bmNerve.{u}) X (lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap)
    (Category.comp_id _)

/-- For the identity of `BM^⊗`, the vertex of `P` over every object `X` of `RM^⊗` lies in
`LMod(BM_m)^⊗`: its functor is `Pr(-, X)`, which preserves inert morphisms. -/
theorem prVertex_mem (X : RM) :
    prVertex.{u} X ∈ (relativeLeftModuleOperad (𝟙 bmNerve.{u})).obj (op ⦋0⦌) := by
  rw [mem_relativeLeftModuleOperad_iff]
  intro e he
  rw [prVertex, mapOfVertex_familyVertex, Category.id_comp]
  exact isInertOver_bmProj_pr X e he


/-- The vertex `(X, Pr(-, X))` of `LMod(BM_m)^⊗`. -/
def prMember (X : RM) : (relativeLeftModuleOperad (𝟙 bmNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨prVertex X, prVertex_mem X⟩

/-- The structure map sends the vertex `(X, Pr(-, X))` to `X`. -/
theorem proj_prMember (X : RM) :
    (relativeLeftModuleOperad.proj (𝟙 bmNerve.{u})).app _ (prMember X) = rmVertex X :=
  snd_familyVertex (𝟙 bmNerve.{u}) X _ (Category.comp_id _)

/-- `θ` sends the vertex `(X, Pr(-, X))` to the pair of `Pr(m, X)` and `X`. -/
theorem forget_prMember (X : RM) :
    (relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.fst _ _).app _ (prMember X) =
        prNerveMap.app _ (lmVertex (LM.ofColor .m), rmVertex X) ∧
      (relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.snd _ _).app _ (prMember X) =
        rmVertex X := by
  refine ⟨?_, ?_⟩
  · rw [forget_fst_app]
    exact congrArg (fun φ : lmNerve.{u} ⟶ bmNerve.{u} => φ.app _ (lmVertex (LM.ofColor .m)))
      (mapOfVertex_familyVertex (𝟙 bmNerve.{u}) X _ (Category.comp_id _))
  · rw [forget_snd]
    exact proj_prMember X

/-- Over the module colour `m` of `RM^⊗`, the `BM^⊗`-component of `θ(m, Pr(-, m))` is the
bimodule colour `(⟨1⟩, 0, 1)`; the value `Pr(a, m)` at the algebra colour would be
`a₋ = (⟨1⟩, 0, 0)`. -/
theorem forget_prMember_module :
    List.ofFn (((relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.fst _ _).app _
        (prMember ⟨1, fun _ => .m⟩)).down.obj 0).lo = [0] ∧
      List.ofFn (((relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.fst _ _).app _
        (prMember ⟨1, fun _ => .m⟩)).down.obj 0).hi = [1] := by
  rw [(forget_prMember _).1]
  exact ⟨by decide, by decide⟩

/-- Over the algebra colour `a` of `RM^⊗`, the `BM^⊗`-component of `θ(a, Pr(-, a))` is the colour
`a₊ = (⟨1⟩, 1, 1)`. -/
theorem forget_prMember_algebra :
    List.ofFn (((relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.fst _ _).app _
        (prMember ⟨1, fun _ => .a⟩)).down.obj 0).lo = [1] ∧
      List.ofFn (((relativeLeftModuleOperad.forget (𝟙 bmNerve.{u}) ≫ pullback.fst _ _).app _
        (prMember ⟨1, fun _ => .a⟩)).down.obj 0).hi = [1] := by
  rw [(forget_prMember _).1]
  exact ⟨by decide, by decide⟩

/-- The slice `RM^⊗ → BM^⊗` sends `X` to `Pr(m, X)`. -/
theorem prModuleSlice_app_rmVertex (X : RM) :
    (prModuleSlice.{u}.app _ (rmVertex X)).down.obj 0 = BM.pr (LM.ofColor .m) X.toLM :=
  rfl

/-- The slice `RM^⊗ → BM^⊗` sends the module colour to the bimodule colour `(⟨1⟩, 0, 1)` and the
algebra colour to `a₊ = (⟨1⟩, 1, 1)`; the slice at the algebra colour of `LM^⊗` would send them
to `a₋` and to `⟨0⟩`. -/
theorem prModuleSlice_app_colours :
    List.ofFn ((prModuleSlice.{u}.app _ (rmVertex ⟨1, fun _ => .m⟩)).down.obj 0).lo = [0] ∧
      List.ofFn ((prModuleSlice.{u}.app _ (rmVertex ⟨1, fun _ => .m⟩)).down.obj 0).hi = [1] ∧
      List.ofFn ((prModuleSlice.{u}.app _ (rmVertex ⟨1, fun _ => .a⟩)).down.obj 0).lo = [1] ∧
      List.ofFn ((prModuleSlice.{u}.app _ (rmVertex ⟨1, fun _ => .a⟩)).down.obj 0).hi = [1] :=
  ⟨by decide, by decide, by decide, by decide⟩

end OperadModuleSanity

namespace OperadModuleSanity

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- Fullness: a simplex of `P`, of any dimension, lies in `LMod(C_m)^⊗` as soon as all its
vertices do. -/
theorem mem_relativeLeftModuleOperad_iff_vertices {k : ℕ} (s : (leftModuleFamily q) _⦋k⦌) :
    s ∈ (relativeLeftModuleOperad q).obj (op ⦋k⦌) ↔ ∀ g : ⦋0⦌ ⟶ ⦋k⦌,
      (leftModuleFamily q).map g.op s ∈ (relativeLeftModuleOperad q).obj (op ⦋0⦌) := by
  refine ⟨fun h g => (relativeLeftModuleOperad q).map g.op h, fun h => ?_⟩
  rw [relativeLeftModuleOperad, ArrowVertex.mem_largestWith_zero_iff]
  exact fun g => (mem_relativeLeftModuleOperad_iff q _).1 (h g)

/-- The functor of the vertex `h(k)` of `P`, for a map `h : K → P` and a vertex `k` of `K`, is
the restriction to `LM^⊗ × {k}` of the map `LM^⊗ × K → C^⊗` that corresponds to `h`. -/
theorem mapOfVertex_app_vertex {K : SSet.{u}} (h : K ⟶ leftModuleFamily q) (k : K _⦋0⦌) :
    mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _ (h.app _ k)) =
      lift (𝟙 _) (const k) ≫ uncurry (h ≫ pullback.fst _ _) := by
  have h1 : yonedaEquiv.symm ((h ≫ pullback.fst _ _).app _ k) =
      yonedaEquiv.symm k ≫ h ≫ pullback.fst _ _ := (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [mapOfVertex, ← NatTrans.comp_app_apply, h1, uncurry_natural_left, ← Category.assoc,
    lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, comp_const]

/-- The universal property of `LMod(C_m)^⊗`, existence: let `f : K → RM^⊗` and let
`F : LM^⊗ × K → C^⊗` lie over `Pr`. If for every vertex `k` of `K` the restriction of `F` to
`LM^⊗ × {k}` sends inert edges to inert edges, then exactly one map `K → LMod(C_m)^⊗` over
`RM^⊗` corresponds to `F`. -/
theorem relativeLeftModuleOperad_existsUnique {K : SSet.{u}} (f : K ⟶ rmNerve.{u})
    (F : lmNerve.{u} ⊗ K ⟶ C) (hF : F ≫ q = (lmNerve.{u} ◁ f) ≫ prNerveMap)
    (hin : ∀ (k : K _⦋0⦌) (e : lmNerve.{u} _⦋1⦌), IsInertOver lmProj e →
      IsInertOver (q ≫ bmProj) ((lift (𝟙 _) (const k) ≫ F).app _ e)) :
    ∃! h : K ⟶ (relativeLeftModuleOperad q : SSet.{u}),
      h ≫ relativeLeftModuleOperad.proj q = f ∧
        uncurry (h ≫ (relativeLeftModuleOperad q).ι ≫ pullback.fst _ _) = F := by
  obtain ⟨h0, ⟨h2, h1⟩, huniq⟩ := leftModuleFamily_existsUnique q f F hF
  have hr : Subcomplex.range h0 ≤ relativeLeftModuleOperad q := by
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    induction n using SimplexCategory.rec with
    | _ n =>
      rw [mem_relativeLeftModuleOperad_iff_vertices]
      intro g
      rw [← NatTrans.naturality_apply, mem_relativeLeftModuleOperad_iff]
      intro e he
      rw [mapOfVertex_app_vertex, h1]
      exact hin _ e he
  refine ⟨Subcomplex.lift h0 hr, ⟨?_, ?_⟩, ?_⟩
  · rw [relativeLeftModuleOperad.proj, ← Category.assoc, Subcomplex.lift_ι, h2]
  · rw [← Category.assoc, Subcomplex.lift_ι, h1]
  · rintro h ⟨h2', h1'⟩
    rw [← cancel_mono (relativeLeftModuleOperad q).ι, Subcomplex.lift_ι]
    exact huniq _ ⟨by rw [Category.assoc]; exact h2', by rw [Category.assoc]; exact h1'⟩

/-- The universal property of `LMod(C_m)^⊗`, necessity: the map `LM^⊗ × K → C^⊗` that
corresponds to a map `h : K → LMod(C_m)^⊗` sends, for every vertex `k` of `K`, the inert edges
of `LM^⊗ × {k}` to inert edges of `C^⊗`. -/
theorem isInertOver_uncurry_app {K : SSet.{u}} (h : K ⟶ (relativeLeftModuleOperad q : SSet.{u}))
    (k : K _⦋0⦌) (e : lmNerve.{u} _⦋1⦌) (he : IsInertOver lmProj e) :
    IsInertOver (q ≫ bmProj) ((lift (𝟙 _) (const k) ≫
      uncurry (h ≫ (relativeLeftModuleOperad q).ι ≫ pullback.fst _ _)).app _ e) := by
  have hm := (mem_relativeLeftModuleOperad_iff q _).1 (h.app _ k).2 e he
  rwa [show (h.app _ k).1 = (h ≫ (relativeLeftModuleOperad q).ι).app _ k from rfl,
    mapOfVertex_app_vertex, Category.assoc] at hm

/-- For the identity of `BM^⊗` the structure map `LMod(BM_m)^⊗ → RM^⊗` has a section: the map
that corresponds to `Pr : LM^⊗ × RM^⊗ → BM^⊗` itself, `X ↦ (X, Pr(-, X))` on vertices. -/
theorem exists_section_proj_id :
    ∃ s : rmNerve.{u} ⟶ (relativeLeftModuleOperad (𝟙 bmNerve.{u}) : SSet.{u}),
      s ≫ relativeLeftModuleOperad.proj (𝟙 bmNerve.{u}) = 𝟙 _ := by
  obtain ⟨s, ⟨hs, -⟩, -⟩ := relativeLeftModuleOperad_existsUnique (𝟙 bmNerve.{u})
    (𝟙 rmNerve.{u}) prNerveMap (by rw [Category.comp_id, whiskerLeft_id, Category.id_comp])
    (fun k e he => by
      have hk : k = rmVertex (k.down.obj 0) := congrArg ULift.up (ComposableArrows.ext₀ rfl)
      rw [hk, Category.id_comp]
      exact isInertOver_bmProj_pr _ e he)
  exact ⟨s, hs⟩

/-- Every simplex of `RM^⊗`, of any dimension, is the image of a simplex of `LMod(BM_m)^⊗`. -/
theorem proj_id_app_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((relativeLeftModuleOperad.proj (𝟙 bmNerve.{u})).app n) := by
  obtain ⟨s, hs⟩ := exists_section_proj_id.{u}
  exact fun t => ⟨s.app n t, congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app n t) hs⟩

/-- `LMod(BM_m)^⊗` is the full simplicial subset on its vertices and not the set of its
vertices: it has an edge with two different ends, over the map `(⟨1⟩, a) → (⟨0⟩, ∅)` of
`RM^⊗`. -/
theorem exists_edge_δ_ne :
    ∃ x : (relativeLeftModuleOperad (𝟙 bmNerve.{u}) : SSet.{u}) _⦋1⦌,
      (relativeLeftModuleOperad (𝟙 bmNerve.{u}) : SSet.{u}).δ 1 x ≠
        (relativeLeftModuleOperad (𝟙 bmNerve.{u}) : SSet.{u}).δ 0 x := by
  obtain ⟨x, hx⟩ := proj_id_app_surjective.{u} (op ⦋1⦌)
    (rmEdge (Ass.toRM.map (show (show Assoc from (1 : ℕ)) ⟶ (show Assoc from (0 : ℕ)) from
      LM.forgetModule.toAss)))
  refine ⟨x, fun h => ?_⟩
  have h' := congrArg (fun v => (((relativeLeftModuleOperad.proj (𝟙 bmNerve.{u})).app _
    v).down.obj 0).n) h
  simp only [SimplicialObject.δ, NatTrans.naturality_apply, hx] at h'
  exact absurd h' (by decide)

end OperadModuleSanity

namespace OperadModuleSanity

section BmProjValues

/-! ### The projection `N(BM^⊗) → N(Fin∗)` on vertices and edges -/

/-- A vertex `(⟨n⟩, c₋, c₊)` of `N(BM^⊗)` lies over the vertex `⟨n⟩` of `N(Fin∗)`: the projection
forgets the two colourings. -/
theorem bmProj_app_vertex (x : BM) :
    bmProj.{u}.app _ (ULift.up (ComposableArrows.mk₀ x) : bmNerve.{u} _⦋0⦌) = finStarVertex x.n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of a map of `BM^⊗` lies over the edge of the map of pointed sets under its map of
`Assoc^⊗`: the projection forgets the colourings and the linear orders of the fibres. -/
theorem bmProj_app_edge {x y : BM} (f : x ⟶ y) :
    bmProj.{u}.app _ (ULift.up (ComposableArrows.mk₁ f) : bmNerve.{u} _⦋1⦌) =
      finStarEdge f.toAss.toFinPointed :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The three colours `a₋ = (⟨1⟩, 0, 0)`, `m = (⟨1⟩, 0, 1)` and `a₊ = (⟨1⟩, 1, 1)` are three
different vertices over the same vertex `⟨1⟩`, while the empty object lies over `⟨0⟩`, another
vertex: the projection sees the number of places and not their colours. -/
theorem bmProj_app_vertex_colours :
    (∀ x : BM, x.n = 1 → bmProj.{u}.app _
      (ULift.up (ComposableArrows.mk₀ x) : bmNerve.{u} _⦋0⦌) = finStarVertex 1) ∧
    (ULift.up (ComposableArrows.mk₀ aMinus) : bmNerve.{u} _⦋0⦌) ≠
      ULift.up (ComposableArrows.mk₀ modObj) ∧
    bmProj.{u}.app _ (ULift.up (ComposableArrows.mk₀ emptyObj) : bmNerve.{u} _⦋0⦌) ≠
      finStarVertex 1 := by
  refine ⟨fun x hx => by rw [bmProj_app_vertex, hx], fun h => ?_, fun h => ?_⟩
  · have h1 : aMinus = modObj :=
      congrArg (fun v : bmNerve.{u} _⦋0⦌ => (v.down.obj 0 : BM)) h
    exact absurd (congrArg (fun x : BM => (List.finRange x.n).map x.hi) h1) (by decide)
  · rw [bmProj_app_vertex] at h
    exact absurd (show (0 : ℕ) = 1 from
      congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => (v.down.obj 0 : FinPointed)) h) zero_ne_one

/-- An edge of `N(Fin∗)` determines its map of pointed sets. -/
theorem finStarEdge_injective {m n : ℕ} :
    Function.Injective (finStarEdge.{u} (m := m) (n := n)) := by
  intro f g h
  have h1 : ComposableArrows.mk₁ (X₀ := FinPointed.of m) (X₁ := FinPointed.of n) f =
      ComposableArrows.mk₁ (X₀ := FinPointed.of m) (X₁ := FinPointed.of n) g :=
    congrArg (fun e : finPointedNerve.{u} _⦋1⦌ => e.down) h
  have h2 : (⟨FinPointed.of m, FinPointed.of n, f⟩ : Σ a b : FinPointed, (a ⟶ b)) =
      ⟨FinPointed.of m, FinPointed.of n, g⟩ :=
    congrArg (fun F : ComposableArrows FinPointed 1 =>
      (⟨F.left, F.right, F.hom⟩ : Σ a b : FinPointed, (a ⟶ b))) h1
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2

/-- `ρⁱ : ⟨n⟩ → ⟨1⟩` is inert: the place `i` is the one place over `1`. -/
theorem inert_proj_place (n : ℕ) (i : Fin n) : FinPointed.inert (FinPointed.proj n i) := by
  intro j
  refine ⟨some i, ?_, ?_⟩
  · change (if i = i then some (0 : Fin 1) else none) = some j
    rw [if_pos rfl, Subsingleton.elim j 0]
  · rintro (_ | k) hk
    · change (none : Option (Fin 1)) = some j at hk
      exact absurd hk (Option.some_ne_none j).symm
    · change (if k = i then some (0 : Fin 1) else none) = some j at hk
      by_cases h : k = i
      · rw [h]
      · rw [if_neg h] at hk
        exact absurd hk (Option.some_ne_none j).symm

/-- Inert lifts exist: over `ρⁱ : ⟨n⟩ → ⟨1⟩` an object `(⟨n⟩, c₋, c₊)` has an inert edge to the
colour `(c₋(i), c₊(i))` of its `i`-th place. -/
theorem bmProj_exists_inert_lift (x : BM) (i : Fin x.n) :
    ∃ f : x ⟶ (⟨1, fun _ => x.lo i, fun _ => x.hi i, fun _ => x.lo_le_hi i⟩ : BM),
      bmProj.{u}.app _ (ULift.up (ComposableArrows.mk₁ f) : bmNerve.{u} _⦋1⦌) =
          finStarEdge (FinPointed.proj x.n i) ∧
        IsInertOver bmProj.{u} (ULift.up (ComposableArrows.mk₁ f) : bmNerve.{u} _⦋1⦌) := by
  let f : x ⟶ (⟨1, fun _ => x.lo i, fun _ => x.hi i, fun _ => x.lo_le_hi i⟩ : BM) :=
    ⟨⟨FinPointed.proj x.n i, fun _ => [i], fun _ => List.nodup_singleton i, fun k j => by
      rw [List.mem_singleton]
      change k = i ↔ (if k = i then some (0 : Fin 1) else none) = some j
      rw [Subsingleton.elim j 0]
      by_cases h : k = i <;> simp [h]⟩, fun _ => by simp [BM.chain]⟩
  exact ⟨f, bmProj_app_edge f, inert_proj_place x.n i,
    isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) _
      (bm_isCoCartesian_of_inert f (inert_proj_place x.n i))⟩

/-- The fibre over `⟨n⟩` records the colours place by place: every edge from `(⟨n⟩, c₋, c₊)` to a
colour that lies over `ρⁱ` ends at the colour `(c₋(i), c₊(i))` of the place `i`, of no other
place. -/
theorem bmProj_lift_colour (x : BM) (i : Fin x.n) (lo hi : Fin 1 → Fin 2)
    (h₁ : ∀ k, lo k ≤ hi k) (f : x ⟶ (⟨1, lo, hi, h₁⟩ : BM)) (k : Fin 1)
    (hf : bmProj.{u}.app _ (ULift.up (ComposableArrows.mk₁ f) : bmNerve.{u} _⦋1⦌) =
      finStarEdge (FinPointed.proj x.n i)) :
    lo k = x.lo i ∧ hi k = x.hi i := by
  have h : f.toAss.toFinPointed = FinPointed.proj x.n i :=
    finStarEdge_injective ((bmProj_app_edge f).symm.trans hf)
  have hfib : f.toAss.fibre k = [i] :=
    eq_singleton_of_nodup (f.toAss.nodup k) i fun t => by
      rw [f.toAss.mem_fibre, h]
      change (if t = i then some (0 : Fin 1) else none) = some k ↔ t = i
      rw [Subsingleton.elim k 0]
      by_cases ht : t = i <;> simp [ht]
  have hc := f.chain k
  rw [hfib] at hc
  by_cases hl : lo k = x.lo i
  · exact ⟨hl, by simpa [BM.chain, hl, eq_comm] using hc⟩
  · simp [BM.chain, hl] at hc

end BmProjValues

end OperadModuleSanity

end
