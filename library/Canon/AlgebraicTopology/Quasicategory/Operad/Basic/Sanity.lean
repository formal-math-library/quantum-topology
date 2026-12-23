import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Widening.multimorphism
import Canon.Lemmas.InfinityCat.FinPointedArrows
import Canon.Lemmas.InfinityCat.FiberSimplices

/-!
# Tests for `Act(O^⊗)`: the arrows of `Fun(Δ¹, O^⊗)` and the full subcategory of active ones

`SSet.edgeOfArrowVertex` reads a vertex of the arrow ∞-category `Fun(Δ¹, O)` as an edge of `O`;
`SSet.activeArrowCategory p` is the full simplicial subset of `Fun(Δ¹, O)` on the vertices whose
edge is active over `N(Fin∗)`.

* `edgeOfArrowVertex` is a bijection from the vertices of `Fun(Δ¹, O)` to the edges of `O`, with the
  explicit inverse `arrowVertexOfEdge` (currying the edge along `Δ¹ × Δ⁰ → Δ¹`); the constant arrow
  at a vertex `x` is read as the degenerate edge at `x`.
* Vertices of `activeArrowCategory p` are exactly the arrows whose edge is active, and a simplex
  lies in it exactly when all its vertices do (fullness).
* In the commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` the fold map `⟨2⟩ → ⟨1⟩` is an object of
  `Act`, the projection `⟨2⟩ → ⟨1⟩` (an inert, non-active map) is not, and `Act` is a proper
  subcomplex of the arrow category.
* `SSet.Subcomplex.largestWith X n R` is the largest simplicial subset whose `n`-simplices satisfy
  `R`, described simplex by simplex; the conditions `True` and `False` give `⊤` and `⊥`.
* `SSet.IsActiveOver p e` holds exactly when `e` lies over an edge `f₊` coming from a map `f` of
  finite sets; active edges contain the degenerate ones and are closed under composition.
* The active subcategory `O^act` has all objects of `O`, its morphisms are the active edges, and it
  is the preimage under `p` of the active part of `N(Fin∗)`.
* `SSet.finStarVertex n` is the vertex `⟨n⟩` of `N(Fin∗)` and `SSet.finStarEdge f` the edge of a
  map `f`: they exhaust the vertices and the edges, without repetition, and the edge of
  `f : ⟨m⟩ → ⟨n⟩` runs from `⟨m⟩` to `⟨n⟩`.
* `SSet.IsInfinityOperad` is decided on the nerves of the wide subcategories of `Fin∗`
  (`isInfinityOperad_arrowsSubcomplex_iff`): such a nerve is an ∞-operad exactly when the
  subcategory contains the inert maps, these can be cancelled, and the Segal condition holds. So
  the commutative ∞-operad, the trivial one (inert maps) and `E₀` (idle maps) are ∞-operads, and
  four near misses are not: the empty simplicial set, the active maps, a class failing only the
  Segal condition and a class in which an inert map is not coCartesian.
* `SSet.underlyingCategory p` is the fibre of `p` over `⟨1⟩`: its simplices are the simplices of
  `O` over the constant simplex at `⟨1⟩`, and it is an ∞-category when `p` is an ∞-operad. It is
  a point for the commutative ∞-operad, the trivial one and `E₀`, and all of `K` for a constant
  map `K → N(Fin∗)` at `⟨1⟩`.
* `SSet.Color p` is the set of objects of the underlying ∞-category, that is, of the objects of
  `O` over `⟨1⟩` (`colorEquiv`): one colour for each of the three ∞-operads above, two for the
  constant map `Δ¹ → N(Fin∗)` at `⟨1⟩`, none for a constant map at `⟨0⟩`, and the object `⟨2⟩` of
  the commutative ∞-operad is not a colour.
-/

noncomputable section

universe u

namespace OperadBasicSanity

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet OperadMultimorphismWidening

variable {O : SSet.{u}}

/-- The vertex of `Fun(Δ¹, O)` named by an edge `e` of `O`: the transpose of
`Δ¹ × Δ⁰ → Δ¹ → O`. -/
def arrowVertexOfEdge (e : O _⦋1⦌) : ((ihom Δ[1]).obj O) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- The constant arrow at a vertex `x`: the transpose of `Δ¹ × Δ⁰ → Δ⁰ → O`. -/
def constArrowVertex (x : O _⦋0⦌) : ((ihom Δ[1]).obj O) _⦋0⦌ :=
  yonedaEquiv (curry (snd Δ[1] Δ[0] ≫ yonedaEquiv.symm x))

theorem fst_comp_lift :
    fst Δ[1] Δ[0] ≫ lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Reading the arrow named by an edge gives the edge back. -/
theorem edgeOfArrowVertex_arrowVertexOfEdge (e : O _⦋1⦌) :
    edgeOfArrowVertex (arrowVertexOfEdge e) = e := by
  simp [edgeOfArrowVertex, arrowVertexOfEdge]

/-- Every arrow is the one named by its edge. -/
theorem arrowVertexOfEdge_edgeOfArrowVertex (v : ((ihom Δ[1]).obj O) _⦋0⦌) :
    arrowVertexOfEdge (edgeOfArrowVertex v) = v := by
  simp only [edgeOfArrowVertex, arrowVertexOfEdge, Equiv.symm_apply_apply]
  rw [← Category.assoc, fst_comp_lift, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

/-- The objects of `Fun(Δ¹, O)` are the morphisms of `O`: `edgeOfArrowVertex` is a bijection. -/
theorem bijective_edgeOfArrowVertex :
    Function.Bijective (edgeOfArrowVertex : ((ihom Δ[1]).obj O) _⦋0⦌ → O _⦋1⦌) :=
  Function.bijective_iff_has_inverse.2 ⟨arrowVertexOfEdge, arrowVertexOfEdge_edgeOfArrowVertex,
    edgeOfArrowVertex_arrowVertexOfEdge⟩

/-- The constant arrow at `x` is read as the degenerate edge at `x`. -/
theorem edgeOfArrowVertex_constArrowVertex (x : O _⦋0⦌) :
    edgeOfArrowVertex (constArrowVertex x) = O.σ 0 x := by
  have h : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = stdSimplex.σ 0 :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [edgeOfArrowVertex, constArrowVertex, Equiv.symm_apply_apply, uncurry_curry,
    lift_snd_assoc, h]
  rw [stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]

/-- Distinct edges name distinct arrows: for instance the two projections `⟨2⟩ → ⟨1⟩`. -/
theorem arrowVertexOfEdge_injective :
    Function.Injective (arrowVertexOfEdge : O _⦋1⦌ → ((ihom Δ[1]).obj O) _⦋0⦌) :=
  Function.LeftInverse.injective edgeOfArrowVertex_arrowVertexOfEdge

variable (p : O ⟶ finPointedNerve.{u})

/-- The objects of `Act(O^⊗)` are exactly the arrows whose edge is active. -/
theorem mem_activeArrowCategory_zero_iff (v : ((ihom Δ[1]).obj O) _⦋0⦌) :
    v ∈ (activeArrowCategory p).obj (op ⦋0⦌) ↔ IsActiveOver p (edgeOfArrowVertex v) :=
  ⟨fun h => of_mem_largestWith (R := fun v => IsActiveOver p (edgeOfArrowVertex v)) h,
    fun h => mem_largestWith fun g => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa only [op_id, Functor.map_id_apply] using h⟩

/-- `Act(O^⊗)` is a full subcategory: a simplex of `Fun(Δ¹, O)` lies in it exactly when each of its
vertices names an active edge. -/
theorem mem_activeArrowCategory_iff {m : SimplexCategoryᵒᵖ} (s : ((ihom Δ[1]).obj O).obj m) :
    s ∈ (activeArrowCategory p).obj m ↔ ∀ g : ⦋0⦌ ⟶ m.unop,
      IsActiveOver p (edgeOfArrowVertex (((ihom Δ[1]).obj O).map g.op s)) :=
  ⟨fun h g => of_mem_largestWith (R := fun v => IsActiveOver p (edgeOfArrowVertex v))
    ((activeArrowCategory p).map g.op h), fun h => mem_largestWith h⟩

/-- The arrow named by an active edge is an object of `Act(O^⊗)`. -/
theorem arrowVertexOfEdge_mem_iff (e : O _⦋1⦌) :
    arrowVertexOfEdge e ∈ (activeArrowCategory p).obj (op ⦋0⦌) ↔ IsActiveOver p e := by
  rw [mem_activeArrowCategory_zero_iff, edgeOfArrowVertex_arrowVertexOfEdge]

/-- An edge over a map sending a non-base point to the base point is not active. -/
theorem not_isActive_proj : ¬ FinPointed.IsActive (FinPointed.proj 2 0) := fun h =>
  absurd (h (some 1) rfl) (by simp)

/-- In the commutative ∞-operad, the fold map `⟨2⟩ → ⟨1⟩` is an object of `Act`. -/
theorem fold_mem_activeArrowCategory :
    arrowVertexOfEdge (finStarEdge.{u} (FinPointed.fold 2)) ∈
      (activeArrowCategory (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) :=
  (arrowVertexOfEdge_mem_iff _ _).2 active_fold

/-- In the commutative ∞-operad, the projection `⟨2⟩ → ⟨1⟩` onto the first point, which sends the
second point to the base point, is not an object of `Act`. -/
theorem proj_not_mem_activeArrowCategory :
    arrowVertexOfEdge (finStarEdge.{u} (FinPointed.proj 2 0)) ∉
      (activeArrowCategory (𝟙 finPointedNerve.{u})).obj (op ⦋0⦌) := fun h =>
  not_isActive_proj ((arrowVertexOfEdge_mem_iff _ _).1 h)

/-- `Act` of the commutative ∞-operad is a proper subcomplex of the arrow category. -/
theorem activeArrowCategory_ne_top :
    activeArrowCategory (𝟙 finPointedNerve.{u}) ≠ ⊤ := fun h =>
  proj_not_mem_activeArrowCategory (h ▸ Set.mem_univ _)

/-- A degenerate edge of `N(Fin∗)` is an identity map, hence active. -/
theorem isActive_σ (y : finPointedNerve.{u} _⦋0⦌) :
    FinPointed.IsActive (finPointedNerve.σ 0 y).down.hom := by
  have h : (finPointedNerve.σ 0 y).down.hom = 𝟙 _ := y.down.map_id _
  rw [h]
  exact fun i hi => hi

/-- Degenerate edges are active over any `p`. -/
theorem isActiveOver_σ (x : O _⦋0⦌) : IsActiveOver p (O.σ 0 x) := by
  have h : p.app _ (O.σ 0 x) = finPointedNerve.σ 0 (p.app _ x) :=
    NatTrans.naturality_apply p (SimplexCategory.σ 0).op x
  unfold IsActiveOver
  rw [h]
  exact isActive_σ _

/-- The constant arrows (identity morphisms of `O^⊗`) all lie in `Act(O^⊗)`. -/
theorem constArrowVertex_mem (x : O _⦋0⦌) :
    constArrowVertex x ∈ (activeArrowCategory p).obj (op ⦋0⦌) := by
  rw [mem_activeArrowCategory_zero_iff, edgeOfArrowVertex_constArrowVertex]
  exact isActiveOver_σ p x

/-! ### The largest simplicial subset with prescribed `n`-simplices -/

section LargestWith

variable {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop}

/-- `largestWith X n R` is the largest simplicial subset of `X` all of whose `n`-simplices satisfy
`R`: it contains exactly the simplicial subsets with this property. -/
theorem le_largestWith_iff (A : X.Subcomplex) :
    A ≤ Subcomplex.largestWith X n R ↔ ∀ s ∈ A.obj (op ⦋n⦌), R s :=
  ⟨fun h _ hs => of_mem_largestWith (h _ hs), fun h => le_sSup h⟩

/-- A simplex lies in `largestWith X n R` exactly when all its `n`-dimensional faces and
degeneracies satisfy `R`. -/
theorem mem_largestWith_iff {m : SimplexCategoryᵒᵖ} (s : X.obj m) :
    s ∈ (Subcomplex.largestWith X n R).obj m ↔ ∀ g : ⦋n⦌ ⟶ m.unop, R (X.map g.op s) :=
  ⟨fun h g => of_mem_largestWith ((Subcomplex.largestWith X n R).map g.op h), mem_largestWith⟩

/-- In dimension `n` itself, the simplices of `largestWith X n R` satisfy `R`. -/
theorem largestWith_obj_subset :
    (Subcomplex.largestWith X n R).obj (op ⦋n⦌) ⊆ {s | R s} := fun _ hs =>
  of_mem_largestWith hs

/-- With the condition that always holds nothing is removed. -/
theorem largestWith_true : Subcomplex.largestWith X n (fun _ => True) = ⊤ :=
  top_unique ((le_largestWith_iff ⊤).2 fun _ _ => trivial)

/-- With the condition that never holds nothing is left: a simplex of any dimension has faces or
degeneracies of dimension `n`. -/
theorem largestWith_false : Subcomplex.largestWith X n (fun _ => False) = ⊥ := by
  refine bot_unique fun m s hs => ?_
  exact ((mem_largestWith_iff s).1 hs
    (SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)).elim

/-- A weaker condition gives a larger simplicial subset. -/
theorem largestWith_mono {R' : X _⦋n⦌ → Prop} (h : ∀ s, R s → R' s) :
    Subcomplex.largestWith X n R ≤ Subcomplex.largestWith X n R' :=
  (le_largestWith_iff _).2 fun s hs => h s (of_mem_largestWith hs)

end LargestWith

/-! ### Active edges and the active subcategory `O^act` -/

/-- The based map `f₊ : ⟨m⟩ → ⟨n⟩` of a map `f` of finite sets: the functor `(−)₊` from finite
sets to finite pointed sets, adjoining a disjoint base point. -/
def plus {m n : ℕ} (f : Fin m → Fin n) : FinPointed.of m ⟶ FinPointed.of n :=
  FinPointed.ofPartial fun i => some (f i)

/-- `(−)₊` is faithful. -/
theorem plus_injective {m n : ℕ} :
    Function.Injective (plus : (Fin m → Fin n) → (FinPointed.of m ⟶ FinPointed.of n)) := by
  intro f g h
  funext i
  have := congrArg (fun α : FinPointed.of m ⟶ FinPointed.of n => α.hom.toFun (some i)) h
  exact Option.some.inj this

/-- The active maps are exactly the maps in the image of `(−)₊`. -/
theorem isActive_iff_exists_plus {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n) :
    FinPointed.IsActive α ↔ ∃ f : Fin m → Fin n, α = plus f := by
  constructor
  · intro h
    have hne : ∀ i : Fin m, α.hom.toFun (some i) ≠ none := fun i hi => by
      have := h _ hi
      cases this
    refine ⟨fun i => Option.get _ (Option.ne_none_iff_isSome.1 (hne i)), ?_⟩
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    cases x with
    | none => exact α.hom.map_point
    | some i => exact (Option.some_get _).symm
  · rintro ⟨f, rfl⟩ i hi
    cases i with
    | none => rfl
    | some i => cases hi

/-- An edge of `O` is active exactly when it lies over an edge of `N(Fin)`: its image in
`N(Fin∗)` is the edge `f₊` of a map `f` of finite sets. -/
theorem isActiveOver_iff_exists_plus (e : O _⦋1⦌) :
    IsActiveOver p e ↔ ∃ (m n : ℕ) (f : Fin m → Fin n), p.app _ e = finStarEdge (plus f) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (isActive_iff_exists_plus (m := (p.app _ e).down.left)
      (n := (p.app _ e).down.right) (p.app _ e).down.hom).1 h
    refine ⟨_, _, f, ULift.ext _ _ ?_⟩
    change (p.app _ e).down = ComposableArrows.mk₁ (plus f)
    rw [← hf]
    exact (ComposableArrows.mk₁_hom _).symm
  · rintro ⟨m, n, f, h⟩
    unfold IsActiveOver
    rw [h]
    exact (isActive_iff_exists_plus _).2 ⟨f, rfl⟩

/-- In the commutative ∞-operad the fold map `⟨2⟩ → ⟨1⟩` is an active edge, and the projection
`⟨2⟩ → ⟨1⟩` onto the first point, which sends the second point to the base point, is not. -/
theorem isActiveOver_fold_not_proj :
    IsActiveOver (𝟙 finPointedNerve.{u}) (finStarEdge (FinPointed.fold 2)) ∧
      ¬ IsActiveOver (𝟙 finPointedNerve.{u}) (finStarEdge (FinPointed.proj 2 0)) :=
  ⟨active_fold, not_isActive_proj⟩

/-- The image of a face or degeneracy of a simplex. -/
theorem app_map {m k : SimplexCategoryᵒᵖ} (g : m ⟶ k) (s : O.obj m) :
    p.app k (O.map g s) = finPointedNerve.map g (p.app m s) :=
  NatTrans.naturality_apply p g s

/-- A simplex of `O` lies in `O^act` exactly when all its edges are active. -/
theorem mem_activeSubcategory_iff {m : SimplexCategoryᵒᵖ} (s : O.obj m) :
    s ∈ (activeSubcategory p).obj m ↔ ∀ g : ⦋1⦌ ⟶ m.unop, IsActiveOver p (O.map g.op s) :=
  mem_largestWith_iff s

/-- `O^act` is the restriction of `O` along `N(Fin) → N(Fin∗)`: it is the preimage under `p` of
the simplicial subset of `N(Fin∗)` made of the simplices all of whose edges are active. -/
theorem activeSubcategory_eq_preimage :
    activeSubcategory p = (activeSubcategory (𝟙 finPointedNerve.{u})).preimage p := by
  ext m s
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_activeSubcategory_iff,
    mem_activeSubcategory_iff]
  refine forall_congr' fun g => ?_
  unfold IsActiveOver
  rw [app_map]
  rfl

/-- Every object of `O` belongs to `O^act`. -/
theorem activeSubcategory_obj_zero : (activeSubcategory p).obj (op ⦋0⦌) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => (mem_activeSubcategory_iff p x).2 fun g => ?_
  obtain rfl : g = SimplexCategory.σ 0 := Subsingleton.elim _ _
  exact isActiveOver_σ p x

/-- An endomorphism of `[1]` is the identity or factors through `[0]`. -/
theorem hom_one_one (g : ⦋1⦌ ⟶ ⦋1⦌) :
    g = 𝟙 _ ∨ ∃ h : ⦋0⦌ ⟶ ⦋1⦌, g = SimplexCategory.σ 0 ≫ h := by
  by_cases h : g.toOrderHom 0 = g.toOrderHom 1
  · refine .inr ⟨SimplexCategory.const _ _ (g.toOrderHom 0), ?_⟩
    ext i : 3
    fin_cases i
    · rfl
    · exact h.symm
  · refine .inl ?_
    have hm := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    have h0 : g.toOrderHom 0 = 0 := by
      rcases Fin.eq_zero_or_eq_succ (g.toOrderHom 0) with h0 | ⟨j, h0⟩
      · exact h0
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact absurd (le_antisymm hm (by rw [h0]; exact Fin.le_last _)) h
    have h1 : g.toOrderHom 1 = 1 := by
      rcases Fin.eq_zero_or_eq_succ (g.toOrderHom 1) with h1 | ⟨j, h1⟩
      · exact absurd (h0.trans h1.symm) h
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact h1
    ext i : 3
    fin_cases i
    · exact h0
    · exact h1

/-- The morphisms of `O^act` are exactly the active edges of `O`. -/
theorem mem_activeSubcategory_one_iff (e : O _⦋1⦌) :
    e ∈ (activeSubcategory p).obj (op ⦋1⦌) ↔ IsActiveOver p e := by
  refine ⟨fun h => of_mem_largestWith h, fun h => (mem_activeSubcategory_iff p e).2 fun g => ?_⟩
  rcases hom_one_one g with rfl | ⟨k, rfl⟩
  · simpa using h
  · have hk : O.map (SimplexCategory.σ 0 ≫ k).op e = O.σ 0 (O.map k.op e) := by
      rw [op_comp, Functor.map_comp_apply]
      rfl
    rw [hk]
    exact isActiveOver_σ p _

/-- Active edges are closed under composition: if two edges of a triangle of `O` are active, so
is their composite, the third edge. -/
theorem isActiveOver_δ_one (σ : O _⦋2⦌) (h2 : IsActiveOver p (O.δ 2 σ))
    (h0 : IsActiveOver p (O.δ 0 σ)) : IsActiveOver p (O.δ 1 σ) := by
  have hδ : ∀ i : Fin 3, p.app _ (O.δ i σ) = finPointedNerve.δ i (p.app _ σ) := fun i =>
    app_map p (SimplexCategory.δ i).op σ
  unfold IsActiveOver at h2 h0 ⊢
  rw [hδ] at h2 h0 ⊢
  let y : ComposableArrows FinPointed 2 := (p.app _ σ).down
  have hy : y.map' 0 2 = y.map' 0 1 ≫ y.map' 1 2 := y.map'_comp 0 1 2
  change FinPointed.IsActive (y.map' 0 1) at h2
  change FinPointed.IsActive (y.map' 1 2) at h0
  change FinPointed.IsActive (y.map' 0 2)
  rw [hy]
  exact fun x hx => h2 x (h0 _ hx)

/-- The projection `⟨2⟩ → ⟨1⟩` is a morphism of the commutative ∞-operad that does not belong to
its active subcategory, while the fold map `⟨2⟩ → ⟨1⟩` does. -/
theorem fold_mem_activeSubcategory_proj_not_mem :
    finStarEdge (FinPointed.fold 2) ∈
        (activeSubcategory (𝟙 finPointedNerve.{u})).obj (op ⦋1⦌) ∧
      finStarEdge (FinPointed.proj 2 0) ∉
        (activeSubcategory (𝟙 finPointedNerve.{u})).obj (op ⦋1⦌) :=
  ⟨(mem_activeSubcategory_one_iff _ _).2 active_fold, fun h =>
    not_isActive_proj ((mem_activeSubcategory_one_iff _ _).1 h)⟩

/-! ### ∞-operads: the vertices and edges of `N(Fin∗)`, and the wide subcategories of `Fin∗` -/

section InfinityOperad

/-- `finStarVertex n` is the object `⟨n⟩` of `Fin∗`, seen as a vertex of the nerve. -/
theorem finStarVertex_obj (n : ℕ) : (finStarVertex.{u} n).down.obj 0 = FinPointed.of n :=
  rfl

/-- Distinct numbers give distinct vertices: `⟨m⟩ = ⟨n⟩` only if `m = n`. -/
theorem finStarVertex_injective : Function.Injective finStarVertex.{u} := fun _ _ h =>
  congrArg (fun x : finPointedNerve.{u} _⦋0⦌ => (x.down.obj 0 : FinPointed)) h

/-- Every vertex of `N(Fin∗)` is some `⟨n⟩`. -/
theorem exists_eq_finStarVertex (x : finPointedNerve.{u} _⦋0⦌) : ∃ n, x = finStarVertex n :=
  ⟨x.down.obj 0, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- The edge `finStarEdge f` of the nerve stands for the map `f`. -/
theorem finStarEdge_hom {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    (finStarEdge.{u} f).down.hom = f :=
  rfl

/-- Distinct maps give distinct edges. -/
theorem finStarEdge_injective {m n : ℕ} : Function.Injective
    (finStarEdge.{u} : (FinPointed.of m ⟶ FinPointed.of n) → finPointedNerve.{u} _⦋1⦌) :=
  fun _ _ h => arrowsSubcomplex.mk₁_inj (congrArg ULift.down h)

/-- The edge of `f : ⟨m⟩ → ⟨n⟩` starts at the vertex `⟨m⟩`. -/
theorem δ_one_finStarEdge {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    finPointedNerve.δ 1 (finStarEdge.{u} f) = finStarVertex m :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of `f : ⟨m⟩ → ⟨n⟩` ends at the vertex `⟨n⟩`. -/
theorem δ_zero_finStarEdge {m n : ℕ} (f : FinPointed.of m ⟶ FinPointed.of n) :
    finPointedNerve.δ 0 (finStarEdge.{u} f) = finStarVertex n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The degenerate edge at the vertex `⟨n⟩` is the edge of the identity map. -/
theorem σ_zero_finStarVertex (n : ℕ) :
    finPointedNerve.σ 0 (finStarVertex.{u} n) = finStarEdge (𝟙 (FinPointed.of n)) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- Every edge of `N(Fin∗)` is the edge of a map `⟨m⟩ → ⟨n⟩`. -/
theorem exists_eq_finStarEdge (e : finPointedNerve.{u} _⦋1⦌) :
    ∃ (m n : ℕ) (f : FinPointed.of m ⟶ FinPointed.of n), e = finStarEdge f := by
  rcases e with ⟨e⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨a, b, f, rfl⟩

/-- The ∞-operads among the nerves of wide subcategories of `Fin∗`. Let `W` be a class of maps of
finite pointed sets containing the identities and closed under composition. The simplicial subset
`arrowsSubcomplex W` of `N(Fin∗)` (the simplices with all arrows in `W`) is an ∞-operad exactly
when `W` contains the inert maps, can be cancelled along them (`f` inert and `f ≫ g ∈ W` give
`g ∈ W`: the inert maps are coCartesian), and satisfies the Segal condition (a map into `⟨n⟩` is
in `W` as soon as its composites with the maps `ρⁱ : ⟨n⟩ → ⟨1⟩` are). -/
theorem isInfinityOperad_arrowsSubcomplex_iff (W : MorphismProperty FinPointed)
    (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    IsInfinityOperad (arrowsSubcomplex.{u} W).ι ↔
      (∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f → W f) ∧
      (∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), FinPointed.inert f → W (f ≫ g) → W g) ∧
      ∀ {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n),
        (∀ i, W (f ≫ FinPointed.proj n i)) → W f := by
  constructor
  · rintro ⟨-, h1, h2, -⟩
    have lift : ∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f →
        ∃ e : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌,
          e.1 = ULift.up (ComposableArrows.mk₁ f) ∧ IsCocartesianEdge (arrowsSubcomplex W).ι e :=
      fun {a b} f hf => by
        obtain ⟨e, -, he, hc⟩ := h1
          ⟨ULift.up (ComposableArrows.mk₀ a), arrowsSubcomplex.vertex_mem hid _⟩
          (ULift.up (ComposableArrows.mk₁ f)) hf (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
        exact ⟨e, he, hc⟩
    refine ⟨fun f hf => ?_, fun f g hf hfg => ?_, fun {a n} f hf => ?_⟩
    · obtain ⟨e, he, -⟩ := lift f hf
      have h := arrowsSubcomplex.hom_of_mem_one e.2
      rw [he] at h
      exact h
    · obtain ⟨e, he, hc⟩ := lift f hf
      exact arrowsSubcomplex.cancel_of_isCocartesianEdge hid f e he hc g hfg
    · choose e he hc using fun i => lift (FinPointed.proj n i) (FinPointed.inert_proj n i)
      let x : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋0⦌ :=
        ⟨finStarVertex n, arrowsSubcomplex.vertex_mem hid _⟩
      have hx : ∀ i, (arrowsSubcomplex.{u} W : SSet.{u}).δ 1 (e i) = x := fun i =>
        Subtype.ext (show finPointedNerve.δ 1 (e i).1 = finStarVertex n from
          (congrArg (finPointedNerve.δ 1) (he i)).trans
            (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
      exact arrowsSubcomplex.of_fill_zero hid x e rfl he
        (h2 n x e rfl (fun i => ⟨hx i, he i, hc i⟩) 0) f hf
  · rintro ⟨hin, hcan, hseg⟩
    refine ⟨arrowsSubcomplex.innerFibrations_ι hid hcomp, fun x g hg hx => ?_,
      fun n x e hx he k => arrowsSubcomplex.exists_fill hid k (fun _ => hseg) x e hx
        (fun i => (he i).2.1), fun n c hc => ?_⟩
    · exact ⟨⟨g, (arrowsSubcomplex.mem_one_iff hid g).2 (hin _ hg)⟩, Subtype.ext hx, rfl,
        arrowsSubcomplex.isCocartesianEdge_ι hid _ (arrowsSubcomplex.cancel_of_simplex hcan g hg)⟩
    · refine ⟨⟨finStarVertex n, arrowsSubcomplex.vertex_mem hid _⟩, fun i =>
        ⟨finStarEdge (FinPointed.proj n i), (arrowsSubcomplex.mem_one_iff hid _).2
          (hin _ (FinPointed.inert_proj n i))⟩, rfl, fun i =>
        ⟨Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
          Subtype.ext (Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
            (hc i).symm), rfl,
          arrowsSubcomplex.isCocartesianEdge_ι hid _
            (arrowsSubcomplex.cancel_of_simplex hcan _ (FinPointed.inert_proj n i))⟩⟩

/-- The commutative ∞-operad: `N(Fin∗)` over itself is an ∞-operad. -/
theorem isInfinityOperad_comm : IsInfinityOperad (𝟙 finPointedNerve.{u}) :=
  isInfinityOperad_id

/-- The trivial ∞-operad `Triv^⊗`: the inert maps of `Fin∗` form an ∞-operad. -/
theorem isInfinityOperad_triv : IsInfinityOperad (arrowsSubcomplex.{u} FinPointed.inert).ι :=
  (isInfinityOperad_arrowsSubcomplex_iff _ FinPointed.inert_id FinPointed.inert_comp).2
    ⟨fun _ h => h, FinPointed.inert_of_comp, FinPointed.inert_of_comp_proj⟩

/-- The ∞-operad `E₀^⊗`: the maps of `Fin∗` under which every point other than the base point has
at most one preimage form an ∞-operad. -/
theorem isInfinityOperad_ezero : IsInfinityOperad (arrowsSubcomplex.{u} FinPointed.idle).ι :=
  (isInfinityOperad_arrowsSubcomplex_iff _ FinPointed.idle_id FinPointed.idle_comp).2
    ⟨FinPointed.idle_of_inert, FinPointed.idle_of_comp, FinPointed.idle_of_comp_proj⟩

/-- The Segal condition on mapping spaces matters. The maps that are inert or send everything to
the base point contain the inert maps as coCartesian edges and every family of colours has a
product, but they do not form an ∞-operad: the map `⟨1⟩ → ⟨2⟩` onto the first point is missing,
although its two components `⟨1⟩ → ⟨1⟩`, the identity and the zero map, are there. -/
theorem not_isInfinityOperad_inertOrZero :
    ¬ IsInfinityOperad (arrowsSubcomplex.{u} FinPointed.inertOrZero).ι := fun h =>
  FinPointed.not_inertOrZero_single
    (((isInfinityOperad_arrowsSubcomplex_iff _ (fun a => Or.inl (FinPointed.inert_id a))
      FinPointed.inertOrZero_comp).1 h).2.2 _ FinPointed.inertOrZero_single_comp_proj)

/-- That the lifts of the inert maps be coCartesian matters. The idle maps other than the maps
from `⟨0⟩` to a non-zero object contain the inert maps and satisfy the Segal condition, and every
family of colours has a product, but they do not form an ∞-operad: the inert map `⟨1⟩ → ⟨0⟩` is
not coCartesian, since the zero map of `⟨1⟩` factors through it by a map `⟨0⟩ → ⟨1⟩` that is
missing. -/
theorem not_isInfinityOperad_idleAwayFromZero :
    ¬ IsInfinityOperad (arrowsSubcomplex.{u} FinPointed.idleAwayFromZero).ι := fun h =>
  FinPointed.not_idleAwayFromZero_zeroTo (FinPointed.ofPartial fun i : Fin 0 => i.elim0)
    (((isInfinityOperad_arrowsSubcomplex_iff _ FinPointed.idleAwayFromZero_id
      FinPointed.idleAwayFromZero_comp).1 h).2.1 _ _ FinPointed.inert_not_isActive_toZero.1
        (FinPointed.idleAwayFromZero_toZero_comp _))

/-- The active maps alone do not form an ∞-operad: the inert map `⟨1⟩ → ⟨0⟩` has no lift. -/
theorem not_isInfinityOperad_active :
    ¬ IsInfinityOperad (arrowsSubcomplex.{u} fun _ _ f => FinPointed.IsActive f).ι := by
  rintro ⟨-, h1, -, -⟩
  obtain ⟨e, -, he, -⟩ := h1
    ⟨finStarVertex 1, arrowsSubcomplex.vertex_mem (fun _ _ hi => hi) _⟩
    (finStarEdge (FinPointed.ofPartial fun _ : Fin 1 => (none : Option (Fin 0))))
    FinPointed.inert_not_isActive_toZero.1 (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have h := arrowsSubcomplex.hom_of_mem_one e.2
  rw [show e.1 = _ from he] at h
  exact FinPointed.inert_not_isActive_toZero.2 h

/-- An ∞-operad has an object over `⟨0⟩`: the product of the empty family of colours. -/
theorem exists_over_zero {p : O ⟶ finPointedNerve.{u}} (hp : IsInfinityOperad p) :
    ∃ x : O _⦋0⦌, p.app _ x = finStarVertex 0 := by
  obtain ⟨x, -, hx, -⟩ := hp.2.2.2 0 Fin.elim0 fun i => i.elim0
  exact ⟨x, hx⟩

/-- The empty simplicial set over `N(Fin∗)` is not an ∞-operad: nothing lies over `⟨0⟩`. -/
theorem not_isInfinityOperad_bot :
    ¬ IsInfinityOperad (⊥ : (finPointedNerve.{u}).Subcomplex).ι := fun h => by
  obtain ⟨x, -⟩ := exists_over_zero h
  exact x.2

end InfinityOperad

/-! ### Colours and the underlying ∞-category: the fibre over `⟨1⟩` -/

section Colours

/-- The simplices of the underlying ∞-category are the simplices of `O` that lie over the constant
simplex at `⟨1⟩`. -/
theorem exists_simplex_underlyingCategory_iff (p : O ⟶ finPointedNerve.{u}) {n : ℕ}
    (s : O _⦋n⦌) :
    (∃ c : (underlyingCategory p) _⦋n⦌, (pullback.fst p _).app _ c = s) ↔
      yonedaEquiv.symm s ≫ p = const (finStarVertex 1) :=
  exists_simplex_fiber_iff p _ s

/-- A simplex of the underlying ∞-category is determined by its image in `O`, so the underlying
∞-category is a simplicial subset of `O`. -/
theorem underlyingCategory_fst_injective (p : O ⟶ finPointedNerve.{u}) (n : ℕ) :
    Function.Injective fun c : (underlyingCategory p) _⦋n⦌ => (pullback.fst p _).app _ c :=
  fiber_fst_app_injective p _ n

/-- The underlying ∞-category of an ∞-operad is an ∞-category. -/
theorem quasicategory_underlyingCategory {p : O ⟶ finPointedNerve.{u}}
    (hp : IsInfinityOperad p) : Quasicategory (underlyingCategory p) :=
  (quasicategory_iff_of_isTerminal (pullback.snd p (const (finStarVertex 1)))
    stdSimplex.isTerminalObj₀).2
      ⟨MorphismProperty.pullback_snd (P := innerFibrations) _ _ hp.1⟩

/-- An object of `O` is a colour exactly when it lies over `⟨1⟩`. -/
theorem exists_color_iff (p : O ⟶ finPointedNerve.{u}) (x : O _⦋0⦌) :
    (∃ c : Color p, (pullback.fst p _).app _ c = x) ↔ p.app _ x = finStarVertex 1 :=
  exists_vertex_fiber_iff p _ x

/-- The colours of `O` are the objects of `O` over `⟨1⟩`, each counted once. -/
def colorEquiv (p : O ⟶ finPointedNerve.{u}) :
    Color p ≃ {x : O _⦋0⦌ // p.app _ x = finStarVertex 1} :=
  Equiv.ofBijective
    (fun c => ⟨(pullback.fst p _).app _ c, (exists_color_iff p _).1 ⟨c, rfl⟩⟩)
    ⟨fun _ _ h => underlyingCategory_fst_injective p 0 (congrArg Subtype.val h), fun x => by
      obtain ⟨c, hc⟩ := (exists_color_iff p x.1).2 x.2
      exact ⟨c, Subtype.ext hc⟩⟩

/-- The underlying ∞-category of the commutative ∞-operad is a point. -/
def underlyingCategoryCommIso : underlyingCategory (𝟙 finPointedNerve.{u}) ≅ Δ[0] :=
  fiberIsoOfMono (𝟙 finPointedNerve.{u}) (finStarVertex 1)

/-- The underlying ∞-category of the nerve of a wide subcategory of `Fin∗` is a point. This
covers the trivial ∞-operad and `E₀`. -/
def underlyingCategoryArrowsSubcomplexIso (W : MorphismProperty FinPointed)
    (hid : ∀ a, W (𝟙 a)) : underlyingCategory (arrowsSubcomplex.{u} W).ι ≅ Δ[0] :=
  fiberIsoOfMono (arrowsSubcomplex.{u} W).ι
    ⟨finStarVertex 1, arrowsSubcomplex.vertex_mem hid _⟩

/-- Over a constant map with value `⟨1⟩` everything lies over `⟨1⟩`: the fibre is the whole
source. -/
def underlyingCategoryConstIso (K : SSet.{u}) :
    underlyingCategory (const (finStarVertex 1) : K ⟶ finPointedNerve.{u}) ≅ K :=
  fiberConstIso K _

/-- The commutative ∞-operad has exactly one colour. -/
theorem card_color_comm : Nat.card (Color (𝟙 finPointedNerve.{u})) = 1 := by
  rw [Nat.card_congr ((underlyingCategoryCommIso.{u}.app (op ⦋0⦌)).toEquiv.trans
    stdSimplex.obj₀Equiv)]
  simp

/-- The nerve of a wide subcategory of `Fin∗` has exactly one colour: so do the trivial
∞-operad and `E₀`. -/
theorem card_color_arrowsSubcomplex (W : MorphismProperty FinPointed) (hid : ∀ a, W (𝟙 a)) :
    Nat.card (Color (arrowsSubcomplex.{u} W).ι) = 1 := by
  rw [Nat.card_congr (((underlyingCategoryArrowsSubcomplexIso.{u} W hid).app
    (op ⦋0⦌)).toEquiv.trans stdSimplex.obj₀Equiv)]
  simp

/-- The object `⟨2⟩` of the commutative ∞-operad is not a colour. -/
theorem not_exists_color_comm_two :
    ¬ ∃ c : Color (𝟙 finPointedNerve.{u}),
      (pullback.fst (𝟙 finPointedNerve.{u}) _).app _ c = finStarVertex 2 :=
  fun h => absurd (finStarVertex_injective ((exists_color_iff _ _).1 h)) (by decide)

/-- Colours are objects, not morphisms or components: over the constant map `Δ¹ → N(Fin∗)` at
`⟨1⟩` there are two colours, the two vertices of `Δ¹`. -/
theorem card_color_const :
    Nat.card (Color (const (finStarVertex 1) : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u})) = 2 := by
  rw [Nat.card_congr (((underlyingCategoryConstIso.{u} Δ[1]).app (op ⦋0⦌)).toEquiv.trans
    stdSimplex.obj₀Equiv)]
  simp

/-- Nothing over `⟨0⟩` is a colour: a constant map at `⟨0⟩` has no colours. -/
theorem isEmpty_color_const_zero (K : SSet.{u}) :
    IsEmpty (Color (const (finStarVertex 0) : K ⟶ finPointedNerve.{u})) :=
  ⟨fun c => absurd (finStarVertex_injective ((exists_color_iff _ _).1 ⟨c, rfl⟩)) (by decide)⟩

end Colours

end OperadBasicSanity

end
