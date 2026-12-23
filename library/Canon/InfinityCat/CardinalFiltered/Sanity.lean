import Canon.InfinityCat.CardinalFiltered
import Canon.Lemmas.InfinityCat.CardinalFiltered
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.ParallelArrows
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.CategoryTheory.SingleObj
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Tests for `κ`-filtered infinity-categories

An infinity-category `C` is `κ`-filtered exactly when every diagram in `C` with fewer than `κ`
nondegenerate simplices has a cone: a vertex `z` with a natural family of simplices of `C` over
the simplices of the diagram that end at `z`.  In particular every family of fewer than `κ`
vertices has a common target.

The nerve of a preorder is `κ`-filtered exactly when every set of fewer than `κ` elements has an
upper bound.  So the nerve of `ℕ` is `ℵ₀`-filtered and not `ℵ₁`-filtered, and the notion agrees
on preorders with Mathlib's `κ`-filtered categories and with the `κ`-filtered quasicategories
`SSet.IsCardinalFiltered` that are defined by simplicial sets of cocones.

A common target for every small family of vertices is not enough.  In a category whose nerve is
`ℵ₀`-filtered every pair of parallel arrows is coequalised by some arrow.  So the category with
two parallel arrows is not `ℵ₀`-filtered, and a group, seen as a category with one object, is
`ℵ₀`-filtered exactly when it is trivial.
-/

namespace InfinityCat

universe w v u

open CategoryTheory Simplicial Opposite Cardinal DiscreteDiagram

attribute [local instance] fact_isRegular_aleph0

/-- The cardinal `ℵ₁` is regular. -/
theorem fact_isRegular_aleph_one : Fact (ℵ₁ : Cardinal.{w}).IsRegular :=
  ⟨isRegular_aleph_one⟩

attribute [local instance] fact_isRegular_aleph_one

/-! ### The cone -/

/-- The inclusion of `K` in the cone is injective on simplices. -/
theorem rightCone.ι_app_injective (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((rightCone.ι K).app n) := fun τ _ h =>
  congrArg (fun s : ConeSimplex K n.unop => (s.elim τ fun t => t.1.2)) h

/-- The cone point is not a vertex of `K`. -/
theorem rightCone.ι_app_ne_apex (K : SSet.{u}) (v : K _⦋0⦌) :
    (rightCone.ι K).app _ v ≠ rightCone.apex K :=
  Option.some_ne_none _

/-- The vertices of the cone are the vertices of `K` and the cone point. -/
theorem rightCone.eq_apex_or_exists_ι (K : SSet.{u}) (x : (rightCone K) _⦋0⦌) :
    x = rightCone.apex K ∨ ∃ v : K _⦋0⦌, x = (rightCone.ι K).app _ v := by
  rcases x with _ | ⟨⟨i, τ⟩, h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨τ, congrArg some (Subtype.ext
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl))⟩

/-- Where `K` has no simplex, the cone has one simplex only: the cone on the empty simplicial set
is a point. -/
theorem rightCone.eq_none_of_isEmpty (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) [IsEmpty (K.obj n)]
    (x : (rightCone K).obj n) : x = none := by
  rcases x with _ | ⟨⟨i, τ⟩, h⟩
  · rfl
  · exact (IsEmpty.false τ).elim

/-- An edge of the cone from the vertex `v` of `K` to the cone point is the simplex that repeats
`v`, with its vertex `0` in `K` and its vertex `1` at the cone point. -/
theorem rightCone.edge_apex_eq (K : SSet.{u}) (v : K _⦋0⦌) (e : (rightCone K) _⦋1⦌)
    (he1 : (rightCone K).δ 1 e = (rightCone.ι K).app _ v)
    (he0 : (rightCone K).δ 0 e = rightCone.apex K) :
    e = some ⟨((Fin.last 0).castSucc, K.σ (Fin.last 0) v),
      ConeSimplex.isConstantAfter_σ_last K v⟩ := by
  rcases e with _ | ⟨⟨i, τ⟩, h⟩
  · exact (Option.some_ne_none _ he1.symm).elim
  · induction i using Fin.lastCases with
    | last =>
      exact (Option.some_ne_none _ ((ConeSimplex.map_some_of_le K (SimplexCategory.δ 0)
        ⟨(Fin.last 1, τ), h⟩ (Fin.le_last _)).symm.trans he0)).elim
    | cast j =>
      obtain rfl : j = Fin.last 0 := Subsingleton.elim _ _
      have h0 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 ≤ (Fin.last 0).castSucc := le_refl _
      have hv := congrArg (fun s : ConeSimplex K ⦋0⦌ => s.elim v fun t => t.1.2)
        ((ConeSimplex.map_some_of_le K (SimplexCategory.δ 1)
          ⟨((Fin.last 0).castSucc, τ), h⟩ h0).symm.trans he1)
      have hc : ConeSimplex.clamp (X := ⦋0⦌)
          (ConeSimplex.cut (SimplexCategory.δ (1 : Fin 2)) (Fin.last 0).castSucc) ≫
            SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ 1 :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a =>
          congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom (Subsingleton.elim (α := Fin 1) _ a)))
      have hτ : K.δ 1 τ = v := by
        change K.map (ConeSimplex.clamp
          (ConeSimplex.cut (SimplexCategory.δ (1 : Fin 2)) (Fin.last 0).castSucc) ≫
            SimplexCategory.δ (1 : Fin 2)).op τ = v at hv
        rwa [hc] at hv
      have hk : ConeSimplex.clamp (X := ⦋1⦌) (Fin.last 0).castSucc =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
        fin_cases a <;> rfl
      have hσ : τ = K.σ (Fin.last 0) v := by
        have h' : K.map (ConeSimplex.clamp (X := ⦋1⦌) (Fin.last 0).castSucc).op τ = τ := h
        rw [hk, op_comp, Functor.map_comp_apply] at h'
        rw [← hτ]
        exact h'.symm
      exact congrArg some (Subtype.ext (Prod.ext rfl hσ))

/-- Every vertex `v` of `K` is joined to the cone point by exactly one edge of the cone. -/
theorem rightCone.existsUnique_edge_apex (K : SSet.{u}) (v : K _⦋0⦌) :
    ∃! e : (rightCone K) _⦋1⦌, (rightCone K).δ 1 e = (rightCone.ι K).app _ v ∧
      (rightCone K).δ 0 e = rightCone.apex K := by
  obtain ⟨c, h1, h2, -⟩ := rightCone.exists_cone K
  have hc0 : (rightCone K).δ 0 (c 0 v) = rightCone.apex K :=
    (δ_zero_eq_map_const (c 0 v)).trans (h2 0 v)
  refine ⟨c 0 v, ⟨h1 0 v, hc0⟩, ?_⟩
  rintro e ⟨he1, he0⟩
  exact (rightCone.edge_apex_eq K v e he1 he0).trans
    (rightCone.edge_apex_eq K v (c 0 v) (h1 0 v) hc0).symm

/-! ### Cones in a filtered infinity-category -/

/-- An infinity-category `C` is `κ`-filtered exactly when every diagram `p : K ⟶ C` with fewer
than `κ` nondegenerate simplices has a cone in `C`: a vertex `z` and, over every simplex `σ` of
`K`, a simplex `l σ` of `C` of one dimension more with `p σ` as its face opposite the last vertex
and `z` as its last vertex, such that the simplex over the restriction of `σ` along an
order-preserving map `θ` is the restriction of `l σ` along the map `θ'` that extends `θ` by
sending the last vertex to the last vertex. -/
theorem isCardinalFiltered_iff_exists_cone {κ : Cardinal.{w}} [Fact κ.IsRegular] {C : SSet.{u}}
    [C.Quasicategory] :
    IsCardinalFiltered κ C ↔ ∀ (K : SSet.{u}) (p : K ⟶ C), HasCardinalLT K.N κ →
      ∃ (z : C _⦋0⦌) (l : ∀ n : ℕ, K _⦋n⦌ → C _⦋n + 1⦌),
        (∀ (n : ℕ) (σ : K _⦋n⦌), C.δ (Fin.last (n + 1)) (l n σ) = p.app _ σ) ∧
        (∀ (n : ℕ) (σ : K _⦋n⦌),
          C.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (l n σ) = z) ∧
        ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (θ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌),
          (∀ a, θ'.toOrderHom a.castSucc = (θ.toOrderHom a).castSucc) →
          θ'.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) →
          ∀ σ : K _⦋n⦌, l m (K.map θ.op σ) = C.map θ'.op (l n σ) :=
  ⟨fun h K p hK => (exists_extension_iff_exists_cone p).1 (h K p hK),
    fun h K p hK => (exists_extension_iff_exists_cone p).2 (h K p hK)⟩

/-- In a `κ`-filtered infinity-category, every family of fewer than `κ` vertices has a common
target: a vertex `z` with an edge from every vertex of the family to `z`. -/
theorem IsCardinalFiltered.exists_edge {κ : Cardinal.{w}} [Fact κ.IsRegular] {C : SSet.{u}}
    [C.Quasicategory] (h : IsCardinalFiltered κ C) {S : Type u} (hS : HasCardinalLT S κ)
    (x : S → C _⦋0⦌) : ∃ z : C _⦋0⦌, ∀ s, ∃ e : C _⦋1⦌, C.δ 1 e = x s ∧ C.δ 0 e = z := by
  obtain ⟨z, l, h1, h2, -⟩ := isCardinalFiltered_iff_exists_cone.1 h (sset S) (hom x)
    (hasCardinalLT_N hS)
  exact ⟨z, fun s => ⟨l 0 s, (h1 0 s).trans (hom_app_zero x s),
    (δ_zero_eq_map_const (l 0 s)).trans (h2 0 s)⟩⟩

/-- A `κ`-filtered infinity-category is not empty. -/
theorem IsCardinalFiltered.nonempty {κ : Cardinal.{w}} [hκ : Fact κ.IsRegular] {C : SSet.{u}}
    [C.Quasicategory] (h : IsCardinalFiltered κ C) : Nonempty (C _⦋0⦌) := by
  obtain ⟨z, -⟩ := h.exists_edge (S := PEmpty)
    (hasCardinalLT_of_finite PEmpty κ hκ.out.aleph0_le) PEmpty.elim
  exact ⟨z⟩

/-- A `κ`-filtered infinity-category is `κ'`-filtered for every regular cardinal `κ' ≤ κ`. -/
theorem IsCardinalFiltered.of_le {κ κ' : Cardinal.{w}} [Fact κ.IsRegular] [Fact κ'.IsRegular]
    (hκ : κ' ≤ κ) {C : SSet.{u}} [C.Quasicategory] (h : IsCardinalFiltered κ C) :
    IsCardinalFiltered κ' C :=
  fun K p hK => h K p (hK.of_le hκ)

/-! ### Nerves of preorders -/

/-- The nerve of a preorder is `κ`-filtered exactly when every set of fewer than `κ` elements
has an upper bound. -/
theorem isCardinalFiltered_nerve_iff {P : Type u} [Preorder P] (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    IsCardinalFiltered κ (nerve P) ↔ ∀ S : Set P, HasCardinalLT S κ → BddAbove S := by
  constructor
  · intro h S hS
    obtain ⟨z, hz⟩ := h.exists_edge hS fun s : S => ComposableArrows.mk₀ s.1
    refine ⟨z.obj 0, fun s hs => ?_⟩
    obtain ⟨e, h1, h2⟩ := hz ⟨s, hs⟩
    have he := le_of_nerve_edge e
    rwa [h1, h2] at he
  · intro h K p hK
    obtain ⟨a, ha⟩ := h (Set.range fun v : K _⦋0⦌ => (p.app _ v).obj 0)
      ((hasCardinalLT_vertices hK).of_surjective _ Set.rangeFactorization_surjective)
    exact ⟨coneExtension p a fun v => ha ⟨v, rfl⟩, ι_coneExtension p a _⟩

/-- The nerve of a preorder is `ℵ₀`-filtered exactly when the preorder is nonempty and
directed. -/
theorem isCardinalFiltered_aleph0_nerve_iff {P : Type u} [Preorder P] :
    IsCardinalFiltered.{w} ℵ₀ (nerve P) ↔ Nonempty P ∧ IsDirected P (· ≤ ·) := by
  rw [isCardinalFiltered_nerve_iff]
  constructor
  · intro h
    refine ⟨?_, ⟨fun a b => ?_⟩⟩
    · obtain ⟨a, -⟩ := h ∅ ((hasCardinalLT_aleph0_iff _).2 inferInstance)
      exact ⟨a⟩
    · obtain ⟨c, hc⟩ := h {a, b} ((hasCardinalLT_aleph0_iff _).2
        ((Set.finite_singleton b).insert a).to_subtype)
      exact ⟨c, hc (Set.mem_insert a _), hc (Set.mem_insert_of_mem a rfl)⟩
  · rintro ⟨_, _⟩ S hS
    exact Set.Finite.bddAbove (Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff _).1 hS))

/-- The nerve of a preorder is a `κ`-filtered infinity-category exactly when the preorder is a
`κ`-filtered category. -/
theorem isCardinalFiltered_nerve_iff_categoryTheory {P : Type u} [Preorder P]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    InfinityCat.IsCardinalFiltered κ (nerve P) ↔ CategoryTheory.IsCardinalFiltered P κ := by
  rw [isCardinalFiltered_nerve_iff]
  constructor
  · intro h
    refine isCardinalFiltered_preorder P κ fun K s hK => ?_
    obtain ⟨j, hj⟩ := h (Set.range s) (((hasCardinalLT_iff_cardinal_mk_lt K κ).2 hK).of_surjective
      _ Set.rangeFactorization_surjective)
    exact ⟨j, fun k => hj ⟨k, rfl⟩⟩
  · intro h S hS
    exact ⟨IsCardinalFiltered.max (fun s : S => s.1) hS, fun s hs =>
      leOfHom (IsCardinalFiltered.toMax (fun s : S => s.1) hS ⟨s, hs⟩)⟩

/-- On nerves of preorders the notion agrees with `SSet.IsCardinalFiltered`, which asks for a
vertex of the simplicial set of cocones of every diagram with fewer than `κ` nondegenerate
simplices instead of an extension over the cone. -/
theorem isCardinalFiltered_nerve_iff_sset {P : Type u} [Preorder P] (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    InfinityCat.IsCardinalFiltered κ (nerve P) ↔ SSet.IsCardinalFiltered κ (nerve P) :=
  (isCardinalFiltered_nerve_iff κ).trans (SSet.isCardinalFiltered_nerve_iff_bddAbove κ).symm

/-! ### Examples -/

/-- The nerve of `ℕ` is `ℵ₀`-filtered. -/
theorem isCardinalFiltered_aleph0_nerve_nat : IsCardinalFiltered.{w} ℵ₀ (nerve ℕ) :=
  isCardinalFiltered_aleph0_nerve_iff.2 ⟨inferInstance, inferInstance⟩

/-- The nerve of `ℕ` is not `ℵ₁`-filtered: the countable set of all natural numbers has no upper
bound. -/
theorem not_isCardinalFiltered_aleph1_nerve_nat : ¬ IsCardinalFiltered.{w} ℵ₁ (nerve ℕ) :=
  fun h => not_bddAbove_univ ((isCardinalFiltered_nerve_iff ℵ₁).1 h Set.univ (by
    simp [HasCardinalLT]))

/-- The nerve of a preorder with a greatest element is `κ`-filtered for every `κ`. -/
theorem isCardinalFiltered_nerve_of_orderTop {P : Type u} [Preorder P] [OrderTop P]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : IsCardinalFiltered κ (nerve P) :=
  (isCardinalFiltered_nerve_iff κ).2 fun S _ => OrderTop.bddAbove S

/-- The nerve of the well-ordered set of the ordinals below a regular cardinal `κ` is
`κ`-filtered. -/
theorem isCardinalFiltered_nerve_ord_toType (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalFiltered κ (nerve κ.ord.ToType) :=
  (isCardinalFiltered_nerve_iff_categoryTheory κ).2 inferInstance

/-- Two points without an edge between them do not form an `ℵ₀`-filtered infinity-category. -/
theorem not_isCardinalFiltered_aleph0_nerve_sum :
    ¬ IsCardinalFiltered.{w} ℵ₀ (nerve (Unit ⊕ Unit)) := fun h => by
  obtain ⟨c, hc⟩ := (isCardinalFiltered_aleph0_nerve_iff.1 h).2.directed (Sum.inl ()) (Sum.inr ())
  rcases c with c | c
  · exact Sum.not_inr_le_inl hc.2
  · exact Sum.not_inl_le_inr hc.1

/-- The empty infinity-category is not `ℵ₀`-filtered. -/
theorem not_isCardinalFiltered_aleph0_nerve_pempty :
    ¬ IsCardinalFiltered.{w} ℵ₀ (nerve PEmpty.{u + 1}) := fun h => by
  obtain ⟨x⟩ := h.nonempty
  exact PEmpty.elim (x.obj 0)

/-! ### Nerves of categories with parallel arrows -/

/-- In a category whose nerve is `ℵ₀`-filtered, every pair of parallel arrows `f` and `g` is
coequalised by some arrow `k`: `f ≫ k = g ≫ k`. -/
theorem IsCardinalFiltered.exists_comp_eq_comp {C : Type u} [Category.{v} C]
    (h : IsCardinalFiltered.{w} ℵ₀ (nerve C)) {X Y : C} (f g : X ⟶ Y) :
    ∃ (Z : C) (k : Y ⟶ Z), f ≫ k = g ≫ k := by
  obtain ⟨K, hK, p, e₁, e₂, hs, ht, h₁, h₂⟩ := exists_finite_parallel_edges f g
  obtain ⟨z, l, h1, -, h3⟩ := isCardinalFiltered_iff_exists_cone.1 h K p
    ((hasCardinalLT_aleph0_iff _).2 hK.finite)
  have hd1 : ∀ e : K _⦋1⦌, (nerve C).δ 1 (l 1 e) = l 0 (K.δ 1 e) := fun e =>
    (h3 0 1 (SimplexCategory.δ 1) (SimplexCategory.δ 1) (by decide) (by decide) e).symm
  have hd0 : ∀ e : K _⦋1⦌, (nerve C).δ 0 (l 1 e) = l 0 (K.δ 0 e) := fun e =>
    (h3 0 1 (SimplexCategory.δ 0) (SimplexCategory.δ 0) (by decide) (by decide) e).symm
  exact exists_comp_eq_comp_of_nerve_faces f g (l 1 e₁) (l 1 e₂) ((h1 1 e₁).trans h₁)
    ((h1 1 e₂).trans h₂) ((hd0 e₁).trans ((congrArg (l 0) ht).trans (hd0 e₂).symm))
    ((hd1 e₁).trans ((congrArg (l 0) hs).trans (hd1 e₂).symm))

/-- The category with two objects and two parallel arrows between them is not `ℵ₀`-filtered: its
two objects have a common target, but no arrow coequalises the two parallel arrows. -/
theorem not_isCardinalFiltered_aleph0_nerve_walkingParallelPair :
    ¬ IsCardinalFiltered.{w} ℵ₀ (nerve Limits.WalkingParallelPair) := fun h => by
  obtain ⟨Z, k, hk⟩ := h.exists_comp_eq_comp (X := Limits.WalkingParallelPair.zero)
    (Y := Limits.WalkingParallelPair.one) Limits.WalkingParallelPairHom.left
    Limits.WalkingParallelPairHom.right
  cases k
  have hk' : Limits.WalkingParallelPairHom.left = Limits.WalkingParallelPairHom.right := hk
  cases hk'

/-- The nerve of a group, seen as a category with one object, is `ℵ₀`-filtered only if the
group is trivial. -/
theorem subsingleton_of_isCardinalFiltered_aleph0_nerve_singleObj (G : Type u) [Group G]
    (h : IsCardinalFiltered.{w} ℵ₀ (nerve (SingleObj G))) : Subsingleton G := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨Z, k, hk⟩ := h.exists_comp_eq_comp (X := SingleObj.star G) (Y := SingleObj.star G) a b
  exact mul_left_cancel (a := k) hk

/-- The nerve of a monoid with one element, seen as a category with one object, is `κ`-filtered
for every `κ`. -/
theorem isCardinalFiltered_nerve_singleObj_of_subsingleton (M : Type u) [Monoid M]
    [Subsingleton M] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalFiltered κ (nerve (SingleObj M)) := fun K p _ => by
  have hs : ∀ (m : ℕ) (F G : ComposableArrows (SingleObj M) m), F = G := fun m F G =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim (α := M) _ _
  refine ⟨SSet.const (ComposableArrows.mk₀ (SingleObj.star M)), ?_⟩
  ext n x : 4
  exact hs _ _ _

/-- The nerve of a group, seen as a category with one object, is `ℵ₀`-filtered exactly when the
group is trivial. -/
theorem isCardinalFiltered_aleph0_nerve_singleObj_iff (G : Type u) [Group G] :
    IsCardinalFiltered.{w} ℵ₀ (nerve (SingleObj G)) ↔ Subsingleton G :=
  ⟨subsingleton_of_isCardinalFiltered_aleph0_nerve_singleObj G, fun _ =>
    isCardinalFiltered_nerve_singleObj_of_subsingleton G ℵ₀⟩

end InfinityCat
