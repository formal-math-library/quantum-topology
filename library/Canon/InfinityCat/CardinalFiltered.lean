import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular

/-!
# `κ`-filtered infinity-categories

For a regular cardinal `κ`, an infinity-category `C` is `κ`-filtered if every diagram in `C`
indexed by a simplicial set with fewer than `κ` nondegenerate simplices extends over the cone on
its indexing simplicial set.  The cone `K^▷ = K ⋆ Δ⁰` is the join of `K` with a point: a simplex
of the cone is a simplex of `K` on an initial segment of its vertices, the remaining vertices
lying at the cone point.

## Main definitions

* `InfinityCat.rightCone K`: the cone `K^▷` on a simplicial set `K`, with its inclusion
  `InfinityCat.rightCone.ι K : K ⟶ rightCone K`.
* `InfinityCat.IsCardinalFiltered κ C`: the infinity-category `C` is `κ`-filtered.
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

variable {X Y Z : SimplexCategory} (K : SSet.{u})

namespace ConeSimplex

/-- The order-preserving map of the vertices of a simplex to themselves that fixes the vertices
`0, …, i` and sends every later vertex to `i`. -/
def clamp (i : Fin (X.len + 1)) : X ⟶ X :=
  SimplexCategory.Hom.mk ⟨fun a => min a i, fun _ _ h => min_le_min_right i h⟩

/-- The last vertex that the order-preserving map `θ` sends into `0, …, i`; it is `0` if `θ`
sends no vertex there. -/
def cut (θ : Y ⟶ X) (i : Fin (X.len + 1)) : Fin (Y.len + 1) :=
  (Finset.univ.filter fun a => θ.toOrderHom a ≤ i).sup id

theorem le_cut_iff {θ : Y ⟶ X} {i : Fin (X.len + 1)} (h : θ.toOrderHom 0 ≤ i)
    {a : Fin (Y.len + 1)} : a ≤ cut θ i ↔ θ.toOrderHom a ≤ i := by
  constructor
  · intro ha
    obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun a => θ.toOrderHom a ≤ i)
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩ id
    exact (θ.toOrderHom.monotone (ha.trans (le_of_eq hbe))).trans (Finset.mem_filter.1 hb).2
  · intro ha
    exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)

theorem comp_clamp {φ : Y ⟶ X} {i : Fin (X.len + 1)} (h : ∀ a, φ.toOrderHom a ≤ i) :
    φ ≫ clamp i = φ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => min_eq_left (h a)))

theorem clamp_last : clamp (Fin.last X.len) = 𝟙 X :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => min_eq_left (Fin.le_last a)))

theorem cut_id (i : Fin (X.len + 1)) : cut (𝟙 X) i = i :=
  le_antisymm ((le_cut_iff (θ := 𝟙 X) (Fin.zero_le i)).1 le_rfl)
    ((le_cut_iff (θ := 𝟙 X) (Fin.zero_le i)).2 le_rfl)

theorem cut_last (θ : Y ⟶ X) : cut θ (Fin.last X.len) = Fin.last Y.len :=
  le_antisymm (Fin.le_last _) ((le_cut_iff (Fin.le_last _)).2 (Fin.le_last _))

theorem cut_comp (ψ : Z ⟶ Y) (θ : Y ⟶ X) {i : Fin (X.len + 1)} (h : θ.toOrderHom 0 ≤ i)
    (h' : ψ.toOrderHom 0 ≤ cut θ i) : cut (ψ ≫ θ) i = cut ψ (cut θ i) :=
  have h'' : (ψ ≫ θ).toOrderHom 0 ≤ i := (le_cut_iff h).1 h'
  le_antisymm ((le_cut_iff h').2 ((le_cut_iff h).2 ((le_cut_iff h'').1 le_rfl)))
    ((le_cut_iff h'').2 ((le_cut_iff h).1 ((le_cut_iff h').1 le_rfl)))

/-- The simplex `τ` of `K` is constant after its vertex `i`: it repeats the vertex `i` at all
later places, so that it is the degeneracy of its face with the vertices `0, …, i` that collapses
the later vertices onto `i`. -/
def IsConstantAfter (i : Fin (X.len + 1)) (τ : K.obj (op X)) : Prop :=
  K.map (clamp i).op τ = τ

theorem isConstantAfter_cut (θ : Y ⟶ X)
    (s : {s : Fin (X.len + 1) × K.obj (op X) // IsConstantAfter K s.1 s.2}) :
    IsConstantAfter K (cut θ s.1.1) (K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2) := by
  change K.map (clamp (cut θ s.1.1)).op (K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2) =
    K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2
  rw [← Functor.map_comp_apply, ← op_comp, ← Category.assoc,
    comp_clamp (φ := clamp (cut θ s.1.1)) fun a => min_le_right a (cut θ s.1.1)]

theorem isConstantAfter_last (τ : K.obj (op X)) : IsConstantAfter K (Fin.last X.len) τ := by
  change K.map (clamp (Fin.last X.len)).op τ = τ
  rw [clamp_last, op_id, Functor.map_id_apply]

end ConeSimplex

open ConeSimplex

/-- The simplices of the cone on `K` with vertices `X`.  The simplex `none` has all its vertices
at the cone point.  The simplex `some (i, τ)` has its vertices `0, …, i` in `K`, where they
span the face with these vertices of the simplex `τ` of `K`, and its later vertices at the cone
point; to record this face by a simplex with vertices `X`, the simplex `τ` is taken constant
after its vertex `i`. -/
def ConeSimplex (X : SimplexCategory) : Type u :=
  Option {s : Fin (X.len + 1) × K.obj (op X) // IsConstantAfter K s.1 s.2}

/-- The restriction of a simplex of the cone along an order-preserving map `θ` of vertices: the
vertices that `θ` sends to vertices in `K` stay in `K`, the others lie at the cone point. -/
def ConeSimplex.map (θ : Y ⟶ X) : ConeSimplex K X → ConeSimplex K Y
  | none => none
  | some s =>
    if θ.toOrderHom 0 ≤ s.1.1 then
      some ⟨(cut θ s.1.1, K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2), isConstantAfter_cut K θ s⟩
    else none

theorem ConeSimplex.map_some_of_le (θ : Y ⟶ X)
    (s : {s : Fin (X.len + 1) × K.obj (op X) // IsConstantAfter K s.1 s.2})
    (h : θ.toOrderHom 0 ≤ s.1.1) :
    ConeSimplex.map K θ (some s) = some ⟨(cut θ s.1.1,
      K.map (clamp (cut θ s.1.1) ≫ θ).op s.1.2), isConstantAfter_cut K θ s⟩ :=
  if_pos h

theorem ConeSimplex.map_some_of_not_le (θ : Y ⟶ X)
    (s : {s : Fin (X.len + 1) × K.obj (op X) // IsConstantAfter K s.1 s.2})
    (h : ¬ θ.toOrderHom 0 ≤ s.1.1) : ConeSimplex.map K θ (some s) = none :=
  if_neg h

theorem ConeSimplex.map_id (s : ConeSimplex K X) : ConeSimplex.map K (𝟙 X) s = s := by
  rcases s with _ | ⟨⟨i, τ⟩, h⟩
  · rfl
  · refine (ConeSimplex.map_some_of_le K (𝟙 X) ⟨(i, τ), h⟩ (Fin.zero_le i)).trans
      (congrArg some (Subtype.ext (Prod.ext (cut_id i) ?_)))
    change K.map (clamp (cut (𝟙 X) i) ≫ 𝟙 X).op τ = τ
    rw [cut_id, Category.comp_id]
    exact h

theorem ConeSimplex.map_comp (ψ : Z ⟶ Y) (θ : Y ⟶ X) (s : ConeSimplex K X) :
    ConeSimplex.map K (ψ ≫ θ) s = ConeSimplex.map K ψ (ConeSimplex.map K θ s) := by
  rcases s with _ | ⟨⟨i, τ⟩, h⟩
  · rfl
  · by_cases h0 : θ.toOrderHom 0 ≤ i
    · rw [ConeSimplex.map_some_of_le K θ ⟨(i, τ), h⟩ h0]
      by_cases h1 : ψ.toOrderHom 0 ≤ cut θ i
      · have h2 : (ψ ≫ θ).toOrderHom 0 ≤ i := (le_cut_iff h0).1 h1
        have h3 : (clamp (cut ψ (cut θ i)) ≫ ψ) ≫ clamp (cut θ i) ≫ θ =
            clamp (cut ψ (cut θ i)) ≫ ψ ≫ θ := by
          rw [← Category.assoc, comp_clamp (φ := clamp (cut ψ (cut θ i)) ≫ ψ) fun a =>
            (le_cut_iff h1).1 (min_le_right a (cut ψ (cut θ i))), Category.assoc]
        refine (ConeSimplex.map_some_of_le K (ψ ≫ θ) ⟨(i, τ), h⟩ h2).trans
          (Eq.trans ?_ (ConeSimplex.map_some_of_le K ψ _ h1).symm)
        refine congrArg some (Subtype.ext (Prod.ext (cut_comp ψ θ h0 h1) ?_))
        change K.map (clamp (cut (ψ ≫ θ) i) ≫ ψ ≫ θ).op τ =
          K.map (clamp (cut ψ (cut θ i)) ≫ ψ).op (K.map (clamp (cut θ i) ≫ θ).op τ)
        rw [← Functor.map_comp_apply, ← op_comp, cut_comp ψ θ h0 h1, h3]
      · have h2 : ¬ (ψ ≫ θ).toOrderHom 0 ≤ i := fun h2 => h1 ((le_cut_iff h0).2 h2)
        exact (ConeSimplex.map_some_of_not_le K (ψ ≫ θ) ⟨(i, τ), h⟩ h2).trans
          (ConeSimplex.map_some_of_not_le K ψ _ h1).symm
    · rw [ConeSimplex.map_some_of_not_le K θ ⟨(i, τ), h⟩ h0]
      exact ConeSimplex.map_some_of_not_le K (ψ ≫ θ) ⟨(i, τ), h⟩ fun h2 =>
        h0 ((θ.toOrderHom.monotone (Fin.zero_le _)).trans h2)

theorem ConeSimplex.map_some_last (θ : Y ⟶ X) (τ : K.obj (op X)) :
    ConeSimplex.map K θ (some ⟨(Fin.last X.len, τ), isConstantAfter_last K τ⟩) =
      some ⟨(Fin.last Y.len, K.map θ.op τ), isConstantAfter_last K _⟩ := by
  refine (ConeSimplex.map_some_of_le K θ ⟨(Fin.last X.len, τ), isConstantAfter_last K τ⟩
    (Fin.le_last _)).trans (congrArg some (Subtype.ext (Prod.ext (cut_last θ) ?_)))
  change K.map (clamp (cut θ (Fin.last X.len)) ≫ θ).op τ = K.map θ.op τ
  rw [cut_last, clamp_last, Category.id_comp]

/-- The cone `K^▷ = K ⋆ Δ⁰` on a simplicial set `K`, the join of `K` with a point: `K` with one
new vertex, the cone point, and with one new simplex for every simplex of `K` and every positive
number of further vertices at the cone point, placed after the vertices in `K`. -/
def rightCone : SSet.{u} where
  obj n := ConeSimplex K n.unop
  map f := ↾(ConeSimplex.map K f.unop)
  map_id n := by
    ext s
    exact ConeSimplex.map_id K s
  map_comp f g := by
    ext s
    exact ConeSimplex.map_comp K g.unop f.unop s

/-- The inclusion `K ⊆ K^▷` of a simplicial set in the cone on it. -/
def rightCone.ι : K ⟶ rightCone K where
  app n := ↾fun τ => some ⟨(Fin.last n.unop.len, τ), isConstantAfter_last K τ⟩
  naturality m n f := by
    ext τ
    exact (ConeSimplex.map_some_last K f.unop τ).symm

/-- The cone point of the cone `K^▷`, the one vertex that does not lie in `K`. -/
def rightCone.apex : (rightCone K) _⦋0⦌ :=
  none

theorem ConeSimplex.isConstantAfter_σ_last {n : ℕ} (σ : K _⦋n⦌) :
    IsConstantAfter K (X := ⦋n + 1⦌) (Fin.last n).castSucc (K.σ (Fin.last n) σ) := by
  have h : clamp (X := ⦋n + 1⦌) (Fin.last n).castSucc ≫ SimplexCategory.σ (Fin.last n) =
      SimplexCategory.σ (Fin.last n) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    change (Fin.last n).predAbove (min a (Fin.last n).castSucc) = (Fin.last n).predAbove a
    induction a using Fin.lastCases with
    | last =>
      rw [min_eq_right (Fin.castSucc_lt_last _).le, Fin.predAbove_last_castSucc,
        Fin.predAbove_right_last]
    | cast b => rw [min_eq_left (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last b))]
  change K.map _ (K.map (SimplexCategory.σ (Fin.last n)).op σ) = _
  rw [← Functor.map_comp_apply, ← op_comp, h]
  rfl

/-- The simplices of `K` span, with the cone point, simplices of the cone `K^▷` of one dimension
more: there is a family `c` such that the simplex `c σ` has `σ` as its face opposite the last
vertex and the cone point as its last vertex, and such that the simplex over the restriction of
`σ` along an order-preserving map `θ` is the restriction of `c σ` along the map `θ'` that
extends `θ` by sending the last vertex to the last vertex. -/
theorem rightCone.exists_cone :
    ∃ c : ∀ n : ℕ, K _⦋n⦌ → (rightCone K) _⦋n + 1⦌,
      (∀ (n : ℕ) (σ : K _⦋n⦌),
        (rightCone K).δ (Fin.last (n + 1)) (c n σ) = (rightCone.ι K).app _ σ) ∧
      (∀ (n : ℕ) (σ : K _⦋n⦌),
        (rightCone K).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (c n σ) =
          rightCone.apex K) ∧
      ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (θ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌),
        (∀ a, θ'.toOrderHom a.castSucc = (θ.toOrderHom a).castSucc) →
        θ'.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) →
        ∀ σ : K _⦋n⦌, c m (K.map θ.op σ) = (rightCone K).map θ'.op (c n σ) := by
  refine ⟨fun n σ => some ⟨((Fin.last n).castSucc, K.σ (Fin.last n) σ),
    isConstantAfter_σ_last K σ⟩, fun n σ => ?_, fun n σ => ?_, fun m n θ θ' hθ hl σ => ?_⟩
  · have h0 : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom 0 ≤ (Fin.last n).castSucc :=
      Fin.zero_le _
    have hc : cut (SimplexCategory.δ (Fin.last (n + 1))) (Fin.last n).castSucc = Fin.last n :=
      le_antisymm (Fin.le_last _) ((le_cut_iff h0).2 (le_of_eq (Fin.succAbove_last_apply _)))
    refine (ConeSimplex.map_some_of_le K _ ⟨((Fin.last n).castSucc, K.σ (Fin.last n) σ),
      isConstantAfter_σ_last K σ⟩ h0).trans (congrArg some (Subtype.ext (Prod.ext hc ?_)))
    change K.map (clamp (cut (SimplexCategory.δ (Fin.last (n + 1))) (Fin.last n).castSucc) ≫
      SimplexCategory.δ (Fin.last (n + 1))).op (K.map (SimplexCategory.σ (Fin.last n)).op σ) = σ
    rw [hc, clamp_last, Category.id_comp, ← Functor.map_comp_apply, ← op_comp, ← Fin.succ_last,
      SimplexCategory.δ_comp_σ_succ, op_id, Functor.map_id_apply]
  · exact ConeSimplex.map_some_of_not_le K _ ⟨((Fin.last n).castSucc, K.σ (Fin.last n) σ),
      isConstantAfter_σ_last K σ⟩ (not_le.2 (Fin.castSucc_lt_last _))
  · have h0 : θ'.toOrderHom 0 ≤ (Fin.last n).castSucc := by
      rw [← Fin.castSucc_zero, hθ]
      exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
    have hc : cut θ' (Fin.last n).castSucc = (Fin.last m).castSucc := by
      refine le_antisymm (Fin.le_castSucc_iff.2 ?_) ((le_cut_iff h0).2 ?_)
      · rw [Fin.succ_last]
        refine Fin.lt_last_iff_ne_last.2 fun h => ?_
        have h1 := (le_cut_iff h0).1 (le_refl (cut θ' (Fin.last n).castSucc))
        rw [h, hl] at h1
        exact absurd h1 (not_le.2 (Fin.castSucc_lt_last _))
      · rw [hθ]
        exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
    have h : (clamp (X := ⦋m + 1⦌) (Fin.last m).castSucc ≫ θ') ≫ SimplexCategory.σ (Fin.last n) =
        SimplexCategory.σ (Fin.last m) ≫ θ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      change (Fin.last n).predAbove (θ'.toOrderHom (min a (Fin.last m).castSucc)) =
        θ.toOrderHom ((Fin.last m).predAbove a)
      induction a using Fin.lastCases with
      | last =>
        rw [min_eq_right (Fin.castSucc_lt_last _).le, hθ, Fin.predAbove_last_castSucc,
          Fin.predAbove_right_last]
      | cast b =>
        rw [min_eq_left (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last b)), hθ,
          Fin.predAbove_last_castSucc, Fin.predAbove_last_castSucc]
    refine ((ConeSimplex.map_some_of_le K θ' ⟨((Fin.last n).castSucc, K.σ (Fin.last n) σ),
      isConstantAfter_σ_last K σ⟩ h0).trans
        (congrArg some (Subtype.ext (Prod.ext hc ?_)))).symm
    change K.map (clamp (cut θ' (Fin.last n).castSucc) ≫ θ').op
      (K.map (SimplexCategory.σ (Fin.last n)).op σ) =
        K.map (SimplexCategory.σ (Fin.last m)).op (K.map θ.op σ)
    rw [hc, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

/-- Let `κ` be a regular cardinal.  An infinity-category `C` is `κ`-filtered if, for every
`κ`-small simplicial set `K`, every map `p : K ⟶ C` extends along the inclusion of `K` in the
cone `K^▷ = K ⋆ Δ⁰` to a map `K^▷ ⟶ C`.  Here `K` is `κ`-small if it has fewer than `κ`
nondegenerate simplices.

See more: bgt-universal-k-theory p.31
See more: bgt-universal-k-theory p.32
Convention: a simplicial set is κ-small when it has fewer than κ nondegenerate simplices. The cone K^▷ = K ⋆ Δ⁰ is written out: a simplex of it is a simplex of K on an initial segment of the vertices, stored as the simplex of K constant after it, the later vertices being the cone point. -/
def IsCardinalFiltered (κ : Cardinal.{w}) [Fact κ.IsRegular] (C : SSet.{u}) [C.Quasicategory] :
    Prop :=
  ∀ (K : SSet.{u}) (p : K ⟶ C), HasCardinalLT K.N κ →
    ∃ q : rightCone K ⟶ C, rightCone.ι K ≫ q = p

end InfinityCat
