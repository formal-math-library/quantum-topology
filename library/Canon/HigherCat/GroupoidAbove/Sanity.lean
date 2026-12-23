import Canon.HigherCat.GroupoidAbove
import Canon.HigherCat.InvertibleTheory.Sanity
import Canon.HigherCat.Truncation
import Canon.HigherCat.UnderlyingGroupoid
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests for the groupoid above the `k`-morphisms

* The inclusion: it is a monomorphism, and a simplex is kept exactly when its vertices are.
  Above `k` only invertible morphisms are kept.  The universal property: a map factors through
  the groupoid above the `k`-morphisms exactly when it sends the `j`-morphisms to invertible
  ones for `k < j ≤ n`, and then in one way only.  The groupoid above the `k`-morphisms is
  everything exactly when all `j`-morphisms with `k < j ≤ n` are invertible; this holds for
  `k ≥ n`, and the groupoids above the morphisms of growing dimension grow.
* What is kept: the objects, the `j`-morphisms with `j ≤ k`, and every simplex of the levels
  `(m_1, …, m_k, 0, …, 0)`, so that the `k`-truncation is that of `X`.  The underlying
  `∞`-groupoid and, with one more direction, the truncation extended by a constant direction lie
  in it.  Nothing is discarded from an `∞`-groupoid, nor above `n` when a direction of identities
  is added.
* One direction: the 1-morphisms of the groupoid above the objects form the space of invertible
  arrows of a simplicial space.
* Just above `k`: a `(k + 1)`-morphism is kept exactly when it is invertible.  With two
  directions the groupoid above the 1-morphisms keeps every object, every 1-morphism and exactly
  the invertible 2-morphisms; in the 2-category with one object of a preordered monoid the
  2-morphism of `x ≤ y` is kept exactly when `y ≤ x`, and for the natural numbers the 2-morphism
  from `1` to `2` is discarded.
* Orders: in the nerve of a preorder the morphism `p ≤ q` is kept above the objects exactly
  when `q ≤ p`, and every morphism is kept above the 1-morphisms; the groupoid above the objects
  is everything exactly when the preorder is symmetric.  For a partial order the groupoid above
  the objects is the underlying `∞`-groupoid, the constant space at the objects, and is again a
  complete Segal space.  The natural numbers with their order
  are a category, a complete Segal space, in which the morphism `0 ≤ 1` is discarded; regarded as
  a 2-category with identity 2-morphisms they are a complete 2-fold Segal space, equal to the
  groupoid above its 1-morphisms and not to the groupoid above its objects.
-/

namespace HigherCat

namespace GroupoidAboveSanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace InvertibleTheorySanity

universe u

variable {n : ℕ}

/-! ### The inclusion, and what is kept -/

section General

variable (k : ℕ) (X : NUpleSimplicialSpace.{u} n)

/-- The point cut out of a vertex by the identities is the vertex itself. -/
theorem part_id (i : Fin n → SimplexCategory) (s : (X.obj (op i)) _⦋0⦌) :
    groupoidAbove.part X (𝟙 i) (𝟙 ⦋0⦌) s = s := by
  unfold groupoidAbove.part
  rw [op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The point cut out of a simplex by the identity of its multi-index and a vertex is
that vertex. -/
theorem part_id_left {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (v : ⦋0⦌ ⟶ Δ.unop) (s : (X.obj m).obj Δ) :
    groupoidAbove.part X (𝟙 m.unop) v s = (X.obj m).map v.op s := by
  unfold groupoidAbove.part
  rw [op_id]
  exact congrArg (fun α => α.app (op ⦋0⦌) ((X.obj m).map v.op s)) (X.map_id m)

/-- A map `F` of n-uple simplicial spaces commutes with cutting points out of
simplices. -/
theorem part_app {B : NUpleSimplicialSpace.{u} n} (F : B ⟶ X)
    {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ} {i : Fin n → SimplexCategory}
    (g : i ⟶ m.unop) (v : ⦋0⦌ ⟶ Δ.unop) (s : (B.obj m).obj Δ) :
    groupoidAbove.part X g v ((F.app m).app Δ s) =
      (F.app (op i)).app (op ⦋0⦌) (groupoidAbove.part B g v s) := by
  unfold groupoidAbove.part
  have h1 : (X.obj m).map v.op ((F.app m).app Δ s) =
      (F.app m).app (op ⦋0⦌) ((B.obj m).map v.op s) :=
    (NatTrans.naturality_apply (F.app m) v.op s).symm
  have h2 : ∀ t : (B.obj m) _⦋0⦌,
      (X.map g.op).app (op ⦋0⦌) ((F.app m).app (op ⦋0⦌) t) =
        (F.app (op i)).app (op ⦋0⦌) ((B.map g.op).app (op ⦋0⦌) t) := fun t =>
    (congrArg (fun α => α.app (op ⦋0⦌) t) (F.naturality g.op)).symm
  rw [h1, h2]

/-- The inclusion is injective on the simplices of every level. -/
theorem inclusion_app_app_injective (m : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective (((groupoidAbove.inclusion k X).app m).app Δ) :=
  fun _ _ h => Subtype.ext h

/-- The inclusion of the groupoid above the `k`-morphisms is a monomorphism. -/
theorem mono_inclusion : Mono (groupoidAbove.inclusion k X) := by
  refine ⟨fun {Z} G G' h => ?_⟩
  ext m Δ s
  exact inclusion_app_app_injective k X m Δ (congrArg (fun α => (α.app m).app Δ s) h)

/-- A simplex is in the image of the inclusion exactly when it is a kept simplex. -/
theorem mem_range_inclusion_iff (m : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (s : (X.obj m).obj Δ) :
    s ∈ Set.range (((groupoidAbove.inclusion k X).app m).app Δ) ↔
      s ∈ (groupoidAbove.level k X m).obj Δ :=
  ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩

/-- At each level the groupoid above the `k`-morphisms is a full simplicial subset: a simplex of
a level of `X` is kept exactly when each of its vertices is kept. -/
theorem mem_range_inclusion_iff_forall_vertex (m : (Fin n → SimplexCategory)ᵒᵖ)
    {Δ : SimplexCategory} (s : (X.obj m).obj (op Δ)) :
    s ∈ Set.range (((groupoidAbove.inclusion k X).app m).app (op Δ)) ↔
      ∀ v : ⦋0⦌ ⟶ Δ, (X.obj m).map v.op s ∈
        Set.range (((groupoidAbove.inclusion k X).app m).app (op ⦋0⦌)) := by
  simp only [mem_range_inclusion_iff]
  constructor
  · intro h v
    exact (groupoidAbove.level k X m).map v.op h
  · intro h v j hkj hjn g
    have := h v (𝟙 ⦋0⦌) j hkj hjn g
    rwa [groupoidAbove.part_map, Category.id_comp] at this

/-- The inclusion sends the `j`-morphisms of the groupoid above the `k`-morphisms, for
`k < j ≤ n`, to invertible `j`-morphisms: above `k` only invertible morphisms are kept. -/
theorem isInvertible_cellLineMap_inclusion (j : ℕ) (hkj : k < j) (hjn : j ≤ n)
    (f : (((groupoidAbove k X).cellLine j) _⦋1⦌) _⦋0⦌) :
    IsInvertible (X.cellLine j)
      (((cellLineMap j (groupoidAbove.inclusion k X)).app (op ⦋1⦌)).app (op ⦋0⦌) f) :=
  (congrArg (IsInvertible (X.cellLine j))
    (part_id X ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) f.1)).mp
      (f.2 (𝟙 ⦋0⦌) j hkj hjn (𝟙 _))

/-- A map that sends the `j`-morphisms to invertible `j`-morphisms for `k < j ≤ n`
takes its values among the kept simplices. -/
theorem range_app_le_level {B : NUpleSimplicialSpace.{u} n} (F : B ⟶ X)
    (h : ∀ j : ℕ, k < j → j ≤ n → ∀ f : ((B.cellLine j) _⦋1⦌) _⦋0⦌,
      IsInvertible (X.cellLine j) (((cellLineMap j F).app (op ⦋1⦌)).app (op ⦋0⦌) f))
    (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range (F.app m) ≤ groupoidAbove.level k X m := by
  rintro Δ _ ⟨s, rfl⟩ v j hkj hjn g
  rw [part_app]
  exact h j hkj hjn _

/-- The factorization through the groupoid above the `k`-morphisms of a map that sends
the `j`-morphisms to invertible `j`-morphisms for `k < j ≤ n`. -/
def factor {B : NUpleSimplicialSpace.{u} n} (F : B ⟶ X)
    (h : ∀ j : ℕ, k < j → j ≤ n → ∀ f : ((B.cellLine j) _⦋1⦌) _⦋0⦌,
      IsInvertible (X.cellLine j) (((cellLineMap j F).app (op ⦋1⦌)).app (op ⦋0⦌) f)) :
    B ⟶ groupoidAbove k X where
  app m := SSet.Subcomplex.lift (F.app m) (range_app_le_level k X F h m)
  naturality m m' f := by
    ext Δ s
    apply Subtype.ext
    exact congrArg (fun α => α.app Δ s) (F.naturality f)

/-- The factorization composed with the inclusion is the map. -/
theorem factor_inclusion {B : NUpleSimplicialSpace.{u} n} (F : B ⟶ X)
    (h : ∀ j : ℕ, k < j → j ≤ n → ∀ f : ((B.cellLine j) _⦋1⦌) _⦋0⦌,
      IsInvertible (X.cellLine j) (((cellLineMap j F).app (op ⦋1⦌)).app (op ⦋0⦌) f)) :
    factor k X F h ≫ groupoidAbove.inclusion k X = F :=
  rfl

/-- **The universal property.**  A map `F` from `B` to `X`, a strict functor, factors through
the inclusion of the groupoid above the `k`-morphisms exactly when its values at the
`j`-morphisms of `B` are invertible `j`-morphisms of `X` for all `j` with `k < j ≤ n`.  The
factorization is then unique. -/
theorem existsUnique_comp_inclusion_eq_iff {B : NUpleSimplicialSpace.{u} n} (F : B ⟶ X) :
    (∃! G : B ⟶ groupoidAbove k X, G ≫ groupoidAbove.inclusion k X = F) ↔
      ∀ j : ℕ, k < j → j ≤ n → ∀ f : ((B.cellLine j) _⦋1⦌) _⦋0⦌,
        IsInvertible (X.cellLine j) (((cellLineMap j F).app (op ⦋1⦌)).app (op ⦋0⦌) f) := by
  constructor
  · rintro ⟨G, rfl, -⟩ j hkj hjn f
    exact isInvertible_cellLineMap_inclusion k X j hkj hjn
      (((cellLineMap j G).app (op ⦋1⦌)).app (op ⦋0⦌) f)
  · intro h
    have := mono_inclusion k X
    exact ⟨factor k X F h, factor_inclusion k X F h, fun G' hG' =>
      (cancel_mono (groupoidAbove.inclusion k X)).1 (hG'.trans (factor_inclusion k X F h).symm)⟩

/-- The groupoid above the `k`-morphisms is all of `X` exactly when every `j`-morphism of `X`
is invertible for all `j` with `k < j ≤ n`. -/
theorem isIso_inclusion_iff :
    IsIso (groupoidAbove.inclusion k X) ↔
      ∀ j : ℕ, k < j → j ≤ n → ∀ e : ((X.cellLine j) _⦋1⦌) _⦋0⦌, IsInvertible (X.cellLine j) e := by
  have hid : (∀ j : ℕ, k < j → j ≤ n → ∀ e : ((X.cellLine j) _⦋1⦌) _⦋0⦌,
      IsInvertible (X.cellLine j) e) ↔
      ∀ j : ℕ, k < j → j ≤ n → ∀ f : ((X.cellLine j) _⦋1⦌) _⦋0⦌,
        IsInvertible (X.cellLine j) (((cellLineMap j (𝟙 X)).app (op ⦋1⦌)).app (op ⦋0⦌) f) :=
    Iff.rfl
  rw [hid, ← existsUnique_comp_inclusion_eq_iff]
  constructor
  · intro h
    have := mono_inclusion k X
    exact ⟨inv (groupoidAbove.inclusion k X), IsIso.inv_hom_id _, fun G hG =>
      (cancel_mono (groupoidAbove.inclusion k X)).1 (hG.trans (IsIso.inv_hom_id _).symm)⟩
  · rintro ⟨G, hG, -⟩
    have := mono_inclusion k X
    have : IsSplitEpi (groupoidAbove.inclusion k X) := ⟨⟨⟨G, hG⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _

/-- For `k ≥ n` nothing is discarded: the groupoid above the `k`-morphisms is all of `X`. -/
theorem isIso_inclusion_of_le (h : n ≤ k) : IsIso (groupoidAbove.inclusion k X) :=
  (isIso_inclusion_iff k X).2 fun _ hkj hjn => absurd (h.trans_lt hkj) (not_lt.mpr hjn)

/-- The groupoids above the morphisms of growing dimension grow: for `k ≤ k'` the inclusion of
the groupoid above the `k`-morphisms factors, in one way only, through the groupoid above the
`k'`-morphisms. -/
theorem existsUnique_comp_inclusion_eq_inclusion {k k' : ℕ} (h : k ≤ k') :
    ∃! G : groupoidAbove k X ⟶ groupoidAbove k' X,
      G ≫ groupoidAbove.inclusion k' X = groupoidAbove.inclusion k X :=
  (existsUnique_comp_inclusion_eq_iff k' X _).2 fun j hkj hjn f =>
    isInvertible_cellLineMap_inclusion k X j (h.trans_lt hkj) hjn f

end General

/-! ### What is kept: the objects and the morphisms up to dimension `k` -/

/-- Sending the `j`-th entry `1` of the multi-index `(1, …, 1, 0, …, 0)` with `j`
entries `1` to `0` and back is the identity at every other place. -/
theorem cellIndexFunctor_map_sigma_delta_apply (j : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 ≠ j) :
    (cellIndexFunctor j n).map
        ((SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) i = 𝟙 _ := by
  have key : ∀ F : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
      ((∃ c, F = (Functor.const _).obj c) ∨ F = CategoryTheory.Prod.snd _ _) →
        F.map ((SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) = 𝟙 _ := by
    rintro F (⟨c, rfl⟩ | rfl) <;> rfl
  refine key _ ?_
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨_, rfl⟩

/-- A morphism of multi-indices from `(1, …, 1, 0, …, 0)` with `j` entries `1` to a
multi-index whose `j`-th entry is `0` does not change when the `j`-th entry `1` is first sent to
`0` and back. -/
theorem map_sigma_delta_comp (j : ℕ) {m : Fin n → SimplexCategory}
    (hm : ∀ i : Fin n, (i : ℕ) + 1 = j → m i = ⦋0⦌)
    (g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ m) :
    (cellIndexFunctor j n).map
        ((SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) ≫ g = g := by
  have term : ∀ (t : SimplexCategory), t = ⦋0⦌ → ∀ {s : SimplexCategory} (a b : s ⟶ t), a = b := by
    rintro t rfl s a b
    exact SimplexCategory.isTerminalZero.hom_ext a b
  funext i
  by_cases hi : (i : ℕ) + 1 = j
  · exact term (m i) (hm i hi) _ _
  · show (cellIndexFunctor j n).map _ i ≫ g i = g i
    rw [cellIndexFunctor_map_sigma_delta_apply j i hi, Category.id_comp]

/-- The `j`-morphism obtained from a point of a level whose `j`-th entry is `0` by
restriction along a morphism of multi-indices is an identity `j`-morphism, and is invertible. -/
theorem isInvertible_map_of_eq_zero (X : NUpleSimplicialSpace.{u} n) (j : ℕ)
    {m : Fin n → SimplexCategory} (hm : ∀ i : Fin n, (i : ℕ) + 1 = j → m i = ⦋0⦌)
    (g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ m) (y : (X.obj (op m)) _⦋0⦌) :
    IsInvertible (X.cellLine j) ((X.map g.op).app (op ⦋0⦌) y) := by
  have hg : g = (cellIndexFunctor j n).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫
      ((cellIndexFunctor j n).map
        ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) ≫ g) := by
    rw [← Category.assoc, ← Functor.map_comp]
    exact (map_sigma_delta_comp j hm g).symm
  rw [hg, op_comp, Functor.map_comp]
  exact isInvertible_degenerate (X.cellLine j) _

section Kept

variable (k : ℕ) (X : NUpleSimplicialSpace.{u} n)

/-- Nothing is discarded at the levels whose entries are `0` from the place `k` on, the levels
`(m_1, …, m_k, 0, …, 0)` that hold the objects and the `j`-morphisms with `j ≤ k`: every simplex
of such a level of `X` is kept. -/
theorem inclusion_app_app_surjective_of_forall_eq_zero (m : (Fin n → SimplexCategory)ᵒᵖ)
    (hm : ∀ i : Fin n, k ≤ (i : ℕ) → m.unop i = ⦋0⦌) (Δ : SimplexCategoryᵒᵖ) :
    Function.Surjective (((groupoidAbove.inclusion k X).app m).app Δ) := fun s =>
  (mem_range_inclusion_iff k X m Δ s).2 fun v j hkj _ g =>
    isInvertible_map_of_eq_zero X j (fun i hi => hm i (by omega)) g _

/-- The groupoid above the `k`-morphisms has all the objects of `X`. -/
theorem inclusion_app_zeroIndex_bijective :
    Function.Bijective (((groupoidAbove.inclusion k X).app (op (zeroIndex n))).app (op ⦋0⦌)) :=
  ⟨inclusion_app_app_injective k X _ _,
    inclusion_app_app_surjective_of_forall_eq_zero k X _ (fun _ _ => rfl) _⟩

/-- The groupoid above the `k`-morphisms has all the `j`-morphisms of `X` for `j ≤ k`. -/
theorem cellLineMap_inclusion_bijective (j : ℕ) (hjk : j ≤ k) :
    Function.Bijective
      (((cellLineMap j (groupoidAbove.inclusion k X)).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
  ⟨inclusion_app_app_injective k X _ _,
    inclusion_app_app_surjective_of_forall_eq_zero k X _ (fun i hi => by
      show (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) i = ⦋0⦌
      rw [cellIndexFunctor_obj_apply, if_neg (by omega), if_neg (by omega)]) _⟩

end Kept

/-! ### The underlying groupoid, and spaces with identity morphisms only -/

section Core

variable (k : ℕ) (X : NUpleSimplicialSpace.{u} n)

/-- The underlying `∞`-groupoid of `X`, the constant n-uple simplicial space at its space of
objects, lies in the groupoid above the `k`-morphisms for every `k`: its inclusion into `X`
factors, in one way only, through the groupoid above the `k`-morphisms. -/
theorem existsUnique_comp_inclusion_eq_coreInclusion :
    ∃! G : NUpleSimplicialSpace.const n X.core ⟶ groupoidAbove k X,
      G ≫ groupoidAbove.inclusion k X = coreInclusion X :=
  (existsUnique_comp_inclusion_eq_iff k X _).2 fun j _ _ f =>
    isInvertible_map_of_eq_zero X j (fun _ _ => rfl) (toZero _) f

/-- In a constant n-uple simplicial space, an `∞`-groupoid, nothing is discarded. -/
theorem isIso_inclusion_const (K : SSet.{u}) :
    IsIso (groupoidAbove.inclusion k (NUpleSimplicialSpace.const n K)) :=
  (isIso_inclusion_iff k _).2 fun _ _ _ e => isInvertible_const K e

end Core

/-! ### One direction: the invertible arrows of a simplicial space -/

section OneDirection

variable (Y : SimplicialObject SSet.{u})

/-- The restriction of an invertible arrow along a map from `⦋1⦌` to `⦋1⦌` is
invertible: it is the arrow or an identity. -/
theorem isInvertible_map_of_isInvertible {f : (Y _⦋1⦌) _⦋0⦌} (hf : IsInvertible Y f)
    (θ : ⦋1⦌ ⟶ ⦋1⦌) : IsInvertible Y ((Y.map θ.op).app (op ⦋0⦌) f) := by
  by_cases hθ : Function.Injective θ.toOrderHom
  · have : Mono θ := SimplexCategory.mono_iff_injective.2 hθ
    rw [SimplexCategory.eq_id_of_mono θ, op_id, Y.map_id]
    exact hf
  · obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [op_comp, Functor.map_comp]
    exact isInvertible_degenerate Y _

/-- With one direction, the 1-morphisms of the groupoid above the objects form the space of the
invertible arrows: in the level `1` of a simplicial space `Y` the simplices kept are those of
the space of invertible arrows of `Y`. -/
theorem range_cellLineMap_inclusion_ofSimplicial :
    SSet.Subcomplex.range
        ((cellLineMap 1 (groupoidAbove.inclusion 0 (ofSimplicial.obj Y))).app (op ⦋1⦌)) =
      invSpace Y := by
  ext Δ s
  refine (mem_range_inclusion_iff 0 (ofSimplicial.obj Y) _ Δ s).trans ⟨fun h i => ?_, fun h => ?_⟩
  · exact (congrArg (IsInvertible Y) (part_id_left (ofSimplicial.obj Y)
      (m := op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌))) (SimplexCategory.const ⦋0⦌ Δ.unop i) s)).mp
        (h (SimplexCategory.const ⦋0⦌ Δ.unop i) 1 Nat.zero_lt_one le_rfl (𝟙 _))
  · intro v j hj hj1 g
    obtain rfl : j = 1 := le_antisymm hj1 hj
    obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    exact isInvertible_map_of_isInvertible Y (h a) (g 0)

/-- With one direction, a 1-morphism is kept in the groupoid above the objects exactly when it
is invertible. -/
theorem mem_range_cellLineMap_inclusion_ofSimplicial_iff (f : (Y _⦋1⦌) _⦋0⦌) :
    f ∈ Set.range (((cellLineMap 1 (groupoidAbove.inclusion 0
      (ofSimplicial.obj Y))).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔ IsInvertible Y f := by
  have h := congrArg (fun S : (Y _⦋1⦌).Subcomplex => f ∈ S.obj (op ⦋0⦌))
    (range_cellLineMap_inclusion_ofSimplicial Y)
  refine (iff_of_eq h).trans ⟨fun hf => ?_, fun hf i => ?_⟩
  · have h1 := hf 0
    have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h2, op_id, CategoryTheory.Functor.map_id] at h1
    exact h1
  · have h2 : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h2, op_id, CategoryTheory.Functor.map_id]
    exact hf

end OneDirection

/-! ### The morphisms just above `k`: exactly the invertible ones are kept -/

section JustAbove

/-- At a place of the multi-index `(1, …, 1, a, 0, …, 0)` that does not depend on `a`,
every morphism of the entry is a component of a natural transformation in `a`, whatever is done
with `a`. -/
theorem exists_natTrans_of_const (F : SimplexCategory × SimplexCategory ⥤ SimplexCategory)
    (hF : (∃ c, F = (Functor.const _).obj c) ∨ F = CategoryTheory.Prod.snd _ _)
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) (h : F.obj (⦋1⦌, ⦋0⦌) ⟶ F.obj (⦋1⦌, ⦋0⦌)) :
    ∃ τ : Prod.sectL SimplexCategory ⦋0⦌ ⋙ F ⟶ Prod.sectL SimplexCategory ⦋0⦌ ⋙ F,
      h = τ.app ⦋1⦌ ≫
        F.map ((θ, 𝟙 ⦋0⦌) : ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) := by
  obtain ⟨c, rfl⟩ | rfl := hF
  · exact ⟨{ app := fun _ => h
             naturality := fun _ _ _ => (Category.id_comp h).trans (Category.comp_id h).symm },
      (Category.comp_id h).symm⟩
  · exact ⟨{ app := fun _ => h
             naturality := fun _ _ _ => (Category.id_comp h).trans (Category.comp_id h).symm },
      (Category.comp_id h).symm⟩

/-- At the place of the multi-index `(1, …, 1, a, 0, …, 0)` that holds `a`, a morphism
of the entry at `a = 1` is a morphism from `⦋1⦌` to `⦋1⦌`. -/
theorem exists_hom_of_fst (F : SimplexCategory × SimplexCategory ⥤ SimplexCategory)
    (hF : F = CategoryTheory.Prod.fst _ _) (h : F.obj (⦋1⦌, ⦋0⦌) ⟶ F.obj (⦋1⦌, ⦋0⦌)) :
    ∃ θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌,
      h = (𝟙 (Prod.sectL SimplexCategory ⦋0⦌ ⋙ F) : _ ⟶ _).app ⦋1⦌ ≫
        F.map ((θ, 𝟙 ⦋0⦌) : ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) := by
  subst hF
  exact ⟨h, (Category.id_comp h).symm⟩

/-- The restriction of an invertible `j`-morphism along a morphism of the multi-index
`(1, …, 1, 0, …, 0)` with `j` entries `1` to itself is invertible: the `j`-th entry gives the
`j`-morphism or an identity, and the other entries act on the whole simplicial space of
`j`-morphisms. -/
theorem isInvertible_map_endo (X : NUpleSimplicialSpace.{u} n) (j : ℕ)
    (g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))
    {e : ((X.cellLine j) _⦋1⦌) _⦋0⦌} (he : IsInvertible (X.cellLine j) e) :
    IsInvertible (X.cellLine j) ((X.map g.op).app (op ⦋0⦌) e) := by
  let F : Fin n → (SimplexCategory × SimplexCategory ⥤ SimplexCategory) := fun i =>
    if (i : ℕ) + 1 < j then (Functor.const _).obj ⦋1⦌
    else if (i : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
    else if (i : ℕ) = j then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌
  have hF : ∀ i : Fin n, (i : ℕ) + 1 ≠ j →
      ((∃ c, F i = (Functor.const _).obj c) ∨ F i = CategoryTheory.Prod.snd _ _) := by
    intro i hi
    simp only [F]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨_, rfl⟩
  have hF' : ∀ i : Fin n, (i : ℕ) + 1 = j → F i = CategoryTheory.Prod.fst _ _ := by
    intro i hi
    simp only [F]
    rw [if_neg (by omega), if_pos hi]
  obtain ⟨θ, hθ⟩ : ∃ θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌, ∀ i : Fin n,
      ∃ τ : Prod.sectL SimplexCategory ⦋0⦌ ⋙ F i ⟶ Prod.sectL SimplexCategory ⦋0⦌ ⋙ F i,
        g i = τ.app ⦋1⦌ ≫ (F i).map ((θ, 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) := by
    by_cases h : ∃ i₀ : Fin n, (i₀ : ℕ) + 1 = j
    · obtain ⟨i₀, hi₀⟩ := h
      obtain ⟨θ, hθ⟩ := exists_hom_of_fst (F i₀) (hF' i₀ hi₀) (g i₀)
      refine ⟨θ, fun i => ?_⟩
      by_cases hi : (i : ℕ) + 1 = j
      · obtain rfl : i = i₀ := Fin.ext (by omega)
        exact ⟨𝟙 _, hθ⟩
      · exact exists_natTrans_of_const (F i) (hF i hi) θ (g i)
    · exact ⟨𝟙 _, fun i => exists_natTrans_of_const (F i) (hF i fun hi => h ⟨i, hi⟩) _ (g i)⟩
  choose τ hτ using hθ
  let T : ∀ a : SimplexCategory,
      (cellIndexFunctor j n).obj (a, ⦋0⦌) ⟶ (cellIndexFunctor j n).obj (a, ⦋0⦌) :=
    fun a i => (τ i).app a
  have hT : ∀ {a a' : SimplexCategory} (f : a' ⟶ a),
      T a' ≫ (cellIndexFunctor j n).map ((f, 𝟙 ⦋0⦌) : (a', ⦋0⦌) ⟶ (a, ⦋0⦌)) =
        (cellIndexFunctor j n).map ((f, 𝟙 ⦋0⦌) : (a', ⦋0⦌) ⟶ (a, ⦋0⦌)) ≫ T a :=
    fun f => funext fun i => ((τ i).naturality f).symm
  have hX : ∀ {a a' : SimplexCategory} (f : a' ⟶ a),
      X.map ((cellIndexFunctor j n).map ((f, 𝟙 ⦋0⦌) : (a', ⦋0⦌) ⟶ (a, ⦋0⦌))).op ≫
          X.map (T a').op =
        X.map (T a).op ≫
          X.map ((cellIndexFunctor j n).map ((f, 𝟙 ⦋0⦌) : (a', ⦋0⦌) ⟶ (a, ⦋0⦌))).op :=
    fun f => by rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hT f]
  let Φ : X.cellLine j ⟶ X.cellLine j :=
    { app := fun a => X.map (T a.unop).op
      naturality := fun a a' f => hX f.unop }
  have key : (X.map g.op).app (op ⦋0⦌) e =
      (Φ.app (op ⦋1⦌)).app (op ⦋0⦌) (((X.cellLine j).map θ.op).app (op ⦋0⦌) e) := by
    have hg : g = T ⦋1⦌ ≫ (cellIndexFunctor j n).map ((θ, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) :=
      funext fun i => hτ i
    have h3 : X.map g.op = X.map ((cellIndexFunctor j n).map ((θ, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))).op ≫
          X.map (T ⦋1⦌).op := by
      rw [hg, op_comp, X.map_comp]
    exact congrArg (fun t => t.app (op ⦋0⦌) e) h3
  rw [key]
  exact (isInvertible_map_of_isInvertible (X.cellLine j) he θ).map Φ

/-- The `(k + 1)`-morphisms of the groupoid above the `k`-morphisms are the invertible
`(k + 1)`-morphisms of `X`: a `(k + 1)`-morphism of `X` is kept exactly when it is invertible.
With two directions and `k = 1` these are the invertible 2-morphisms, while every object and
every 1-morphism is kept. -/
theorem mem_range_cellLineMap_inclusion_succ_iff (k : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hk : k < n) (e : ((X.cellLine (k + 1)) _⦋1⦌) _⦋0⦌) :
    e ∈ Set.range (((cellLineMap (k + 1) (groupoidAbove.inclusion k X)).app (op ⦋1⦌)).app
        (op ⦋0⦌)) ↔ IsInvertible (X.cellLine (k + 1)) e := by
  refine (mem_range_inclusion_iff k X (op ((cellIndexFunctor (k + 1) n).obj (⦋1⦌, ⦋0⦌)))
    (op ⦋0⦌) e).trans ⟨fun h => ?_, fun h v j hkj hjn g => ?_⟩
  · exact (congrArg (IsInvertible (X.cellLine (k + 1)))
      (part_id X ((cellIndexFunctor (k + 1) n).obj (⦋1⦌, ⦋0⦌)) e)).mp
        (h (𝟙 ⦋0⦌) (k + 1) (Nat.lt_succ_self k) hk (𝟙 _))
  · obtain rfl : v = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
    have hv : groupoidAbove.part X g (𝟙 ⦋0⦌) e = (X.map g.op).app (op ⦋0⦌) e := by
      unfold groupoidAbove.part
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hv]
    by_cases hj : j = k + 1
    · subst hj
      exact isInvertible_map_endo X (k + 1) g h
    · exact isInvertible_map_of_eq_zero X j (fun i hi => by
        show (cellIndexFunctor (k + 1) n).obj (⦋1⦌, ⦋0⦌) i = ⦋0⦌
        rw [cellIndexFunctor_obj_apply, if_neg (by omega), if_neg (by omega)]) g e

/-- The groupoid above the 1-morphisms in two directions, the first case of the source: every
object and every 1-morphism of a 2-uple simplicial space `X` is kept, and a 2-morphism of `X` is
kept exactly when it is invertible. -/
theorem inclusion_one_bijective_and_mem_range_iff_isInvertible (X : NUpleSimplicialSpace.{u} 2) :
    Function.Bijective (((groupoidAbove.inclusion 1 X).app (op (zeroIndex 2))).app (op ⦋0⦌)) ∧
      Function.Bijective
        (((cellLineMap 1 (groupoidAbove.inclusion 1 X)).app (op ⦋1⦌)).app (op ⦋0⦌)) ∧
      ∀ e : ((X.cellLine 2) _⦋1⦌) _⦋0⦌,
        e ∈ Set.range (((cellLineMap 2 (groupoidAbove.inclusion 1 X)).app (op ⦋1⦌)).app
          (op ⦋0⦌)) ↔ IsInvertible (X.cellLine 2) e :=
  ⟨inclusion_app_zeroIndex_bijective 1 X, cellLineMap_inclusion_bijective 1 X 1 le_rfl,
    fun e => mem_range_cellLineMap_inclusion_succ_iff 1 X (by decide) e⟩

end JustAbove

/-! ### The nerve of an order -/

section Order

variable {P : Type u} [Preorder P]

/-- In the nerve of a preorder the arrow of an inequality `p ≤ q` is invertible exactly
when `q ≤ p`. -/
theorem isInvertible_edge_iff (p q : P) (hpq : p ≤ q) :
    IsInvertible (orderSpace P) (orderNerve.edge p q hpq) ↔ q ≤ p :=
  (HoArrow.isIso_ofEdge_iff (X := orderSpace P) _).symm.trans
    (HoArrow.isIso_iff_hi_le_lo (leArrow p q hpq))

/-- In the nerve of a preorder, a category with at most one morphism between two objects, the
morphism of an inequality `p ≤ q` is kept in the groupoid above the objects exactly when
`q ≤ p`. -/
theorem edge_mem_range_cellLineMap_inclusion_iff (p q : P) (hpq : p ≤ q) :
    orderNerve.edge p q hpq ∈ Set.range (((cellLineMap 1 (groupoidAbove.inclusion 0
      (ofSimplicial.obj (orderSpace P)))).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔ q ≤ p :=
  (mem_range_cellLineMap_inclusion_ofSimplicial_iff (orderSpace P) _).trans
    (isInvertible_edge_iff p q hpq)

/-- In the groupoid above the 1-morphisms of the nerve of a preorder every morphism is kept,
invertible or not. -/
theorem edge_mem_range_cellLineMap_inclusion_one (p q : P) (hpq : p ≤ q) :
    orderNerve.edge p q hpq ∈ Set.range (((cellLineMap 1 (groupoidAbove.inclusion 1
      (ofSimplicial.obj (orderSpace P)))).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
  (cellLineMap_inclusion_bijective 1 (ofSimplicial.obj (orderSpace P)) 1 le_rfl).2 _

/-- The groupoid above the objects of the nerve of a preorder is the whole nerve exactly when
the preorder is symmetric, that is, when the category is a groupoid. -/
theorem isIso_inclusion_orderSpace_iff :
    IsIso (groupoidAbove.inclusion 0 (ofSimplicial.obj (orderSpace P))) ↔
      ∀ p q : P, p ≤ q → q ≤ p := by
  rw [isIso_inclusion_iff]
  constructor
  · intro h p q hpq
    exact (isInvertible_edge_iff p q hpq).1 (h 1 Nat.zero_lt_one le_rfl _)
  · intro h j hj hj1 e
    obtain rfl : j = 1 := le_antisymm hj1 hj
    have he : IsInvertible (orderSpace P) (e : (orderNerve P).obj (op ⦋1⦌)) := by
      rw [orderNerve.edge_eta e]
      exact (isInvertible_edge_iff _ _ _).2 (h _ _ ((show Fin 2 →o P from e).monotone (by decide)))
    exact he

end Order

/-! ### Partial orders: the groupoid above the objects is the underlying groupoid -/

section PartialOrder

variable {P : Type u} [PartialOrder P]

/-- The morphism of multi-indices with one entry given by a map from `⦋1⦌`. -/
def oneIndex {m : Fin 1 → SimplexCategory} (θ : ⦋1⦌ ⟶ m 0) :
    (cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌) ⟶ m :=
  Fin.cases θ fun l => l.elim0

/-- In the nerve of a partial order, a chain that is kept in the groupoid above the
objects is constant: its inequalities are invertible. -/
theorem eq_zero_of_mem_level_orderSpace (m : (Fin 1 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (c : Fin ((m.unop 0).len + 1) →o P)
    (hc : c ∈ (groupoidAbove.level 0 (ofSimplicial.obj (orderSpace P)) m).obj Δ)
    (i : Fin ((m.unop 0).len + 1)) : c i = c 0 := by
  let θ : ⦋1⦌ ⟶ m.unop 0 := SimplexCategory.Hom.mk
    ⟨fun x => if x = 0 then 0 else i, fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp_all⟩
  have h := hc (SimplexCategory.const ⦋0⦌ Δ.unop 0) 1 Nat.zero_lt_one le_rfl (oneIndex θ)
  have h2 : IsInvertible (orderSpace P)
      (orderNerve.edge (c 0) (c i) (c.monotone (Fin.zero_le i))) :=
    (congrArg (IsInvertible (orderSpace P))
      (orderNerve.edge_eta (P := P) ((orderNerve P).map θ.op c))).mp h
  exact le_antisymm ((isInvertible_edge_iff _ _ _).1 h2) (c.monotone (Fin.zero_le i))

/-- For a partial order, a category in which only the identities are invertible, the groupoid
above the objects is the underlying `∞`-groupoid, the constant 1-uple simplicial space at the
space of objects: the two are isomorphic over the nerve. -/
theorem exists_iso_comp_inclusion_eq_coreInclusion_orderSpace :
    ∃ G : NUpleSimplicialSpace.const 1 (ofSimplicial.obj (orderSpace P)).core ≅
        groupoidAbove 0 (ofSimplicial.obj (orderSpace P)),
      G.hom ≫ groupoidAbove.inclusion 0 (ofSimplicial.obj (orderSpace P)) =
        coreInclusion (ofSimplicial.obj (orderSpace P)) := by
  obtain ⟨G, hG, -⟩ :=
    existsUnique_comp_inclusion_eq_coreInclusion 0 (ofSimplicial.obj (orderSpace P))
  have h2 : ∀ (m : (Fin 1 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
      (t : Fin 1 →o P), (((G.app m).app Δ t).1 : Fin ((m.unop 0).len + 1) →o P) =
        t.comp (toZero m.unop 0).toOrderHom := fun m Δ t =>
    congrArg (fun α => (α.app m).app Δ t) hG
  have hbij : ∀ (m : (Fin 1 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ),
      Function.Bijective ((G.app m).app Δ) := fun m Δ => by
    constructor
    · intro (s : Fin 1 →o P) (s' : Fin 1 →o P) hss
      have h1 := congrArg
        (fun t : (groupoidAbove.level 0 (ofSimplicial.obj (orderSpace P)) m).obj Δ =>
          (show Fin ((m.unop 0).len + 1) →o P from t.1) 0) hss
      simp only [h2] at h1
      apply OrderHom.ext
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact h1
    · intro t
      refine ⟨orderNerve.vertex ((show Fin ((m.unop 0).len + 1) →o P from t.1) 0),
        Subtype.ext ?_⟩
      refine (h2 m Δ _).trans ?_
      apply OrderHom.ext
      funext i
      exact (eq_zero_of_mem_level_orderSpace m Δ t.1 t.2 i).symm
  have h1 : ∀ m : (Fin 1 → SimplexCategory)ᵒᵖ, IsIso (G.app m) := fun m => by
    have : ∀ Δ : SimplexCategoryᵒᵖ, IsIso ((G.app m).app Δ) := fun Δ =>
      (isIso_iff_bijective _).2 (hbij m Δ)
    exact NatIso.isIso_of_isIso_app _
  have : IsIso G := NatIso.isIso_of_isIso_app _
  exact ⟨asIso G, hG⟩

/-- The groupoid above the objects of a partial order is again a category in the sense of the
source, a complete 1-fold Segal space. -/
theorem isCompleteNFoldSegal_groupoidAbove_orderSpace :
    IsCompleteNFoldSegal (groupoidAbove 0 (ofSimplicial.obj (orderSpace P))) := by
  obtain ⟨G, -⟩ := exists_iso_comp_inclusion_eq_coreInclusion_orderSpace (P := P)
  have : SSet.KanComplex (ofSimplicial.obj (orderSpace P)).core := discrete_kanComplex _
  exact IsCompleteNFoldSegal.of_iso G (isCompleteNFoldSegal_const_of_kanComplex 1 _)

end PartialOrder

/-- The natural numbers with their order are a category in the sense of the source: their nerve
is a complete Segal space, a complete 1-fold Segal space. -/
theorem isCompleteNFoldSegal_ofSimplicial_orderSpace_nat :
    IsCompleteNFoldSegal (ofSimplicial.obj (orderSpace ℕ)) :=
  (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_orderSpace ℕ)

/-- The morphism `0 ≤ 1` of the natural numbers is not invertible, and it is discarded in the
groupoid above the objects. -/
theorem edge_zero_one_not_mem_range_cellLineMap_inclusion :
    orderNerve.edge (0 : ℕ) 1 zero_le_one ∉ Set.range (((cellLineMap 1 (groupoidAbove.inclusion 0
      (ofSimplicial.obj (orderSpace ℕ)))).app (op ⦋1⦌)).app (op ⦋0⦌)) := fun h =>
  absurd ((edge_mem_range_cellLineMap_inclusion_iff (0 : ℕ) 1 zero_le_one).1 h) (by decide)

/-- The groupoid above the objects of the natural numbers with their order is not the whole
category. -/
theorem not_isIso_inclusion_orderSpace_nat :
    ¬ IsIso (groupoidAbove.inclusion 0 (ofSimplicial.obj (orderSpace ℕ))) := fun h =>
  absurd ((isIso_inclusion_orderSpace_iff (P := ℕ)).1 h 0 1 zero_le_one) (by decide)

/-- The groupoid above the 1-morphisms of the natural numbers with their order is the whole
category: with one direction there is nothing above the 1-morphisms. -/
theorem isIso_inclusion_one_orderSpace_nat :
    IsIso (groupoidAbove.inclusion 1 (ofSimplicial.obj (orderSpace ℕ))) :=
  isIso_inclusion_of_le 1 _ le_rfl

/-! ### A 2-category with one object: the double nerve of a preordered monoid -/

section DoubleNerve

variable {M : Type u} [Monoid M] [Preorder M]

/-- An inequality between two elements of a preordered monoid is an inequality between
the chains of length `1` that they span. -/
theorem ofList_singleton_le {x y : M} (h : x ≤ y) :
    MonoidChain.ofList [x] 1 ≤ MonoidChain.ofList [y] 1 :=
  (MonoidChain.le_iff_one _ _).2 (by
    rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact h)

/-- In the 2-category with one object of a preordered monoid `M`, whose 1-morphisms are the
elements of `M`, composed by multiplication, with a 2-morphism from `x` to `y` exactly when
`x ≤ y`, the 2-morphism of an inequality `x ≤ y` is kept in the groupoid above the
1-morphisms exactly when `y ≤ x`: the 2-morphisms kept are the invertible ones. -/
theorem edge_mem_range_cellLineMap_inclusion_monoidNerve_iff {x y : M} (h : x ≤ y) :
    orderNerve.edge (MonoidChain.ofList [x] 1) (MonoidChain.ofList [y] 1)
        (ofList_singleton_le h) ∈
      Set.range (((cellLineMap 2 (groupoidAbove.inclusion 1
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)))).app (op ⦋1⦌)).app
          (op ⦋0⦌)) ↔ y ≤ x :=
  (mem_range_cellLineMap_inclusion_succ_iff 1
    (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) (by decide) _).trans
    ((isInvertible_edge_iff _ _ (ofList_singleton_le h)).trans
      ((MonoidChain.le_iff_one _ _).trans (by
        rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry])))

/-- In the 2-category with one object of the natural numbers under multiplication, with a
2-morphism from `x` to `y` exactly when `x ≤ y`, the 2-morphism from the 1-morphism `1` to the
1-morphism `2` is not invertible, and it is discarded in the groupoid above the 1-morphisms. -/
theorem edge_one_two_not_mem_range_cellLineMap_inclusion_monoidNerve_nat :
    orderNerve.edge (MonoidChain.ofList [(1 : ℕ)] 1) (MonoidChain.ofList [2] 1)
        (ofList_singleton_le one_le_two) ∉
      Set.range (((cellLineMap 2 (groupoidAbove.inclusion 1
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve ℕ)))).app (op ⦋1⦌)).app
          (op ⦋0⦌)) := fun h =>
  absurd ((edge_mem_range_cellLineMap_inclusion_monoidNerve_iff one_le_two).1 h) (by decide)

end DoubleNerve

/-! ### The truncation, and a direction of identities -/

section Truncation

/-- The multi-index `(a_1, …, a_k, 0, …, 0)` has the entry `0` from the place `k` on. -/
theorem appendZeroFunctor_obj_of_le (k m : ℕ) (a : Fin k → SimplexCategory) (i : Fin (k + m))
    (hi : k ≤ (i : ℕ)) : (appendZeroFunctor k m).obj a i = ⦋0⦌ := by
  obtain ⟨i', rfl⟩ : ∃ i' : Fin m, i = Fin.natAdd k i' :=
    ⟨⟨(i : ℕ) - k, by omega⟩, Fin.ext (by simp; omega)⟩
  exact Functor.congr_obj (appendZeroFunctor_comp_eval_natAdd k m i') a

/-- The groupoid above the `k`-morphisms of a (k+m)-uple simplicial space `X` has the
`k`-truncation of `X`, the k-uple simplicial space of the levels `(a_1, …, a_k, 0, …, 0)`: the
inclusion induces an isomorphism of the truncations. -/
theorem isIso_truncation_map_inclusion (k m : ℕ) (X : NUpleSimplicialSpace.{u} (k + m)) :
    IsIso ((truncation k m).map (groupoidAbove.inclusion k X)) := by
  have hmono : Mono ((truncation k m).map (groupoidAbove.inclusion k X)) := by
    refine ⟨fun {Z} G G' h => ?_⟩
    ext a Δ s
    exact inclusion_app_app_injective k X _ Δ (congrArg (fun α => (α.app a).app Δ s) h)
  let G : (truncation k m).obj X ⟶ (truncation k m).obj (groupoidAbove k X) :=
    { app := fun a => SSet.Subcomplex.lift (𝟙 _) (by
        rintro Δ _ ⟨s, rfl⟩
        exact (mem_range_inclusion_iff k X _ Δ s).1
          (inclusion_app_app_surjective_of_forall_eq_zero k X
            (op ((appendZeroFunctor k m).obj a.unop))
            (fun i hi => appendZeroFunctor_obj_of_le k m a.unop i hi) Δ s))
      naturality := fun a a' f => by
        ext Δ s
        rfl }
  have hG : G ≫ (truncation k m).map (groupoidAbove.inclusion k X) = 𝟙 _ := by
    ext a Δ s
    rfl
  have : IsSplitEpi ((truncation k m).map (groupoidAbove.inclusion k X)) := ⟨⟨⟨G, hG⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The truncation of an (n+1)-uple simplicial space `X`, extended by a constant last direction,
lies in the groupoid above the `n`-morphisms: its canonical map to `X` factors, in one way only,
through the groupoid above the `n`-morphisms. -/
theorem existsUnique_comp_inclusion_eq_truncation_ι :
    ∃! G : (truncation n 1 ⋙ extensionFunctor n).obj X ⟶ groupoidAbove n X,
      G ≫ groupoidAbove.inclusion n X = (truncation.ι n).app X :=
  (existsUnique_comp_inclusion_eq_iff n X _).2 fun j hnj hj f => by
    obtain rfl : j = n + 1 := le_antisymm hj hnj
    exact isInvertible_map_of_eq_zero X (n + 1)
      (m := (appendZeroFunctor n 1).obj ((initFunctor n).obj _))
      (fun i hi => appendZeroFunctor_obj_of_le n 1 _ i (by omega)) ((collapseLast n).app _) f

end Truncation

section Extension

variable (X : NUpleSimplicialSpace.{u} n)

/-- In the extension of an n-uple simplicial space by a constant last direction every
`(n + 1)`-morphism is an identity, and is invertible. -/
theorem isInvertible_cellLine_extension (e : ((X.extension.cellLine (n + 1)) _⦋1⦌) _⦋0⦌) :
    IsInvertible (X.extension.cellLine (n + 1)) e := by
  have h1 : (initFunctor n).map ((cellIndexFunctor (n + 1) (n + 1)).map
      ((SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) = 𝟙 _ :=
    funext fun i => cellIndexFunctor_map_sigma_delta_apply (n + 1) i.castSucc
      (by have := i.isLt; simp; omega)
  have h2 : X.extension.map ((cellIndexFunctor (n + 1) (n + 1)).map
      ((SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))).op = 𝟙 _ := by
    have h2' := congrArg (fun t : (initFunctor n).obj ((cellIndexFunctor (n + 1) (n + 1)).obj
      (⦋1⦌, ⦋0⦌)) ⟶ (initFunctor n).obj ((cellIndexFunctor (n + 1) (n + 1)).obj (⦋1⦌, ⦋0⦌)) =>
        X.map t.op) h1
    exact h2'.trans (X.map_id _)
  have h3 : (X.extension.map ((cellIndexFunctor (n + 1) (n + 1)).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫
      (cellIndexFunctor (n + 1) (n + 1)).map
        ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))).op).app (op ⦋0⦌) e =
        e := by
    rw [← Functor.map_comp]
    exact congrArg (fun t => t.app (op ⦋0⦌) e) h2
  rw [op_comp, Functor.map_comp] at h3
  exact (congrArg (IsInvertible (X.extension.cellLine (n + 1))) h3).mp
    (isInvertible_degenerate (X.extension.cellLine (n + 1)) _)

/-- An n-uple simplicial space extended by a constant last direction, a higher category regarded
as one with identity `(n + 1)`-morphisms only, is its own groupoid above the `n`-morphisms. -/
theorem isIso_inclusion_extension : IsIso (groupoidAbove.inclusion n X.extension) :=
  (isIso_inclusion_iff n X.extension).2 fun j hnj hj e => by
    obtain rfl : j = n + 1 := le_antisymm hj hnj
    exact isInvertible_cellLine_extension X e

end Extension

/-- The natural numbers with their order, regarded as a 2-category with identity 2-morphisms
only, are a complete 2-fold Segal space, and the groupoid above its 1-morphisms is all of it,
while the groupoid above its objects is not: the 1-morphism `0 ≤ 1` is discarded at `k = 0` and
kept at `k = 1`. -/
theorem isIso_inclusion_one_and_not_isIso_inclusion_zero_extension_orderSpace_nat :
    IsCompleteNFoldSegal (ofSimplicial.obj (orderSpace ℕ)).extension ∧
      IsIso (groupoidAbove.inclusion 1 (ofSimplicial.obj (orderSpace ℕ)).extension) ∧
      ¬ IsIso (groupoidAbove.inclusion 0 (ofSimplicial.obj (orderSpace ℕ)).extension) := by
  refine ⟨isCompleteNFoldSegal_extension_orderSpace ℕ, isIso_inclusion_extension _, fun h => ?_⟩
  have h1 : IsInvertible (orderSpace ℕ) (orderNerve.edge (0 : ℕ) 1 zero_le_one) :=
    (isIso_inclusion_iff 0 _).1 h 1 Nat.zero_lt_one (by decide)
      (orderNerve.edge (0 : ℕ) 1 zero_le_one)
  exact absurd ((isInvertible_edge_iff (0 : ℕ) 1 zero_le_one).1 h1) (by decide)

end GroupoidAboveSanity

end HigherCat
