import Canon.AlgebraicTopology.DeltaComplex
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for Δ-complexes

* `functorEquiv`: Δ-complexes are the functors `SemiSimplexCategoryᵒᵖ ⥤ TopCat`, the semi-simplicial
  objects of `TopCat` (`CategoryTheory.SemiSimplicialObject`), with the same spaces and the same maps.
* `ofSimplicialSpace`: the restriction of a simplicial space to the order-preserving injections.
* `chains`: the strictly increasing chains of a preorder, the nerve of its strict order; for the
  order `0 < 1` it has two vertices, one edge and nothing above.
* Face maps satisfy `d_i d_{j+1} = d_j d_i` for `i ≤ j`; an injection `[n] → [n]` acts as the
  identity; a Δ-complex with an `n`-simplex has a vertex, and need not have an edge.
-/

namespace AlgebraicTopology.DeltaComplexSanity

universe u

open CategoryTheory Opposite

/-! ### Δ-complexes are the functors `(Δf)ᵒᵖ ⥤ Top` -/

/-- The functor of a Δ-complex. -/
def toFunctor (Z : DeltaComplex.{u}) : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj n := TopCat.of (Z.space n.unop.len)
  map f := TopCat.ofHom (Z.map (SemiSimplexCategory.homEquiv f.unop))
  map_id n := by
    rw [unop_id, SemiSimplexCategory.homEquiv_id, Z.map_id]
    rfl
  map_comp f g := by
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp, Z.map_comp]
    rfl

/-- The Δ-complex of a functor. -/
def ofFunctor (F : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u}) : DeltaComplex.{u} where
  space n := F.obj (op (SemiSimplexCategory.mk n))
  map f := (F.map (SemiSimplexCategory.homEquiv.symm f).op).hom
  map_id n := by
    rw [← SemiSimplexCategory.homEquiv_id, Equiv.symm_apply_apply, op_id, F.map_id]
    rfl
  map_comp f g := by
    have h : SemiSimplexCategory.homEquiv.symm (f.trans g) =
        SemiSimplexCategory.homEquiv.symm f ≫ SemiSimplexCategory.homEquiv.symm g :=
      SemiSimplexCategory.homEquiv.injective (by simp)
    rw [h, op_comp, F.map_comp]
    rfl

/-- Δ-complexes are the semi-simplicial objects of the category of topological spaces. -/
def functorEquiv : DeltaComplex.{u} ≃ (CategoryTheory.SemiSimplicialObject TopCat.{u}) where
  toFun := toFunctor
  invFun := ofFunctor
  left_inv _ := rfl
  right_inv _ := rfl

theorem functorEquiv_obj (Z : DeltaComplex.{u}) (n : ℕ) :
    ((functorEquiv Z).obj (op (SemiSimplexCategory.mk n)) : Type u) = Z.space n :=
  rfl

theorem functorEquiv_map (Z : DeltaComplex.{u}) {n k : ℕ}
    (f : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk k) :
    ((functorEquiv Z).map f.op).hom = Z.map (SemiSimplexCategory.homEquiv f) :=
  rfl

theorem functorEquiv_symm_map (F : (CategoryTheory.SemiSimplicialObject TopCat.{u})) {n k : ℕ}
    (f : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk k) :
    (functorEquiv.symm F).map (SemiSimplexCategory.homEquiv f) = (F.map f.op).hom :=
  rfl

/-! ### Examples -/

/-- The restriction of a simplicial space to the order-preserving injections. -/
def ofSimplicialSpace (X : SimplicialObject TopCat.{u}) : DeltaComplex.{u} :=
  ofFunctor (SemiSimplexCategory.toSimplexCategory.op ⋙ X)

theorem ofSimplicialSpace_space (X : SimplicialObject TopCat.{u}) (n : ℕ) :
    (ofSimplicialSpace X).space n = X.obj (op (SimplexCategory.mk n)) :=
  rfl

theorem ofSimplicialSpace_map (X : SimplicialObject TopCat.{u}) {n k : ℕ}
    (f : Fin (n + 1) ↪o Fin (k + 1)) :
    (ofSimplicialSpace X).map f =
      (X.map (SimplexCategory.mkHom (n := n) (m := k) f.toOrderHom).op).hom :=
  rfl

/-- A strictly increasing chain `p₀ < ⋯ < pₙ` of a preorder. -/
@[ext]
structure Chain (P : Type u) [Preorder P] (n : ℕ) where
  /-- The elements `p₀, …, pₙ` of the chain. -/
  vertex : Fin (n + 1) → P
  strictMono : StrictMono vertex

instance (P : Type u) [Preorder P] (n : ℕ) : TopologicalSpace (Chain P n) := ⊥

/-- The strictly increasing chains of a preorder, with the discrete topology: the nerve of its
strict order. An injection `[n] → [k]` sends a chain to the subchain that it picks. -/
def chains (P : Type u) [Preorder P] : DeltaComplex.{u} where
  space n := Chain P n
  map f := ⟨fun c => ⟨c.vertex ∘ f, c.strictMono.comp f.strictMono⟩, continuous_bot⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An injection `[n] → [k]` picks a subchain. -/
theorem vertex_map (P : Type u) [Preorder P] {n k : ℕ} (f : Fin (n + 1) ↪o Fin (k + 1))
    (c : Chain P k) (i : Fin (n + 1)) : Chain.vertex ((chains P).map f c) i = c.vertex (f i) :=
  rfl

/-- The face `d₀` of an edge `p < q` is its end `q`, and the face `d₁` is its start `p`. -/
theorem vertex_face_edge (P : Type u) [Preorder P] (c : Chain P 1) :
    Chain.vertex ((chains P).map (Fin.succAboveOrderEmb 0) c) 0 = c.vertex 1 ∧
      Chain.vertex ((chains P).map (Fin.succAboveOrderEmb 1) c) 0 = c.vertex 0 :=
  ⟨rfl, rfl⟩

/-- The vertices of `chains P` are the elements of `P`. -/
def chainsZeroEquiv (P : Type u) [Preorder P] : (chains P).space 0 ≃ P :=
  show Chain P 0 ≃ P from
  { toFun := fun c => c.vertex 0
    invFun := fun p => ⟨fun _ => p, fun i j hij => absurd hij (by simp [Fin.fin_one_eq_zero])⟩
    left_inv := fun c => Chain.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
    right_inv := fun _ => rfl }

/-- The edges of `chains P` are the pairs `p < q`. -/
def chainsOneEquiv (P : Type u) [Preorder P] : (chains P).space 1 ≃ {p : P × P // p.1 < p.2} :=
  show Chain P 1 ≃ {p : P × P // p.1 < p.2} from
  { toFun := fun c => ⟨(c.vertex 0, c.vertex 1), c.strictMono (by decide)⟩
    invFun := fun p => ⟨![p.1.1, p.1.2], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact p.2 | exact absurd hij (by decide)⟩
    left_inv := fun c => Chain.ext (funext fun i => by fin_cases i <;> rfl)
    right_inv := fun _ => rfl }

/-- The chains of `0 < 1` form an interval: two vertices, one edge, no triangle. -/
theorem card_chains_fin_two :
    Nat.card ((chains (Fin 2)).space 0) = 2 ∧ Nat.card ((chains (Fin 2)).space 1) = 1 ∧
      IsEmpty ((chains (Fin 2)).space 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (chainsZeroEquiv (Fin 2))]
    simp
  · rw [Nat.card_congr (chainsOneEquiv (Fin 2)), Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨(0, 1), by decide⟩⟩⟩
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    change a < b at hab
    change c < d at hcd
    omega
  · refine ⟨fun (c : Chain (Fin 2) 2) => ?_⟩
    have h01 : c.vertex 0 < c.vertex 1 := c.strictMono (by decide)
    have h12 : c.vertex 1 < c.vertex 2 := c.strictMono (by decide)
    omega

/-! ### Properties -/

/-- The semi-simplicial identity `d_i d_{j+1} = d_j d_i` for `i ≤ j`, where the face `d_i` is
the map of the injection `[n] → [n + 1]` whose image misses `i`. -/
theorem face_comp_face (Z : DeltaComplex.{u}) {n : ℕ} (i j : Fin (n + 2)) (hij : i ≤ j) :
    (Z.map (Fin.succAboveOrderEmb i)).comp (Z.map (Fin.succAboveOrderEmb j.succ)) =
      (Z.map (Fin.succAboveOrderEmb j)).comp (Z.map (Fin.succAboveOrderEmb i.castSucc)) := by
  rw [← Z.map_comp, ← Z.map_comp]
  congr 1
  apply DFunLike.ext
  intro x
  change j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x)
  rcases i with ⟨i, _⟩
  rcases j with ⟨j, _⟩
  rcases x with ⟨x, _⟩
  simp only [Fin.succAbove, Fin.lt_def, Fin.le_def] at *
  split_ifs <;> simp at * <;> omega

/-- An order-preserving injection `[n] → [n]` is the identity, and acts as the identity. -/
theorem map_endomorphism (Z : DeltaComplex.{u}) {n : ℕ} (f : Fin (n + 1) ↪o Fin (n + 1)) :
    Z.map f = ContinuousMap.id (Z.space n) := by
  have hf : f = RelEmbedding.refl (· ≤ ·) := by
    apply DFunLike.coe_injective
    apply (f.strictMono.range_inj (OrderEmbedding.strictMono (RelEmbedding.refl (· ≤ ·)))).mp
    rw [(Finite.injective_iff_surjective.mp f.injective).range_eq]
    exact Set.range_id.symm
  rw [hf, Z.map_id]

/-- The structure maps are continuous. -/
theorem continuous_map (Z : DeltaComplex.{u}) {n k : ℕ} (f : Fin (n + 1) ↪o Fin (k + 1)) :
    Continuous (Z.map f) :=
  (Z.map f).continuous

/-- A Δ-complex with an `n`-simplex has a vertex. -/
theorem nonempty_vertices (Z : DeltaComplex.{u}) (n : ℕ) (h : Nonempty (Z.space n)) :
    Nonempty (Z.space 0) :=
  h.map (Z.map (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.zero_le n))))

/-- A Δ-complex may have a vertex and no edge: a point. -/
theorem exists_vertex_without_edge :
    ∃ Z : DeltaComplex.{u}, Nonempty (Z.space 0) ∧ IsEmpty (Z.space 1) :=
  ⟨chains PUnit, ⟨(chainsZeroEquiv PUnit).symm PUnit.unit⟩,
    (chainsOneEquiv PUnit).isEmpty_congr.mpr ⟨fun p => lt_irrefl _ p.2⟩⟩

/-- No Δ-complex has an edge and no vertex. -/
theorem not_exists_edge_without_vertex :
    ¬ ∃ Z : DeltaComplex.{u}, IsEmpty (Z.space 0) ∧ Nonempty (Z.space 1) :=
  fun ⟨Z, h0, h1⟩ => (nonempty_vertices Z 1 h1).elim h0.false

end AlgebraicTopology.DeltaComplexSanity
