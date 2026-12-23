import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Canon.AlgebraicTopology.DeltaComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Hom.PowersetCard

/-!
# Tests for semi-simplicial objects and Δ-complexes

* Faces: the cofaces `[n] → [n + 1]` of `Δf` give the faces `X_{n + 1} ⟶ X_n` of a semi-simplicial
  object, which satisfy `d_i d_{j + 1} = d_j d_i` for `i ≤ j`.
* The restriction of a simplicial object has the same objects and the same faces, and the
  restriction functor is faithful but not essentially surjective: the semi-simplicial set
  `vertex` has one vertex and no edge, while a simplicial set with a vertex has an edge.
  No semi-simplicial set has an edge and no vertex.
* The standard `m`-simplex `stdSimplex m`, the functor represented by `[m]`, has
  `(m + 1).choose (n + 1)` simplices of dimension `n`.
* `chains P`, the nerve of the strict order of `P`, a category without identities: its vertices
  are the elements, its edges the pairs `p < q`, and the `i`-th face omits the `i`-th member.
* Δ-complexes, the semi-simplicial objects of the category of topological spaces: they are the
  Δ-complexes given by a space for each `n` and a continuous map for each order-preserving
  injection (`deltaComplexEquiv`); a semi-simplicial set gives one with discrete spaces; the one
  with a single vertex is the restriction of no simplicial space; and the topology is part of
  the data: the discrete and the indiscrete Δ-complex of a semi-simplicial set with two vertices
  are not isomorphic.
-/

namespace CategoryTheory.SemiSimplicialObjectSanity

universe v u

open CategoryTheory Opposite Simplicial

variable {C : Type u} [Category.{v} C]

/-! ### Faces -/

/-- The `i`-th coface `[n] → [n + 1]` of `Δf`: the order-preserving injection whose image
misses `i`. -/
def coface {n : ℕ} (i : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm i.succAboveOrderEmb

theorem toSimplexCategory_map_coface {n : ℕ} (i : Fin (n + 2)) :
    SemiSimplexCategory.toSimplexCategory.map (coface i) = SimplexCategory.δ i :=
  rfl

theorem coface_comp_coface {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    coface i ≫ coface j.succ = coface j ≫ coface i.castSucc :=
  SemiSimplexCategory.toSimplexCategory.map_injective (by
    rw [Functor.map_comp, Functor.map_comp]
    exact SimplexCategory.δ_comp_δ h)

/-- Different indices give different cofaces: there are `n + 2` cofaces `[n] → [n + 1]`. -/
theorem coface_injective {n : ℕ} :
    Function.Injective (coface : Fin (n + 2) → (⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ)) :=
  fun _ _ h => Fin.succAbove_left_injective
    (congrArg DFunLike.coe (SemiSimplexCategory.homEquiv.symm.injective h))

/-- The `i`-th face `X_{n + 1} ⟶ X_n` of a semi-simplicial object `X`. -/
def face (X : SemiSimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    X.obj (op ⦋n + 1⦌ₛ) ⟶ X.obj (op ⦋n⦌ₛ) :=
  X.map (coface i).op

/-- The semi-simplicial identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j`. -/
theorem face_comp_face (X : SemiSimplicialObject C) {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    face X j.succ ≫ face X i = face X i.castSucc ≫ face X j := by
  simp only [face, ← X.map_comp, ← op_comp, coface_comp_coface h]

/-- An injection `[n] → [k]` exists only for `n ≤ k`: there are no degeneracies. -/
theorem len_le_of_hom {a b : SemiSimplexCategory} (f : a ⟶ b) : a.len ≤ b.len := by
  have h := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f).injective
  simpa using h

/-! ### Restriction of a simplicial object -/

theorem restriction_obj (X : SimplicialObject C) (n : ℕ) :
    ((SemiSimplicialObject.restriction C).obj X).obj (op ⦋n⦌ₛ) = X.obj (op ⦋n⦌) :=
  rfl

theorem face_restriction (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    face ((SemiSimplicialObject.restriction C).obj X) i = X.δ i :=
  rfl

theorem restriction_map_app {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    ((SemiSimplicialObject.restriction C).map f).app (op ⦋n⦌ₛ) = f.app (op ⦋n⦌) :=
  rfl

theorem faithful_restriction : (SemiSimplicialObject.restriction C).Faithful :=
  ⟨fun {X Y f g} h => by
    ext n
    induction n using Opposite.rec with
    | _ n =>
      induction n using SimplexCategory.rec with
      | _ n => exact congrArg (fun φ => NatTrans.app φ (op ⦋n⦌ₛ)) h⟩

/-! ### A vertex and nothing else -/

/-- The semi-simplicial set with one vertex and no simplex of positive dimension. -/
def vertex : SemiSimplicialObject (Type u) where
  obj n := ULift.{u} (PLift (n.unop.len = 0))
  map f := ↾fun x => ⟨⟨Nat.le_zero.1 (x.down.down ▸ len_le_of_hom f.unop)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem exists_vertex_without_edge :
    ∃ X : SemiSimplicialObject (Type u),
      Nonempty (X.obj (op ⦋0⦌ₛ)) ∧ IsEmpty (X.obj (op ⦋1⦌ₛ)) :=
  ⟨vertex, ⟨⟨⟨rfl⟩⟩⟩, ⟨fun x => Nat.succ_ne_zero 0 x.down.down⟩⟩

theorem not_exists_edge_without_vertex :
    ¬ ∃ X : SemiSimplicialObject (Type u),
      IsEmpty (X.obj (op ⦋0⦌ₛ)) ∧ Nonempty (X.obj (op ⦋1⦌ₛ)) :=
  fun ⟨X, h, ⟨e⟩⟩ => h.false (face X 0 e)

/-- A simplicial set with a vertex has a degenerate edge, so `vertex` is the restriction of no
simplicial set. -/
theorem not_essSurj_restriction : ¬ (SemiSimplicialObject.restriction (Type u)).EssSurj :=
  fun h => by
    obtain ⟨X, ⟨e⟩⟩ := h.mem_essImage vertex
    exact Nat.succ_ne_zero 0
      (e.hom.app (op ⦋1⦌ₛ) (X.σ 0 (e.inv.app (op ⦋0⦌ₛ) ⟨⟨rfl⟩⟩))).down.down

/-! ### The standard simplices -/

/-- The standard `m`-simplex as a semi-simplicial set: its `n`-simplices are the
order-preserving injections `[n] → [m]`, and its maps are given by composition. -/
def stdSimplex (m : ℕ) : SemiSimplicialObject Type :=
  yoneda.obj ⦋m⦌ₛ

theorem face_stdSimplex (m : ℕ) {n : ℕ} (i : Fin (n + 2)) (s : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    face (stdSimplex m) i s = coface i ≫ s := by
  simp only [face, stdSimplex, yoneda_obj_map, Quiver.Hom.unop_op]
  rfl

/-- The standard `m`-simplex has as many `n`-simplices as `[m]` has subsets of `n + 1`
elements. -/
theorem card_stdSimplex (m n : ℕ) :
    Nat.card ((stdSimplex m).obj (op ⦋n⦌ₛ)) = (m + 1).choose (n + 1) := by
  have e : (stdSimplex m).obj (op ⦋n⦌ₛ) ≃ Set.powersetCard (Fin (m + 1)) (n + 1) :=
    SemiSimplexCategory.homEquiv.trans Set.powersetCard.ofFinEmbEquiv
  rw [Nat.card_congr e, Set.powersetCard.card, Nat.card_fin]

/-! ### Chains of a strict order -/

/-- The nerve of the strict order of a preorder `P`, a category without identities: the
semi-simplicial set whose `n`-simplices are the chains `p_0 < p_1 < ⋯ < p_n` of `P`, an
injection `[n] → [k]` sending a chain of length `k` to the subchain that it picks out. -/
def chains (P : Type u) [Preorder P] : SemiSimplicialObject (Type u) where
  obj n := {c : Fin (n.unop.len + 1) → P // StrictMono c}
  map f := ↾fun c => ⟨c.1 ∘ SemiSimplexCategory.homEquiv f.unop,
    c.2.comp (SemiSimplexCategory.homEquiv f.unop).strictMono⟩
  map_id n := by
    ext c x
    simp [SemiSimplexCategory.homEquiv_id]
  map_comp f g := by
    ext c x
    simp [SemiSimplexCategory.homEquiv_comp]

/-- The `i`-th face of a chain omits its `i`-th member. -/
theorem face_chains (P : Type u) [Preorder P] {n : ℕ} (i : Fin (n + 2))
    (c : (chains P).obj (op ⦋n + 1⦌ₛ)) (k : Fin (n + 1)) :
    (face (chains P) i c).1 k = c.1 (i.succAbove k) :=
  rfl

/-- The vertices of `chains P` are the elements of `P`. -/
def chainsZeroEquiv (P : Type u) [Preorder P] : (chains P).obj (op ⦋0⦌ₛ) ≃ P where
  toFun c := c.1 0
  invFun p := ⟨fun _ => p, fun i j h => absurd h (by
    have := Fin.subsingleton_one.elim (α := Fin 1) i j
    exact this ▸ lt_irrefl i)⟩
  left_inv c :=
    Subtype.ext (funext fun i => congrArg c.1 (Fin.subsingleton_one.elim (α := Fin 1) _ _))
  right_inv _ := rfl

/-- `chains P` has an edge exactly when some element is strictly below another. -/
theorem isEmpty_chains_one_iff (P : Type u) [Preorder P] :
    IsEmpty ((chains P).obj (op ⦋1⦌ₛ)) ↔ ∀ p q : P, ¬ p < q :=
  ⟨fun h p q hpq => h.false ⟨![p, q], Fin.strictMono_iff_lt_succ.2 (by
      intro i
      fin_cases i
      simpa using hpq)⟩,
    fun h => ⟨fun c => h _ _ (c.2 (show (0 : Fin 2) < 1 by decide))⟩⟩

/-- A finite order has no chain with more members than elements. -/
theorem isEmpty_chains_of_card_lt (P : Type u) [Preorder P] [Fintype P] {n : ℕ}
    (h : Fintype.card P < n + 1) : IsEmpty ((chains P).obj (op ⦋n⦌ₛ)) :=
  ⟨fun c => absurd (Fintype.card_le_of_injective c.1 c.2.injective) (by simpa using h)⟩

/-! ### Δ-complexes -/

/-- A Δ-complex, as a semi-simplicial object of the category of topological spaces, is a
Δ-complex given by its spaces and its continuous maps, and conversely. -/
def deltaComplexEquiv : SemiSimplicialObject TopCat.{u} ≃ AlgebraicTopology.DeltaComplex.{u} where
  toFun X :=
    { space := fun n => X.obj (op ⦋n⦌ₛ)
      map := fun f => (X.map (SemiSimplexCategory.homEquiv.symm f).op).hom
      map_id := fun n => by
        rw [← SemiSimplexCategory.homEquiv_id, Equiv.symm_apply_apply, op_id, X.map_id]
        rfl
      map_comp := fun f g => by
        have h : SemiSimplexCategory.homEquiv.symm (f.trans g) =
            SemiSimplexCategory.homEquiv.symm f ≫ SemiSimplexCategory.homEquiv.symm g :=
          SemiSimplexCategory.homEquiv.injective (by simp)
        rw [h, op_comp, X.map_comp]
        rfl }
  invFun Z :=
    { obj := fun n => TopCat.of (Z.space n.unop.len)
      map := fun f => TopCat.ofHom (Z.map (SemiSimplexCategory.homEquiv f.unop))
      map_id := fun n => by
        rw [unop_id, SemiSimplexCategory.homEquiv_id, Z.map_id]
        rfl
      map_comp := fun f g => by
        rw [unop_comp, SemiSimplexCategory.homEquiv_comp, Z.map_comp]
        rfl }
  left_inv _ := rfl
  right_inv _ := rfl

theorem deltaComplexEquiv_space (X : SemiSimplicialObject TopCat.{u}) (n : ℕ) :
    (deltaComplexEquiv X).space n = X.obj (op ⦋n⦌ₛ) :=
  rfl

theorem deltaComplexEquiv_map (X : SemiSimplicialObject TopCat.{u}) {n k : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) :
    (deltaComplexEquiv X).map (SemiSimplexCategory.homEquiv f) = (X.map f.op).hom :=
  rfl

/-- The faces of a Δ-complex are continuous maps. -/
theorem continuous_face (X : SemiSimplicialObject TopCat.{u}) {n : ℕ} (i : Fin (n + 2)) :
    Continuous (face X i) :=
  (face X i).hom.continuous

/-- The Δ-complex of a semi-simplicial set, each set of simplices with the discrete topology. -/
def discrete (S : SemiSimplicialObject (Type u)) : SemiSimplicialObject TopCat.{u} :=
  S ⋙ TopCat.discrete

/-- The Δ-complex of a semi-simplicial set, each set of simplices with the indiscrete
topology. -/
def indiscrete (S : SemiSimplicialObject (Type u)) : SemiSimplicialObject TopCat.{u} :=
  S ⋙ TopCat.trivial

theorem discreteTopology_discrete (S : SemiSimplicialObject (Type u)) (n : ℕ) :
    DiscreteTopology ((discrete S).obj (op ⦋n⦌ₛ)) :=
  ⟨rfl⟩

/-- The Δ-complex of the restriction of a simplicial set is the restriction of a simplicial
space. -/
theorem discrete_restriction (X : SSet.{u}) :
    discrete ((SemiSimplicialObject.restriction (Type u)).obj X) =
      (SemiSimplicialObject.restriction TopCat).obj (X ⋙ TopCat.discrete) :=
  rfl

/-- A simplicial space with a point of degree `0` has a point of degree `1`: the Δ-complex with
one vertex and nothing else is the restriction of no simplicial space. -/
theorem exists_forall_isEmpty_restriction_iso :
    ∃ Z : SemiSimplicialObject TopCat.{u}, ∀ X : SimplicialObject TopCat.{u},
      IsEmpty ((SemiSimplicialObject.restriction TopCat).obj X ≅ Z) :=
  ⟨discrete vertex, fun X => ⟨fun e => Nat.succ_ne_zero 0
    (e.hom.app (op ⦋1⦌ₛ) (X.σ 0 (e.inv.app (op ⦋0⦌ₛ)
      (⟨⟨rfl⟩⟩ : ULift.{u} (PLift (0 = 0))))) : ULift.{u} (PLift (1 = 0))).down.down⟩⟩

/-- The topology of the spaces is part of a Δ-complex: two Δ-complexes with the same
underlying semi-simplicial set need not be isomorphic. -/
theorem exists_forget_iso_and_isEmpty_iso :
    ∃ Z Z' : SemiSimplicialObject TopCat.{u},
      Nonempty (Z ⋙ forget TopCat ≅ Z' ⋙ forget TopCat) ∧ IsEmpty (Z ≅ Z') := by
  refine ⟨discrete (chains (ULift.{u} Bool)), indiscrete (chains (ULift.{u} Bool)),
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩, ⟨fun e => ?_⟩⟩
  have hc : Continuous (e.inv.app (op ⦋0⦌ₛ)) := (e.inv.app (op ⦋0⦌ₛ)).hom.continuous
  have hinj : Function.Injective (e.inv.app (op ⦋0⦌ₛ)) := fun a b h => by
    have := congrArg (e.hom.app (op ⦋0⦌ₛ)) h
    simpa using this
  set a : (chains (ULift.{u} Bool)).obj (op ⦋0⦌ₛ) := (chainsZeroEquiv _).symm ⟨false⟩ with ha
  set b : (chains (ULift.{u} Bool)).obj (op ⦋0⦌ₛ) := (chainsZeroEquiv _).symm ⟨true⟩ with hb
  have hab : a ≠ b := fun h => by
    have := congrArg (chainsZeroEquiv _) h
    simp [ha, hb] at this
  have hopen : IsOpen (e.inv.app (op ⦋0⦌ₛ) ⁻¹' {e.inv.app (op ⦋0⦌ₛ) a}) :=
    hc.isOpen_preimage _ (@isOpen_discrete _ _ (discreteTopology_discrete _ 0) _)
  rcases (TopologicalSpace.isOpen_top_iff _).1 hopen with h | h
  · exact (Set.eq_empty_iff_forall_notMem.1 h a) rfl
  · exact hab (hinj (show b ∈ e.inv.app (op ⦋0⦌ₛ) ⁻¹' {e.inv.app (op ⦋0⦌ₛ) a} from
      h ▸ Set.mem_univ b)).symm

end CategoryTheory.SemiSimplicialObjectSanity
