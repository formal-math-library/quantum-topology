import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Mathlib.Topology.Homotopy.HSpaces

/-!
# Monoidal ∞-categories

A monoidal ∞-category is a cocartesian fibration over the nerve of `Assoc`.  Its tensor product and
unit object are given by cocartesian transport, and invertible objects and internal homs are defined
by them.  There are also the nonunital monoid objects of an ∞-category, and the H-spaces that are
groups up to homotopy.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- The morphism `⟨m⟩ → ⟨1⟩` of `Assoc` that takes the points of the list `l`, in the order of the
list, to `1` and all others to the base point. -/
def Ass.ofOrdering {m : ℕ} (l : List (Fin m)) (hl : l.Nodup) : Ass.Hom m 1 where
  toFinPointed := FinPointed.ofPartial fun i => if i ∈ l then some 0 else none
  fibre _ := l
  nodup _ := hl
  mem_fibre i j := by
    rw [Subsingleton.elim j 0]
    change _ ↔ (if i ∈ l then some 0 else none) = some 0
    split_ifs with h
    · simp only [h, Fin.isValue]
    · simp only [h]

/-- The injective map `[1] → [n]` with the values `k` and `k + 1`. -/
def semiSimplexSegalInclusion (n : ℕ) (k : Fin n) : ⦋1⦌ₛ ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm <| OrderEmbedding.ofStrictMono
    (fun j : Fin 2 => (⟨k + j, by omega⟩ : Fin (n + 1))) fun a b h => by
      simp only [Fin.lt_def] at h ⊢; omega

end CategoryTheory

namespace SSet

variable {C : SSet.{u}}

/-- The vertex `⟨n⟩` of the nerve of `Assoc`. -/
abbrev assVertex (n : ℕ) : assNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (show Assoc from n))

/-- A morphism of `Assoc` as an edge of the nerve. -/
abbrev assEdge {m n : ℕ} (f : Ass.Hom m n) : assNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (X₀ := show Assoc from m) (X₁ := show Assoc from n) f)

/-- `q` is a monoidal ∞-category: a cocartesian fibration whose total space is an ∞-operad over the
finite pointed sets, and which carries inert edges to inert edges. -/
def IsMonoidalInfinityCategory (q : C ⟶ assNerve.{u}) : Prop :=
  IsCocartesianFibration q ∧ IsInfinityOperad (q ≫ assProj) ∧
    ∀ e, IsInertOver (q ≫ assProj) e → IsInertOver assProj (q.app _ e)

/-- The underlying ∞-category: the fibre of `q` over `⟨1⟩`. -/
abbrev monoidalUnderlying (q : C ⟶ assNerve.{u}) : SSet.{u} := fiber q (assVertex 1)

/-- The map from the fibre over `⟨1⟩` to the total space. -/
abbrev monoidalι (q : C ⟶ assNerve.{u}) : monoidalUnderlying q ⟶ C :=
  pullback.fst q (const (X := Δ[0]) (assVertex 1))

/-- The homotopy `H` from `F₀` to `F₁` lies over the edge `g`, and its edge at each vertex of `A` is
cocartesian. -/
def IsCocartesianTransportOver {A S : SSet.{u}} (q : C ⟶ S) (g : S _⦋1⦌) (F₀ F₁ : A ⟶ C)
    (H : A ⊗ Δ[1] ⟶ C) : Prop :=
  lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = F₀ ∧
    lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = F₁ ∧
    H ≫ q = snd _ _ ≫ yonedaEquiv.symm g ∧
    ∀ a : A _⦋0⦌, IsCocartesianEdge q (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))

/-- A tensor product and a unit object for `q`, as functors that arise by cocartesian transport
along the morphisms `⟨2⟩ → ⟨1⟩` and `⟨0⟩ → ⟨1⟩` of `Assoc`. -/
structure MonoidalTensorUnit (q : C ⟶ assNerve.{u}) where
  /-- The unit object. -/
  unit : (monoidalUnderlying q) _⦋0⦌
  unit_transport : ∃ e : C _⦋1⦌, q.app _ (C.δ 1 e) = assVertex 0 ∧
    C.δ 0 e = (monoidalι q).app _ unit ∧
      q.app _ e = assEdge (Ass.ofOrdering (m := 0) [] List.nodup_nil) ∧
    IsCocartesianEdge q e
  /-- The object of the total space whose two components are the given ones. -/
  pair : monoidalUnderlying q ⊗ monoidalUnderlying q ⟶ C
  /-- The tensor product. -/
  tensor : monoidalUnderlying q ⊗ monoidalUnderlying q ⟶ monoidalUnderlying q
  transport_fst : ∃ H, IsCocartesianTransportOver q
    (assEdge (Ass.ofOrdering (m := 2) [0] (List.nodup_singleton _))) pair (fst _ _ ≫ monoidalι q) H
  transport_snd : ∃ H, IsCocartesianTransportOver q
    (assEdge (Ass.ofOrdering (m := 2) [1] (List.nodup_singleton _))) pair (snd _ _ ≫ monoidalι q) H
  transport_tensor : ∃ H, IsCocartesianTransportOver q
    (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) pair (tensor ≫ monoidalι q) H

variable {q : C ⟶ assNerve.{u}} (T : MonoidalTensorUnit q)

/-- Some object `d` is inverse to `c`: in the homotopy category `c ⊗ d` and `d ⊗ c` are isomorphic
to the unit object. -/
def IsInvertibleObject (c : (monoidalUnderlying q) _⦋0⦌) : Prop :=
  ∃ d, Nonempty (hoObj (T.tensor.app _ (c, d)) ≅ hoObj T.unit) ∧
    Nonempty (hoObj (T.tensor.app _ (d, c)) ≅ hoObj T.unit)

/-- The full subcategory of the invertible objects. -/
def picardSubcategory : (monoidalUnderlying q).Subcomplex :=
  fullSubcomplex _ (IsInvertibleObject T)

/-- The functor `x ↦ x ⊗ c`. -/
def tensorRight (c : (monoidalUnderlying q) _⦋0⦌) : monoidalUnderlying q ⟶ monoidalUnderlying q :=
  lift (𝟙 _) (const c) ≫ T.tensor

/-- `h` is an internal hom from `c` to `d`, with the evaluation `ev : h ⊗ c → d`.  In the homotopy
category of the diagrams of every shape `K` the morphisms from `E` to the constant diagram `h`
correspond by `ev` to those from `E ⊗ c` to the constant diagram `d`. -/
def IsInternalHom (c d h : (monoidalUnderlying q) _⦋0⦌)
    (ev : Edge ((tensorRight T c).app _ h) d) : Prop :=
  ∀ K : SSet.{u}, let Δ := curry (snd K (monoidalUnderlying q))
    ∃ hK : (hoFunctor.map ((ihom K).map (tensorRight T c))).toFunctor.obj (hoObj (Δ.app _ h)) =
        hoObj (Δ.app _ ((tensorRight T c).app _ h)),
      ∀ E, Function.Bijective fun f : E ⟶ hoObj (Δ.app _ h) =>
        (hoFunctor.map ((ihom K).map (tensorRight T c))).toFunctor.map f ≫ eqToHom hK ≫
          Truncated.HomotopyCategory.homMk (ev.map Δ).toTruncated

/-- The semisimplicial objects in `C`. -/
abbrev SemiSimplicialObjectIn (C : SSet.{u}) : Type u :=
  nerve (AsSmall.{u} SemiSimplexCategoryᵒᵖ) ⟶ C

/-- The semisimplicial object `X` is a nonunital monoid object: the maps `X_n → X_1` for the edges
from `k` to `k + 1` make `X_n` the product of `n` copies of `X_1`. -/
def IsNonunitalMonoidObject (X : SemiSimplicialObjectIn C) : Prop :=
  ∀ n : ℕ, IsProductCone ((AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙
    (hoFunctor.map X).toFunctor).mapCone
      (Fan.mk (op ⦋n⦌ₛ) fun k : Fin n => (semiSimplexSegalInclusion n k).op))

variable (C) in
/-- The full subcategory of the nonunital monoid objects among the semisimplicial ones. -/
def nonunitalMonoidObjects :
    ((ihom (nerve (AsSmall.{u} SemiSimplexCategoryᵒᵖ))).obj C).Subcomplex :=
  fullSubcomplex _ fun F => IsNonunitalMonoidObject (homOfVertex F)

/-- The edge `e` is cocartesian and lies over an inert edge of the nerve of `Δᵒᵖ`. -/
def IsPlanarInertEdge {O : SSet.{u}} (q : O ⟶ deltaOpNerve.{u}) (e : O _⦋1⦌) : Prop :=
  IsInertDeltaOpEdge (q.app _ e) ∧ IsCocartesianEdge q e

/-- The nerve of the category with one object whose endomorphisms are the monoid `M`. -/
abbrev monoidClassifyingSpace (M : Type u) [Monoid M] : SSet.{u} := nerve (SingleObj M)

end SSet

namespace HSpace

open ContinuousMap

variable (X : Type u) [TopologicalSpace X] [HSpace X]

/-- The two products of three points are homotopic, as maps from `X × X × X` to `X`, relative to the
triple of the unit `e`. -/
def IsHomotopyAssociative : Prop :=
  HomotopicRel (⟨fun p : X × X × X => hmul (hmul (p.1, p.2.1), p.2.2), by fun_prop⟩ : C(_, X))
    ⟨fun p => hmul (p.1, hmul p.2), by fun_prop⟩ {(e, e, e)}

/-- The multiplication is associative up to homotopy, and a map `χ` that fixes the unit `e` gives
inverses on both sides up to homotopy relative to `e`. -/
def IsHGroup : Prop :=
  IsHomotopyAssociative X ∧ ∃ χ : C(X, X), χ e = e ∧
    HomotopicRel (hmul.comp ((ContinuousMap.id X).prodMk χ)) (const X e) {e} ∧
    HomotopicRel (hmul.comp (χ.prodMk (ContinuousMap.id X))) (const X e) {e}

end HSpace
