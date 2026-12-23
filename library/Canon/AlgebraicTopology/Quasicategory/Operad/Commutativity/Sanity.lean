import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.SSet.HomotopyEdge
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the components of a homotopy and their invertibility

A homotopy `H` between maps `f g : X ⟶ Y` of simplicial sets has a component at every vertex
`x` of `X`: the edge of `Y` from `f x` to `g x` that `x` traces. It is the value of the map
`X ⊗ Δ[1] ⟶ Y` on the edge `{x} × Δ[1]`, and for a homotopy that does not move it is the
identity edge.

The homotopy of nerves attached to a natural transformation `α` has the morphisms `α.app c` as
its components, and it is componentwise invertible exactly when `α` is a natural isomorphism.
The components of any homotopy into a nerve form a natural family, and every homotopy into the
nerve of a groupoid is componentwise invertible.

Commuting objects. In a monoidal category the two products `X ⊗ Y` and `Y ⊗ X` form a family
indexed by the two-point set. In a braided monoidal category the braiding and the identity give
a componentwise invertible homotopy from this family to the constant family at `Y ⊗ X`. A
componentwise invertible homotopy from the family to any constant family makes the two products
isomorphic, so there is none for the two letters of the monoid of words in two letters.

Examples. The unit of an equivalence of categories gives a componentwise invertible homotopy.
Multiplication by an integer `k` is a natural transformation of the identity functor of the
one-object category of the monoid `ℤ`; its homotopy is componentwise invertible exactly for
`k = 1` and `k = -1`, and for `k = 2` the component is not the identity edge. The successor
map is a loop of the one-object category of the monoid of maps `ℕ → ℕ`; its homotopy is not
componentwise invertible, although the predecessor map is an inverse of its component on one
side. The transformation from the identity functor of `Fin 2` to the constant functor at `1`
gives a homotopy to a constant map that is not componentwise invertible, although its component
at `1` is invertible.
-/

namespace SSet.CommutativitySanity

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

/-! ### Components in any simplicial set -/

section General

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

/-- The component of a homotopy `H` at a vertex `x` is the value of the map `X ⊗ Δ[1] ⟶ Y` on
the edge of `X ⊗ Δ[1]` formed by the degenerate edge at `x` and the nondegenerate edge of
`Δ[1]`. -/
theorem edge_component (H : Homotopy f g) (x : X _⦋0⦌) :
    (H.component x).edge = H.h.app (op ⦋1⦌) (X.σ 0 x, stdSimplex.objMk₁ 1) :=
  rfl

/-- The component of a homotopy `H` at a vertex `x`, as a map `Δ[1] ⟶ Y`, is the restriction
of `H` to `{x} × Δ[1]`. -/
theorem yonedaEquiv_symm_edge_component (H : Homotopy f g) (x : X _⦋0⦌) :
    yonedaEquiv.symm (H.component x).edge = lift (const x) (𝟙 Δ[1]) ≫ H.h :=
  Homotopy.yonedaEquiv_symm_h_zero H x

/-- A homotopy from a map `f` to itself that does not depend on the coordinate in `Δ[1]` has
the identity edges as its components. -/
theorem component_of_h_eq_fst_comp {f : X ⟶ Y} (H : Homotopy f f) (hH : H.h = fst X Δ[1] ≫ f)
    (x : X _⦋0⦌) : H.component x = Edge.id (f.app _ x) :=
  Edge.ext (Homotopy.h_zero_of_h_eq_fst_comp H hH x)

/-- A homotopy from a map to itself that does not depend on the coordinate in `Δ[1]` is
componentwise invertible. -/
theorem componentwiseInvertible_of_h_eq_fst_comp {f : X ⟶ Y} (H : Homotopy f f)
    (hH : H.h = fst X Δ[1] ≫ f) : H.ComponentwiseInvertible := fun x => by
  rw [component_of_h_eq_fst_comp H hH x]
  exact ⟨Edge.InvStruct.invStructId _⟩

/-- Every map has a componentwise invertible homotopy to itself. -/
theorem exists_componentwiseInvertible (f : X ⟶ Y) :
    ∃ H : Homotopy f f, H.ComponentwiseInvertible :=
  ⟨RelativeMorphism.Homotopy.refl _, componentwiseInvertible_of_h_eq_fst_comp _ rfl⟩

end General

/-! ### Homotopies of nerves -/

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

/-- The component of the homotopy attached to a natural transformation `α`, at the vertex of
an object `c`, is the arrow `α.app c`. -/
theorem edge_component_nerveHomotopy (α : F ⟶ G) (x : ComposableArrows C 0) :
    ((nerveHomotopy α).component x).edge = ComposableArrows.mk₁ (α.app (nerveEquiv x)) :=
  nerveHomotopy_h_zero α x

/-- Under the bijection between the edges of a nerve and the morphisms of the category, the
component of the homotopy attached to `α` at the vertex of `c` is the morphism `α.app c`. -/
theorem homEquiv_component_nerveHomotopy (α : F ⟶ G) (x : ComposableArrows C 0) :
    nerve.homEquiv ((nerveHomotopy α).component x) = α.app (nerveEquiv x) :=
  homEquiv_eq_of_edge_eq _ _ (nerveHomotopy_h_zero α x)

/-- The homotopy attached to a natural transformation is componentwise invertible exactly
when every value of the transformation is an isomorphism. -/
theorem componentwiseInvertible_nerveHomotopy_iff (α : F ⟶ G) :
    (nerveHomotopy α).ComponentwiseInvertible ↔ ∀ c : C, IsIso (α.app c) :=
  ⟨fun h c => (nonempty_invStruct_iff_isIso_app α (nerveEquiv.symm c) _ rfl).1 (h _),
    fun h x => (nonempty_invStruct_iff_isIso_app α x _ rfl).2 (h _)⟩

/-- The homotopy attached to a natural transformation is componentwise invertible exactly
when the transformation is a natural isomorphism. -/
theorem componentwiseInvertible_nerveHomotopy_iff_isIso (α : F ⟶ G) :
    (nerveHomotopy α).ComponentwiseInvertible ↔ IsIso α :=
  (componentwiseInvertible_nerveHomotopy_iff α).trans (NatTrans.isIso_iff_isIso_app α).symm

/-- The unit of an equivalence of categories gives a componentwise invertible homotopy from
the identity to the composite of the two functors. -/
theorem componentwiseInvertible_nerveHomotopy_unit (e : C ≌ D) :
    (nerveHomotopy e.unit).ComponentwiseInvertible :=
  (componentwiseInvertible_nerveHomotopy_iff_isIso _).2 inferInstance

variable {K : SSet.{max u v}} {φ ψ : K ⟶ nerve D}

/-- The component of a homotopy into a nerve at a vertex is the edge that the vertex traces
under the combinatorial homotopy. -/
theorem component_eq_homotopyEdge (H : Homotopy φ ψ) (x : K _⦋0⦌) :
    H.component x = homotopyEdge H.toSimplicialObjectHomotopy x :=
  rfl

/-- A homotopy between two maps into a nerve is componentwise invertible exactly when the
morphism of every component is an isomorphism. -/
theorem componentwiseInvertible_iff_isIso_homEquiv (H : Homotopy φ ψ) :
    H.ComponentwiseInvertible ↔ ∀ x : K _⦋0⦌, IsIso (nerve.homEquiv (H.component x)) :=
  forall_congr' fun _ => nonempty_invStruct_iff_isIso_homEquiv _

/-- The components of a homotopy between two maps into a nerve are natural: for an edge `e`
from `x` to `y` of the source, the image of `e` under the first map followed by the component
at `y` is the component at `x` followed by the image of `e` under the second map. -/
theorem homEquiv_map_comp_homEquiv_component (H : Homotopy φ ψ) {x y : K _⦋0⦌}
    (e : K.Edge x y) :
    nerve.homEquiv (e.map φ) ≫ nerve.homEquiv (H.component y) =
      nerve.homEquiv (H.component x) ≫ nerve.homEquiv (e.map ψ) :=
  homEquiv_map_comp_homotopyEdge H.toSimplicialObjectHomotopy e

/-- Every homotopy between two maps into the nerve of a groupoid is componentwise
invertible. -/
theorem componentwiseInvertible_of_groupoid {E : Type u} [Groupoid.{v} E] {φ ψ : K ⟶ nerve E}
    (H : Homotopy φ ψ) : H.ComponentwiseInvertible := fun _ =>
  (nerve.nonempty_invStruct_iff _).2 inferInstance

end Nerve

/-! ### The two products of a pair of objects -/

section Products

variable {M : Type} [Category.{0} M] [MonoidalCategory M]

/-- The two products `X ⊗ Y` and `Y ⊗ X` of a pair of objects of a monoidal category, as a
family indexed by the two-point set. -/
def products (X Y : M) : Discrete Bool ⥤ M :=
  Discrete.functor fun b => cond b (Y ⊗ X) (X ⊗ Y)

/-- If the family of the two products of `X` and `Y` has a componentwise invertible homotopy
to the constant family at an object `E`, then `X ⊗ Y` and `Y ⊗ X` are isomorphic: the two
components are isomorphisms onto `E`. -/
theorem nonempty_iso_of_componentwiseInvertible {X Y E : M}
    (H : Homotopy (nerveMap (products X Y)) (nerveMap ((Functor.const (Discrete Bool)).obj E)))
    (hH : H.ComponentwiseInvertible) : Nonempty (X ⊗ Y ≅ Y ⊗ X) := by
  have h := (componentwiseInvertible_iff_isIso_homEquiv H).1 hH
  have h0 := h (ComposableArrows.mk₀ (Discrete.mk false))
  have h1 := h (ComposableArrows.mk₀ (Discrete.mk true))
  exact ⟨@asIso _ _ (X ⊗ Y) E (nerve.homEquiv (H.component (ComposableArrows.mk₀ ⟨false⟩))) h0 ≪≫
    (@asIso _ _ (Y ⊗ X) E (nerve.homEquiv (H.component (ComposableArrows.mk₀ ⟨true⟩))) h1).symm⟩

/-- In the monoidal category of words in two letters, with no morphisms but identities, the
family of the two products of the two letters has no componentwise invertible homotopy to a
constant family: the words `ab` and `ba` are different. -/
theorem not_componentwiseInvertible_letters {E : Discrete (FreeMonoid (Fin 2))}
    (H : Homotopy (nerveMap (products (Discrete.mk (FreeMonoid.of (0 : Fin 2)))
      (Discrete.mk (FreeMonoid.of (1 : Fin 2)))))
      (nerveMap ((Functor.const (Discrete Bool)).obj E))) : ¬ H.ComponentwiseInvertible := by
  intro hH
  obtain ⟨e⟩ := nonempty_iso_of_componentwiseInvertible H hH
  have h : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 = FreeMonoid.of 1 * FreeMonoid.of 0 :=
    Discrete.eq_of_hom e.hom
  have h' : [(0 : Fin 2), 1] = [1, 0] := congrArg FreeMonoid.toList h
  exact absurd h' (by decide)

variable [BraidedCategory M]

/-- The braiding `X ⊗ Y ⟶ Y ⊗ X` and the identity of `Y ⊗ X`, as a natural transformation from
the family of the two products to the constant family at `Y ⊗ X`. -/
def toSwapped (X Y : M) : products X Y ⟶ (Functor.const (Discrete Bool)).obj (Y ⊗ X) :=
  Discrete.natTrans fun b => Bool.rec (motive := fun c => (cond c (Y ⊗ X) (X ⊗ Y) ⟶ Y ⊗ X))
    (β_ X Y).hom (𝟙 (Y ⊗ X)) b.as

/-- In a braided monoidal category the braiding gives a componentwise invertible homotopy from
the family of the two products of `X` and `Y` to the constant family at `Y ⊗ X`. -/
theorem componentwiseInvertible_nerveHomotopy_toSwapped (X Y : M) :
    (nerveHomotopy (toSwapped X Y)).ComponentwiseInvertible :=
  (componentwiseInvertible_nerveHomotopy_iff _).2 fun c => by
    obtain ⟨b⟩ := c
    cases b
    · exact inferInstanceAs (IsIso (β_ X Y).hom)
    · exact inferInstanceAs (IsIso (𝟙 (Y ⊗ X)))

/-- The component at the first point of the homotopy of the braiding is the braiding. -/
theorem homEquiv_component_toSwapped (X Y : M) :
    nerve.homEquiv ((nerveHomotopy (toSwapped X Y)).component
      (ComposableArrows.mk₀ (Discrete.mk false))) = (β_ X Y).hom :=
  homEquiv_component_nerveHomotopy (toSwapped X Y) _

end Products

/-! ### Multiplication by an integer -/

/-- The homotopy of multiplication by `k` on the one-object category of the monoid `ℤ` is
componentwise invertible exactly when `k` is `1` or `-1`. -/
theorem componentwiseInvertible_scaling_iff (k : ℤ) :
    (nerveHomotopy (scaling k)).ComponentwiseInvertible ↔ k = 1 ∨ k = -1 := by
  rw [componentwiseInvertible_nerveHomotopy_iff, ← Int.isUnit_iff]
  exact ⟨fun h => (isIso_scaling_app_iff k (SingleObj.star ℤ)).1 (h _),
    fun h c => (isIso_scaling_app_iff k c).2 h⟩

/-- The homotopy of multiplication by `-1` is componentwise invertible. -/
theorem componentwiseInvertible_scaling_neg_one :
    (nerveHomotopy (scaling (-1))).ComponentwiseInvertible :=
  (componentwiseInvertible_scaling_iff (-1)).2 (Or.inr rfl)

/-- The homotopy of multiplication by `2` is not componentwise invertible. -/
theorem not_componentwiseInvertible_scaling_two :
    ¬ (nerveHomotopy (scaling 2)).ComponentwiseInvertible := fun h =>
  absurd ((componentwiseInvertible_scaling_iff 2).1 h) (by decide)

/-- The component of the homotopy of multiplication by `k` is the loop `k`. -/
theorem homEquiv_component_scaling (k : ℤ) (x : ComposableArrows (SingleObj ℤ) 0) :
    nerve.homEquiv ((nerveHomotopy (scaling k)).component x) = SingleObj.toEnd ℤ k :=
  homEquiv_component_nerveHomotopy (scaling k) x

/-- The component of the homotopy of multiplication by `2` is a loop and is not the identity
edge. -/
theorem component_scaling_two_ne_id (x : ComposableArrows (SingleObj ℤ) 0) :
    (nerveHomotopy (scaling 2)).component x ≠ Edge.id _ := fun h => by
  have h1 := homEquiv_component_scaling 2 x
  rw [h] at h1
  have h2 : (1 : ℤ) = 2 := (nerve.homEquiv_id _).symm.trans h1
  exact absurd h2 (by decide)

/-! ### The successor map -/

/-- The component of the homotopy of the successor map has an inverse on one side: the edge of
the predecessor map composes with it to the identity edge. -/
theorem exists_compStruct_component_succTrans (x : ComposableArrows (Fin 1) 0) :
    ∃ inv, Nonempty (Edge.CompStruct ((nerveHomotopy succTrans).component x) inv (Edge.id _)) :=
  exists_compStruct_of_comp_eq_id _ _ _ (nerveHomotopy_h_zero succTrans x)
    (succTrans_app_comp_pred _)

/-- The homotopy of the successor map is not componentwise invertible: an inverse on one side
is not enough. -/
theorem not_componentwiseInvertible_succTrans :
    ¬ (nerveHomotopy succTrans).ComponentwiseInvertible := fun h =>
  not_isIso_succTrans_app 0 ((componentwiseInvertible_nerveHomotopy_iff succTrans).1 h 0)

/-! ### The transformation to the constant functor at `1` on `Fin 2` -/

/-- The component at the vertex `1` of the homotopy attached to `toOne` is invertible. -/
theorem nonempty_invStruct_component_toOne :
    Nonempty ((nerveHomotopy toOne).component (ComposableArrows.mk₀ 1)).InvStruct :=
  (nonempty_invStruct_iff_isIso_app toOne _ _ rfl).2 isIso_toOne_app_one

/-- The homotopy attached to `toOne` is not componentwise invertible: its component at the
vertex `0` is the morphism `0 ⟶ 1`, which has no inverse. -/
theorem not_componentwiseInvertible_toOne :
    ¬ (nerveHomotopy toOne).ComponentwiseInvertible := fun h =>
  not_isIso_toOne_app_zero ((componentwiseInvertible_nerveHomotopy_iff toOne).1 h 0)

end SSet.CommutativitySanity
