import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.NerveTypeColimit
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Order.Lattice.Nat

/-!
# Tests for colimit cocones in simplicial sets

* A colimit cocone with vertex `x` is constant at `x` over the end vertex of the interval.
* In the nerve of a preorder, colimit cocones are least upper bounds: a cocone with vertex `x`
  under a diagram is a colimit cocone exactly when `x` is a least upper bound of the vertices
  of the diagram.
* The nerve of a complete lattice has colimits of every shape; the nerve of the natural
  numbers has colimits of every shape with finitely many vertices, but the identity diagram of
  the nerve of the natural numbers has no colimit.
* A monotone map between preorders preserves colimits of a shape exactly when it preserves
  the least upper bounds of the diagrams of that shape; the successor map of the natural
  numbers preserves colimits of every shape that has a vertex and does not preserve colimits
  of a shape without vertices.
* The lower adjoint of a Galois connection between preorders preserves colimits of every
  shape.  The identity map preserves colimits of every shape, and so does a composite of two
  maps that preserve them; the constant map of the natural numbers at `c` preserves colimits
  of a shape without vertices exactly when `c = 0`.
* In the nerve of a partial order the vertex of a colimit cocone is determined by the cocone;
  under a diagram without vertices in the nerve of the natural numbers the constant cocone at
  `c` is a colimit cocone exactly when `c = 0`.
* Under a diagram without vertices the colimit cocones are the strongly initial vertices, so
  a simplicial set has colimits of such a shape exactly when it has a strongly initial vertex;
  the nerve of the multiplicative monoid of natural numbers has none, although its vertex has
  an edge to every vertex.
* In the nerve of a category `D`, the map given by a cocone under a functor `J ⥤ D` is a
  colimit cocone exactly when the cocone is a colimit cocone in the sense of category theory;
  so the nerve of `D` has the colimits indexed by the nerve of `J` exactly when `D` has the
  colimits indexed by `J`, and the nerve of a functor preserves them exactly when the functor
  does.
* For an arbitrary indexing simplicial set `K`, a cocone in the nerve of `D` is a colimit
  cocone exactly when its legs are universal among the families of morphisms that are
  compatible with the edges of `K`.
* The nerve of the category of types has the colimits indexed by every simplicial set with a
  small set of vertices; the constant cocone at a type `Y` is a colimit cocone exactly when
  `Y` is empty or the indexing simplicial set is connected; and adding a fixed nonempty type,
  `X ↦ W ⊕ X`, preserves the colimits indexed by `K` exactly when `K` is connected; coproducts
  of families indexed by a set and pushouts are examples.
* A category has the colimits indexed by `J`, as a nerve, exactly when the constant diagram
  functor has a left adjoint.
* In a slice of an ∞-category over a diagram, a cocone that projects to a colimit cocone is a
  colimit cocone, colimits exist as soon as the projected diagrams have them, and the projection
  preserves these (Proposition 1.2.13.8).
* The simplicial set of `2`-cocycles, which is no nerve, and its contractible ambient
  simplicial set of cochains show the notions beyond nerves.
-/

namespace InfinityCat.ColimitSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

variable {K C : SSet.{u}} {P : Type u} [Preorder P]

/-- A colimit cocone with vertex `x` is constant at `x` over the end vertex of the interval. -/
theorem ι₁_eq_const_of_isColimitCocone {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) : ι₁ ≫ h = const x := by
  obtain ⟨hx, -⟩ := hh
  exact hx

/-- In the nerve of a preorder, a map `h : K ⊗ Δ[1] ⟶ nerve P` is a colimit cocone with vertex
`x` exactly when it ends at `x` and `x` is a least upper bound of the vertices of the diagram
that `h` starts from. -/
theorem isColimitCocone_nerve_iff (h : K ⊗ Δ[1] ⟶ nerve P) (x : P) :
    IsColimitCocone h (nerveEquiv.symm x) ↔
      ι₁ ≫ h = const (nerveEquiv.symm x) ∧
        IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((ι₀ ≫ h).app _ k)) x :=
  InfinityCat.isColimitCocone_nerve_iff h x

/-- In the nerve of a preorder, a diagram with a least upper bound `x` has a colimit cocone
with vertex `x`. -/
theorem exists_isColimitCocone_nerve (p : K ⟶ nerve P) (x : P)
    (hx : IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x) :
    ∃ h : K ⊗ Δ[1] ⟶ nerve P, ι₀ ≫ h = p ∧ IsColimitCocone h (nerveEquiv.symm x) :=
  InfinityCat.exists_isColimitCocone_nerve p x hx

/-- The nerve of a preorder has colimits of shape `K` exactly when the vertices of every
`K`-shaped diagram have a least upper bound. -/
theorem hasColimitsOfShape_nerve_iff (K : SSet.{u}) :
    HasColimitsOfShape K (nerve P) ↔
      ∀ p : K ⟶ nerve P, ∃ x : P, IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x :=
  InfinityCat.hasColimitsOfShape_nerve_iff K

/-- The nerve of a complete lattice has colimits of every shape. -/
theorem hasColimitsOfShape_nerve_of_completeLattice {L : Type u} [CompleteLattice L]
    (K : SSet.{u}) : HasColimitsOfShape K (nerve L) :=
  (hasColimitsOfShape_nerve_iff K).2 fun _ ↦ ⟨_, isLUB_sSup _⟩

/-- The nerve of the natural numbers has colimits of every shape with finitely many
vertices. -/
theorem hasColimitsOfShape_nerve_nat_of_finite (K : SSet.{0}) [Finite (K _⦋0⦌)] :
    HasColimitsOfShape K (nerve ℕ) :=
  (hasColimitsOfShape_nerve_iff K).2 fun p ↦
    ⟨sSup (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)),
      isLUB_csSup' (Set.finite_range _).bddAbove⟩

/-- The identity diagram of the nerve of the natural numbers has no colimit. -/
theorem not_hasColimitsOfShape_nerve_nat : ¬ HasColimitsOfShape (nerve ℕ) (nerve ℕ) := by
  intro hK
  obtain ⟨x, hx⟩ := (hasColimitsOfShape_nerve_iff _).1 hK (𝟙 _)
  exact absurd (hx.1 ⟨nerveEquiv.symm (x + 1), nerveEquiv.apply_symm_apply _⟩) (by simp)

/-- The map of nerves induced by a monotone map `g` preserves colimits of shape `K` exactly
when `g` preserves the least upper bounds of the vertices of `K`-shaped diagrams. -/
theorem preservesColimitsOfShape_nerveMap_iff {Q : Type u} [Preorder Q] (g : P → Q)
    (hg : Monotone g) (K : SSet.{u}) :
    PreservesColimitsOfShape K (nerveMap hg.functor) ↔
      ∀ (p : K ⟶ nerve P) (x : P),
        IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x →
          IsLUB (Set.range fun k : K _⦋0⦌ ↦ g (nerveEquiv (p.app _ k))) (g x) :=
  InfinityCat.preservesColimitsOfShape_nerveMap_iff g hg K

/-- The successor map of the natural numbers preserves colimits of every shape that has a
vertex: it commutes with least upper bounds of nonempty families. -/
theorem preservesColimitsOfShape_nerveMap_succ (K : SSet.{0}) [Nonempty (K _⦋0⦌)]
    (hs : Monotone fun n : ℕ ↦ n + 1) : PreservesColimitsOfShape K (nerveMap hs.functor) := by
  rw [preservesColimitsOfShape_nerveMap_iff]
  intro p x hx
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact Nat.succ_le_succ (hx.1 ⟨k, rfl⟩)
  · intro y hy
    obtain ⟨k₀⟩ := ‹Nonempty (K _⦋0⦌)›
    obtain _ | y := y
    · exact absurd (hy ⟨k₀, rfl⟩) (by simp)
    · exact Nat.succ_le_succ (hx.2 (by
        rintro _ ⟨k, rfl⟩
        exact Nat.le_of_succ_le_succ (hy ⟨k, rfl⟩)))

/-- The successor map of the natural numbers does not preserve colimits of a shape without
vertices: it does not send the least element to the least element. -/
theorem not_preservesColimitsOfShape_nerveMap_succ (K : SSet.{0}) [IsEmpty (K _⦋0⦌)]
    (hs : Monotone fun n : ℕ ↦ n + 1) : ¬ PreservesColimitsOfShape K (nerveMap hs.functor) := by
  rw [preservesColimitsOfShape_nerveMap_iff]
  intro hK
  have h := hK (const (nerveEquiv.symm 0)) 0
    ⟨by rintro _ ⟨k, rfl⟩; exact isEmptyElim k, fun y _ ↦ Nat.zero_le y⟩
  have h0 : (0 : ℕ) ∈ upperBounds (Set.range fun k : K _⦋0⦌ ↦
      nerveEquiv ((const (nerveEquiv.symm 0) : K ⟶ nerve ℕ).app _ k) + 1) := by
    rintro _ ⟨k, rfl⟩
    exact isEmptyElim k
  exact absurd (h.2 h0) (by simp)

/-- The lower adjoint of a Galois connection between preorders preserves colimits of every
shape: a left adjoint preserves least upper bounds. -/
theorem preservesColimitsOfShape_nerveMap_of_galoisConnection {Q : Type u} [Preorder Q]
    {l : P → Q} {r : Q → P} (gc : GaloisConnection l r) (K : SSet.{u}) :
    PreservesColimitsOfShape K (nerveMap gc.monotone_l.functor) := by
  rw [preservesColimitsOfShape_nerveMap_iff]
  intro p x hx
  have h := gc.isLUB_l_image hx
  rwa [← Set.range_comp] at h

/-- The constant map of the natural numbers at `c` preserves colimits of a shape without
vertices exactly when `c` is the least element. -/
theorem preservesColimitsOfShape_nerveMap_const_iff (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] (c : ℕ)
    (hc : Monotone fun _ : ℕ ↦ c) : PreservesColimitsOfShape K (nerveMap hc.functor) ↔ c = 0 := by
  rw [preservesColimitsOfShape_nerveMap_iff]
  constructor
  · intro hK
    have h := hK (const (nerveEquiv.symm 0)) 0
      ⟨by rintro _ ⟨k, rfl⟩; exact isEmptyElim k, fun y _ ↦ Nat.zero_le y⟩
    exact Nat.le_zero.1 (h.2 (by rintro _ ⟨k, rfl⟩; exact isEmptyElim k))
  · rintro rfl p x -
    exact ⟨by rintro _ ⟨k, rfl⟩; exact le_rfl, fun y _ ↦ Nat.zero_le y⟩

/-- The identity map preserves colimits of every shape. -/
theorem preservesColimitsOfShape_id (K C : SSet.{u}) : PreservesColimitsOfShape K (𝟙 C) := by
  intro h x hh
  simpa using hh

/-- A composite of two maps that preserve colimits of shape `K` preserves them. -/
theorem preservesColimitsOfShape_comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesColimitsOfShape K F) (hG : PreservesColimitsOfShape K G) :
    PreservesColimitsOfShape K (F ≫ G) := by
  intro h x hh
  simpa using hG _ _ (hF h x hh)

/-- In the nerve of a partial order the vertex of a colimit cocone is determined by the
cocone: the least upper bound is unique. -/
theorem eq_of_isColimitCocone_nerve {Q : Type u} [PartialOrder Q] (h : K ⊗ Δ[1] ⟶ nerve Q)
    {x y : Q} (hx : IsColimitCocone h (nerveEquiv.symm x))
    (hy : IsColimitCocone h (nerveEquiv.symm y)) : x = y :=
  ((isColimitCocone_nerve_iff h x).1 hx).2.unique ((isColimitCocone_nerve_iff h y).1 hy).2

/-- Under a diagram without vertices in the nerve of the natural numbers, the constant cocone
at `c` is a colimit cocone exactly when `c` is the least element: the cocone at `1` is not. -/
theorem isColimitCocone_const_nerve_nat_iff (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] (c : ℕ) :
    IsColimitCocone (const (nerveEquiv.symm c) : K ⊗ Δ[1] ⟶ nerve ℕ) (nerveEquiv.symm c) ↔
      c = 0 := by
  rw [isColimitCocone_nerve_iff]
  constructor
  · rintro ⟨-, h⟩
    exact Nat.le_zero.1 (h.2 (by rintro _ ⟨k, rfl⟩; exact isEmptyElim k))
  · rintro rfl
    exact ⟨rfl, by rintro _ ⟨k, rfl⟩; exact isEmptyElim k, fun y _ ↦ Nat.zero_le y⟩

/-- Under a diagram without vertices, a map `h : K ⊗ Δ[1] ⟶ C` is a colimit cocone with vertex
`x` exactly when `x` is a strongly initial vertex of `C`. -/
theorem isColimitCocone_iff_isStronglyInitial_of_isEmpty [IsEmpty (K _⦋0⦌)]
    (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) : IsColimitCocone h x ↔ IsStronglyInitial x :=
  InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty h x

/-- A simplicial set has colimits of a shape without vertices exactly when it has a strongly
initial vertex. -/
theorem hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty [IsEmpty (K _⦋0⦌)] :
    HasColimitsOfShape K C ↔ ∃ x : C _⦋0⦌, IsStronglyInitial x :=
  InfinityCat.hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty

/-- The nerve of the multiplicative monoid of natural numbers has no colimit of a diagram
without vertices: its only vertex has an edge to every vertex, but the edges given by `0` and
`1` are not homotopic. -/
theorem not_hasColimitsOfShape_nerve_singleObj_nat (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] :
    ¬ HasColimitsOfShape K (nerve (SingleObj ℕ)) := by
  rw [hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty]
  rintro ⟨x, hx⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  have h01 : SingleObj.toEnd ℕ 0 = SingleObj.toEnd ℕ 1 :=
    hom_ext_of_nerve_boundary_two_extension (hx 1) _ _
  exact absurd ((SingleObj.toEnd ℕ).injective h01) (by decide)

section Categories

universe v

variable {J D D' : Type u} [Category.{v} J] [Category.{v} D] [Category.{v} D']

/-- In the nerve of a category, the map given by a cocone `c` under a functor `F : J ⥤ D` is
a colimit cocone with vertex the point of `c` exactly when `c` is a colimit cocone of `F` in
the sense of category theory. -/
theorem isColimitCocone_nerveCocone_iff {F : J ⥤ D} (c : Limits.Cocone F) :
    IsColimitCocone (nerveCocone c) (nerveEquiv.symm c.pt) ↔ Nonempty (Limits.IsColimit c) :=
  InfinityCat.isColimitCocone_nerveCocone_iff c

/-- The nerve of a category `D` has the colimits indexed by the nerve of `J` exactly when `D`
has the colimits indexed by `J`. -/
theorem hasColimitsOfShape_nerve_nerve_iff :
    HasColimitsOfShape (nerve J) (nerve D) ↔ Limits.HasColimitsOfShape J D :=
  InfinityCat.hasColimitsOfShape_nerve_nerve_iff

/-- The nerve of a functor `G` preserves the colimits indexed by the nerve of `J` exactly
when `G` preserves the colimits indexed by `J`. -/
theorem preservesColimitsOfShape_nerve_nerveMap_iff (G : D ⥤ D') :
    PreservesColimitsOfShape (nerve J) (nerveMap G) ↔ Limits.PreservesColimitsOfShape J G :=
  InfinityCat.preservesColimitsOfShape_nerve_nerveMap_iff G

end Categories

section Families

universe v w

variable {D : Type (max w v)} [Category.{v} D] {K : SSet.{max w v}} {p : K ⟶ nerve D}

/-- For an arbitrary indexing simplicial set `K`: a map `h : K ⊗ Δ[1] ⟶ nerve D` that
restricts to `p` over the vertex `0`, is constant at an object `a` over the vertex `1` and has
the morphisms `α k` as its edges at the vertices of `K` is a colimit cocone exactly when every
family of morphisms `β k` to an object `b` from the images of the vertices of `K` that is
compatible with the edges of `K` factors uniquely through `α`. -/
theorem isColimitCocone_nerve_iff_of_legs (h : K ⊗ Δ[1] ⟶ nerve D) (hp : ι₀ ≫ h = p) {a : D}
    (hx : ι₁ ≫ h = const (nerveEquiv.symm a)) {α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a}
    (hα : ∀ k, h.app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max w v}))) :
      (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k)) :
    IsColimitCocone h (nerveEquiv.symm a) ↔
      ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
          ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k :=
  InfinityCat.isColimitCocone_nerve_iff_of_legs h hp hx hα

end Families

section Types

/-- The nerve of the category of types has the colimits indexed by every simplicial set whose
set of vertices is small. -/
theorem hasColimitsOfShape_nerve_type (K : SSet.{u + 1}) [Small.{u} (K _⦋0⦌)] :
    HasColimitsOfShape K (nerve (Type u)) :=
  InfinityCat.hasColimitsOfShape_nerve_type K

/-- The constant cocone at a type `Y`, on the constant diagram at `Y` indexed by `K`, is a
colimit cocone exactly when `Y` is empty or `K` is connected. -/
theorem isColimitCocone_const_type_iff (K : SSet.{u + 1}) (Y : Type u) :
    IsColimitCocone (const (nerveEquiv.symm Y) : K ⊗ Δ[1] ⟶ nerve (Type u))
      (nerveEquiv.symm Y) ↔ IsEmpty Y ∨ K.IsConnected :=
  InfinityCat.isColimitCocone_const_type_iff K Y

/-- For a functor `Γ` from types to types that is, naturally in `X`, the disjoint union of a
fixed nonempty type `W` and `X`, the nerve of `Γ` preserves the colimits indexed by `K`
exactly when `K` is connected. -/
theorem preservesColimitsOfShape_nerveMap_sum_iff (K : SSet.{u + 1}) (Γ : Type u ⥤ Type u)
    {W : Type u} [Nonempty W] (e : ∀ X : Type u, Γ.obj X ≃ W ⊕ X)
    (he : ∀ {X Y : Type u} (f : X ⟶ Y) (z : Γ.obj X),
      e Y (Γ.map f z) = Sum.map id f (e X z)) :
    PreservesColimitsOfShape K (nerveMap Γ) ↔ K.IsConnected :=
  InfinityCat.preservesColimitsOfShape_nerveMap_sum_iff K Γ e he

end Types

section TwoCocycles

open HigherCat

/-- The simplicial set of `2`-cocycles with values in `Bool` is an ∞-category and a Kan complex
with two triangles on the same boundary, so it is the nerve of no category. -/
theorem twoCocycles_kanComplex_not_nerve :
    KanComplex (twoCocycles : SSet.{0}) ∧ (twoCocycles : SSet.{0}).Quasicategory ∧
      ∃ s t : (twoCocycles : SSet.{0}) _⦋2⦌, s ≠ t ∧
        ∀ i, (twoCocycles : SSet.{0}).δ i s = (twoCocycles : SSet.{0}).δ i t :=
  ⟨kanComplex_twoCocycles, quasicategory_twoCocycles, exists_ne_triangle_twoCocycles⟩

/-- The extension conditions of dimensions `0` and `1` do not make an initial object: all
boundaries of edges and of triangles extend in the simplicial set of cocycles, and it has no
colimit of a diagram without vertices. -/
theorem not_hasColimitsOfShape_twoCocycles (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] :
    (∀ n ≤ 1, ∀ σ : (∂Δ[n + 1] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}),
      ∃ τ : Δ[n + 1] ⟶ (twoCocycles : SSet.{0}), ∂Δ[n + 1].ι ≫ τ = σ) ∧
    ¬ HasColimitsOfShape K (twoCocycles : SSet.{0}) := by
  refine ⟨twoCocycles_boundary.1, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1 h
  exact not_isStronglyInitial_twoCocycles x hx

/-- A diagram indexed by two points in the simplicial set of cocycles has no colimit: its only
vertex has, up to homotopy, one edge to itself, and is not the coproduct of two copies of
itself. -/
theorem not_hasColimitsOfShape_bool_twoCocycles :
    ¬ HasColimitsOfShape ((Functor.const SimplexCategoryᵒᵖ).obj Bool)
      (twoCocycles : SSet.{0}) := by
  intro h
  obtain ⟨g, x, -, hg⟩ := h (const ⟨twoCochains.zero _, fun _ ↦ rfl⟩)
  exact not_isColimitCocone_twoCocycles_bool g x hg

/-- In a Kan complex every cocone on a point is a colimit cocone, so a Kan complex has the
colimits indexed by a point; the cocycles are an example. -/
theorem hasColimitsOfShape_point_twoCocycles :
    (∀ (C : SSet.{u}) [KanComplex C], HasColimitsOfShape (Δ[0] : SSet.{u}) C ∧
      ∀ (h : Δ[0] ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₁ ≫ h = const x → IsColimitCocone h x) ∧
    HasColimitsOfShape (Δ[0] : SSet.{0}) (twoCocycles : SSet.{0}) := by
  refine ⟨fun C _ ↦ ⟨hasColimitsOfShape_stdSimplex_zero_of_kanComplex,
    fun h x ↦ isColimitCocone_of_kanComplex h x⟩, ?_⟩
  have := kanComplex_twoCocycles
  exact hasColimitsOfShape_stdSimplex_zero_of_kanComplex

/-- The contractible simplicial set of all `2`-cochains has the colimits of every shape, every
cocone in it being one. -/
theorem hasColimitsOfShape_twoCochains (K : SSet.{0}) :
    HasColimitsOfShape K twoCochains ∧
      ∀ (h : K ⊗ Δ[1] ⟶ twoCochains) (x : twoCochains _⦋0⦌), ι₁ ≫ h = const x →
        IsColimitCocone h x :=
  ⟨hasColimitsOfShape_of_trivialFibrations_toUnit trivialFibrations_toUnit_twoCochains K,
    fun _ _ hx ↦ isColimitCocone_of_trivialFibrations_toUnit
      trivialFibrations_toUnit_twoCochains hx⟩

/-- The inclusion of the cocycles into the cochains preserves the colimits of every shape and
does not reflect them; a constant map from the cochains to the cocycles preserves neither the
initial object nor coproducts of two points. -/
theorem preservesColimitsOfShape_twoCocycles_ι (K : SSet.{0})
    (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    PreservesColimitsOfShape K twoCocycles.ι ∧
      ¬ PreservesColimitsOfShape ((Functor.const SimplexCategoryᵒᵖ).obj Bool)
        (const v : twoCochains ⟶ (twoCocycles : SSet.{0})) ∧
      ∀ [IsEmpty (K _⦋0⦌)], ¬ PreservesColimitsOfShape K
        (const v : twoCochains ⟶ (twoCocycles : SSet.{0})) := by
  refine ⟨fun h x hh ↦ ?_, fun hP ↦ ?_, ?_⟩
  · obtain ⟨hx, -⟩ := hh
    refine isColimitCocone_of_trivialFibrations_toUnit trivialFibrations_toUnit_twoCochains ?_
    rw [← Category.assoc, hx, const_comp]
  · obtain ⟨h, x, -, hh⟩ := (hasColimitsOfShape_twoCochains _).1
      (const (twoCochains.zero (op ⦋0⦌)))
    exact not_isColimitCocone_twoCocycles_bool _ _ (hP h x hh)
  · intro hK hP
    obtain ⟨h, x, -, hh⟩ := (hasColimitsOfShape_twoCochains K).1
      (const (twoCochains.zero (op ⦋0⦌)))
    exact not_isStronglyInitial_twoCocycles _
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hP h x hh))

end TwoCocycles

section Coherence

/-- The colimit cocones under a diagram, when there is one, span a contractible Kan complex in
the simplicial set of all cocones: the colimit is unique up to a contractible space of
choices. -/
theorem contractible_colimitCocones {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    trivialFibrations (toUnit
      (fullSubcomplex (altSlice (ι₀ ≫ h)) {s | IsStronglyInitial s} : SSet.{u})) ∧
    KanComplex (fullSubcomplex (altSlice (ι₀ ≫ h)) {s | IsStronglyInitial s} : SSet.{u}) ∧
    ∀ (h' : K ⊗ Δ[1] ⟶ C) (x' : C _⦋0⦌) (hx' : ι₁ ≫ h' = const x'), IsColimitCocone h' x' ↔
      altSlice.coconeVertex h' x' hx' ∈
        (fullSubcomplex (altSlice (ι₀ ≫ h')) {s | IsStronglyInitial s}).obj (op ⦋0⦌) :=
  ⟨trivialFibrations_toUnit_colimitVertices hh,
    kanComplex_of_trivialFibrations_toUnit (trivialFibrations_toUnit_colimitVertices hh),
    fun h' x' hx' ↦ isColimitCocone_iff_mem_colimitVertices h' x' hx'⟩

/-- Two colimit cocones on the same diagram have vertices joined by an invertible edge. -/
theorem colimit_unique_up_to_equivalence {h h' : K ⊗ Δ[1] ⟶ C} {x x' : C _⦋0⦌}
    (hh : IsColimitCocone h x) (hh' : IsColimitCocone h' x') (e : ι₀ ≫ h = ι₀ ≫ h') :
    ∃ f : Edge x x', IsInvertibleEdge f :=
  IsColimitCocone.exists_isInvertibleEdge hh hh' e

/-- A colimit in the ambient simplicial set that belongs to a full simplicial subset is a
colimit there. -/
theorem isColimitCocone_fullSubcomplex {P : Set (C _⦋0⦌)}
    (h : K ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}))
    (x : (fullSubcomplex C P : SSet.{u}) _⦋0⦌)
    (hh : IsColimitCocone (h ≫ (fullSubcomplex C P).ι) x.1) : IsColimitCocone h x :=
  isColimitCocone_of_comp_fullSubcomplex_ι h x hh

/-- A trivial fibration preserves and reflects colimit cocones. -/
theorem isColimitCocone_comp_trivialFibration {D : SSet.{u}} {F : C ⟶ D}
    (hF : trivialFibrations F) :
    PreservesColimitsOfShape K F ∧ ∀ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₁ ≫ h = const x →
      (IsColimitCocone (h ≫ F) (F.app _ x) ↔ IsColimitCocone h x) :=
  ⟨preservesColimitsOfShape_of_trivialFibration hF K,
    fun _ _ hx ↦ isColimitCocone_comp_iff_of_trivialFibration hF hx⟩

/-- A colimit cocone is a colimit cocone in the sense of mapping spaces, in any simplicial
set; in the nerve of a category the converse holds. -/
theorem isColimitCocone_sset :
    (∀ (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌),
      IsColimitCocone (coconeCylinder c) (coconeApex c) → SSet.IsColimitCocone c) ∧
    ∀ (D : Type u) [Category.{u} D] (p : K ⟶ nerve D) (c : (coconeSpace p) _⦋0⦌),
      SSet.IsColimitCocone c ↔ IsColimitCocone (coconeCylinder c) (coconeApex c) :=
  ⟨fun _ _ hc ↦ hc.sset, fun _ _ _ c ↦ SSet.isColimitCocone_nerve_iff_infinityCat c⟩

/-- The projection from the category of objects over `a` to a category with colimits of shape
`J` preserves those colimits, also as a map of nerves. -/
theorem preservesColimitsOfShape_nerveMap_over_forget {J D : Type u} [SmallCategory J]
    [SmallCategory D] [Limits.HasColimitsOfShape J D] (a : D) :
    HasColimitsOfShape (nerve J) (nerve (Over a)) ∧
      PreservesColimitsOfShape (nerve J) (nerveMap (Over.forget a)) :=
  ⟨hasColimitsOfShape_nerve_nerve_iff.2 inferInstance,
    (preservesColimitsOfShape_nerve_nerveMap_iff _).2 inferInstance⟩

end Coherence

section Shapes

/-- A category has the colimits indexed by `J`, as a nerve, exactly when the constant diagram
functor has a left adjoint: the colimit is the left adjoint of the constant diagram. -/
theorem hasColimitsOfShape_nerve_iff_isRightAdjoint_const {J D : Type u} [SmallCategory J]
    [SmallCategory D] :
    HasColimitsOfShape (nerve J) (nerve D) ↔ (Functor.const J : D ⥤ J ⥤ D).IsRightAdjoint :=
  hasColimitsOfShape_nerve_nerve_iff.trans Limits.hasColimitsOfShape_iff_isRightAdjoint_const

/-- In a small category with coproducts indexed by `ι`, resp. with pushouts, the nerve has
colimits of families indexed by `ι`, resp. of spans, and the nerve of a functor preserves them
exactly when the functor does. -/
theorem hasColimitsOfShape_coproducts_pushouts {D D' : Type} [SmallCategory D] [SmallCategory D']
    (ι : Type) (G : D ⥤ D') :
    (Limits.HasCoproductsOfShape ι D → HasColimitsOfShape (nerve (Discrete ι)) (nerve D)) ∧
    (Limits.HasPushouts D → HasColimitsOfShape (nerve Limits.WalkingSpan) (nerve D)) ∧
    (PreservesColimitsOfShape (nerve (Discrete ι)) (nerveMap G) ↔
      Limits.PreservesColimitsOfShape (Discrete ι) G) ∧
    (PreservesColimitsOfShape (nerve Limits.WalkingSpan) (nerveMap G) ↔
      Limits.PreservesColimitsOfShape Limits.WalkingSpan G) :=
  ⟨fun _ ↦ hasColimitsOfShape_nerve_nerve_iff.2 inferInstance,
    fun _ ↦ hasColimitsOfShape_nerve_nerve_iff.2 inferInstance,
    preservesColimitsOfShape_nerve_nerveMap_iff G, preservesColimitsOfShape_nerve_nerveMap_iff G⟩

end Shapes

section Slices

variable {Y : SSet.{u}} [Quasicategory C] {t : Y ⟶ C}

/-- Proposition 1.2.13.8 (2): in a slice of an ∞-category over a diagram, a cocone whose image
in the ∞-category is a colimit cocone is a colimit cocone. -/
theorem isColimitCocone_altSliceOver {h : K ⊗ Δ[1] ⟶ altSliceOver t}
    {x : (altSliceOver t) _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hh : IsColimitCocone (h ≫ altSliceOver.forget t) ((altSliceOver.forget t).app _ x)) :
    IsColimitCocone h x :=
  hh.of_comp_forget hx

/-- Proposition 1.2.13.8 (1): a diagram in the slice whose image has a colimit has a colimit
lying over it, and the projection carries every colimit of the diagram to a colimit. -/
theorem exists_isColimitCocone_altSliceOver (p : K ⟶ altSliceOver t) {h₀ : K ⊗ Δ[1] ⟶ C}
    {x₀ : C _⦋0⦌} (hp₀ : ι₀ ≫ h₀ = p ≫ altSliceOver.forget t) (hh₀ : IsColimitCocone h₀ x₀) :
    (∃ (h : K ⊗ Δ[1] ⟶ altSliceOver t) (x : (altSliceOver t) _⦋0⦌), ι₀ ≫ h = p ∧
      IsColimitCocone h x ∧ h ≫ altSliceOver.forget t = h₀) ∧
    ∀ (h : K ⊗ Δ[1] ⟶ altSliceOver t) (x : (altSliceOver t) _⦋0⦌), ι₀ ≫ h = p →
      IsColimitCocone h x →
        IsColimitCocone (h ≫ altSliceOver.forget t) ((altSliceOver.forget t).app _ x) := by
  refine ⟨?_, fun h x hp hh ↦ ?_⟩
  · obtain ⟨h, x, hp, hh, e, -⟩ := altSliceOver.exists_isColimitCocone p hp₀ hh₀
    exact ⟨h, x, hp, hh, e⟩
  · subst hp
    exact altSliceOver.isColimitCocone_comp_forget hh hp₀ hh₀

/-- An ∞-category with colimits of shape `K` has slices with colimits of shape `K` and
projections that preserve them. -/
theorem hasColimitsOfShape_altSliceOver (hC : HasColimitsOfShape K C) :
    HasColimitsOfShape K (altSliceOver t) ∧
      PreservesColimitsOfShape K (altSliceOver.forget t) :=
  ⟨hC.altSliceOver t, hC.preservesColimitsOfShape_forget t⟩

/-- The slices of the cocycles over their vertex are an example that is no nerve. -/
theorem hasColimitsOfShape_altSliceOver_twoCocycles
    (v : (HigherCat.twoCocycles : SSet.{0}) _⦋0⦌) :
    HasColimitsOfShape (Δ[0] : SSet.{0}) (altSliceOver (const v : Δ[0] ⟶ _)) ∧
      PreservesColimitsOfShape (Δ[0] : SSet.{0})
        (altSliceOver.forget (const v : Δ[0] ⟶ _)) := by
  have := HigherCat.quasicategory_twoCocycles
  have h := hasColimitsOfShape_point_twoCocycles.{0}.2
  exact ⟨h.altSliceOver _, h.preservesColimitsOfShape_forget _⟩

end Slices

end InfinityCat.ColimitSanity
