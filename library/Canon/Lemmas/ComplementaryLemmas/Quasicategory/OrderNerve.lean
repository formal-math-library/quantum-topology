import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Nerves of ordered sets

The nerve of a partially ordered set is a quasicategory with at most one edge between any two
vertices, and its equivalent vertices are equal. The multiplication of an ordered monoid is a map of
nerves.

## Main definitions and results

* `ComplementaryLemmas.OrderNerve.simplex_ext`: simplices are determined by their vertices.
* `ComplementaryLemmas.OrderNerve.eq_of_iso`: equivalent vertices are equal.
* `ComplementaryLemmas.OrderNerve.isIso_lift_constAt`: discrete simplicial subsets.
* `ComplementaryLemmas.OrderNerve.mul`: the multiplication of an ordered monoid.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas.OrderNerve

variable {P : Type u}

section Preorder

variable [Preorder P]

/-- The simplices of the nerve of an ordered set are determined by their vertices. -/
theorem simplex_ext {d : SimplexCategoryᵒᵖ} {x y : (nerve P).obj d}
    (h : ∀ i, (show ComposableArrows P _ from x).obj i = (show ComposableArrows P _ from y).obj i) :
    x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The edge of an inequality. -/
def edge {x y : (nerve P) _⦋0⦌} (h : nerveEquiv x ≤ nerveEquiv y) : Edge x y :=
  nerve.homEquiv.symm (homOfLE h)

theorem le_of_edge {x y : (nerve P) _⦋0⦌} (e : Edge x y) : nerveEquiv x ≤ nerveEquiv y :=
  leOfHom (nerve.homEquiv e)

theorem edge_ext {x y : (nerve P) _⦋0⦌} (e e' : Edge x y) : e = e' :=
  nerve.homEquiv.injective (Subsingleton.elim _ _)

/-- Every three composable inequalities form a triangle. -/
theorem nonempty_compStruct {x y z : (nerve P) _⦋0⦌} (e : Edge x y) (f : Edge y z) (g : Edge x z) :
    Nonempty (Edge.CompStruct e f g) :=
  (InfinityCat.nonempty_compStruct_iff_homEquiv _ _ _).2 (Subsingleton.elim _ _)

/-- The homotopy category of the nerve of an ordered set has at most one morphism between any two
objects. -/
theorem hom_ext {x y : (nerve P) _⦋0⦌}
    (f g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve P)) x ⟶
      Truncated.HomotopyCategory.mk y) : f = g := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g
  rw [edge_ext e e']

/-- The map of nerves of a monotone map. -/
def map {f : P → P} (hf : Monotone f) : nerve P ⟶ nerve P := nerveMap hf.functor

end Preorder

/-- Equivalent vertices of the nerve of a partially ordered set are equal. -/
theorem eq_of_iso [PartialOrder P] {x y : (nerve P) _⦋0⦌}
    (e : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve P)) x ≅
      Truncated.HomotopyCategory.mk y) : x = y := by
  obtain ⟨a, -⟩ := InfinityCat.TwoCells.exists_homMk_eq e.hom
  obtain ⟨b, -⟩ := InfinityCat.TwoCells.exists_homMk_eq e.inv
  exact nerveEquiv.injective (le_antisymm (le_of_edge a) (le_of_edge b))

/-- The constant simplices at a family of elements. -/
def constAt [Preorder P] {T : Type u} (f : T → P) :
    (Functor.const SimplexCategoryᵒᵖ).obj T ⟶ nerve P where
  app _ := ↾fun t => (Functor.const _).obj (f t)
  naturality _ _ _ := rfl

/-- A simplex of the nerve of a partially ordered set is constant when its edges are invertible. -/
theorem eq_const [PartialOrder P] {d : SimplexCategoryᵒᵖ} {x : (nerve P).obj d}
    (h : ∀ f : ⦋1⦌ ⟶ d.unop, Nonempty (Edge.mk' ((nerve P).map f.op x)).InvStruct) (i) :
    (show ComposableArrows P _ from x).obj i = (show ComposableArrows P _ from x).obj 0 := by
  let g : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  obtain ⟨I⟩ := h g
  exact le_antisymm (le_of_edge I.inv) (le_of_edge (Edge.mk' ((nerve P).map g.op x)))

/-- A simplicial subset that consists of the constant simplices at the members of an injective
family is discrete. -/
theorem isIso_lift_constAt [Preorder P] {T : Type u} {f : T → P} (hf : Function.Injective f)
    {K : (nerve P).Subcomplex} (h : Subcomplex.range (constAt f) ≤ K)
    (h' : ∀ {d} {x : (nerve P).obj d}, x ∈ K.obj d → ∃ t, x = (constAt f).app _ t) :
    IsIso (Subcomplex.lift (constAt f) h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun a b hab => ?_, fun ⟨x, hx⟩ => ?_⟩
  · exact hf (congrArg (fun y => (show ComposableArrows P _ from Subtype.val y).obj 0) hab)
  · obtain ⟨t, rfl⟩ := h' hx
    exact ⟨t, rfl⟩

/-- The multiplication of an ordered monoid, as a map of nerves. -/
def mul [CommMonoid P] [PartialOrder P] [IsOrderedMonoid P] : nerve P ⊗ nerve P ⟶ nerve P where
  app _ := ↾fun p => Monotone.functor (f := fun i =>
    (show ComposableArrows P _ from p.1).obj i * (show ComposableArrows P _ from p.2).obj i)
      fun _ _ h => mul_le_mul' (leOfHom ((show ComposableArrows P _ from p.1).map (homOfLE h)))
        (leOfHom ((show ComposableArrows P _ from p.2).map (homOfLE h)))
  naturality _ _ _ := rfl

end ComplementaryLemmas.OrderNerve
