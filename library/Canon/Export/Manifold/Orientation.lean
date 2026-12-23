/-
Preservation of orientations at a point, and fundamental classes of oriented manifolds, in singular
homology.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.ROrientation

/-!
# Preserving orientation at a point, in local homology

Let `M` and `N` be manifolds of dimension `n` without boundary with orientations `o` and `o'`, that
is, locally consistent choices of generators of the local homology groups `H_n(M, M ∖ {x})` and
`H_n(N, N ∖ {y})`.  A map `f : M → N` which near `x` is continuous and takes the value `f x` only
at `x` has a local map `H_n(M, M ∖ {x}) → H_n(N, N ∖ {f x})`: restrict to such a neighbourhood
`U` and use excision.  The map preserves orientation at `x` when this local map sends `o x` to
`o' (f x)`, that is, when its local degree at `x` is `+1`.  A fundamental class of `M` is a class
of `H_n(M)` whose image in every `H_n(M, M ∖ {x})` is `o x`.

## Main definitions

* `Export.Manifold.PreservesOrientationAt o o' f x`: the map `f` preserves orientation at `x`.
* `Export.Manifold.reverseOrientation o`: the orientation `-o`.
* `Export.Manifold.IsFundamentalClass o z`: the class `z` of `H_n(M; ℤ)` is a fundamental class
  of `M` for the orientation `o`.
-/

open AlgebraicTopology Set CategoryTheory

universe u

namespace Export.Manifold

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The map `f : M → N` **preserves orientation at the point `x`** with respect to the
orientations `o` of `M` and `o'` of `N`: there are an open neighbourhood `U` of `x`, on which `f`
is continuous and takes the value `f x` only at `x`, and a class `α` of `H_n(U, U ∖ {x})` which
the inclusion sends to the generator `o x` of `H_n(M, M ∖ {x})` and which the restriction of `f`
sends to the generator `o' (f x)` of `H_n(N, N ∖ {f x})`.  By excision the inclusion induces an
isomorphism on these groups when the points of `M` are closed, so the class `α` is unique and
the condition says that the local degree of `f` at `x` is `+1`; it does not depend on `U`.

See more: standard textbooks
Convention: preservation at a point is read in local homology with integer coefficients on spaces without boundary, and includes that near the point the map is continuous and takes the value at the point nowhere else, where the local degree has its usual meaning; no manifold hypothesis is imposed. -/
def PreservesOrientationAt (o : TopManifold.ROrientation ℤ n M)
    (o' : TopManifold.ROrientation ℤ n N) (f : M → N) (x : M) : Prop :=
  ∃ (U : Set M) (_ : IsOpen U) (hx : x ∈ U) (hc : ContinuousOn f U)
    (hne : ∀ y ∈ U, f y = f x → y = x),
    ∃ α : homologyAlong ℤ ({(⟨x, hx⟩ : U)} : Set U) n,
      (homologyAlong.map ℤ (Subtype.val : U → M) continuous_subtype_val Subtype.val_injective
          (⟨x, hx⟩ : U) n).hom α = (o.toFun x).val ∧
        (relativeHomology.map ℤ (⟨fun y => f y.1, hc.domRestrict⟩ : C(U, N))
          (subset_univ ({(⟨x, hx⟩ : U)}ᶜ : Set U)) (subset_univ ({f x}ᶜ : Set N)) (mapsTo_univ _ _)
          (fun (y : U) hy h =>
            hy (show y = ⟨x, hx⟩ from
              Subtype.ext (hne y.1 y.2 (mem_singleton_iff.1 h)))) n).hom α =
            (o'.toFun (f x)).val

/-- The **reversed orientation** `-o` of an oriented manifold: at every point the negative of the
generator `o x`.  It is again an orientation, the classes along the neighbourhoods being negated.

See more: standard textbooks -/
noncomputable def reverseOrientation (o : TopManifold.ROrientation ℤ n M) :
    TopManifold.ROrientation ℤ n M where
  toFun x := ⟨-(o.toFun x).val, by
    rw [← Set.neg_singleton, Submodule.span_neg, (o.toFun x).span_eq_top]⟩
  locally_consistent x := by
    obtain ⟨U, hU, hxU, z, hz, hz'⟩ := o.locally_consistent x
    refine ⟨U, hU, hxU, -z, fun y hy => ?_, fun y hy => ?_⟩
    · rw [map_neg, ← Set.neg_singleton, Submodule.span_neg]
      exact hz y hy
    · rw [map_neg, hz' y hy]

/-- The class `z` of the singular homology `H_n(M; ℤ)` is a **fundamental class of the manifold
without boundary `M`** for the orientation `o`: for every point `x` the natural map
`H_n(M) → H_n(M, M ∖ {x})` sends `z` to `o x`.  A closed oriented manifold has exactly one, the
class `[M]`.

See more: standard textbooks
Convention: the absolute class of manifolds without boundary, read as the class inducing the given generator at every point; the relative class in H_n(M, ∂M) is another notion; the same condition is written for any space with an orientation, no compactness; Mathlib's singular homology over ℤ. -/
def IsFundamentalClass (o : TopManifold.ROrientation ℤ n M)
    (z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) : Prop :=
  ∀ x : M,
    (relativeHomology.fromAbsolute ℤ (univ : Set M) ({x}ᶜ : Set M) (subset_univ _) n).hom
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩ :
          C(M, (univ : Set M))))).hom z) = (o.toFun x).val

end Export.Manifold
