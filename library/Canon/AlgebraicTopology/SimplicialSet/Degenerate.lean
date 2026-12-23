import Canon.AlgebraicTopology.DeltaComplex.Singular
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Topology.Category.TopCat.Monoidal

universe u

open CategoryTheory Limits Opposite Simplicial

namespace Topology.SDeltaComplexStructure

variable {X : Type u} [TopologicalSpace X]

/-- The *simplicial set `Δ(X)` of an sΔ-complex* `X`, as a subcomplex of the singular simplicial
set `S(X)`: its `k`-simplices are the simplicial maps `f : Δᵏ → X`, those continuous maps such that
for every face `ι : Δʲ → Δᵏ` of the standard simplex (`ι` strictly monotone on vertices) the
restriction `f ∘ ι` is `σ_β ∘ q : Δʲ → Δᵐ → X` for a simplex `β` of `X` and a linear surjection
`q` taking vertices to vertices in order. For a morphism `g` of the simplex category, `g*` is
precomposition with `g`, exactly as in `S(X)`. Every simplicial map `Δᵏ → X` is uniquely
`σ_α ∘ q`.

Original citation: Hatcher, Algebraic Topology, p. 537.
See more: Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221,
Example 3.3.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
def simplicialSet (K : SDeltaComplexStructure X) :
    (TopCat.toSSet.obj (TopCat.of X)).Subcomplex where
  obj n := {σ | ∀ (j : ℕ) (ι : Fin (j + 1) → Fin (n.unop.len + 1)), StrictMono ι →
    ∃ (m : ℕ) (β : K.simplex m) (q : Fin (j + 1) → Fin (m + 1)), Monotone q ∧
      Function.Surjective q ∧ ∀ t, (TopCat.of X).toSSetObjEquiv n σ (stdSimplex.map ι t) =
        K.charMap m β (stdSimplex.map q t)}
  map {n n'} g σ hσ j ι hι := by
    let e : ⦋j⦌ ⟶ n.unop := SimplexCategory.mkHom ⟨ι, hι.monotone⟩ ≫ g.unop
    have hfac := congrArg SimplexCategory.Hom.toOrderHom (image.fac e)
    rw [SimplexCategory.comp_toOrderHom] at hfac
    obtain ⟨m, β, q, hq, hqs, h⟩ := hσ (image e).len (image.ι e).toOrderHom
      ((image.ι e).toOrderHom.monotone.strictMono_of_injective
        (SimplexCategory.mono_iff_injective.mp inferInstance))
    refine ⟨m, β, q ∘ (factorThruImage e).toOrderHom, hq.comp (OrderHom.monotone _),
      hqs.comp (SimplexCategory.epi_iff_surjective.mp inferInstance), fun t ↦ ?_⟩
    have hcomp : ⇑g.unop.toOrderHom ∘ ι =
        ⇑(image.ι e).toOrderHom ∘ ⇑(factorThruImage e).toOrderHom :=
      funext fun x ↦ (DFunLike.congr_fun hfac x).symm
    calc (TopCat.of X).toSSetObjEquiv n' ((TopCat.toSSet.obj (TopCat.of X)).map g σ)
          (stdSimplex.map ι t)
        = (TopCat.of X).toSSetObjEquiv n σ
            (stdSimplex.map g.unop.toOrderHom (stdSimplex.map ι t)) := rfl
      _ = (TopCat.of X).toSSetObjEquiv n σ (stdSimplex.map (image.ι e).toOrderHom
            (stdSimplex.map (factorThruImage e).toOrderHom t)) := by
          rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, ← hcomp]
      _ = K.charMap m β (stdSimplex.map q (stdSimplex.map (factorThruImage e).toOrderHom t)) :=
          h _
      _ = K.charMap m β (stdSimplex.map (q ∘ (factorThruImage e).toOrderHom) t) := by
          rw [stdSimplex.map_comp_apply]

end Topology.SDeltaComplexStructure
