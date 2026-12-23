import Canon.CobordismProgram.CobordismCategory.ArrowNerve
import Canon.CobordismProgram.CobordismCategory.ArrowTopology
import Canon.CobordismProgram.CobordismCategory.ThetaNerve
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Topology.Homotopy.SerreFibration

/-!
# The two models of the nerve of the cobordism category

The cobordism category of Galatius, Madsen, Tillmann and Weiss is a topological category of embedded
manifolds with a lift of their Gauss maps. The nerve that is formed from smooth families over
extended simplices, with bundle maps in place of lifts, is weakly equivalent to its nerve.
-/

open CategoryTheory CobordismProgram

namespace ComparisonTheorems.CobordismCategory

/-- **The nerve of the cobordism category, by smooth families and by embedded manifolds.** Let
`θ : B → BO(d)` be a Serre fibration, `d ≥ 0`. The chains of `k` composable smooth families of
cobordisms over the extended simplices, with bundle maps to `θ^*γ_d`, form a simplicial set for each
`k`, and so do the singular simplices of the space of strings of `k` composable morphisms of the
topological category `C_θ` of Galatius, Madsen, Tillmann and Weiss. A finite zigzag of maps that are
natural in `k`, and weak homotopy equivalences for each `k`, connects the two. Hence the diagonal of
the first is weakly equivalent to the singular simplicial set of the classifying space `BC_θ`.

An object of `C_θ` is a closed manifold `M` at a time, with a lift through `θ` of the tangent spaces
of `ℝ × M`. A morphism that is no identity is a cobordism with a lift of its tangent spaces.

Catalogue: qt-thm-w-std-bridge-2-37-cobordism-nerve

First proved or stated (we believe): Galatius, Madsen, Tillmann, Weiss (2009), The homotopy type of the cobordism category.
See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.20
See more: gmtw-homotopy-type-cobordism p.22 -/
theorem areWeaklyEquivalent_cobordismNerve {d : ℕ} {B : Type} [TopologicalSpace B]
    (θ : C(B, TopCat.infiniteGrassmannian d)) (hθ : θ.IsSerreFibration) :
    AreWeaklyEquivalent (thetaNerve θ)
      ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙
        TopologicalCategory.nerve (arrowTopology θ) ⋙ TopCat.toSSet) ∧
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj ((realisation 1).obj (thetaNerve θ)))
      ((Functor.const (Discrete PUnit.{1})).obj
        (TopCat.toSSet.obj (TopologicalCategory.classifyingSpace (arrowTopology θ)))) :=
  sorry

end ComparisonTheorems.CobordismCategory
