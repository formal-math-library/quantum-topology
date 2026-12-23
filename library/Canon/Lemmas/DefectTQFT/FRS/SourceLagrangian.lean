/-
The Lagrangian subspace of the double of a world sheet, in homology.
-/
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.Lemmas.DefectTQFT.FRS.Filling.Lagrangian

/-!
# The Lagrangian subspace of a double is the kernel of a map in homology

The source takes the classes of the double which bound in the connecting manifold, the kernel of
`f_* : H₁(X̂; ℝ) → H₁(M_X; ℝ)` for the inclusion `f : X̂ → M_X` of the boundary.  The library has
their Poincaré duals.

## Main result

* `DefectTQFT.FRS.Double.exists_map_lagrangian_eq_ker`
-/

open AlgebraicTopology BordismB CategoryTheory DGGPR Manifold MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {A : C}
  [MonObj A] {X : WorldSheet k A}

/-- **The Lagrangian subspace of the double is `Ker f_*`.**  Let `f : X̂ → W` be the inclusion of
the double `X̂` as the boundary of a connecting manifold `W`.  Poincaré duality `P c = c ∩ [X̂]`,
the isomorphism of `H¹(X̂; ℝ)` with `H₁(X̂; ℝ)` for which `a` has on `P c` the value of `a ∪ c` on
a fundamental cycle `z`, carries the Lagrangian subspace of the double onto the kernel of
`f_* : H₁(X̂; ℝ) → H₁(W; ℝ)`. -/
theorem Double.exists_map_lagrangian_eq_ker (D : Double X)
    {W : BordismB (.empty : DecoratedSurface C).surface D.surface.surface}
    {e : W.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold W e) :
    ∃ P : singularCohomologyB ℝ D.surface.surface.carrier ℝ 1 ≃ₗ[ℝ]
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
          (TopCat.of D.surface.surface.carrier),
      (∀ (z : singularChain D.surface.surface.carrier (1 + 1))
          (φ ψ : singularCocyclesB ℝ D.surface.surface.carrier ℝ 1),
        IsFundamentalCycle D.surface.surface.orientation z →
          singularCohomologyB.kronecker ℝ _ ℝ 1 (Submodule.Quotient.mk φ)
              (P (Submodule.Quotient.mk ψ)) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z) ∧
      D.surface.lagrangian.map P.toLinearMap =
        LinearMap.ker (((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).map (TopCat.ofHom W.outEnd)).hom := by
  obtain ⟨P, hP, -⟩ := Checks.existsUnique_isDuality D.surface.surface
  refine ⟨P, fun z φ ψ hz => ?_, ?_⟩
  · obtain ⟨β, hβ, h⟩ := hP
    exact (h _ _).trans (hβ.apply_mk_mk (k := 1) hz φ ψ)
  · rw [← he.pushLagrangian_eq]
    exact Checks.map_pushLagrangian_bot W hP

end DefectTQFT.FRS

end
