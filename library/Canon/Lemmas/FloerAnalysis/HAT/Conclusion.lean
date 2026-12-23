/-
The square of the hat differential of a pointed diagram, from the index one and two inputs.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.Assembly
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# The hat complex of a pointed diagram for one path

For a path of nearly symmetric structures of a pointed diagram for which finitely many classes
of index one avoiding the basepoints carry discs, each finitely many, and for which the broken
pairs over every class of index two bound compact one-manifolds, the hat differential squares to
zero.

## Main results

* `FloerAnalysis.hatDifferential_comp_self_eq_zero`: the square is zero.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis

variable {D : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- The juxtaposition of two classes of index one avoiding the basepoints has index two and avoids
the basepoints. -/
theorem juxtapose_wFree_index_two {x y z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hφ1 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hψ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ)
    (hψ1 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (juxtapose φ ψ) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (juxtapose φ ψ) 2 :=
  ⟨((isWFree_juxtapose_iff (fun i => D.w_notMem i) x.2 y.2 z.2 φ ψ).1 hφ).2 hψ,
    (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2 z.2
      hφ1 hψ1 2).2 rfl⟩

/-- A class of discs between generators has at most one Maslov index. -/
theorem isMaslovIndex_unique {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ ν : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hν : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν) : μ = ν :=
  (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses φ).unique hμ hν

/-- **The square of the hat differential is zero**, for a path with finitely many counted discs
whose broken pairs bound compact one-manifolds. -/
theorem hatDifferential_comp_self_eq_zero
    (hcls : ∀ x y : D.Generator,
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (hends : ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 1) W),
          Nonempty (↥((𝓡∂ 1).boundary W) ≃
            Σ (y : D.Generator)
              (φ₁ : {φ₁ : WhitneyClass
                  (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₁ ∧
                  IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1})
              (φ₂ : {φ₂ : WhitneyClass
                  (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₂ ∧
                  IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧
                  juxtapose φ₁.1 φ₂ = φ}),
              ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) x.1 y.1 φ₁.1) ×
                ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) y.1 z.1 φ₂.1))) :
    D.hatDifferential J ∘ₗ D.hatDifferential J = 0 :=
  have := D.finite_generator
  HatAssembly.comp_self_eq_zero (fun _ _ _ _ _ => isMaslovIndex_unique)
    (fun _ _ _ _ _ => juxtapose_wFree_index_two) hcls horb hends

end FloerAnalysis
