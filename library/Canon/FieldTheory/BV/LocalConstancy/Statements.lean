/-
Observables of topological perturbative theories on Euclidean space are locally constant.
-/
import Canon.FieldTheory.BV.LocalConstancy.DilationAction
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.FieldTheory.BV.QuantumObservables

/-!
# Topological perturbative theories have locally constant observables

For a classical theory on `ℝⁿ`, respectively a BV quantisation of one, a smooth action of the
translations on the observables that is trivial up to homotopy makes the inclusions of balls
quasi-isomorphisms, for `n ≥ 2` if the homotopies keep the observables that vanish at the zero field
or if the dilations act in the same way.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

namespace BVTheory

/-- **Topological perturbative theories on `ℝⁿ` have locally constant observables.**  The
observables are either the classical ones over `ℝ` of a local L∞ algebra with invariant pairing, or
the quantum ones over `ℝ[[ħ]]` of a BV quantisation; in both cases they form a prefactorization
algebra.  Let the translations of `ℝⁿ` act smoothly on an algebra `F` identified with them by `e`,
trivially up to homotopy.  Then the maps of inclusions of open balls are quasi-isomorphisms, for
`n ≥ 2` if the homotopies keep the observables that vanish at the zero field (modulo `ħ` for quantum
ones), or if the dilations of `ℝⁿ` act smoothly and trivially up to homotopy too.

The source finds a locally constant algebra for a topological field theory that is a functor on
bordisms: its local operators, the value on the sphere.  For `n ≥ 2` and values in modules this is
`BordismB.TQFT.exists_isLocallyConstantOnBalls`.

For `n ≥ 2` translations alone are not enough, even with invariant homotopies: neither for classical
observables (`BVTheory.exists_not_isLocallyConstantOnBalls`) nor for quantum ones
(`BVTheory.exists_quantisation_not_isLocallyConstantOnBalls`).  In every dimension the free theory
of forms with the action `∫ B dA` has both actions, trivial up to homotopy, on the classical
observables (`BVTheory.exists_translationAction_dilationAction`) and on the quantum ones
(`BVTheory.exists_quantisation_translationAction_dilationAction`).

Smoothness is tested by the linear forms with which the observables are convenient vector spaces
(`BVTheory.isConvenientOn_observableValue`, `BVTheory.Quantisation.isConvenientOn_observablesDual`).
Less is asked of the translations than of the dilations: their homotopies need not be invariant, and
translates need to be smooth in the interior of their domain only.  If single translates are smooth
there, so are the products of translates that `TranslationAction` speaks of
(`PrefactorizationAlgebra.HasBoundedProducts.exists_contDiffOn_translates`).

Catalogue: qt-thm-w-topological-perturbative-theories-on-r-n-have-lo

Convention: for `n ≥ 2`, where the claim from translations alone fails as we read it (`BVTheory.exists_not_isLocallyConstantOnBalls`, `BVTheory.exists_quantisation_not_isLocallyConstantOnBalls`), the homotopies keep observables that vanish at the zero field, or dilations act too.
First proved or stated (we believe): Elliott, Safronov (2019), Topological twists of supersymmetric algebras of observables. -/
theorem observables_isLocallyConstantOnBalls (n : ℕ) :
    (∀ (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))),
      (∃ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
        (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        T.IsObservablesAlgebra F e) ∧
      ∀ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
      (_ : T.IsObservablesAlgebra F e)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
      (H : τ.TrivialisingHomotopy)
      (_ : 2 ≤ n →
        (∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0) ∨
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
          Nonempty δ.TrivialisingHomotopy),
      F.IsLocallyConstantOnBalls) ∧
    ∀ (T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))) (G : GaugeFixing T)
      (I : Quantisation G),
      (∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n)))
        (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
        (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
        (d : QuantumSeries G → QuantumSeries G), I.IsObservablesAlgebra F e mul d) ∧
      ∀ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
      (d : QuantumSeries G → QuantumSeries G)
      (_ : I.IsObservablesAlgebra F e mul d)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
          φ = fun a => ψ (e U p a)})
      (H : τ.TrivialisingHomotopy)
      (_ : 2 ≤ n →
        (∀ i U p q (h : p + -1 = q) a, e U p a (0, 0) = 0 →
          e U q ((H.η i).app U h a) (0, 0) = 0) ∨
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
            φ = fun a => ψ (e U p a)},
          Nonempty δ.TrivialisingHomotopy),
      F.IsLocallyConstantOnBalls := by
  sorry

end BVTheory
