/-
The canonical grading modulo two of instanton homology.
-/
import Canon.Analysis.SpectralFlow
import Canon.InstantonFloer.Admissible.Orientation

/-!
# The canonical grading modulo two of instanton homology

The instanton homology of an admissible bundle over a closed connected oriented 3-manifold has a
canonical grading modulo two, for which the two generators of the 3-torus are odd.

The degree of a generator is one plus the parity of the spectral flow of the extended Hessians from
a reducible connection on the same bundle to the generator.  A reducible connection splits the
bundle into a real and a complex line, and the flows on the complex line are even, so every
reducible connection gives the same parity.

## Main definitions

* `GaugeAnalysis.IsReducible P θ`: the connection `θ` has a parallel section.
* `GaugeAnalysis.hessianPath g π L θ α δ`: the operators from `θ` to `α`.
* `GaugeAnalysis.IsCanonicalParity d ε`: `ε` is the canonical grading modulo two of the generators.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace GaugeAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- The connection `θ` on the bundle `P` is reducible: some section of the adjoint bundle other than
zero is parallel for it. -/
def IsReducible (P : BifoldBundle A) (θ : FrameOneForm A) : Prop :=
  P.IsConnection θ ∧ ∃ γ, P.IsZeroForm γ ∧ γ ≠ 0 ∧ ∀ i, ∀ x ∈ A.domain i, covDeriv θ γ i x = 0

/-- The operator `(1 - s) (K - δ) + s K'` on the smooth pairs of a section and a 1-form, for the
extended Hessians `K` of the Chern-Simons functional at `θ` and `K'` of the perturbed functional at
`α`.  It is linear on these pairs, so its graph is the span by which it is given. -/
def hessianPath {w : Set M} (g : BifoldMetric A) (π : Perturbation A univ w) {P : BifoldBundle A}
    (L : SpinLift P (univ \ (∅ ∪ w))) (θ α : FrameOneForm A) (δ s : ℝ) :
    FramePair A →ₗ.[ℝ] FramePair A :=
  (Submodule.span ℝ {p : FramePair A × FramePair A | P.IsZeroForm p.1.1 ∧ P.IsOneForm p.1.2 ∧
    p.2 = restrictPair
      ((1 - s) • (extendedHessian g ([] : Perturbation A univ w) L θ p.1 - δ • p.1) +
        s • extendedHessian g π L α p.1)}).toLinearPMap

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}

/-- **The canonical grading modulo two** of the generators: `ε x` is one plus the parity of the
spectral flow of the extended Hessians from a reducible connection on the bundle of `x` to `x`. It
is the grading that the degrees of the maps of cobordisms determine: if `W` is a compact oriented
cobordism from a manifold with generators to this one, then for the canonical grading of the other
end it is the only grading for which the map of `W` has the degree `ι(W)`
(`FurtherProofs.InstantonKnot.Bordism.IsCompletion.exists_isCanonicalParity_iff`). All generators
of the flat three-torus are odd for it, as the source normalises it
(`InstantonFloer.Admissible.TorusModel.isCanonicalParity_iff`); every manifold with its data has
exactly one (`FurtherProofs.InstantonKnot.exists_isCanonicalParity`,
`FurtherProofs.InstantonKnot.isCanonicalParity_unique`).

See more: kronheimer-mrowka-instanton-floer-homology p.8 ; kronheimer-mrowka-knots-sutures-excision p.7
Convention: the source fixes the grading by the degree `ι(W)` of the map of a cobordism `W`; this rule follows by adding indices and is not built in; one is added, as the generators of the 3-torus are odd; by the shift `-δ` the eigenvalue zero at the reducible connection counts as negative; `M` is connected. -/
def IsCanonicalParity (d : OrientationData a) (ε : a.CriticalClass → ZMod 2) : Prop :=
  ∀ x, ∃ θ, IsReducible (d.rep x).bundle θ ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n : ℤ,
    SpectralFlow.IsSpectralFlow
      (hessianPath a.metric a.perturbation (d.rep x).spin θ (d.rep x).form δ) 0 1 n ∧
        ε x = (1 + n : ℤ)

end GaugeAnalysis

end
