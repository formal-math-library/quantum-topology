/-
Floer's instanton homology of integral homology 3-spheres: statements.
-/
import Mathlib.Topology.GDelta.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Canon.Casson.Basic
import Canon.InstantonFloer.Closed.Continuation
import Canon.Manifold3.Brieskorn

/-!
# Instanton homology of integral homology 3-spheres: statements

* `InstantonFloer.Closed.instantonHomology_invariant`: admissible perturbations are generic, the
  differential squares to zero and its homology is an invariant of the oriented homology sphere.
* `InstantonFloer.Closed.instantonHomology_grading`: the spectral flow from the trivial connection
  grades the complex modulo eight, compatibly with continuation.
* `InstantonFloer.Closed.eulerChar_instantonHomology`: the Euler characteristic is twice Casson's
  invariant.
-/

open scoped Manifold ContDiff
open Set

namespace InstantonFloer.Closed

/-- **Floer's instanton homology is an invariant of oriented integral homology 3-spheres.**  For a
closed connected oriented smooth 3-manifold `M` with the homology of the 3-sphere: the
Chern-Simons functional changes by integers under gauge transformations, its critical points are
the flat connections, and the trivial connection is the only reducible one up to gauge and is
non-degenerate.  (i) For every metric the perturbations near zero in every Banach space of
holonomy perturbations are small, admissible ones exist, and they form a residual subset of the
space of small ones; metrics and such spaces exist.  (ii) For an admissible perturbation there are
finitely many generators, orientation data exist, every count `n(a, b)` is a finite sum of signs
`±1`, and the differential squares to zero.  (iii) Two admissible choices have isomorphic
homology, and (iv) an orientation-preserving diffeomorphism `f : M → N` induces an isomorphism:
for admissible data on `N` there are admissible data on `M`, in the frame that `f` carries to that
of `N`, for which composition with `f` is, up to gauge, a bijection of the generators that
commutes with the differentials, and the homologies are isomorphic; with (iii) so are those of any
admissible data on the two manifolds.

Catalogue: qt-thm-w-floer-s-instanton-homology-is-a-topological-inva

Convention: a metric is given by a positively oriented orthonormal frame; generic is asked for each metric separately, which gives genericity among pairs.
First proved or stated (we believe): Floer (1988), An instanton-invariant for 3-manifolds. -/
theorem instantonHomology_invariant
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (∀ (e : OrientedFrame o) (A : Form M), IsConnection A → ∀ g ∈ gaugeGroup M,
        ∃ k : ℤ, chernSimons e (gaugeTransform e g A) = chernSimons e A + k) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e),
        criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
          HasOnlyTrivialReducible P.toPerturbationFamily P.zero) ∧
      (Nonempty (OrientedFrame o) ∧ ∀ e : OrientedFrame o, Nonempty (PerturbationSpace e) ∧
        ∀ P : PerturbationSpace e,
          (∃ r > 0, ∀ π : P.Element, P.norm π < r → IsSmall P.toPerturbationFamily π) ∧
            (∃ π : P.Element, IsAdmissible P.toPerturbationFamily π) ∧
              ∀ᶠ π in residual {π : P.Element // IsSmall P.toPerturbationFamily π},
                IsAdmissible P.toPerturbationFamily π.1) ∧
      (∀ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element),
        IsAdmissible P.toPerturbationFamily π →
        Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
          Nonempty (OrientationData P.toPerturbationFamily π) ∧
          ∀ d : OrientationData P.toPerturbationFamily π,
            (∀ a b, (trajectoryOrbits d a b).Finite ∧ ∀ O ∈ trajectoryOrbits d a b,
              ∃ σ : ℤ, IsUnit σ ∧ ∀ τ, IsOrbitSign d a b O τ ↔ τ = σ) ∧
              differential d ∘ₗ differential d = 0) ∧
      (∀ (e e' : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
        (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
        (d' : OrientationData P'.toPerturbationFamily π'), IsAdmissible P.toPerturbationFamily π →
          IsAdmissible P'.toPerturbationFamily π' →
          Nonempty (homology d ≃+ homology d')) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e' : OrientedFrame o') (P' : PerturbationSpace e') (π' : P'.Element)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P'.toPerturbationFamily π' →
            ∃ (e : OrientedFrame o) (P : PerturbationSpace e) (π : P.Element)
              (d : OrientationData P.toPerturbationFamily π),
              (∀ a x, mfderiv (𝓡 3) (𝓡 3) f x (e.toFun a x) = e'.toFun a (f x)) ∧
              IsAdmissible P.toPerturbationFamily π ∧ Nonempty (homology d ≃+ homology d') ∧
              ∃ φ : IrreducibleCriticalClass P'.toPerturbationFamily π' ≃
                  IrreducibleCriticalClass P.toPerturbationFamily π,
                (∀ a, ∃ g ∈ gaugeGroup M,
                  gaugeTransform e g (d.rep (φ a)) = fun i => d'.rep a i ∘ f) ∧
                ∀ x, differential d (Finsupp.mapDomain φ x) =
                  Finsupp.mapDomain φ (differential d' x) := sorry

/-- **The mod 8 grading of instanton homology.**  For a closed connected oriented smooth
3-manifold `M` with the homology of the 3-sphere: metrics exist, and for each of them the critical
points of the Chern-Simons functional are the flat connections, it changes under a gauge
transformation by its degree, an integer, and every space of perturbations has a generic and
admissible element.  For a generic perturbation there are finitely many generators, and shifts and
orientation data exist.  (i) Every path of connections has a spectral flow, which is `8 deg u` along
a path from `A` to `u · A`; an irreducible critical point has one grading modulo eight, whatever the
path and the shift, and its gauge transforms have the same.  (ii) The differential, which squares to
zero for an admissible perturbation, has degree `-1`, so the homology is the direct sum of its parts
in the eight degrees, a cycle of degree `j` having its class in degree `j` as its only component.
(iii) Every continuation map of regular interpolating data between admissible choices preserves the
degrees and induces isomorphisms.  Regular data exist where interpolating data do, and any second
metric has an orthonormal frame for which they lead from all choices for the first metric to all
choices for the second.  So each group is an invariant of the oriented manifold.

Catalogue: qt-thm-w-mod-8-grading-of-floer-s-instanton-homology

Convention: generic data in (iii) are admissible ones, which exist for every metric: also the trajectories at the trivial connection are transverse, without which the complexes need not be comparable; interpolation needs homotopic frames, and every metric has one in each class.
First proved or stated (we believe): Floer (1988), An instanton-invariant for 3-manifolds. -/
theorem instantonHomology_grading
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    Nonempty (OrientedFrame o) ∧
      (∀ e : OrientedFrame o,
        (∀ A : Form M, IsConnection A →
          (IsGradient e (chernSimons e) A 0 ↔ starCurvature e A = 0) ∧
            ∀ g ∈ gaugeGroup M, ∃ k : ℤ, gaugeDegree e g = k ∧
              chernSimons e (gaugeTransform e g A) = chernSimons e A + k) ∧
        Nonempty (PerturbationSpace e) ∧
        (∀ P : PerturbationSpace e, ∃ π : P.Element,
          IsGeneric P.toPerturbationFamily π ∧ IsAdmissible P.toPerturbationFamily π) ∧
        ∀ P : PerturbationFamily e,
          criticalSet P P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
          ∀ π, IsGeneric P π →
            Finite (IrreducibleCriticalClass P π) ∧ (∃ δ, IsShift P π δ) ∧
            Nonempty (OrientationData P π) ∧
            (∀ δ, IsShift P π δ → ∀ A A' B, IsPath A A' B →
              ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧
                ∀ g ∈ gaugeGroup M, A' = gaugeTransform e g A → (n : ℝ) = 8 * gaugeDegree e g) ∧
            (∀ α ∈ criticalSet P π, IsIrreducible e α →
              ∃ i, ∀ g ∈ gaugeGroup M, ∀ j, IsGrade P π (gaugeTransform e g α) j ↔ j = i) ∧
            ∀ d : OrientationData P π,
              (IsAdmissible P π → differential d ∘ₗ differential d = 0) ∧
              (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
                ∃ Φ : homology d ≃+ ((j : ZMod 8) → gradedHomology d j),
                  ∀ j (x : degreePart d j) (hx : differential d x = 0),
                    Φ (QuotientAddGroup.mk ⟨x, hx⟩) =
                      Pi.single j (QuotientAddGroup.mk ⟨x, x.2, hx⟩)) ∧
      (∀ e e' : OrientedFrame o,
        (∀ (P : PerturbationSpace e) (π : P.Element) (P' : PerturbationSpace e') (π' : P'.Element),
          IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
          ∀ H : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π',
            (∃ K : Homotopy P.toPerturbationFamily π P'.toPerturbationFamily π', K.IsRegular) ∧
              (H.IsRegular → ∀ d d', IsGradedQuasiIso d d' (H.continuationMap d d'))) ∧
        ∃ e₁ : OrientedFrame o,
          (∀ x, ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
            ∀ a, e₁.toFun a x = ∑ b, R a b • e'.toFun b x) ∧
          ∀ (P : PerturbationSpace e) (π : P.Element) (P₁ : PerturbationSpace e₁) (π₁ : P₁.Element),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P₁.toPerturbationFamily π₁ →
            ∃ H : Homotopy P.toPerturbationFamily π P₁.toPerturbationFamily π₁, H.IsRegular) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f →
        ∀ (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
          (P' : PerturbationSpace e') (π' : P'.Element)
          (d : OrientationData P.toPerturbationFamily π)
          (d' : OrientationData P'.toPerturbationFamily π'),
            IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
            ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j) := sorry

/-- **The Euler characteristic of instanton homology is twice the Casson invariant.**  There is a
Casson invariant `lam` such that for every closed oriented integral homology 3-sphere: the
unperturbed critical points are the flat connections, admissible data exist on the frames of
`-o`, whose trajectories are the perturbed anti-self-dual connections on `ℝ × M` with the product
orientation, and for all of them the groups `I_j`, `j` in Floer's grading (spectral flow less
three), are finitely generated, their signed ranks add up to `2 lam`, and for the link of the
singularity `z₀² + z₁³ + z₂⁵` they are `ℤ` in the degrees `1` and `5` and zero in the others,
where moreover `lam = -1`.

Catalogue: qt-thm-w-euler-characteristic-of-instanton-floer-homology

Convention: the surgery formula normalises Casson's invariant; `-1` on the link of `z₀² + z₁³ + z₂⁵`, the boundary of negative definite E8, is part of the claim; frames are of `-o`, so that trajectories are anti-self-dual on `ℝ × M`, the cylinder of the notions being `M × ℝ`.
First proved or stated (we believe): Taubes (1990), Casson's invariant and gauge theory. -/
theorem eulerChar_instantonHomology :
    ∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      Casson.IsCassonInvariant lam ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
        (∃ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
          criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
            IsAdmissible P.toPerturbationFamily π ∧
              Nonempty (OrientationData P.toPerturbationFamily π)) ∧
        ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
          (d : OrientationData P.toPerturbationFamily π), IsAdmissible P.toPerturbationFamily π →
          (∀ j : ZMod 8, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
            ∑ j : ZMod 8, (-1) ^ j.val * (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
              2 * lam M o hM ∧
            (Manifold3.IsBrieskornManifold ![2, 3, 5] M o →
              lam M o hM = -1 ∧ ∀ j : ZMod 8,
                ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
                  (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3)))) := sorry

end InstantonFloer.Closed
