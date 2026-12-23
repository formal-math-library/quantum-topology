/-
Examples for the tests of the Reidemeister torsion: gauge equivalent connections, and a
connection without a torsion.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.GaugeInvariance
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Acyclic
import Canon.Gauge.GaugeEquivalence.Sanity

/-!
# Gauge equivalent connections, and a connection that is not flat

The torsion of gauge equivalent `SU(n)`-connections is the same, for every invariant inner
product of the Lie algebra and in bases of the cohomology that correspond under the isomorphism
of the cohomologies; in particular when the cohomology vanishes and the bases are empty.

A connection on the three-sphere that is not flat has no torsion, for any form and in any bases
of its cohomology.

These rest on the examples of `Canon/Gauge/GaugeEquivalence/Sanity.lean`.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open IsReidemeisterTorsion

section GaugeInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {A A' : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}

/-- **Gauge invariance.**  If a gauge transformation `g` carries the `SU(n)`-connection `A` to
`A'` and `t` is the torsion of `A` for the invariant inner product `B`, in the bases `b` of its
cohomology, then `t` is the torsion of `A'` for `B` in the images of these bases under the
isomorphism `H^q(M, d_A) ≃ H^q(M, d_{A'})` induced by `η ↦ g⁻¹ η g`. -/
theorem IsReidemeisterTorsion.of_carries_specialUnitaryGroup
    {g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin n) ℂ)} (hg : g.Carries A A')
    {k : ℕ → ℕ} {b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B b t) :
    IsReidemeisterTorsion A' B (fun q => (b q).map (g.twistedCohomologyEquiv
      (fun _ ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) hg q)) t :=
  ht.of_carries _ hg
    ((GaugeEquivalenceSanity.isFlat_iff_of_gaugeEquivalent_specialUnitaryGroup ⟨g, hg⟩).1
      ht.isFlat)

/-- **Gauge invariance, when the cohomology vanishes.**  Gauge equivalent `SU(n)`-connections
have the same torsion in empty bases, for the same inner product: if `t` is the torsion of `A`
and `A'` is gauge equivalent to `A`, then `t` is the torsion of `A'`. -/
theorem IsReidemeisterTorsion.of_gaugeEquivalent (h : GaugeEquivalent A A')
    {b : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)}
    (b' : ∀ q, Module.Basis (Fin 0) ℝ (A'.twistedCohomology q)) {t : ℝ}
    (ht : IsReidemeisterTorsion A B b t) : IsReidemeisterTorsion A' B b' t := by
  obtain ⟨g, hg⟩ := h
  exact basis_fin_zero_eq _ b' ▸ ht.of_carries_specialUnitaryGroup hg

/-- Gauge equivalent `SU(n)`-connections have the same torsion in empty bases, for the same
inner product. -/
theorem isReidemeisterTorsion_iff_of_gaugeEquivalent (h : GaugeEquivalent A A')
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ))
    (b : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q))
    (b' : ∀ q, Module.Basis (Fin 0) ℝ (A'.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B b t ↔ IsReidemeisterTorsion A' B b' t :=
  ⟨fun ht => ht.of_gaugeEquivalent h b', fun ht => ht.of_gaugeEquivalent
    (GaugeEquivalenceSanity.equivalence_gaugeEquivalent_specialUnitaryGroup.symm h) b⟩

end GaugeInvariance

section Sphere

open Metric

/-- On the unit sphere of `ℝ⁴` the `SU(2)`-connection `J dx₁ + K dx₂`, which is not flat, has no
torsion, for any form and in any bases of its cohomology; here `J` is the diagonal matrix of
entries `i`, `-i` and `K` is the rotation matrix. -/
theorem exists_connection_sphere_not_isFlat_not_isReidemeisterTorsion :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] =
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 2 •
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∀ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (k : ℕ → ℕ)
        (b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ),
        ¬ IsReidemeisterTorsion A B b t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA, hnf⟩ := ConnectionSanity.exists_connection_sphere_not_isFlat
  exact ⟨A, hA, fun B k b t ht => hnf ht.isFlat⟩

end Sphere

end Gauge

end
