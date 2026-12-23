/-
Existence of the relative torsion of a polarised manifold on a given triangulation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsion
import Canon.Lemmas.Triangulation.HarmonicPeriods

/-!
# Existence of the relative torsion

On a `C¹` triangulation of a polarised manifold with `∂₁M` a union of simplices, the integrals
over the simplices of a closed form differ by a coboundary from the harmonic cochain of its
class, so the torsion exists in every basis (`BVBFV.exists_isRelativeTorsion`).
-/

open scoped Manifold ContDiff Matrix
open Manifold.DeRhamPeriods AlgebraicTopology Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {k : ℕ → ℕ} {T : TriangulationB P.M}

section Periods

variable (hcov : ∀ x ∈ P.incl '' P.aPart,
  ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart)

include hcov

/-- **Harmonic cochains of classes of forms.**  A basis of `H(M, ∂₁M)` is given by harmonic
cochains: on the relative cycles they have the values of the classes. -/
theorem exists_harmonic_periods (h : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)) :
    ∃ Z : ∀ q, Matrix (Face (relativeFaces P T) q × Fin 1) (Fin (k q)) ℝ,
      (∀ q p, constCoboundary (relativeFaces P T) ℝ p q * Z q = 0 ∧
        (constCoboundary (relativeFaces P T) ℝ q p)ᵀ * Z q = 0) ∧
      (∀ q, (Gauge.IsReidemeisterTorsion.laplacian (relativeFaces P T) (fun _ _ => 1) q +
          Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
      ∀ q (i : Fin (k q)) (a : Face (relativeFaces P T) q →₀ ℤ)
        (ha : T.faceChain (relativeFaces_subset T) q a ∈
          relativeCycles P.M (P.incl '' P.aPart) q),
          a.sum (fun s m => (m : ℝ) * Z q (s, 0) i) =
            relativeCohomology.evalChain ℝ ℝ (T.faceChain (relativeFaces_subset T) q a) ha
              (realBasisA P (h q) i) := by
  have key : ∀ (R : Set P.M) (_ : T.outsideUnion (relativeFaces P T) = R)
      (b : ∀ q, Module.Basis (Fin (k q)) ℝ (relativeCohomology ℝ P.M ℝ R q)),
      ∃ Z : ∀ q, Matrix (Face (relativeFaces P T) q × Fin 1) (Fin (k q)) ℝ,
        (∀ q p, constCoboundary (relativeFaces P T) ℝ p q * Z q = 0 ∧
          (constCoboundary (relativeFaces P T) ℝ q p)ᵀ * Z q = 0) ∧
        (∀ q, (Gauge.IsReidemeisterTorsion.laplacian (relativeFaces P T) (fun _ _ => 1) q +
            Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
        ∀ q (i : Fin (k q)) (a : Face (relativeFaces P T) q →₀ ℤ)
          (ha : T.faceChain (relativeFaces_subset T) q a ∈ relativeCycles P.M R q),
            a.sum (fun s m => (m : ℝ) * Z q (s, 0) i) =
              relativeCohomology.evalChain ℝ ℝ (T.faceChain (relativeFaces_subset T) q a) ha
                (b q i) := by
    rintro R rfl b
    exact T.exists_harmonic_periods (relativeFaces_subset T) (relativeFaces_up T) b
  exact key _ (outsideUnion_relativeFaces hcov) _

/-- **Cochains with the periods of a form.**  A simplicial cochain that has on the relative cycles
the values of the class of a closed form differs by a coboundary from the integrals of the form over
the simplices. -/
theorem exists_eq_facePeriod_add (hagree : PeriodsAgree P T) {p : ℕ} (α : P.closedA p)
    {w : Face (relativeFaces P T) p × Fin 1 → ℝ}
    (hw : ∀ (a : Face (relativeFaces P T) p →₀ ℤ) (ha : T.faceChain (relativeFaces_subset T) p a ∈
      relativeCycles P.M (P.incl '' P.aPart) p), a.sum (fun s m => (m : ℝ) * w (s, 0)) =
        relativeCohomology.evalChain ℝ ℝ (T.faceChain (relativeFaces_subset T) p a) ha
          ((isBoundaryEmbedding_incl P).deRhamEquiv P.isClopen_aPart p (P.classA p α))) :
    ∃ c, ∀ a, w a = facePeriod T α.1.1 a.1.1 +
      (constCoboundary (relativeFaces P T) ℝ p (p - 1)).mulVec c a := by
  have hR := outsideUnion_relativeFaces hcov
  obtain ⟨c, hc⟩ := T.exists_mulVec_eq_of_periods_eq_zero (relativeFaces_subset T)
    (relativeFaces_up T) (D := fun a => w a - facePeriod T α.1.1 a.1.1) fun a ha => by
      have h1 := hw a (hR ▸ ha)
      rw [← hagree p α a (hR ▸ ha)] at h1
      simp only [Finsupp.sum] at h1 ⊢
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h1
  exact ⟨c, fun a => eq_add_of_sub_eq' (congrFun hc a).symm⟩

end Periods

/-- **The relative torsion exists on every triangulation adapted to `∂₁M`.** -/
theorem exists_isRelativeTorsion (hT : T.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart)
    (hagree : PeriodsAgree P T) (h : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)) :
    ∃ t, IsRelativeTorsion P h t := by
  obtain ⟨Z, hZ, hdet, hper⟩ := exists_harmonic_periods hcov h
  refine ⟨_, T, Z, hT, hcov, fun p => ⟨fun m => hZ p m, fun j => ?_⟩, hdet, rfl⟩
  obtain ⟨α, hα⟩ := Submodule.mkQ_surjective _ (h p j)
  obtain ⟨c, hc⟩ := exists_eq_facePeriod_add hcov hagree α (w := fun a => Z p a j) fun a ha =>
    (hper p j a ha).trans (congrArg _ ((Module.Basis.map_apply (h p) _ j).trans
      (congrArg _ hα.symm)))
  exact ⟨α, hα, c, hc⟩

end BVBFV
