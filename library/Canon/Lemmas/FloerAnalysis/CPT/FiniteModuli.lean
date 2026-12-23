/-
Finitely many unparametrised disks of index one from compactness up to translation.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Translation
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.CPT.FiniteOrbits
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finiteness in index one

A class of Maslov index one is not the class of a constant disk, so all its disks are non-constant
and, once they are cut out transversally, form a curve on which the translations act freely.  Each
orbit is then open, so compactness up to translation leaves finitely many of them.

## Main results

* `FloerAnalysis.CPT.not_forall_eq_of_isMaslovIndex_one`: disks of index one are non-constant.
* `FloerAnalysis.CPT.finite_unparametrizedModuli_of_seq_compact`: finitely many orbits.
-/

open Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.CPT

/-- The path of arcs of a constant Whitney disk is constant. -/
theorem classEquiv_mk_of_forall_eq {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x : X}
    (hx : x ∈ Tα ∩ Tβ) {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x x u)
    (hconst : ∀ z, u z = x) :
    WhitneyPath.classEquiv hx hx (Quot.mk _ ⟨u, hu⟩) = Path.Homotopic.Quotient.refl _ := by
  change Path.Homotopic.Quotient.mk (WhitneyPath.toPath ⟨u, hu⟩) = _
  exact congrArg _ (Path.ext (funext fun t => Subtype.ext (ContinuousMap.ext fun s => hconst _)))

variable {D : PointedDiagram}

/-- A disk whose class has Maslov index one, and no other, takes more than one value. -/
theorem not_forall_eq_of_isMaslovIndex_one {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (h1 : ∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν → ν = 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hφ : Quot.mk _ ⟨u, hu⟩ = φ) : ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z' := by
  by_contra! hne
  have hx : ∀ z, u z = x.1 := fun z =>
    (hne z ⟨-Complex.I, by simp⟩).trans (hu.1 _ rfl)
  obtain rfl : y = x := Subtype.ext ((hu.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hx _))
  refine zero_ne_one (h1 0 ?_)
  have hc := classEquiv_mk_of_forall_eq y.2 hu hx
  rw [← hφ, ← (WhitneyPath.classEquiv y.2 y.2).symm_apply_apply (Quot.mk _ ⟨u, hu⟩), hc]
  exact MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses y.2

/-- A space with charts in the euclidean line has charts in the real line. -/
theorem exists_chart_real {M : Type*} [TopologicalSpace M]
    (h : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)) (u : M) :
    ∃ Φ : OpenPartialHomeomorph M ℝ, u ∈ Φ.source := by
  obtain ⟨_⟩ := h
  exact ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) u).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simp⟩

/-- The conclusion of transversality at the path `J` and compactness up to translation of the
disks of a class of index one leave finitely many unparametrised disks in the class. -/
theorem finite_unparametrizedModuli_of_seq_compact
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hTR : ∃ μ : ℤ,
      (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
      let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
      (μ ≤ 0 → M = ∅) ∧
      (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
      (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
      ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
        IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2))
    (hseq : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) →
      ∃ (k : ℕ → ℕ) (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        StrictMono k ∧ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ ∧
        (∀ n, IsTranslate (u (k n)) (w n)) ∧ Tendsto w atTop (𝓝 v)) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  obtain ⟨μ, hiff, -, hman, hfree, hinv, -⟩ := hTR
  obtain rfl : (1 : ℤ) = μ := (hiff 1).1 hμ
  obtain ⟨-, -, hcharts⟩ := hman 1 rfl
  set M := moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ
  have hM : {u ∈ M | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'} = M :=
    Subset.antisymm (fun u hu => hu.1) fun u hu => by
      obtain ⟨-, hw, hφ, -⟩ := id hu
      exact ⟨hu, not_forall_eq_of_isMaslovIndex_one (fun ν => (hiff ν).1) hw hφ⟩
  rw [hM] at hfree hinv hcharts
  refine finite_orbits_of_seq_compact (exists_chart_real hcharts) (fun u hu v huv => ?_)
    (fun u hu c d hc hd hcd => ?_) hseq
  · obtain ⟨c, hc, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation huv
    have h := hinv (-(2 / Real.pi) * Real.artanh c) u hu
    have e : diskShift (-(2 / Real.pi) * Real.artanh c) = diskTranslation c hc := by
      simp only [diskShift, shiftParam_artanh hc]
    rwa [← e]
  · have e : ∀ {a : ℝ} (ha : |a| < 1),
        diskShift (-(2 / Real.pi) * Real.artanh a) = diskTranslation a ha := fun ha => by
      simp only [diskShift, shiftParam_artanh ha]
    set τ := -(2 / Real.pi) * Real.artanh c with hτ
    set σ := -(2 / Real.pi) * Real.artanh d with hσ
    rw [← e hc, ← e hd, ← hτ, ← hσ] at hcd
    have h : u.comp (diskShift (τ - σ)) = u := by
      rw [sub_eq_add_neg, diskShift_add, ← ContinuousMap.comp_assoc, hcd, ContinuousMap.comp_assoc,
        ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id]
    have h0 : τ = σ := sub_eq_zero.1 (hfree _ u hu h)
    rw [← shiftParam_artanh hc, ← shiftParam_artanh hd, ← hτ, ← hσ, h0]

end FloerAnalysis.CPT
