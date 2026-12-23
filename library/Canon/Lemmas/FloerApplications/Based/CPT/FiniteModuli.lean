/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli

/-!
# Finiteness in index one, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FarFloer.Based.CPT

open FloerAnalysis
open FloerAnalysis.CPT

variable {D : BasedDiagram}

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

end FarFloer.Based.CPT
