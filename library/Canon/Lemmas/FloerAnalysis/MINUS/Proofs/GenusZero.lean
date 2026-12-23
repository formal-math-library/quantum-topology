/-
The minus complex of a diagram without circles.
-/
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FloerAnalysis.MINUS.Assembly
import Canon.Lemmas.FloerAnalysis.MINUS.GradingTransfer
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# The minus complex in genus zero

Without circles there is one generator and the only class has index and multiplicities zero.  So
the differential is zero and the gradings that are zero are gradings of the complex.

## Main results

* `FloerAnalysis.MinusLaws.isGrading_zero_of_noCircles`.
* `FloerAnalysis.MinusLaws.isMinusComplex_of_genus_eq_zero`: in genus zero every path gives a
  minus complex.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis.MinusLaws

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Without circles no class has index one. -/
theorem not_hasClassMaslovIndex_one_of_noCircles (hd : d = 0) (a b : Fin d → Set S)
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
  subst hd
  exact fun h => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h)

/-- Without circles the differential is zero. -/
theorem minusDifferential_eq_zero_of_noCircles (hd : d = 0) (a b : Fin d → Set S) (w : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    minusDifferential a b (fun _ : Fin 1 => w) J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  refine (congrArg (Finsupp.single y) (finsum_eq_zero_of_forall_eq_zero fun k => ?_)).trans
    (Finsupp.single_zero y)
  refine (congrArg (MvPolynomial.monomial k) ?_).trans (map_zero _)
  exact finsum_eq_zero_of_forall_eq_zero fun φ =>
    if_neg fun h => not_hasClassMaslovIndex_one_of_noCircles hd a b φ h.1

/-- **The gradings in genus zero.** -/
theorem isGrading_zero_of_noCircles (hd : d = 0) (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) (fun _ => 0)
      fun _ _ => 0 := by
  have hd0 := minusDifferential_eq_zero_of_noCircles hd a b w J
  subst hd
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  refine ⟨fun x y φ μ nw hμ hnw => ?_, fun x y φ j nw nz hnw hnz => ?_,
    ⟨Finsupp.single hU.default 1, ?_, ?_, ?_⟩, fun e he c hc _ => ?_, fun s => ?_⟩
  · have h1 := (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ
    have h2 := fun i => (PointModel.hasClassMultiplicity_iff _ a b w φ (nw i)).1 (hnw i)
    simp [maslovDifference, h1, h2]
  · have h1 := fun i => (PointModel.hasClassMultiplicity_iff _ a b w φ (nw i)).1
      (hnw i (Subsingleton.elim _ _))
    have h2 := fun i => (PointModel.hasClassMultiplicity_iff _ a b z φ (nz i)).1
      (hnz i (Subsingleton.elim _ _))
    simp [alexanderDifference, h1, h2]
  · exact single_mem_maslovPiece (M := fun _ => (0 : ℤ)) hU.default
  · exact LinearMap.congr_fun hd0 _
  · rw [show minusDifferential.model SymmetricProductSpace.mk a b _ J = 0 from hd0,
      LinearMap.range_zero, Submodule.mem_bot]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  · refine (Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_ : c = 0) ▸ Submodule.zero_mem _
    simp only [Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_zero]
    by_contra hne
    have h1 := mem_maslovPiece_iff.1 hc x m (MvPolynomial.mem_support_iff.2 hne)
    have h2 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    omega
  · rw [Grid.alexanderReflection_id]
    by_cases hs : s = 0
    · subst hs
      rw [show (fun _ : Fin 1 => -(0 : Fin 1 → ℚ) 0) = 0 from funext fun _ => neg_zero]
    · have hzero : ∀ t : Fin 1 → ℚ, t ≠ 0 → ∀ e, Module.finrank (ZMod 2) (bigradedHomology
          (hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
            (fun _ : Fin 1 => z) J) (fun _ => (0 : ℤ)) (fun _ _ => (0 : ℚ)) e t) = 0 :=
        fun t ht e => finrank_bigradedHomology_eq_zero fun _ h => ht h.2.symm
      exact (finsum_eq_zero_of_forall_eq_zero (hzero s hs)).trans
        (finsum_eq_zero_of_forall_eq_zero (hzero _ fun h => hs (funext fun j => by
          rw [Subsingleton.elim j 0]
          simpa using congrFun h 0))).symm

/-- **In genus zero every path gives a minus complex.** -/
theorem isMinusComplex_of_genus_eq_zero (D : SphereDiagram) (hD : D.genus + 1 - 1 = 0)
    (z : D.Surface) (J : D.StructurePath) : IsMinusComplex D z J := by
  have hno := fun (x y : D.Generator)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1) =>
    not_hasClassMaslovIndex_one_of_noCircles hD _ _ φ
  have h0 : knotDifferential D J = 0 :=
    minusDifferential_eq_zero_of_noCircles hD (Set.range ∘ D.lower) (Set.range ∘ D.upper) _ J
  have := AnalyticBridge.finite_generator D
  have := Fintype.ofFinite D.Generator
  refine ⟨⟨fun x y φ h => absurd h (hno x y φ), fun x => ?_⟩, by rw [h0]; simp,
    ⟨_, _, isGrading_zero_of_noCircles hD _ _ _ z J⟩, fun M A _ => ?_⟩
  · exact Set.finite_empty.subset fun p hp => hno x p.1 p.2 hp.1
  · rw [h0]
    exact isFilteredComplex M id A 0 (by simp) (by simp) (LinearMap.comp_zero 0)

end FloerAnalysis.MinusLaws
