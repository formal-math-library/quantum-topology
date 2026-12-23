/-
The link complex of a diagram without circles.
-/
import Canon.Lemmas.FloerAnalysis.Grid.ReflectionOne
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Gradings of a diagram without circles

A doubly pointed diagram of genus zero has no circle and one generator.  The only class has
Maslov index zero and multiplicity zero everywhere, so both differentials vanish and the zero
functions are the normalised Maslov and Alexander gradings, for every path of structures.

## Main results

* `FloerAnalysis.Link.minusDifferential_eq_zero_of_genus_zero`: the differential vanishes.
* `FloerAnalysis.Link.hatFloerDifferential_eq_zero_of_genus_zero`: so does the hat differential.
* `FloerAnalysis.Link.isGrading_zero_of_genus_zero`: the gradings are zero.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (a b : Fin 0 → Set S) (w z : Fin 1 → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- Without circles no class is counted: it has index zero. -/
theorem diskCount_eq_zero_of_genus_zero (x y : SymmetricProductSpace S 0)
    (P : WhitneyClass (torus a) (torus b) x y → Prop) :
    diskCount SymmetricProductSpace.mk a b J x y P = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => by
    simpa using (PointModel.hasClassMaslovIndex_iff SymmetricProductSpace.mk a b φ 1).1 h.1

/-- Without circles the minus differential vanishes. -/
theorem minusDifferential_eq_zero_of_genus_zero : minusDifferential a b w J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  refine (congrArg (Finsupp.single y) (finsum_eq_zero_of_forall_eq_zero fun k => ?_)).trans
    (Finsupp.single_zero y)
  exact (congrArg (MvPolynomial.monomial k)
    (diskCount_eq_zero_of_genus_zero a b J _ _ _)).trans (map_zero _)

/-- Without circles the differential of the hat complex vanishes. -/
theorem hatFloerDifferential_eq_zero_of_genus_zero :
    hatFloerDifferential SymmetricProductSpace.mk a b w z J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  exact (congrArg (Finsupp.single y) (diskCount_eq_zero_of_genus_zero a b J _ _ _)).trans
    (Finsupp.single_zero y)

/-- **Without circles the zero functions are the normalised gradings.** -/
theorem isGrading_zero_of_genus_zero :
    IsGrading a b w z J (id : Fin 1 → Fin 1) (fun _ => 0) fun _ _ => 0 := by
  obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter a b
  set x₀ : ↥(torus a ∩ torus b) := hu.default
  change IsGrading.model SymmetricProductSpace.mk a b w z J id (fun _ => 0) fun _ _ => 0
  refine ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hw hz => ?_, ?_, fun e he c hc _ => ?_,
    fun s => ?_⟩
  · simp [maslovDifference, (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1 hμ,
      fun i => (PointModel.hasClassMultiplicity_iff _ a b _ φ (nw i)).1 (hn i)]
  · have h1 : ∀ i, id i = j → ((nz i : ℚ) - nw i) = 0 := fun i hi => by
      simp [(PointModel.hasClassMultiplicity_iff _ a b _ φ (nw i)).1 (hw i hi),
        (PointModel.hasClassMultiplicity_iff _ a b _ φ (nz i)).1 (hz i hi)]
    rw [alexanderDifference, Finset.sum_eq_zero fun i hi => h1 i (Finset.mem_filter.1 hi).2]
    simp
  · refine ⟨Finsupp.single x₀ 1, AddSubgroup.subset_closure ⟨x₀, 0, by simp, ?_⟩, ?_, ?_⟩
    · simp
    · exact LinearMap.congr_fun (minusDifferential_eq_zero_of_genus_zero a b w J) _
    · rintro ⟨u, hu⟩
      exact (Finsupp.single_ne_zero.2 one_ne_zero)
        (hu.symm.trans (LinearMap.congr_fun (minusDifferential_eq_zero_of_genus_zero a b w J) u))
  · have h0 : maslovPiece (l := 1) (fun _ : ↥(torus a ∩ torus b) => (0 : ℤ)) e = ⊥ := by
      refine AddSubgroup.closure_eq_bot_iff.2 ?_
      rintro _ ⟨x, m, hm, -⟩
      exfalso
      have : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      simp only [zero_sub] at hm
      omega
    obtain rfl : c = 0 := AddSubgroup.mem_bot.1 (h0 ▸ hc)
    exact zero_mem _
  · rw [Grid.alexanderReflection_id]
    by_cases hs : s 0 = 0
    · rw [show (fun _ : Fin 1 => -s 0) = s from funext fun i => by
        rw [Subsingleton.elim i 0, hs, neg_zero]]
    have hsub : ∀ (e : ℤ) (t : Fin 1 → ℚ), t 0 ≠ 0 → Module.finrank (ZMod 2)
        (bigradedHomology (hatFloerDifferential SymmetricProductSpace.mk a b w z J)
          (fun _ => (0 : ℤ)) (fun _ _ => (0 : ℚ)) e t) = 0 := fun e t ht => by
      have : Subsingleton (bigradedHomology (hatFloerDifferential SymmetricProductSpace.mk a b w z J)
          (fun _ => (0 : ℤ)) (fun _ _ => (0 : ℚ)) e t) := by
        refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
        have hv : (v.1 : ↥(torus a ∩ torus b) →₀ ZMod 2) = 0 := Finsupp.ext fun y => by
          by_contra hy
          exact ht (congrFun ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hy)).2
            0).symm
        rw [show v = 0 from Subtype.ext hv]
        exact zero_mem _
      exact Module.finrank_zero_of_subsingleton
    exact (finsum_eq_zero_of_forall_eq_zero fun e => hsub e s hs).trans
      (finsum_eq_zero_of_forall_eq_zero fun e => hsub e _ (neg_ne_zero.2 hs)).symm

end FloerAnalysis.Link
