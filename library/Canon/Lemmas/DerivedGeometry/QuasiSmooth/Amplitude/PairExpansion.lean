import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence

/-!
# Expansion of pairs in finitely many pairs

If the classes of pairs of a semifree algebra form a finite projective module, finitely many
pairs and covectors expand every pair up to boundaries, and a lift of the differential of pairs
projects the chains of degree one to the pairs.

* `DerivedGeometry.Amplitude.exists_pairClasses_expansion`: the expansion.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)
  {n : ℕ} (x : Fin n → A.zeroCycles) [IsNoetherianRing A.zeroHomology]

/-- **Pairs expand in finitely many pairs.** -/
theorem exists_pairClasses_expansion (hx : Function.Surjective (Presentation.classMap x))
    (hexact : IsExactAfterTensor G) (hfin : IsFiniteDegreeOne G) :
    ∃ (m : ℕ) (q : Fin m → LinearMap.ker (pairDiff G x))
      (C : Fin m → LinearMap.ker (pairDiff G x) →ₗ[A.zeroHomology] A.zeroHomology),
      (∀ j η, C j (pairBoundary G x η) = 0) ∧
        ∀ w, ∃ η, w = pairBoundary G x η + ∑ j, C j w • q j := by
  classical
  have := finite_pairClasses G x hfin
  have := projective_pairClasses G x hx hexact hfin
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' A.zeroHomology (PairClasses G x)
  obtain ⟨c, hc⟩ := Module.projective_lifting_property π LinearMap.id hπ
  choose q hq using fun j =>
    Submodule.Quotient.mk_surjective (LinearMap.range (pairBoundary G x)) (π (Pi.single j 1))
  let C : Fin m → LinearMap.ker (pairDiff G x) →ₗ[A.zeroHomology] A.zeroHomology := fun j =>
    (LinearMap.proj j).comp (c.comp (LinearMap.range (pairBoundary G x)).mkQ)
  refine ⟨m, q, C, fun j η => ?_, fun w => ?_⟩
  · show c (Submodule.Quotient.mk (pairBoundary G x η)) j = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ η), map_zero]
    rfl
  · have hw : Submodule.Quotient.mk w =
        (Submodule.Quotient.mk (∑ j, C j w • q j) : PairClasses G x) := by
      have h₁ : π (c (Submodule.Quotient.mk w)) = Submodule.Quotient.mk w :=
        LinearMap.congr_fun hc _
      conv_lhs => rw [← h₁, pi_eq_sum_univ' (c (Submodule.Quotient.mk w))]
      simp only [map_sum, map_smul, ← Submodule.mkQ_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, hq]
      rfl
    obtain ⟨η, hη⟩ := (Submodule.Quotient.eq _).1 hw
    exact ⟨η, by rw [hη, sub_add_cancel]⟩

end DerivedGeometry.Amplitude
