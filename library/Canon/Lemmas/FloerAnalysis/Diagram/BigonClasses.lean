/-
Classes of Whitney disks between the corners of the bigon, in both directions.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.BigonSymmetric
import Canon.Lemmas.HeegaardFloer.CapCount

/-!
# Classes between the corners of the bigon

For the real axis and the unit circle without `-i` there are constant disks, the bigon and its
reflection.  So some class leads from each corner to each corner, and it has a Maslov index and,
at a point off the curves, a multiplicity.

## Main results

* `FloerAnalysis.BigonSymmetric.exists_class`: such a class.
-/

open scoped Manifold ContDiff

open Complex HeegaardFloer HeegaardFloer.PlaneModel

noncomputable section

namespace FloerAnalysis.BigonSymmetric

/-- A class of Whitney disks, with an index and a multiplicity, joins every two corners. -/
theorem exists_class {z : ℂ} (hza : z.im ≠ 0) (hzb : ‖z‖ ≠ 1) (x y : Gen) :
    ∃ (φ : WhitneyClass (torus axisCurve) (torus circleCurve) (x : SymmetricProductSpace ℂ 1) y)
      (μ n : ℤ), IsMaslovIndex axisCurve circleCurve φ μ ∧
        HasClassMultiplicity SymmetricProductSpace.mk axisCurve circleCurve z φ n := by
  obtain ⟨u, rfl⟩ := genEquiv.surjective x
  obtain ⟨v, rfl⟩ := genEquiv.surjective y
  suffices h : ∃ (ψ : WhitneyClass realAxisTorus puncturedCircleTorus (u : Fin 1 → ℂ) v) (μ : ℤ),
      HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) axisCurve circleCurve ψ μ by
    obtain ⟨ψ, μ, hμ⟩ := h
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (a := axisCurve) (b := circleCurve) (p := z)
      (fun _ h => hza h) (fun _ h => hzb h.1) (classes u v ψ)
    exact ⟨classes u v ψ, μ, n, (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
      (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve ψ μ).2 hμ, hn⟩
  have hconst : ∀ c : ℂ, c = -1 ∨ c = 1 →
      IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => c) (fun _ => c)
        (planeDisk (ContinuousMap.const _ c)) := fun c hc =>
    isWhitneyDisk_planeDisk_iff.2 ⟨fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => by rcases hc with rfl | rfl <;> simp,
      fun _ _ _ => by rcases hc with rfl | rfl <;> simp [Complex.ext_iff]⟩
  have hrev : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1)
      (planeDisk (bigonDisk.comp ModelDisk.conjDisk)) := by
    obtain ⟨e1, e2, e3, e4⟩ :=
      isWhitneyDisk_planeDisk_iff.1 isWhitneyDisk_planeDisk_bigonDisk
    refine isWhitneyDisk_planeDisk_iff.2
      ⟨fun z hz => e2 _ ?_, fun z hz => e1 _ ?_, fun z hn hr => e3 _ ?_ ?_,
        fun z hn hr => e4 _ ?_ ?_⟩ <;>
      simp_all [ModelDisk.coe_conjDisk]
  rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus v with rfl | rfl
  · exact ⟨Quot.mk _ ⟨_, hconst (-1) (Or.inl rfl)⟩, 0,
      (hasClassMaslovIndex_same_iff _ _ 0).2 rfl⟩
  · exact ⟨bigonClass, 1, (hasClassMaslovIndex_bigon_iff _ 1).2 rfl⟩
  · exact ⟨Quot.mk _ ⟨_, hrev⟩, -1, (hasClassMaslovIndex_bigon_reversed_iff _ _).2 rfl⟩
  · exact ⟨Quot.mk _ ⟨_, hconst 1 (Or.inr rfl)⟩, 0,
      (hasClassMaslovIndex_same_iff _ _ 0).2 rfl⟩

end FloerAnalysis.BigonSymmetric

end
