/-
Unparametrised disks as the orbits of the translations.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# The space of unparametrised disks as an orbit space

The real numbers act on the moduli space `M(φ)` of holomorphic disks by the translations of the
strip, and the space of unparametrised disks is the topological quotient `M(φ) / ℝ`.

* `FloerAnalysis.UnparametrizedModuliSpace.exists_orbitSpace_homeomorph`
-/

open Metric
open scoped Manifold ContDiff

open HeegaardFloer (WhitneyClass moduliSpace)

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- **The space of unparametrised disks is `M(φ) / ℝ`**: the quotient of the moduli space by the
orbits of the translations of the strip. -/
theorem UnparametrizedModuliSpace.exists_orbitSpace_homeomorph :
    ∃ _ : AddAction ℝ (moduliSpace I J Tα Tβ x y φ),
      (∀ (τ : ℝ) (u : moduliSpace I J Tα Tβ x y φ), (τ +ᵥ u).1 = translate τ u.1) ∧
        ∃ e : Quotient (AddAction.orbitRel ℝ (moduliSpace I J Tα Tβ x y φ)) ≃ₜ
            UnparametrizedModuliSpace I J Tα Tβ x y φ,
          ∀ u, e (Quotient.mk _ u) = UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u := by
  let a : AddAction ℝ (moduliSpace I J Tα Tβ x y φ) :=
    { vadd := fun τ u => ⟨translate τ u.1, translate_mem_moduliSpace u.2 τ⟩
      zero_vadd := fun u => Subtype.ext (by
        change translate 0 u.1 = u.1
        rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
      add_vadd := fun σ τ u => Subtype.ext (by
        change translate (σ + τ) u.1 = translate σ (translate τ u.1)
        rw [translate_eq_comp_diskShift, translate_eq_comp_diskShift, translate_eq_comp_diskShift,
          ContinuousMap.comp_assoc, ← diskShift_add, add_comm]) }
  have h : AddAction.orbitRel ℝ (moduliSpace I J Tα Tβ x y φ) =
      Setoid.ker (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ) := by
    refine Setoid.ext fun u v => ⟨?_, fun h => ?_⟩
    · rintro ⟨τ, rfl⟩
      exact ((GLUB.mk_eq_mk_iff _ _).2 (GLUB.isTranslate_translate τ v.1)).symm
    · obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq_of_mk_eq (Setoid.ker_def.1 h).symm
      exact ⟨τ, Subtype.ext hτ⟩
  refine ⟨a, fun _ _ => rfl, ?_⟩
  rw [h]
  exact ⟨Topology.IsQuotientMap.homeomorph (f := ⟨_, GLUB.isOpenQuotientMap_mk.continuous⟩)
    GLUB.isOpenQuotientMap_mk.isQuotientMap, fun _ => rfl⟩

end FloerAnalysis
