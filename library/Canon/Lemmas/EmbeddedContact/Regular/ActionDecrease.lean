/-
Currents of index one lose action.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.Adjunction.Inequality
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official

/-!
# Currents of index one lose action

A holomorphic current whose ends have the same action consists of cylinders over closed orbits. So
for regular structures the currents of index one lose action, and so does the differential of
embedded contact homology.

## Main results

* `EmbeddedContact.HasECHIndex.action_lt`: the currents.
* `EmbeddedContact.IsRegularStructure.lt_of_integralCount_ne_zero`: the differential.
-/

open FarFloer.Taubes Manifold Manifold3 Set
open scoped ContDiff Manifold

universe u

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- **Currents of index one lose action.** -/
theorem HasECHIndex.action_lt (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hJ : IsRegularStructure α J)
    (h : HasECHIndex α J p m 𝒞 1) : action α m < action α p := by
  obtain ⟨hJ', ψ, -, -, u, hu, -⟩ := id h
  have h1 := (isTamedCurrent_complexStructure hα hJ').2 ⟨u, hu⟩
  have hX := isTamedStructure_complexStructure hα hJ'
  refine (h1.action_le hα hX).lt_of_ne fun h0 => ?_
  obtain ⟨w, -, h2, h3, -⟩ := (h.nonneg_and_eq_one hα hn he hJ.one_le).2.2 rfl
  rw [h1.eq_cylinderCurrent hα hX h0] at h3
  obtain ⟨O, hO, h4⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.2 (h3.trans_ne one_ne_zero)))
  obtain ⟨γ, τ, hγ, rfl⟩ := h1.isOrbitSet.1 O hO
  exact h2 ⟨_, ⟨γ, τ, hγ, rfl⟩, h4.symm⟩

/-- **The differential loses action.** -/
theorem IsRegularStructure.lt_of_integralCount_ne_zero (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsRegularStructure α J) {d : OrientationData α J} {p m : Generator α Γ}
    (h : integralCount d Γ p m ≠ 0) : action α m.1 < action α p.1 := by
  obtain ⟨P, 𝒞, h𝒞, -⟩ : (unparametrisedModuli α J p.1 m.1).Nonempty := by
    by_contra h0
    simp [integralCount, MonopoleFloer.signedCount, not_nonempty_iff_eq_empty.1 h0] at h
  exact ((h𝒞.2 1).2 rfl).action_lt hα hn he hJ

end EmbeddedContact
