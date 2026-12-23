/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily

/-!
# Ring maps and consistent families

The image of a consistent family under a ring map is consistent, and a family whose image under
an injective one is consistent is consistent.

## Main statements

* `Cluster.IsConsistentFamily.map`;
* `Cluster.IsConsistentFamily.of_map`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k] {K : Type*} [CommRing K] {φ : k →+* K} {q : kˣ}
  {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} {F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

/-- A product of crossings of a family is mapped to that of a family with the image coefficients
at the generic points. -/
theorem map_coeff_eventProduct_crossingEvent (hF : ∀ n y, PowerSeries.constantCoeff (F n y) = 1)
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
      ∀ j, φ (PowerSeries.coeff j (F n y)) = PowerSeries.coeff j (F' n y))
    {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {N : ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
    (hts : IsCrossingTimes γ N ts n) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    φ (MvPowerSeries.coeff ν (eventProduct B q (ts.map (crossingEvent F γ n)) m)) =
      MvPowerSeries.coeff ν
        (eventProduct B (Units.map φ.toMonoidHom q) (ts.map (crossingEvent F' γ n)) m) := by
  have hev : IsEventSeq (ts.map (crossingEvent F γ n)) := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact ⟨ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1, hF _ _⟩
  rw [map_coeff_eventProduct φ q hev, List.map_map]
  refine congrArg (fun L => MvPowerSeries.coeff ν (eventProduct B _ L m))
    (List.map_congr_left fun t ht => ?_)
  obtain ⟨⟨h0, h1⟩, hp, -, hz⟩ := hts.2.1 t ht
  have hgen := (hγ.2.2.2.2 t ⟨h0.le, h1.le⟩ _
    (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hp)) hz).1
  simp only [Function.comp_apply, crossingEvent, Prod.mk.injEq, true_and, and_true]
  exact PowerSeries.ext fun j => by rw [PowerSeries.coeff_map, h _ hp _ hgen j]

/-- The image of a consistent family is consistent. -/
theorem IsConsistentFamily.map (hF : IsConsistentFamily B q F) (φ : k →+* K) :
    IsConsistentFamily B (Units.map φ.toMonoidHom q) fun n y => PowerSeries.map φ (F n y) := by
  have h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
      ∀ j, φ (PowerSeries.coeff j (F n y)) = PowerSeries.coeff j (PowerSeries.map φ (F n y)) :=
    fun n _ y _ j => (PowerSeries.coeff_map φ j _).symm
  refine ⟨fun n y => ?_, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF.1, map_one]
  · rw [← map_coeff_eventProduct_crossingEvent hF.1 h hγ hts,
      ← map_coeff_eventProduct_crossingEvent hF.1 h hγ' hts',
      hF.2 γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m]

/-- A family with a consistent image under an injective map is consistent. -/
theorem IsConsistentFamily.of_map (hφ : Function.Injective φ)
    (hF' : IsConsistentFamily B (Units.map φ.toMonoidHom q) F')
    (h₁ : ∀ n y, PowerSeries.constantCoeff (F n y) = 1)
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
      ∀ j, φ (PowerSeries.coeff j (F n y)) = PowerSeries.coeff j (F' n y)) :
    IsConsistentFamily B q F := by
  refine ⟨h₁, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => hφ ?_⟩
  rw [map_coeff_eventProduct_crossingEvent h₁ h hγ hts,
    map_coeff_eventProduct_crossingEvent h₁ h hγ' hts',
    hF'.2 γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m]

end Cluster
