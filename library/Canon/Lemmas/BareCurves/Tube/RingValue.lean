/-
Functions of links that pick out one closed idempotent, and their values at rings.
-/
import Canon.Lemmas.BareCurves.Tube.RingMap
import Canon.Lemmas.BareCurves.Tube.Separation

/-!
# Rings around closed braids

For each diagram there is a function of framed links in the thickened annulus that picks out the
coefficient of its closed idempotent.  A ring around a closed braid multiplies this coefficient by a
number that determines the diagram.

## Main results

* `BareCurves.exists_ringValue`: the functions.
-/

open LowDimensionalTopology.OoguriVafa SkeinCount
open Homfly hiding thickening
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- Rings around closed braids, over a field that contains the power series. -/
theorem exists_ringValue_map {K : Type} [Field K] {ψ : ℚ⟦X⟧ →+* K} (hψ : Function.Injective ψ)
    (k : ℕ) : ∃ (a : Kˣ) (e : YoungDiagram → K), (∃ b : ℚ⟦X⟧ˣ, ψ b = a) ∧ Function.Injective e ∧
      ∀ μ : YoungDiagram, μ.card ≤ k → ∃ (g : ClosedLink Annulus.region → K) (m : ℕ) (A : ℕ → K),
        IsSkeinValue (fun _ => ()) (fun _ => a) (ψ PowerSeries.X) g ∧
        (∀ D, ∃ b : ℕ → ℚ⟦X⟧, g D = ∑ j ∈ Finset.range m, A j * ψ (b j)) ∧
        ∀ χ, IsBraidCharacter μ.card χ → ∀ (β : Braid.BraidGroup μ.card) D,
          Quot.mk _ D = Annulus.closureClass β → g D = ψ (χ β μ) ∧
            ∀ (l R : ℝ) (L : ClosedLink Annulus.region), 0 < l → 0 < R → 2 * l ^ 2 < R ^ 2 →
              IsRinged l R D L → g L = e μ * ψ (χ β μ) := by
  let _ := (ψ.comp PowerSeries.C).toAlgebra
  have := algebraRat.charZero K
  let s := Units.map (ψ : ℚ⟦X⟧ →* K) (halfPowerSeries ℚ)
  have hs : Transcendental ℤ (s : K) := transcendental_halfPowerSeries hψ
  have hz : (s : K) - ((s⁻¹ : Kˣ) : K) = ψ PowerSeries.X := by
    rw [← halfPowerSeries_sub_inv ℚ, map_sub]
    rfl
  let v := (s ^ (k + 1))⁻¹
  have hv : v⁻¹ = s ^ (k + 1) := inv_inv _
  let v' := (halfPowerSeries ℚ ^ (k + 1))⁻¹
  have hp : ParamMap ψ 1 v' PowerSeries.X 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) :=
    ⟨by simp, congrArg Units.val (show Units.map (ψ : ℚ⟦X⟧ →* K) v' = v by simp [v, v', s]),
      hz.symm⟩
  -- the value of the circle
  obtain ⟨δ, hδ⟩ := sub_dvd_pow_sub_pow (halfPowerSeries ℚ : ℚ⟦X⟧)
    ((halfPowerSeries ℚ)⁻¹ : ℚ⟦X⟧ˣ) (k + 1)
  obtain ⟨G, hG0, hG, hGr⟩ := exists_linkingMap_ringed (1 : ℚ⟦X⟧ˣ) v' PowerSeries.X
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_linkingFunctional_of_map (s := s) hp (δ' := δ) (by
      rw [halfPowerSeries_sub_inv] at hδ
      rw [← hδ]
      simp [v']) (isUnit_iff_ne_zero.2 (by simpa using sub_inv_ne_zero hs)) (by simp)
      (sq_ne_one_of_transcendental hs hv) hG0 hG
  refine ⟨s ^ (k + 1), circleEigen 1 v s, ⟨halfPowerSeries ℚ ^ (k + 1), ?_⟩,
    circleEigen_injective hs, fun μ hμ => ?_⟩
  · rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]
    rfl
  obtain ⟨m, A, hA⟩ := exists_coeff_idempotentClosure hs hv hμ h2 h3
  have hF (D) : (∑ j ∈ Finset.range m, A μ j • g j) (ClosedSkein.mk 1 v _ D) =
      ∑ j ∈ Finset.range m, A μ j * g j (ClosedSkein.mk 1 v _ D) := by simp
  refine ⟨fun D => (∑ j ∈ Finset.range m, A μ j • g j) (ClosedSkein.mk 1 v _ D), m, A μ, ?_,
    fun D => ?_, fun χ hχ β D hD => ?_⟩
  · have h := (isSkeinValue_mk Annulus.region v ((s : K) - ((s⁻¹ : Kˣ) : K))).linearMap_comp
      (∑ j ∈ Finset.range m, A μ j • g j)
    rw [hv] at h
    rwa [← hz]
  · choose b hb using fun j => h1 j D
    exact ⟨b, by simp only [hF, hb]⟩
  · choose W hW using Annulus.exists_isIdempotentClosure 1 v s
      (admissible_and_injective_eval₂ hs).1
    have h : Annulus.braidClosure 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) β = ClosedSkein.mk 1 v _ D := by
      rw [Annulus.braidClosure, ← hD]
      rfl
    have h5 := hA W hW (fun μ => ψ (χ β μ)) μ rfl
    rw [← hχ K ψ _ s rfl W hW β, h] at h5
    refine ⟨by simpa [hF] using h5 0, fun l R L hl hR hlR hL => ?_⟩
    simpa [hF, fun j => h4 j (j + 1) L D (hGr j l R D L hl hR hlR hL)] using h5 1

/-- The products of a Laurent series with power series have no terms of low degree. -/
theorem exists_forall_coeff_mul_eq_zero (x : ℚ⸨X⸩) :
    ∃ N : ℤ, ∀ (b : ℚ⟦X⟧), ∀ i < N, (x * (b : ℚ⸨X⸩)).coeff i = 0 :=
  ⟨x.order, fun b i hi => by
    rw [← LaurentSeries.single_order_mul_powerSeriesPart x, mul_assoc, ← PowerSeries.coe_mul,
      HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, if_pos (by omega), mul_zero]⟩

/-- **Rings around closed braids.**  For each size there are functions of framed links that pick out
one closed idempotent, and a ring multiplies its coefficient by a number `e μ`. -/
theorem exists_ringValue (k : ℕ) : ∃ (a : ℚ⸨X⸩ˣ) (e : YoungDiagram → ℚ⸨X⸩),
    (∃ b : ℚ⟦X⟧ˣ, (b : ℚ⸨X⸩) = a) ∧ Function.Injective e ∧
    ∀ μ : YoungDiagram, μ.card ≤ k → ∃ (g : ClosedLink Annulus.region → ℚ⸨X⸩) (N : ℤ),
      IsSkeinValue (fun _ => ()) (fun _ => a) (HahnSeries.single 1 1) g ∧
      (∀ D, ∀ m < N, (g D).coeff m = 0) ∧
      ∀ χ, IsBraidCharacter μ.card χ → ∀ (β : Braid.BraidGroup μ.card) D,
        Quot.mk _ D = Annulus.closureClass β → g D = (χ β μ : ℚ⟦X⟧) ∧
          ∀ (l R : ℝ) (L : ClosedLink Annulus.region), 0 < l → 0 < R → 2 * l ^ 2 < R ^ 2 →
            IsRinged l R D L → g L = e μ * (χ β μ : ℚ⟦X⟧) := by
  rw [← HahnSeries.ofPowerSeries_X]
  obtain ⟨a, e, ha, he, h⟩ := exists_ringValue_map
    (ψ := HahnSeries.ofPowerSeries ℤ ℚ) HahnSeries.ofPowerSeries_injective k
  refine ⟨a, e, ha, he, fun μ hμ => ?_⟩
  obtain ⟨g, m, A, hg, hb, hχ⟩ := h μ hμ
  choose N hN using fun j => exists_forall_coeff_mul_eq_zero (A j)
  obtain ⟨M, hM⟩ := ((Finset.range m).image N).bddBelow
  refine ⟨g, M, hg, fun D i hi => ?_, hχ⟩
  obtain ⟨b, hb⟩ := hb D
  rw [hb, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun j hj => hN j _ i
    (hi.trans_le (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem N hj))))

end BareCurves
