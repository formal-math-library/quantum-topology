/-
Functions of links in the model around the standard tube, with Laurent series as values.
-/
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Tube.ModelProduct
import Canon.Lemmas.BareCurves.Tube.Separation

/-!
# Functions of links with values of bounded order

## Main results

* `BareCurves.exists_isSkeinValue_model_of_bounded`: products of functions of links in the three
  rings of the model, if the orders of their values are bounded from below.
-/

open SkeinCount
open Homfly hiding thickening
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- A series of bounded order is a power series, up to a power of the variable. -/
private theorem exists_single_mul_eq {x : ℚ⸨X⸩} {N : ℤ} (h : ∀ m < N, x.coeff m = 0) :
    ∃ y : ℚ⟦X⟧, (y : ℚ⸨X⸩) = HahnSeries.single (-N) 1 * x := by
  refine ⟨.mk fun n => x.coeff (n + N), HahnSeries.ext (funext fun m => ?_)⟩
  rw [PowerSeries.coeff_coe, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  split_ifs with hm
  · exact (h _ (by omega)).symm
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

/-- **Products of functions of links in the three rings** of the model, for functions with values of
bounded order. The orders of the values of the product are bounded, too. -/
theorem exists_isSkeinValue_model_of_bounded {a : ℚ⸨X⸩ˣ} (ha : ∃ b : ℚ⟦X⟧ˣ, (b : ℚ⸨X⸩) = a)
    {g : Fin 3 → ClosedLink Annulus.region → ℚ⸨X⸩}
    (hg : ∀ j, IsSkeinValue (fun _ => ()) (fun _ => a) (HahnSeries.single 1 1) (g j))
    (hN : ∀ j, ∃ N, ∀ D, ∀ m < N, (g j D).coeff m = 0) :
    ∃ (Φ : ClosedLink modelRegion → ℚ⸨X⸩) (N : ℤ),
      IsSkeinValue modelIndex (fun _ => a) (HahnSeries.single 1 1) Φ ∧
      (∀ L, ∀ m < N, (Φ L).coeff m = 0) ∧
      ∀ (D : Fin 3 → ClosedLink Annulus.region) (L : ClosedLink modelRegion),
        L.1.points = (pushUnion modelPart fun j => (D j).1).points →
          Φ L = g 0 (D 0) * g 1 (D 1) * g 2 (D 2) := by
  obtain ⟨b, hb⟩ := ha
  choose N hN using hN
  choose g' hg' using fun j D => exists_single_mul_eq (hN j D)
  let ψ : ℚ⟦X⟧ →+* ℚ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℚ
  have hψ : Function.Injective ψ := HahnSeries.ofPowerSeries_injective
  have hb' : Units.map (ψ : ℚ⟦X⟧ →* ℚ⸨X⸩) b = a := Units.ext hb
  have hX : ψ PowerSeries.X = HahnSeries.single 1 1 := PowerSeries.coe_X
  have h1 (j : Fin 3) : IsSkeinValue (fun _ => ()) (fun _ => b) PowerSeries.X (g' j) := by
    rw [← isSkeinValue_comp_iff hψ, hb', hX]
    exact (funext (hg' j) : (fun D => ψ (g' j D)) = _) ▸
      (hg j).linearMap_comp (LinearMap.mulLeft ℚ⸨X⸩ (HahnSeries.single (-N j) 1))
  obtain ⟨Φ, hΦ, h2⟩ := exists_isSkeinValue_model (a := fun _ => b) (h1 0) (h1 1) (h1 2)
  rw [← isSkeinValue_comp_iff hψ, hb', hX] at hΦ
  refine ⟨_, N 0 + N 1 + N 2,
    hΦ.linearMap_comp (LinearMap.mulLeft ℚ⸨X⸩ (HahnSeries.single (N 0 + N 1 + N 2) 1)), ?_, ?_⟩
  · intro L m hm
    rw [LinearMap.mulLeft_apply, HahnSeries.coeff_single_mul, one_mul]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  · intro D L hL
    rw [LinearMap.mulLeft_apply, h2 D L hL, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    change _ * ((g' 0 (D 0) : ℚ⸨X⸩) * ((g' 1 (D 1) : ℚ⸨X⸩) * (g' 2 (D 2) : ℚ⸨X⸩))) = _
    rw [hg', hg', hg']
    have h3 : HahnSeries.single (N 0 + N 1 + N 2) (1 : ℚ) * HahnSeries.single (-N 0) 1 *
        HahnSeries.single (-N 1) 1 * HahnSeries.single (-N 2) 1 = 1 := by
      simp only [HahnSeries.single_mul_single, mul_one]
      rw [show N 0 + N 1 + N 2 + -N 0 + -N 1 + -N 2 = 0 by ring, HahnSeries.single_zero_one]
    linear_combination g 0 (D 0) * g 1 (D 1) * g 2 (D 2) * h3

end BareCurves
