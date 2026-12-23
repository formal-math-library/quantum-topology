import Canon.FareySet.IdealTriangulation
import Canon.FareySet.SurfaceSymmetry
import Canon.Lemmas.FareySet.IsotopyInvariance

/-!
# Symmetries of the Farey set under isotopy

The symmetries induced by the lifts of two isotopic homeomorphisms differ by a deck
transformation, and those of a composite are composites.

## Main results

* `FareySet.IdealTriangulation.exists_smul_of_isotopy`: isotopic homeomorphisms.
* `FareySet.IsSymmetryOver.mul`, `FareySet.IsSymmetryOver.one`: composites.
-/

open Filter
open scoped unitInterval

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {C : Type*} {p : E → S}
  {cusp : C → Filter E}

/-- The identity induces the identity. -/
theorem IsSymmetryOver.one : IsSymmetryOver p cusp (1 : S ≃ₜ S) 1 :=
  ⟨Homeomorph.refl E, fun _ => rfl, fun _ => map_id⟩

/-- A composite induces the composite. -/
theorem IsSymmetryOver.mul {φ φ' : S ≃ₜ S} {Φ Φ' : Equiv.Perm C}
    (h : IsSymmetryOver p cusp φ Φ) (h' : IsSymmetryOver p cusp φ' Φ') :
    IsSymmetryOver p cusp (φ * φ') (Φ * Φ') := by
  obtain ⟨ψ, hψ, hc⟩ := h
  obtain ⟨ψ', hψ', hc'⟩ := h'
  exact ⟨ψ'.trans ψ, fun e => (hψ (ψ' e)).trans (congrArg φ (hψ' e)), fun c => by
    rw [show ⇑(ψ'.trans ψ) = ψ ∘ ψ' from rfl, ← map_map, hc', hc]
    rfl⟩

namespace IdealTriangulation

variable {G : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {ι : Type*}

/-- **Isotopic homeomorphisms have the same symmetries up to a deck transformation.** -/
theorem exists_smul_of_isotopy [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S]
    (T : IdealTriangulation G p cusp ι) (F : C(I × S, S))
    (hF : ∀ t, IsHomeomorph fun x => F (t, x)) (hF0 : ∀ x, F (0, x) = x) {φ φ' : S ≃ₜ S}
    (hF1 : ∀ x, F (1, φ x) = φ' x) {Φ Φ' : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ)
    (h' : IsSymmetryOver p cusp φ' Φ') : ∃ g : G, ∀ c, Φ' c = g • Φ c := by
  obtain ⟨ψ, hψ, hc⟩ := h
  obtain ⟨ψ', hψ', hc'⟩ := h'
  have hq := T.isQuotientCoveringMap
  have := hq.toContinuousConstSMul
  obtain ⟨H, hH, hH0⟩ := exists_lift_homotopy hq.isCoveringMap F hF0
  have hover : ∀ e, p (H (1, ψ e)) = p (ψ' e) := fun e => by rw [hH, hψ, hF1, hψ']
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 (hover e₀))
  have hpg : ∀ e, p (g • e) = p e := fun e => hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have heq : (fun e => H (1, ψ e)) = fun e => g • ψ' e :=
    hq.isCoveringMap.eq_of_comp_eq (by fun_prop) ((continuous_const_smul g).comp ψ'.continuous)
      (funext fun e => by simp [Function.comp, hpg, hover]) e₀ hg.symm
  refine ⟨g⁻¹, fun c => ?_⟩
  rw [eq_inv_smul_iff]
  by_contra hne
  have := T.cusp_neBot (Φ c)
  have := T.cusp_neBot c
  have hfix : Tendsto (fun e => H (1, e)) (cusp (Φ c)) (cusp (Φ c)) :=
    tendsto_lift_cusp T.disjoint_cusp (fun l a b d => T.exists_le_cusp l a d b) F hF H hH hH0
      (fun s hs => T.exists_isPreconnected_cusp (Φ c) s hs) continuous_id tendsto_id
      (T.tendsto_cusp (Φ c)) 1
  have h1 : Tendsto (fun e => H (1, ψ e)) (cusp c) (cusp (Φ c)) :=
    hfix.comp (by rw [← hc c]; exact tendsto_map)
  have h2 : Tendsto (fun e => H (1, ψ e)) (cusp c) (cusp (g • Φ' c)) := by
    rw [heq, ← T.map_smul_cusp g, ← hc' c]
    exact tendsto_map.comp tendsto_map
  exact h2.not_tendsto (T.disjoint_cusp _ _ hne) h1

end IdealTriangulation

end FareySet
