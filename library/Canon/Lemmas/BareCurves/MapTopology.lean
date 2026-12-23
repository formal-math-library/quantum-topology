/-
Continuous functions of bare maps, and families whose parameter is a function of the map.
-/
import Canon.Lemmas.BareCurves.Family

/-!
# Continuous functions of bare maps

The parameter of a family of perturbations may be replaced by a continuous function of the map.

## Main definitions

* `BareCurves.IsMapContinuous`: the continuous functions for the topology of maps.
* `BareCurves.Family.along`: a family whose parameter is a function of the map.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]

section Topology

variable (σ : T → SymplecticForm 𝓘(ℝ, E) X) (J : T → EndoField E X) (L : Set X)

/-- The function `f` of maps is **continuous** along nearly holomorphic maps. -/
def IsMapContinuous {Y : Type*} [TopologicalSpace Y] (f : T → BareMap L → Y) : Prop :=
  ∀ t u P, Tendsto (fun q => f q.1 q.2.1) (𝓝 t ×ˢ nearly (σ t) (J t) u P) (𝓝 (f t u))

end Topology

variable {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}

theorem isMapContinuous_iff {Y : Type*} [TopologicalSpace Y] {f : T → BareMap L → Y} :
    IsMapContinuous σ J L f ↔ Continuous[mapTopology σ J L, _] fun q => f q.1 q.2 := by
  let := mapTopology σ J L
  exact ⟨fun h => ⟨fun U hU q hq P => h q.1 q.2 P (hU.mem_nhds hq)⟩, fun h t u P =>
    tendsto_nhds.2 fun U hU hu => hU.preimage h (t, u) hu P⟩

variable {T' : Type} [TopologicalSpace T'] {σ' : T' → SymplecticForm 𝓘(ℝ, E) X}
  {J' J₀' : T' → EndoField E X}

/-- **The parameter** of a family as a function `f` of another parameter and the map. -/
def Family.along (Λ : Family σ' J' J₀' L) {f : T → BareMap L → T'} (hf : IsMapContinuous σ J L f)
    (hσ : ∀ t u, σ' (f t u) = σ t) (hJ : ∀ t u, J' (f t u) = J t)
    (hJ₀ : ∀ t u, J₀' (f t u) = J₀ t) : Family σ J J₀ L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u := Λ.branch (f t u) u
  comp_self t u := Λ.comp_self (f t u) u
  contMDiff t u := Λ.contMDiff (f t u) u
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    exact ⟨K, hK, hKL, fun t u k p x hx => by rw [h _ u k p x hx, hJ₀]⟩
  continuity t u P O hO hP K hK ε hε := by
    have h := Λ.continuity (f t u) u P O hO hP K hK ε hε
    simp only [hσ, hJ] at h
    exact ((hf t u P).prodMk tendsto_snd).eventually h

end BareCurves
