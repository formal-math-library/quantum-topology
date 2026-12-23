/-
Gates of one network in another one.
-/
import Canon.Lemmas.FerromagneticPoint.FourRooms
import Canon.Lemmas.FerromagneticPoint.RecordScales

/-!
# Gates of one network in another one

A part of the torus is embedded in a network.  A gate of the torus, seen from one side of the told
column, is then a gate of the network: the event is found with the images of the bonds near the gap,
it has the same probability, it does not see the spins that are not told, and its type changes when
one part of the told column is turned.

## Main definitions

* `AdditionalLemmas.RandomBond.IsFrame`: an embedding of a set of bonds.
* `AdditionalLemmas.RandomBond.halfGate`: one side of a gate.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Frame

variable {V E V' E' : Type*} {ends : E → V × V} {ends' : E' → V' × V'} {θ : E' → E} {ρ : V' → V}
  {S T : Set E'}

/-- The maps `θ` and `ρ` embed the bonds in `S` and their ends in another network. -/
structure IsFrame (ends' : E' → V' × V') (ends : E → V × V) (θ : E' → E) (ρ : V' → V)
    (S : Set E') : Prop where
  injOn : Set.InjOn θ S
  injOn' : Set.InjOn ρ (touched ends' S)
  ends_eq (e : E') (he : e ∈ S) : ends (θ e) = Prod.map ρ ρ (ends' e) ∨
    ends (θ e) = (Prod.map ρ ρ (ends' e)).swap

/-- Fewer bonds. -/
theorem IsFrame.mono (h : IsFrame ends' ends θ ρ S) (hT : T ⊆ S) : IsFrame ends' ends θ ρ T where
  injOn := h.injOn.mono hT
  injOn' := h.injOn'.mono fun v (hv : v ∈ touched ends' T) =>
    let ⟨e, he, hev⟩ := hv
    (⟨e, hT he, hev⟩ : v ∈ touched ends' S)
  ends_eq e he := h.ends_eq e (hT he)

/-- The bonds where a configuration changes. -/
theorem IsFrame.cut_apply (h : IsFrame ends' ends θ ρ S) (σ : V → ZMod 2) {e : E'} (he : e ∈ S) :
    cut ends σ (θ e) = cut ends' (σ ∘ ρ) e := by
  rcases h.ends_eq e he with h | h <;>
    simp only [Function.comp_apply, ComparisonTheorems.RandomBond.cut_apply, h, Prod.map_fst,
      Prod.map_snd, Prod.fst_swap, Prod.snd_swap, add_comm]

end Frame

section HalfGate

variable {V E : Type*} {L L' N x j l k K : ℕ} [NeZero L] [NeZero L'] {p C : ℝ} {φ : ℕ → ℝ}
  {θ : ZMod L × ZMod L × Fin 2 → E} {ρ : ZMod L × ZMod L → V} {ends : E → V × V}
  {t : E → ZMod 2}

/-- The event that the gap above the face `(x, j)`, seen from the right, follows the path `φ` up to
the scale `l`, when the map `θ` embeds the bonds near the gap. -/
def halfGate (L x j : ℕ) [NeZero L] (p : ℝ) (K : ℕ) (C : ℝ) (φ : ℕ → ℝ) (l : ℕ)
    (θ : ZMod L × ZMod L × Fin 2 → E) : Set (E → ZMod 2) :=
  {t | IsNear C φ l (rightRatio L x j p (radii K) (t ∘ θ))}

/-- The beginning of a path. -/
theorem halfGate_subset (h : l ≤ k) :
    halfGate L x j p K C φ k θ ⊆ halfGate L x j p K C φ l θ := fun _ ht m hm => ht m (hm.trans h)

/-- The event is found with the bonds near the gap. -/
theorem dependsOn_halfGate (hK : 0 < K) : DependsOn (· ∈ halfGate L x j p K C φ l θ)
    (θ '' rightDisc L x j (radii K l)) := fun t t' h => by
  refine propext (isNear_congr fun m hm => dependsOn_toldRatio _ _ _ fun e he => ?_)
  exact h _ (Set.mem_image_of_mem θ (rightDisc_mono L x j (radii_mono hK hm) he))

/-- **The probability of one side of a gate.** -/
theorem sum_halfGate [Fintype E] [DecidableEq E] (hp : 0 < p ∧ p < 1) (hK : 0 < K)
    (hN : radii K l ≤ N) (hL' : 2 * N + 3 ≤ L') (hx : x + N + 2 ≤ L) (hj : N ≤ j + 1)
    (hj' : j + N + 3 ≤ L) {P : E → ℝ} (hθ : Set.InjOn θ (rightDisc L x j (radii K l)))
    (hP : ∀ e ∈ rightDisc L x j (radii K l), P (θ e) = p) :
    ∑ t with t ∈ halfGate L x j p K C φ l θ, noise P t =
      nearProb (noise fun _ => p) (lowerRatio L' N p (radii K)) C φ l := by
  have h₀ : ∀ m, radii K (min m l) ≤ N := fun m => (radii_mono hK (min_le_right m l)).trans hN
  have h₁ := noiseMean_rightDisc hp hL' hx hj hj' h₀ fun r => if IsNear C φ l r then 1 else 0
  have h₂ := noiseMean_comp_of_injOn (p := P) (p' := fun _ => p) hθ hP
    (F := fun t => if IsNear C φ l (rightRatio L x j p (radii K) t) then (1 : ℝ) else 0)
    fun t t' h => if_congr (isNear_congr fun m hm => dependsOn_toldRatio _ _ _ fun e he =>
      h _ (rightDisc_mono L x j (radii_mono hK hm) he)) rfl rfl
  have h₃ : ∑ t with t ∈ halfGate L x j p K C φ l θ, noise P t = noiseMean P fun t =>
      if IsNear C φ l (rightRatio L x j p (radii K) (t ∘ θ)) then (1 : ℝ) else 0 := by
    rw [sum_filter, noiseMean]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_ite, mul_one, mul_zero]
    exact if_congr Iff.rfl rfl rfl
  rw [h₃, h₂, nearProb, sum_filter]
  refine .trans (congrArg _ (funext fun c => if_congr (isNear_congr fun m hm => ?_) rfl rfl))
    (h₁.trans (sum_congr rfl fun c _ => ?_))
  · rw [min_eq_left hm, rightRatio]
  · rw [mul_ite, mul_one, mul_zero]
    exact if_congr (isNear_congr fun m hm => by rw [min_eq_left hm, lowerRatio]) rfl rfl

/-- **Spins that are not told** do not matter. -/
theorem add_cut_mem_halfGate (hK : 0 < K)
    (hθ : IsFrame (edgeFaces L) ends θ ρ (rightDisc L x j (radii K l))) {σ : V → ZMod 2}
    (hσ : ∀ v ∈ touched (edgeFaces L) (rightDisc L x j (radii K l)), v.1.val = x → σ (ρ v) = 0) :
    t + cut ends σ ∈ halfGate L x j p K C φ l θ ↔ t ∈ halfGate L x j p K C φ l θ := by
  refine isNear_congr fun m hm => ?_
  have h₁ := rightDisc_mono L x j (radii_mono hK hm)
  have h₂ := toldRatio_add_cut (ends := edgeFaces L) (p := fun _ => p) (K := column L x)
    (U := above L x j) (S := rightDisc L x j (radii K m)) (σ := σ ∘ ρ)
    (fun v hv hv' => hσ v (let ⟨e, he, h⟩ := hv'; ⟨e, h₁ he, h⟩) hv) (t ∘ θ)
  rw [rightRatio, rightRatio, ← h₂]
  refine dependsOn_toldRatio _ _ _ fun e he => ?_
  rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, Function.comp_apply,
    hθ.cut_apply σ (h₁ he)]

/-- **Opposite types.** The path is inverted when one part of the told column is turned. -/
theorem add_mem_halfGate (hK : 0 < K) {g : E → ZMod 2} {U : Set (ZMod L × ZMod L)}
    (hg : ∀ e ∈ rightDisc L x j (radii K l), g (θ e) = border (edgeFaces L) U e)
    (hU : ∀ v ∈ touched (edgeFaces L) (rightDisc L x j (radii K l)), v.1.val = x →
      (v ∈ U ↔ j < v.2.val)) :
    t + g ∈ halfGate L x j p K C φ l θ ↔ t ∈ halfGate L x j p K C (-φ) l θ := by
  refine .trans (isNear_congr fun m hm => ?_) isNear_inv
  have h₁ := rightDisc_mono L x j (radii_mono hK hm)
  have h₂ := toldRatio_add_cut_eq_inv (ends := edgeFaces L) (p := fun _ => p) (K := column L x)
    (U := above L x j) (S := rightDisc L x j (radii K m)) (σ := U.indicator 1)
    (fun v hv hv' => ?_) (t ∘ θ)
  · rw [Pi.inv_apply, rightRatio, rightRatio, ← h₂]
    refine dependsOn_toldRatio _ _ _ fun e he => ?_
    rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, Function.comp_apply, hg e (h₁ he), border]
  · have h₃ := hU v (let ⟨e, he, h⟩ := hv'; ⟨e, h₁ he, h⟩) hv
    by_cases h₄ : v ∈ U
    · rw [Set.indicator_of_mem h₄, Set.indicator_of_mem (show v ∈ above L x j from ⟨hv, h₃.1 h₄⟩)]
    · rw [Set.indicator_of_notMem h₄, Set.indicator_of_notMem fun h => h₄ (h₃.2 h.2)]

end HalfGate

end AdditionalLemmas.RandomBond
