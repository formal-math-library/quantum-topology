/-
Values carried along maps by a local cocycle.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Transport by a local cocycle

Let a local cocycle with values in a group act on a type.  A function on a space over the base
follows the cocycle when near each point it changes by the values of the cocycle.  On a connected
space such a function is determined by one value, along a path it exists with every starting
value, and on a product it follows as soon as it does along the lines and across one point of
each line.

## Main results

* `IsLocalCocycle.Follows.eq`: uniqueness;
* `IsLocalCocycle.exists_follows`: existence along a path;
* `IsLocalCocycle.follows_prod`: families of paths.
-/

open Filter Topology Set
open scoped unitInterval

namespace IsLocalCocycle

variable {E G X : Type*} [TopologicalSpace E] [Group G] [MulAction G X] {φ : E → E → G}
  {T P : Type*} [TopologicalSpace T] [TopologicalSpace P]

/-- The values `ν` change along `γ` by the cocycle. -/
def Follows (φ : E → E → G) (γ : T → E) (ν : T → X) : Prop :=
  ∀ s, ∀ᶠ s' in 𝓝 s, ν s = φ (γ s) (γ s') • ν s'

omit [TopologicalSpace E] in
theorem Follows.comp {γ : T → E} {ν : T → X} (h : Follows φ γ ν) {f : P → T} (hf : Continuous f) :
    Follows φ (γ ∘ f) (ν ∘ f) :=
  fun s => (hf.tendsto s).eventually (h (f s))

omit [TopologicalSpace E] in
/-- Values that follow along a connected space are determined by one of them. -/
theorem Follows.eq [PreconnectedSpace T] {γ : T → E} {ν ν' : T → X} (h : Follows φ γ ν)
    (h' : Follows φ γ ν') {s₀ : T} (h₀ : ν s₀ = ν' s₀) : ν = ν' := by
  have hlc : IsLocallyConstant fun s => ν s = ν' s :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
      filter_upwards [h s, h' s] with s' hs hs'
      rw [hs, hs']
      exact propext (MulAction.injective _).eq_iff.symm
  funext s
  rw [hlc.apply_eq_of_preconnectedSpace s s₀]
  exact h₀

/-- Along a connected piece of a line on which the cocycle identity holds from `y`, the value seen
from `y` is constant. -/
private theorem smul_eq_smul_along {F : P × T → E} {ν : P × T → X}
    (hline : ∀ p, Follows φ (fun s => F (p, s)) fun s => ν (p, s)) {y : E} {U : Set E}
    (hU : ∀ w ∈ U, ∀ᶠ z in 𝓝 w, φ y z = φ y w * φ w z) {p : P} {B : Set T}
    (hB : IsPreconnected B) (hBU : ∀ s ∈ B, F (p, s) ∈ U) {a b : T} (ha : a ∈ B) (hb : b ∈ B)
    (hF : Continuous F) : φ y (F (p, a)) • ν (p, a) = φ y (F (p, b)) • ν (p, b) := by
  have : PreconnectedSpace B := Subtype.preconnectedSpace hB
  have hlc : IsLocallyConstant fun r : B => φ y (F (p, r.1)) • ν (p, r.1) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      have hc : Continuous fun r' : B => (p, r'.1) := by fun_prop
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hline p r.1),
        ((hF.comp hc).tendsto r).eventually (hU _ (hBU _ r.2))] with r' h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, ← mul_smul, ← h2]
  exact hlc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

variable (hφ : IsLocalCocycle φ)
include hφ

/-- Every value at the start of a path is carried along it. -/
theorem exists_follows {γ : I → E} (hγ : Continuous γ) (x : X) :
    ∃ ν, Follows φ γ ν ∧ ν 0 = x := by
  let Γ := hφ.isCoveringMap.liftPath ⟨γ, hγ⟩ ⟨γ 0, 1⟩ rfl
  have hp : ∀ s, (Γ s).point = γ s := fun s =>
    congrFun (hφ.isCoveringMap.liftPath_lifts ⟨γ, hγ⟩ ⟨γ 0, 1⟩ rfl) s
  have h0 : Γ 0 = ⟨γ 0, 1⟩ := hφ.isCoveringMap.liftPath_zero ..
  refine ⟨fun s => (Γ s).value⁻¹ • x, fun s => ?_, by simp [h0]⟩
  let O : Set (Total φ) := {z |
    (∀ᶠ y in 𝓝 z.point, φ (γ s) y = φ (γ s) z.point * φ z.point y) ∧
      z.value = (Γ s).value * φ (γ s) z.point}
  have hO : IsOpen O := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    filter_upwards [h1, hφ.trans z.point, h1.eventually_nhds] with y hy hy' hy''
    refine ⟨?_, by simp only [h2, hy, mul_assoc]⟩
    filter_upwards [hy', hy''] with w hw hw'
    rw [hw', hw, hy, mul_assoc]
  have hmem : Γ s ∈ O := by
    refine ⟨?_, by rw [hp, hφ.self, mul_one]⟩
    rw [hp]
    exact Eventually.of_forall fun y => by rw [hφ.self, one_mul]
  filter_upwards [(hO.preimage Γ.continuous).mem_nhds hmem] with s' hs'
  have h2 : (Γ s').value = (Γ s).value * φ (γ s) (γ s') := by rw [hs'.2, hp]
  rw [h2, mul_inv_rev, mul_smul, smul_inv_smul]

/-- In a family of lines values follow jointly when they follow along each line and across one
point of each. -/
theorem follows_prod [PreconnectedSpace T] [LocallyConnectedSpace T] {F : P × T → E}
    (hF : Continuous F) {ν : P × T → X}
    (hline : ∀ p, Follows φ (fun s => F (p, s)) fun s => ν (p, s))
    (hstart : ∀ p, ∃ s, ∀ᶠ q in 𝓝 (p, s), ν (p, s) = φ (F (p, s)) (F q) • ν q) :
    Follows φ F ν := by
  rintro ⟨p, t⟩
  let good : T → Prop := fun s => ∀ᶠ q in 𝓝 (p, s), ν (p, s) = φ (F (p, s)) (F q) • ν q
  suffices hlc : IsLocallyConstant good by
    obtain ⟨s, hs⟩ := hstart p
    exact (hlc.apply_eq_of_preconnectedSpace t s).mpr hs
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (hφ.trans (F (p, s₀)))
  have hbox : ∀ᶠ q in 𝓝 (p, s₀), F q ∈ U :=
    (hF.tendsto (p, s₀)).eventually (hUo.mem_nhds hyU)
  rw [nhds_prod_eq] at hbox
  obtain ⟨P₁, hP₁, T₁, hT₁, hPT⟩ := Filter.eventually_prod_iff.1 hbox
  obtain ⟨B, hB, hBpre, hBT⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance s₀
    {s | T₁ s} hT₁
  obtain ⟨B', hB'B, hB'o, hsB'⟩ := mem_nhds_iff.1 hB
  set y := F (p, s₀)
  have hconst : ∀ p', P₁ p' → ∀ a ∈ B, ∀ b ∈ B,
      φ y (F (p', a)) • ν (p', a) = φ y (F (p', b)) • ν (p', b) := fun p' hp' a ha b hb =>
    smul_eq_smul_along hline hU (p := p') hBpre (fun r hr => hPT hp' (hBT hr)) ha hb hF
  have hpass : ∀ a ∈ B', ∀ b ∈ B', good a → good b := by
    intro a ha b hb hgood
    have hpa := hPT hP₁.self_of_nhds (hBT (hB'B ha))
    have hpb := hPT hP₁.self_of_nhds (hBT (hB'B hb))
    have hQ : ∀ᶠ p' in 𝓝 p, φ y (F (p', a)) • ν (p', a) = φ y (F (p, a)) • ν (p, a) := by
      have hc : Continuous fun p' : P => (p', a) := by fun_prop
      filter_upwards [(hc.tendsto p).eventually hgood,
        ((hF.comp hc).tendsto p).eventually (hU _ hpa)] with p' h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, ← mul_smul, ← h2]
    show ∀ᶠ q in 𝓝 (p, b), ν (p, b) = φ (F (p, b)) (F q) • ν q
    rw [nhds_prod_eq]
    filter_upwards [(hQ.and hP₁).prod_mk (hB'o.mem_nhds hb),
      nhds_prod_eq (x := p) (y := b) ▸ (hF.tendsto (p, b)).eventually (hU _ hpb)] with q hq h2
    obtain ⟨⟨h1, hq1⟩, hq2⟩ := hq
    apply MulAction.injective (φ y (F (p, b)))
    show φ y (F (p, b)) • ν (p, b) = φ y (F (p, b)) • φ (F (p, b)) (F q) • ν q
    rw [← mul_smul, ← h2, hconst p hP₁.self_of_nhds b (hB'B hb) a (hB'B ha), ← h1]
    exact hconst q.1 hq1 a (hB'B ha) q.2 (hB'B hq2)
  filter_upwards [hB'o.mem_nhds hsB'] with s hs
  exact propext ⟨hpass s hs s₀ hsB', hpass s₀ hsB' s hs⟩

/-- In a family of lines values follow jointly when they follow along each line and along one
row across the lines. -/
theorem follows_prod_of_row [PreconnectedSpace T] [LocallyConnectedSpace T] {F : P × T → E}
    (hF : Continuous F) {ν : P × T → X}
    (hline : ∀ p, Follows φ (fun s => F (p, s)) fun s => ν (p, s)) {s₀ : T}
    (hrow : Follows φ (fun p => F (p, s₀)) fun p => ν (p, s₀)) : Follows φ F ν := by
  refine hφ.follows_prod hF hline fun p => ⟨s₀, ?_⟩
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (hφ.trans (F (p, s₀)))
  have hbox : ∀ᶠ q in 𝓝 (p, s₀), F q ∈ U :=
    (hF.tendsto (p, s₀)).eventually (hUo.mem_nhds hyU)
  rw [nhds_prod_eq] at hbox
  obtain ⟨P₁, hP₁, T₁, hT₁, hPT⟩ := Filter.eventually_prod_iff.1 hbox
  obtain ⟨B, hB, hBpre, hBT⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance s₀
    {s | T₁ s} hT₁
  have hrow' : ∀ᶠ q in 𝓝 (p, s₀), ν (p, s₀) = φ (F (p, s₀)) (F (q.1, s₀)) • ν (q.1, s₀) :=
    (continuous_fst.tendsto (p, s₀)).eventually (hrow p)
  filter_upwards [hrow', (continuous_fst.tendsto (p, s₀)).eventually hP₁,
    (continuous_snd.tendsto (p, s₀)).eventually hB] with q hq hq1 hq2
  rw [hq]
  exact smul_eq_smul_along hline hU (p := q.1) hBpre (fun b hb => hPT hq1 (hBT hb))
    (mem_of_mem_nhds hB) hq2 hF

end IsLocalCocycle
