/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.UnitInterval

/-!
# Pull-backs of quotient covering maps

Let `q : E → X` be a quotient covering map for an action of an additive group `G` on `E`, and
let `r : C → X` be a continuous map.  The pull-back `{(c, e) | r c = q e}`, with `G` acting on
the second coordinate, is a quotient covering of `C` by the first projection.

## Main results

* `IsAddQuotientCoveringMap.pullbackAddAction`: the action of the group on the pull-back.
* `IsAddQuotientCoveringMap.pullback`: the first projection of the pull-back is a quotient
  covering map.
* `pathConnectedSpace_pullback_of_deformation`: the pull-back of a path connected space along a
  retraction `r` is path connected, when `C` deforms into a section of `r` along the fibres
  of `r`.
-/

open Topology

namespace IsAddQuotientCoveringMap

variable {E X C : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace C]
  {G : Type*} [AddGroup G] [AddAction G E] {q : E → X}

/-- The action of the group on the pull-back `{(c, e) | r c = q e}` of a quotient covering map
`q : E → X` along a map `r : C → X`: the group acts on the second coordinate. -/
@[implicit_reducible]
def pullbackAddAction (hq : IsAddQuotientCoveringMap q G) (r : C → X) :
    AddAction G {p : C × E // r p.1 = q p.2} where
  vadd g p := ⟨(p.1.1, g +ᵥ p.1.2), p.2.trans (hq.map_vadd g).symm⟩
  zero_vadd p := Subtype.ext (Prod.ext rfl (zero_vadd G p.1.2))
  add_vadd g h p := Subtype.ext (Prod.ext rfl (add_vadd g h p.1.2))

/-- **The pull-back of a quotient covering map is a quotient covering map.**  For a quotient
covering map `q : E → X` for the action of an additive group `G`, and a continuous map
`r : C → X`, the first projection of the pull-back `{(c, e) | r c = q e}`, on which the group
acts through the second coordinate, is a quotient covering map onto `C`. -/
theorem pullback (hq : IsAddQuotientCoveringMap q G) {r : C → X} (hr : Continuous r) :
    letI := hq.pullbackAddAction r
    IsAddQuotientCoveringMap (fun p : {p : C × E // r p.1 = q p.2} => p.1.1) G := by
  let := hq.pullbackAddAction r
  have hfst : Continuous fun p : {p : C × E // r p.1 = q p.2} => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun p : {p : C × E // r p.1 = q p.2} => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hqo : IsOpenMap q := hq.isOpenQuotientMap.isOpenMap
  have hopen : IsOpenMap fun p : {p : C × E // r p.1 = q p.2} => p.1.1 := by
    intro W hW
    obtain ⟨W₀, hW₀, rfl⟩ := isOpen_induced_iff.1 hW
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨⟨⟨c, e⟩, h⟩, hp, rfl⟩
    obtain ⟨U, V, hU, hV, hcU, heV, hUV⟩ := isOpen_prod_iff.1 hW₀ c e hp
    refine ⟨U ∩ r ⁻¹' (q '' V), ?_, hU.inter ((hqo V hV).preimage hr), ⟨hcU, e, heV, h.symm⟩⟩
    rintro c' ⟨hc'U, e', he'V, he'⟩
    exact ⟨⟨(c', e'), he'.symm⟩, hUV ⟨hc'U, he'V⟩, rfl⟩
  have hsurj : Function.Surjective fun p : {p : C × E // r p.1 = q p.2} => p.1.1 := by
    intro c
    obtain ⟨e, he⟩ := hq.surjective (r c)
    exact ⟨⟨(c, e), he.symm⟩, rfl⟩
  have hvadd : ContinuousConstVAdd G {p : C × E // r p.1 = q p.2} :=
    ⟨fun g => Continuous.subtype_mk
      (hfst.prodMk ((hq.toContinuousConstVAdd.continuous_const_vadd g).comp hsnd)) _⟩
  have horbit : ∀ {p₁ p₂ : {p : C × E // r p.1 = q p.2}},
      p₁.1.1 = p₂.1.1 ↔ p₁ ∈ AddAction.orbit G p₂ := by
    intro p₁ p₂
    constructor
    · intro h
      have h' : q p₁.1.2 = q p₂.1.2 := p₁.2.symm.trans ((congrArg r h).trans p₂.2)
      obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h'
      exact ⟨g, Subtype.ext (Prod.ext h.symm hg)⟩
    · rintro ⟨g, rfl⟩
      rfl
  have hdisj : ∀ p : {p : C × E // r p.1 = q p.2}, ∃ U ∈ 𝓝 p,
      ∀ g : G, ((g +ᵥ ·) '' U ∩ U).Nonempty → g = 0 := by
    intro p
    obtain ⟨U, hU, hdisj⟩ := hq.disjoint p.1.2
    refine ⟨(fun p' : {p : C × E // r p.1 = q p.2} => p'.1.2) ⁻¹' U, hsnd.continuousAt hU,
      fun g => ?_⟩
    rintro ⟨_, ⟨p₁, hp₁, rfl⟩, hp₂⟩
    exact hdisj g ⟨g +ᵥ p₁.1.2, ⟨p₁.1.2, hp₁, rfl⟩, hp₂⟩
  exact
    { toIsQuotientMap := hopen.isQuotientMap hfst hsurj
      toContinuousConstVAdd := hvadd
      apply_eq_iff_mem_orbit := horbit
      disjoint := hdisj }

end IsAddQuotientCoveringMap

/-- **The pull-back of a path connected space along a deformation retraction is path
connected.**  Let `r : C → X` be a retraction with section `ι`, and let `H` be a deformation of
`C` along the fibres of `r` from the identity to `ι ∘ r`.  Then for every continuous map
`q : E → X` from a path connected space the pull-back `{(c, e) | r c = q e}` is path
connected. -/
theorem pathConnectedSpace_pullback_of_deformation {E X C : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace C] [PathConnectedSpace E] {q : E → X}
    (hq : Continuous q) (r : C(C, X)) (ι : C(X, C)) (H : C(unitInterval × C, C))
    (hι : ∀ x, r (ι x) = x) (hH : ∀ s c, r (H (s, c)) = r c) (h0 : ∀ c, H (0, c) = c)
    (h1 : ∀ c, H (1, c) = ι (r c)) : PathConnectedSpace {p : C × E // r p.1 = q p.2} := by
  -- the section of the second projection
  let j : E → {p : C × E // r p.1 = q p.2} := fun e => ⟨(ι (q e), e), hι (q e)⟩
  have hj : Continuous j :=
    Continuous.subtype_mk ((ι.continuous.comp hq).prodMk continuous_id) _
  have hjoin : ∀ p : {p : C × E // r p.1 = q p.2}, Joined p (j p.1.2) := fun p =>
    ⟨{ toFun := fun s => ⟨(H (s, p.1.1), p.1.2), (hH s p.1.1).trans p.2⟩
       continuous_toFun := Continuous.subtype_mk
        ((H.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const) _
       source' := Subtype.ext (Prod.ext (h0 _) rfl)
       target' := Subtype.ext (Prod.ext ((h1 _).trans (congrArg ι p.2)) rfl) }⟩
  have hjj : ∀ e e' : E, Joined (j e) (j e') := fun e e' =>
    ⟨(PathConnectedSpace.somePath e e').map hj⟩
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  exact ⟨⟨j e₀⟩, fun x y => ((hjoin x).trans (hjj _ _)).trans (hjoin y).symm⟩
