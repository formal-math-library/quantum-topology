/-
Lifts of a regular covering to another space over the base.
-/
import Mathlib.Topology.Covering.Quotient

/-!
# Lifts of a regular covering

Let `p : L → V` be a regular covering with group `G` and connected `L`, let `V` be embedded in a
space `Z` and `c : X → Z` be a local homeomorphism, for instance a covering.  Two lifts `L → X` of
`L → V → Z` have disjoint images or differ by an element of `G`.  So a lift is again a regular
covering of its image, which is open if `V` is, and its group consists of the elements of `G` that
it does not see.

## Main definitions

* `IsQuotientCoveringMap.liftGroup`: the group of a lift.

## Main results

* `IsQuotientCoveringMap.exists_smul_of_lift_eq`: two lifts that meet.
* `IsQuotientCoveringMap.isQuotientCoveringMap_lift`: a lift covers its image.
-/

open Set Topology

namespace IsQuotientCoveringMap

variable {L V Z X : Type*} [TopologicalSpace L] [TopologicalSpace V] [TopologicalSpace Z]
  [TopologicalSpace X] {G : Type*} [Group G] [MulAction G L]

/-- The elements of the group of a covering that a map on the covering space does not see. -/
def liftGroup (G : Type*) [Group G] [MulAction G L] (φ : L → X) : Subgroup G where
  carrier := {g | ∀ v, φ (g • v) = φ v}
  one_mem' := fun v => by rw [one_smul]
  mul_mem' := fun {a b} ha hb v => by rw [mul_smul, ha, hb]
  inv_mem' := fun {a} ha v => by rw [← ha, smul_inv_smul]

variable {p : L → V} (hp : IsQuotientCoveringMap p G) {f : V → Z} {c : X → Z}

include hp

omit [TopologicalSpace Z] in
/-- **Two lifts that meet differ by an element of the group.** -/
theorem exists_smul_of_lift_eq [PreconnectedSpace L] [T2Space X] (hf : Function.Injective f)
    (hc : IsLocallyInjective c) {φ φ' : L → X} (hφ : Continuous φ) (hφ' : Continuous φ')
    (h : c ∘ φ = f ∘ p) (h' : c ∘ φ' = f ∘ p) {v v' : L} (hv : φ v = φ' v') :
    ∃ g : G, g • v = v' ∧ ∀ x, φ' (g • x) = φ x := by
  have := hp.toContinuousConstSMul
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (hf ((congrFun h' v').symm.trans
    ((congrArg c hv.symm).trans (congrFun h v))))
  refine ⟨g, hg, congrFun ((T2Space.isSeparatedMap c).eq_of_comp_eq hc
    (hφ'.comp (continuous_const_smul g)) hφ ?_ v ?_)⟩
  · rw [h]
    funext x
    exact (congrFun h' (g • x)).trans (congrArg f (hp.map_smul g))
  · exact (congrArg φ' hg).trans hv.symm

/-- A lift is a local homeomorphism. -/
theorem isLocalHomeomorph_lift (hf : IsOpenEmbedding f) (hc : IsLocalHomeomorph c) {φ : L → X}
    (hφ : Continuous φ) (h : c ∘ φ = f ∘ p) : IsLocalHomeomorph φ :=
  .of_comp (h ▸ hf.isLocalHomeomorph.comp hp.isCoveringMap.isLocalHomeomorph) hc hφ

/-- **A lift is a regular covering of its image.** -/
theorem isQuotientCoveringMap_lift [PreconnectedSpace L] [T2Space X] (hf : IsOpenEmbedding f)
    (hc : IsLocalHomeomorph c) {φ : L → X} (hφ : Continuous φ) (h : c ∘ φ = f ∘ p) :
    IsQuotientCoveringMap (fun v => (⟨φ v, mem_range_self v⟩ : ↥(range φ))) (liftGroup G φ) where
  toIsQuotientMap := (IsOpenMap.isQuotientMap (fun U hU => by
    rw [isOpen_induced_iff]
    refine ⟨φ '' U, (hp.isLocalHomeomorph_lift hf hc hφ h).isOpenMap U hU, ?_⟩
    ext ⟨x, hx⟩
    simp [Subtype.ext_iff]) (by fun_prop) fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩)
  toContinuousConstSMul := ⟨fun g => hp.continuous_const_smul (g : G)⟩
  apply_eq_iff_mem_orbit := by
    intro a b
    refine ⟨fun hab => ?_, ?_⟩
    · obtain ⟨g, hg, hgφ⟩ := hp.exists_smul_of_lift_eq hf.injective hc.isLocallyInjective hφ hφ h h
        (Subtype.ext_iff.1 hab).symm
      exact ⟨⟨g, hgφ⟩, hg⟩
    · rintro ⟨g, rfl⟩
      exact Subtype.ext (g.2 b)
  disjoint := fun e => by
    obtain ⟨U, hU, hd⟩ := hp.disjoint e
    exact ⟨U, hU, fun g hg => Subtype.ext (hd g hg)⟩

end IsQuotientCoveringMap
