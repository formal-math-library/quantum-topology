/-
Covering maps are determined by the loops that lift to loops; coverings with two sheets.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.ZMod.Basic

/-!
# Coverings and subgroups of the fundamental group

For a covering map `p : E → X` and a point `e` over `x`, the loop classes of `X` at `x` whose
lifts starting at `e` are loops form the image of the fundamental group of `E` at `e`.  Two
coverings of `X` by path-connected, locally path-connected spaces with the same such subgroup
are isomorphic.  For coverings with two sheets the subgroup is the kernel of a homomorphism onto
the group with two elements, so a space whose fundamental group has only one such homomorphism
has only one connected covering with two sheets.

## Main results

* `IsCoveringMap.mem_range_mapOfEq_iff`: the image of the fundamental group of the total space
  consists of the loop classes whose lifts are loops.
* `IsCoveringMap.exists_continuousMap_of_range_le`: the lifting criterion between two coverings.
* `IsCoveringMap.exists_homeomorph_of_range_eq`: coverings with the same subgroup are isomorphic.
* `IsCoveringMap.exists_monoidHom_zmod_two`: the homomorphism to the group with two elements
  given by a connected covering with two sheets.
* `IsCoveringMap.exists_continuousMap_section_of_forall_monodromy_eq`: a covering with trivial
  monodromy at a point has a continuous section through this point.
* `IsCoveringMap.exists_homeomorph_of_card_fiber_eq_two`: uniqueness of the connected covering
  with two sheets.
-/

open Topology

namespace IsCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X}

set_option backward.isDefEq.respectTransparency.types false in
/-- A loop class of the base at `x` is the image of a loop class of the total space at a point
`e` over `x` exactly when its lift starting at `e` ends at `e`. -/
theorem mem_range_mapOfEq_iff (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ↔ hp.monodromy γ e = e := by
  constructor
  · rintro ⟨Γ, rfl⟩
    refine hp.monodromy_eq_of_map_eq (ex := e) (ey := e) Γ ?_
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_cast]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  · intro h
    refine ⟨(hp.liftPathQuotient γ e).cast rfl (congrArg Subtype.val h.symm), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
      hp.map_liftPathQuotient, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_cast]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _

set_option backward.isDefEq.respectTransparency.types false in
/-- The lifting criterion between two coverings of the same space: if the loops of the base that
lift to loops at `e` also lift to loops at `e'`, there is a continuous map over the base from
the first total space to the second that carries `e` to `e'`. -/
theorem exists_continuousMap_of_range_le [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p') {x : X} (e : p ⁻¹' {x}) (e' : p' ⁻¹' {x})
    (hr : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ≤
      (FundamentalGroup.mapOfEq ⟨p', hp'.continuous⟩ e'.2).range) :
    ∃ F : C(E, E'), F e = e' ∧ ∀ a, p' (F a) = p a := by
  obtain ⟨e, he⟩ := e
  subst he
  have hle : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range ≤
      (FundamentalGroup.mapOfEq ⟨p', hp'.continuous⟩ e'.2).range := by
    refine le_trans (le_of_eq ?_) hr
    congr 1
    ext g
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp'.existsUnique_continuousMap_lifts_of_range_le
    (f := ⟨p, hp.continuous⟩) (a₀ := e) (e₀ := e') e'.2 hle
  exact ⟨F, hF0, fun a => congrFun hF a⟩

/-- **Coverings are determined by their subgroups.**  Two covering maps onto the same space from
path-connected, locally path-connected spaces, for which the loops of the base at `x` that lift
to loops at `e` are those that lift to loops at `e'`, are related by a homeomorphism over the
base that carries `e` to `e'`. -/
theorem exists_homeomorph_of_range_eq [PathConnectedSpace E] [PathConnectedSpace E']
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace E']
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p') {x : X} (e : p ⁻¹' {x}) (e' : p' ⁻¹' {x})
    (hr : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range =
      (FundamentalGroup.mapOfEq ⟨p', hp'.continuous⟩ e'.2).range) :
    ∃ φ : E ≃ₜ E', (∀ a, p' (φ a) = p a) ∧ φ e = e' := by
  obtain ⟨F, hF0, hF⟩ := hp.exists_continuousMap_of_range_le hp' e e' hr.le
  obtain ⟨G, hG0, hG⟩ := hp'.exists_continuousMap_of_range_le hp e' e hr.ge
  have hGF : (fun a => G (F a)) = id := by
    refine hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ e ?_
    · funext a
      simp [hG, hF]
    · simp [hF0, hG0]
  have hFG : (fun a => F (G a)) = id := by
    refine hp'.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ e' ?_
    · funext a
      simp [hG, hF]
    · simp [hF0, hG0]
  exact ⟨⟨⟨F, G, fun a => congrFun hGF a, fun a => congrFun hFG a⟩, F.continuous,
    G.continuous⟩, hF, hF0⟩

/-- For a covering map with two points over `x`, the loops of the base that lift to loops at a
point `e` of the fibre form the kernel of a homomorphism of the fundamental group to the group
with two elements. -/
theorem exists_monoidHom_zmod_two_monodromy_eq_iff (hp : IsCoveringMap p) {x : X}
    (h2 : Nat.card (p ⁻¹' {x}) = 2) (e : p ⁻¹' {x}) :
    ∃ χ : FundamentalGroup X x →* Multiplicative (ZMod 2),
      ∀ γ : FundamentalGroup X x, hp.monodromy γ e = e ↔ χ γ = 1 := by
  have : Finite (p ⁻¹' {x}) := Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
  have hperm : Nat.card (Equiv.Perm (p ⁻¹' {x})) = 2 := by
    rw [Nat.card_perm, h2]
    rfl
  have hz : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ψ : Equiv.Perm (p ⁻¹' {x}) ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq hperm hz
  obtain ⟨e₂, -, huniq⟩ := (Nat.card_eq_two_iff' e).1 h2
  have hfix : ∀ γ : FundamentalGroup X x, hp.monodromy γ e = e ↔ hp.monodromyPerm x γ = 1 := by
    intro γ
    constructor
    · intro h
      ext a
      by_cases ha : a = e
      · rw [ha]
        exact congrArg Subtype.val h
      · have h1 : hp.monodromyPerm x γ a ≠ e := by
          intro h1
          apply ha
          apply (hp.monodromyPerm x γ).injective
          rw [h1]
          exact h.symm
        have h2 : hp.monodromyPerm x γ a = a := (huniq _ h1).trans (huniq a ha).symm
        rw [h2]
        rfl
    · intro h
      have := congrArg (fun σ : Equiv.Perm (p ⁻¹' {x}) => σ e) h
      exact this
  refine ⟨ψ.toMonoidHom.comp (hp.monodromyPerm x), fun γ => ?_⟩
  rw [hfix γ]
  constructor
  · intro h
    show ψ (hp.monodromyPerm x γ) = 1
    rw [h, map_one]
  · intro h
    have h3 : ψ (hp.monodromyPerm x γ) = 1 := h
    rw [← map_one ψ] at h3
    exact ψ.injective h3

/-- For a covering map with two sheets and path-connected total space, the loops of the base
that lift to loops at a point `e` of the fibre form the kernel of a non-trivial homomorphism of
the fundamental group to the group with two elements. -/
theorem exists_monoidHom_zmod_two (hp : IsCoveringMap p) [PathConnectedSpace E] {x : X}
    (h2 : Nat.card (p ⁻¹' {x}) = 2) (e : p ⁻¹' {x}) :
    ∃ χ : FundamentalGroup X x →* Multiplicative (ZMod 2), χ ≠ 1 ∧
      ∀ γ : FundamentalGroup X x, hp.monodromy γ e = e ↔ χ γ = 1 := by
  obtain ⟨χ, hχ⟩ := hp.exists_monoidHom_zmod_two_monodromy_eq_iff h2 e
  obtain ⟨e₂, he₂, -⟩ := (Nat.card_eq_two_iff' e).1 h2
  refine ⟨χ, fun h1 => ?_, hχ⟩
  obtain ⟨γ, hγ⟩ := hp.monodromy_surjective_of_pathConnected e e₂
  exact he₂ (hγ.symm.trans ((hχ γ).2 (by rw [h1]; rfl)))

/-- **Coverings with trivial monodromy have sections.**  Let `p` be a covering map onto a
path-connected, locally path-connected space, and `e` a point over `x` which is fixed by the
monodromy of every loop class at `x`.  Then `p` has a continuous section through `e`. -/
theorem exists_continuousMap_section_of_forall_monodromy_eq [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})
    (h : ∀ γ : FundamentalGroup X x, hp.monodromy γ e = e) :
    ∃ s : C(X, E), s x = e ∧ ∀ y, p (s y) = y :=
  -- the lifting criterion, for the identity of the base
  (Homeomorph.refl X).isCoveringMap.exists_continuousMap_of_range_le hp ⟨x, rfl⟩ e
    fun γ _ => (hp.mem_range_mapOfEq_iff e γ).2 (h γ)

/-- **Coverings with two sheets are unique when the base has only one.**  Let `X` be a locally
path-connected space whose fundamental group at `x` has at most one non-trivial homomorphism to
the group with two elements.  Then two covering maps onto `X` from path-connected spaces, both
with two points over `x`, are related by a homeomorphism over `X`. -/
theorem exists_homeomorph_of_card_fiber_eq_two [PathConnectedSpace E] [PathConnectedSpace E']
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) (hp' : IsCoveringMap p') {x : X}
    (h2 : Nat.card (p ⁻¹' {x}) = 2) (h2' : Nat.card (p' ⁻¹' {x}) = 2)
    (hH : ∀ χ χ' : FundamentalGroup X x →* Multiplicative (ZMod 2), χ ≠ 1 → χ' ≠ 1 → χ = χ') :
    ∃ φ : E ≃ₜ E', ∀ a, p' (φ a) = p a := by
  have := hp.locallyPathConnectedSpace
  have := hp'.locallyPathConnectedSpace
  have hne : Nonempty (p ⁻¹' {x}) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Nat.card_of_isEmpty] at h2
    exact absurd h2 (by norm_num)
  have hne' : Nonempty (p' ⁻¹' {x}) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Nat.card_of_isEmpty] at h2'
    exact absurd h2' (by norm_num)
  obtain ⟨e⟩ := hne
  obtain ⟨e'⟩ := hne'
  obtain ⟨χ, hχ, hχe⟩ := hp.exists_monoidHom_zmod_two h2 e
  obtain ⟨χ', hχ', hχe'⟩ := hp'.exists_monoidHom_zmod_two h2' e'
  have hχχ' := hH χ χ' hχ hχ'
  have hr : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range =
      (FundamentalGroup.mapOfEq ⟨p', hp'.continuous⟩ e'.2).range := by
    ext γ
    rw [hp.mem_range_mapOfEq_iff, hp'.mem_range_mapOfEq_iff, hχe, hχe', hχχ']
  obtain ⟨φ, hφ, -⟩ := hp.exists_homeomorph_of_range_eq hp' e e' hr
  exact ⟨φ, hφ⟩

end IsCoveringMap
