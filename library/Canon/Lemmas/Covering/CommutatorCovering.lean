import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.Links2.MaximalAbelianCovering

/-!
# The maximal abelian covering as the covering of the commutator subgroup

A connected covering is a maximal abelian covering, for one action of the first homology group,
exactly when its fundamental group is the commutator subgroup of that of the base.

## Main results

* `IsMaximalAbelianCovering.exists_iff_range_map_eq_commutator`
-/

universe u

open AlgebraicTopology Topology

namespace IsMaximalAbelianCovering

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]

/-- A homeomorphism over the base carries a maximal abelian covering to another one. -/
theorem exists_of_homeomorph [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E'] {p : C(E, X)} {p' : C(E', X)}
    (hp' : IsMaximalAbelianCovering p') (φ : E ≃ₜ E') (hφ : ∀ a, p' (φ a) = p a) :
    ∃ _ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E, IsMaximalAbelianCovering p := by
  obtain ⟨h1, h2, h3⟩ := hp'
  have := h1.toContinuousConstVAdd
  let _ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E :=
    { vadd := fun c a => φ.symm (c +ᵥ φ a)
      zero_vadd := fun a => φ.symm_apply_eq.2 (zero_vadd _ _)
      add_vadd := fun c d a => congrArg φ.symm
        ((add_vadd c d (φ a)).trans (congrArg (c +ᵥ ·) (φ.apply_symm_apply _).symm)) }
  have hv (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (a : E) : φ (c +ᵥ a) = c +ᵥ φ a :=
    φ.apply_symm_apply _
  have hpφ : p = p' ∘ φ := funext fun a => (hφ a).symm
  refine ⟨inferInstance, ⟨?_, ?_, fun {a b} => ?_, fun a => ?_⟩,
    φ.symm.surjective.pathConnectedSpace φ.symm.continuous, fun σ c hσ => ?_⟩
  · rw [hpφ]
    exact h1.toIsQuotientMap.comp φ.isQuotientMap
  · exact ⟨fun c => φ.symm.continuous.comp ((continuous_const_vadd c).comp φ.continuous)⟩
  · rw [← hφ, ← hφ, h1.apply_eq_iff_mem_orbit, AddAction.mem_orbit_iff, AddAction.mem_orbit_iff]
    simp only [← hv, φ.injective.eq_iff]
  · obtain ⟨U, hU, hd⟩ := h1.disjoint (φ a)
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt hU, fun c => ?_⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, hb'⟩
    exact hd c ⟨_, ⟨φ b, hb, rfl⟩, (congrArg (· ∈ U) (hv c b)).mp hb'⟩
  · have hc : p.comp σ = p'.comp ((φ : C(E, E')).comp σ) :=
      ContinuousMap.ext fun s => (hφ (σ s)).symm
    rw [hc]
    exact h3 _ c ((congrArg φ hσ).trans (hv _ _))

/-- **The maximal abelian covering is the connected covering of the commutator subgroup**: a map to
a connected space with a universal covering is a maximal abelian covering, for one action of the
first homology group, exactly when it is a covering map with path-connected total space whose
fundamental group has the commutator subgroup as its image. -/
theorem exists_iff_range_map_eq_commutator [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (p : C(E, X)) (x : E) :
    (∃ _ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E, IsMaximalAbelianCovering p) ↔
      IsCoveringMap p ∧ PathConnectedSpace E ∧
        (FundamentalGroup.map p x).range = commutator (FundamentalGroup X (p x)) := by
  refine ⟨fun ⟨_, hp⟩ => ⟨hp.isCoveringMap, hp.2.1, hp.range_map_eq_commutator x⟩,
    fun ⟨hp, hE, hr⟩ => ?_⟩
  obtain ⟨E', _, _, p', hp'⟩ := hX.exists_isMaximalAbelianCovering
  obtain ⟨x', hx'⟩ := hp'.surjective (p x)
  have := hp'.2.1
  have := hp.locallyPathConnectedSpace
  have := hp'.isCoveringMap.locallyPathConnectedSpace
  have key {F : Type u} [TopologicalSpace F] (q : C(F, X)) (a : F)
      (h : (FundamentalGroup.map q a).range = commutator (FundamentalGroup X (q a))) {b : X}
      (hb : q a = b) :
      (FundamentalGroup.mapOfEq q hb).range = commutator (FundamentalGroup X b) := by
    subst hb
    rw [← h]
    congr 1
    ext g
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  obtain ⟨φ, hφ, -⟩ := hp.exists_homeomorph_of_range_eq hp'.isCoveringMap (x := p x) ⟨x, rfl⟩
    ⟨x', hx'⟩ ((key p x hr rfl).trans (key p' x' (hp'.range_map_eq_commutator x') hx').symm)
  exact hp'.exists_of_homeomorph φ hφ

end IsMaximalAbelianCovering
