/-
Finite regular coverings and normal subgroups of finite index of the fundamental group.
-/
import Canon.Lemmas.Covering.KernelCover
import Canon.Lemmas.Links3.Covering.DeckGroup
import Canon.Topology.Covering.FiniteRegular

/-!
# Finite regular coverings and the fundamental group

A covering of a path-connected space by a path-connected, locally path-connected space is finite and
regular exactly when the image of the fundamental group of the total space is a normal subgroup of
finite index. Over a semilocally simply connected base every such subgroup occurs.

## Main results

* `isNormalCovering_iff_normal_range`: regular coverings are those with a normal subgroup.
* `isFiniteRegularCovering_iff_normal_range_and_finiteIndex`: finite regular coverings are those
  with a normal subgroup of finite index.
* `exists_isFiniteRegularCovering_range_eq`: every normal subgroup of finite index occurs.
-/

universe u

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The image of the fundamental group does not depend on how the base point of the base is
written. -/
theorem IsCoveringMap.range_mapOfEq_rfl (hp : IsCoveringMap p) (e : E) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e = p e)).range =
      (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range := by
  congr 1
  ext γ
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- If the deck transformations of a covering of a path-connected space act transitively on one
fibre, they act transitively on every fibre. -/
theorem IsCoveringMap.isNormalCovering_of_fibre [PathConnectedSpace X] (hp : IsCoveringMap p)
    (x : X) (h : ∀ a b : E, p a = x → p b = x → ∃ f ∈ deckTransformations p, f a = b) :
    IsNormalCovering p := by
  refine ⟨hp, fun e e' he => ?_⟩
  let γ : Path (p e) x := PathConnectedSpace.somePath (p e) x
  obtain ⟨Γ, hΓ, hΓ0⟩ := hp.exists_path_lifts γ.toContinuousMap e γ.source
  obtain ⟨Γ', hΓ', hΓ'0⟩ := hp.exists_path_lifts γ.toContinuousMap e' (γ.source.trans he)
  obtain ⟨f, hf, hf1⟩ := h (Γ 1) (Γ' 1) ((congrFun hΓ 1).trans γ.target)
    ((congrFun hΓ' 1).trans γ.target)
  refine ⟨f, hf, ?_⟩
  have hl : (fun t => f (Γ t)) = Γ' := hp.eq_of_comp_eq (f.continuous.comp Γ.continuous)
    Γ'.continuous (funext fun t => (congrFun hf (Γ t)).trans
      ((congrFun hΓ t).trans (congrFun hΓ' t).symm)) 1 hf1
  rw [← hΓ0, ← hΓ'0]
  exact congrFun hl 0

/-- **Regular coverings and normal subgroups.**  A covering map from a path-connected, locally
path-connected space onto a path-connected space is regular exactly when the image of the
fundamental group of the total space, at one point, is a normal subgroup. -/
theorem isNormalCovering_iff_normal_range [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace X] (hp : IsCoveringMap p) (e : E) :
    IsNormalCovering p ↔ (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.Normal := by
  rw [← hp.range_mapOfEq_rfl]
  refine ⟨fun h => ?_, fun h => hp.isNormalCovering_of_fibre (p e) fun a b ha hb => ?_⟩
  · have hq := Published3.isQuotientCoveringMap_deck h hp.surjective_of_pathConnectedSpace
    rw [← (hq.ker_fundamentalGroupToMulOpposite ⟨e, rfl⟩).trans (hq.ker_monodromyPerm ⟨e, rfl⟩)]
    infer_instance
  · have key : ∀ c : p ⁻¹' {p e}, (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ c.2).range =
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e = p e)).range := fun c => by
      let _ := hp.fundamentalGroupMulAction (p e)
      have hstab : ∀ c : p ⁻¹' {p e}, MulAction.stabilizer (FundamentalGroup X (p e)) c =
          (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ c.2).range := fun c => by
        ext γ
        rw [MulAction.mem_stabilizer_iff]
        exact (hp.mem_range_mapOfEq_iff c γ).symm
      obtain ⟨δ, hδ⟩ := hp.exists_monodromy_apply_eq (⟨e, rfl⟩ : p ⁻¹' {p e}) c
      have hδ' : δ • (⟨e, rfl⟩ : p ⁻¹' {p e}) = c := hδ
      have h' : (MulAction.stabilizer (FundamentalGroup X (p e))
          (⟨e, rfl⟩ : p ⁻¹' {p e})).Normal := by
        rw [hstab]
        exact h
      rw [← hstab c, ← hδ', MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      refine Eq.trans ?_ (hstab ⟨e, rfl⟩)
      exact Subgroup.Normal.map_conj_eq _ δ
    obtain ⟨φ, hφ, hφa⟩ := hp.exists_homeomorph_of_range_eq hp (⟨a, ha⟩ : p ⁻¹' {p e}) ⟨b, hb⟩
      ((key ⟨a, ha⟩).trans (key ⟨b, hb⟩).symm)
    exact ⟨φ, funext hφ, hφa⟩

/-- **Finite regular coverings and normal subgroups of finite index.**  A covering map from a
path-connected, locally path-connected space onto a path-connected space is finite and regular
exactly when the image of the fundamental group of the total space, at one point, is a normal
subgroup of finite index. -/
theorem isFiniteRegularCovering_iff_normal_range_and_finiteIndex [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] [PathConnectedSpace X] (hp : IsCoveringMap p) (e : E) :
    IsFiniteRegularCovering p ↔
      (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.Normal ∧
        (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.FiniteIndex := by
  rw [← isNormalCovering_iff_normal_range hp e]
  have hcard := hp.natCard_fiber_eq_index_range_map e
  refine ⟨fun h => ⟨h.toIsNormalCovering, ⟨?_⟩⟩, fun h => ⟨h.1, ?_, fun x => ?_⟩⟩
  · rw [← hcard]
    have := (h.finite_fibre (p e)).to_subtype
    exact Nat.card_ne_zero.2 ⟨⟨⟨e, rfl⟩⟩, this⟩
  · exact hp.surjective_of_pathConnectedSpace
  · have hs := hp.surjective_of_pathConnectedSpace
    have hx : Nat.card (p ⁻¹' {x}) ≠ 0 := by
      rw [Published3.natCard_fibre_eq h.1 hs x, ← Published3.natCard_fibre_eq h.1 hs (p e), hcard]
      exact h.2.index_ne_zero
    exact Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero hx)

/-- **Every finite quotient of the fundamental group gives a finite regular covering.**  A normal
subgroup of finite index of the fundamental group of a path-connected, locally path-connected and
semilocally simply connected space is the image of the fundamental group of a path-connected finite
regular covering. -/
theorem exists_isFiniteRegularCovering_range_eq {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    {x₀ : X} (N : Subgroup (FundamentalGroup X x₀)) [N.Normal] [N.FiniteIndex] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, X)) (e : E) (he : p e = x₀),
      PathConnectedSpace E ∧ IsFiniteRegularCovering p ∧
        (FundamentalGroup.mapOfEq p he).range = N := by
  obtain ⟨E, _, p, hp, e, rfl, hE, hr, -⟩ :=
    exists_isCoveringMap_range_mapOfEq_eq_ker hX (QuotientGroup.mk' N)
  rw [QuotientGroup.ker_mk'] at hr
  have := hp.locallyPathConnectedSpace
  refine ⟨E, _, ⟨p, hp.continuous⟩, e, rfl, hE, ?_, hr⟩
  refine (isFiniteRegularCovering_iff_normal_range_and_finiteIndex hp e).2 ?_
  rw [← hp.range_mapOfEq_rfl, hr]
  exact ⟨inferInstance, inferInstance⟩
