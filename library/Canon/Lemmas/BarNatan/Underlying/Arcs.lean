/-
Arcs on the curves in the disc.
-/
import Canon.Lemmas.BarNatan.Underlying.Smoothing
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerProduct

/-!
# Arcs on the curves in the disc

A compact connected part of a smooth curve in the disc that is not one of its loops is an arc.  Arcs
are retracts of the plane, and so finite disjoint unions of arcs are neighbourhood retracts, whose
Euler characteristic is the number of the arcs.

## Main results

* `BarNatan.Underlying.exists_injective_real_of_subset`: the proper connected parts of a curve.
* `BarNatan.Underlying.exists_retraction_of_injective`: arcs are retracts.
* `BarNatan.Underlying.eulerCharacteristic_biUnion_of_retraction`: disjoint unions of retracts.
-/

open Set Metric Topology Function FurtherNotions RealAlgebraic AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-- **The proper connected parts of a smooth curve are arcs**: a connected part of a smoothing that
is not one of its loops is mapped injectively into the line. -/
theorem exists_injective_real_of_subset {B T K : Set ℂ} (hT : IsSmoothing B T) (hKT : K ⊆ T)
    (hK : IsConnected K) (h : K ∈ pieces T → ¬ Disjoint K (sphere 0 1)) :
    ∃ θ : C(K, ℝ), Injective θ := by
  obtain ⟨x, hx⟩ := hK.nonempty
  set L := connectedComponentIn T x
  have hKL : K ⊆ L := hK.isPreconnected.subset_connectedComponentIn hx hKT
  have hL : L ∈ pieces T := ⟨x, hKT hx, rfl⟩
  obtain ⟨hn, hc, hLc, hb, hf⟩ := isNeatCurve_of_mem_pieces hT hL
  by_cases hd : Disjoint L (sphere 0 1)
  · obtain ⟨p, hpL, hpK⟩ := not_subset.1 fun hLK : L ⊆ K =>
      h (hKL.antisymm hLK ▸ hL) (hd.mono_left hKL)
    obtain ⟨φ⟩ := nonempty_homeomorph_circle_of_disjoint hn hc hLc hb hd
    obtain ⟨s, hs, hsf⟩ := isCollapse_shrink.exists_section
    rw [range_shrink] at hs
    have hsL : ∀ y ∈ L, shrink (s y) = y := fun y hy => by
      obtain ⟨z, -, rfl⟩ := exists_shrink_eq (mem_closedBall_zero_iff.1 (hb hy))
      exact (hsf z).2
    have hm : ∀ y ∈ L, s y ∈ shrink ⁻¹' L := fun y hy =>
      mem_preimage.2 (mem_of_eq_of_mem (hsL y hy) hy)
    have hinj : ∀ y (hy : y ∈ L) z (hz : z ∈ L), φ.symm ⟨s y, hm y hy⟩ = φ.symm ⟨s z, hm z hz⟩ →
        y = z := fun y hy z hz e => by
      have e' : s y = s z := congrArg Subtype.val (φ.symm.injective e)
      rw [← hsL y hy, ← hsL z hz, e']
    let γ : C(K, Circle) := ⟨fun y => φ.symm ⟨s y, hm y (hKL y.2)⟩, φ.symm.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 (hs.mono (hKL.trans hb))).subtype_mk _)⟩
    exact Circle.exists_injective_real (γ := γ)
      (fun y z e => Subtype.ext (hinj y (hKL y.2) z (hKL z.2) e)) (a := φ.symm ⟨s p, hm p hpL⟩)
      fun y e => hpK (hinj y (hKL y.2) p hpL e ▸ y.2)
  · obtain ⟨-, θ, hθ⟩ := exists_ends_injective_real hn hc hLc hb hf
      (not_disjoint_iff_nonempty_inter.1 hd)
    exact ⟨θ.comp ⟨inclusion hKL, continuous_inclusion hKL⟩, hθ.comp (inclusion_injective hKL)⟩

/-- **An arc is a retract**: a compact connected subset on which some continuous real function is
injective is a retract of the whole space. -/
theorem exists_retraction_of_injective {E : Type*} [MetricSpace E] {K : Set E} (hc : IsCompact K)
    (hK : IsConnected K) {θ : C(K, ℝ)} (hθ : Injective θ) :
    ∃ r : E → E, Continuous r ∧ (∀ x, r x ∈ K) ∧ EqOn r id K := by
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 hK
  have : (range θ).OrdConnected := (isPreconnected_range θ.continuous).ordConnected
  obtain ⟨Θ, hΘ, h⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding θ
    (fun x => mem_range_self x) (range_nonempty θ) hc.isClosed.isClosedEmbedding_subtypeVal
  let e := (θ.continuous.isClosedEmbedding hθ).toHomeomorph
  refine ⟨fun x => e.symm ⟨Θ x, hΘ x⟩, by fun_prop, fun x => (e.symm _).2, fun x hx => ?_⟩
  have h2 : (⟨Θ x, hΘ x⟩ : range θ) = e ⟨x, hx⟩ := Subtype.ext (congrFun h ⟨x, hx⟩)
  exact congrArg Subtype.val ((congrArg e.symm h2).trans (e.symm_apply_apply _))

/-- The strip over a retract is a retract. -/
theorem exists_retraction_prod {E : Type*} [TopologicalSpace E] {K : Set E}
    (h : ∃ r : E → E, Continuous r ∧ (∀ x, r x ∈ K) ∧ EqOn r id K) :
    ∃ r : E × ℝ → E × ℝ, Continuous r ∧ (∀ q, r q ∈ K ×ˢ Icc 0 1) ∧ EqOn r id (K ×ˢ Icc 0 1) := by
  obtain ⟨r, hr, hm, hid⟩ := h
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  exact ⟨fun q => (r q.1, projIcc 0 1 h01 q.2), by fun_prop,
    fun q => ⟨hm q.1, (projIcc 0 1 h01 q.2).2⟩,
    fun q hq => Prod.ext (hid hq.1) (congrArg Subtype.val (projIcc_of_mem h01 hq.2))⟩

/-- **Finite disjoint unions of compact retracts** of a normed space are neighbourhood retracts, and
their Euler characteristic is the number of the retracts. -/
theorem eulerCharacteristic_biUnion_of_retraction {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {s : Finset ι} {K : ι → Set E}
    (hK : ∀ i ∈ s, IsCompact (K i)) (hd : (s : Set ι).PairwiseDisjoint K)
    (hr : ∀ i ∈ s, ∃ r : E → E, Continuous r ∧ (∀ x, r x ∈ K i) ∧ EqOn r id (K i)) :
    IsNbhdRetract (⋃ i ∈ s, K i) ∧ eulerCharacteristic ↥(⋃ i ∈ s, K i) = s.card := by
  classical
  have : TietzeExtension.{0, 0} E := TietzeExtension.of_tvs ℝ
  constructor
  · induction s using Finset.induction_on with
    | empty => simpa using isNbhdRetract_empty
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      obtain ⟨r, hr', hm, hid⟩ := hr a (Finset.mem_insert_self a s)
      have hs := fun i hi => hK i (Finset.mem_insert_of_mem (b := a) hi)
      have hdis : Disjoint (K a) (⋃ i ∈ s, K i) := disjoint_iUnion₂_right.2 fun i hi =>
        hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi)
      refine (isNbhdRetract_of_retraction r hr' hm hid).union
        (hK a (Finset.mem_insert_self a s)).isClosed (s.isCompact_biUnion hs).isClosed
        (ih hs (hd.subset (by simp)) fun i hi => hr i (Finset.mem_insert_of_mem hi)) ?_
      rw [hdis.inter_eq]
      exact isNbhdRetract_empty
  · have hc : ∀ i ∈ s, ContractibleSpace (K i) := fun i hi => by
      obtain ⟨r, hr', hm, hid⟩ := hr i hi
      exact SkeinStructure.PlaneCurve.contractibleSpace_of_retraction hr' hm hid
    rw [(eulerCharacteristic_biUnion hK hd fun i hi => by
      have := hc i hi
      exact ⟨_, isHomologyFinite_of_contractibleSpace⟩).2, Finset.sum_congr rfl fun i hi => by
        have := hc i hi
        exact SkeinStructure.PlaneCurve.eulerCharacteristic_eq_one _]
    simp

end BarNatan.Underlying

end
