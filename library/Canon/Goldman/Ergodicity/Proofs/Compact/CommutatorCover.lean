/-
The lift of the commutator to the universal cover of the quotient by the centre.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointQuotient
import Canon.Goldman.Ergodicity.Proofs.Compact.CenterCommutator
import Canon.Goldman.Ergodicity.Proofs.Compact.FibreSublevel

/-!
# The lifted commutator

Let `P` be the universal cover of the quotient of a compact connected Lie group `G` by its centre.
The commutator lifts to `c : G → G → P`, all fibres of a product of lifted commutators are
connected and non-empty, so `P` is compact and `c` is onto, and the product of the commutators in
`G` is constant on them: it is the value of a homomorphism `j : P →* G` with discrete kernel.

## Main results

* `Goldman.CompactErgodicity.isConnected_preimage_prod_commutatorLift`: the fibres.
* `Goldman.CompactErgodicity.exists_commutatorCover`: `P`, `c` and `j`.
-/

open Filter Function LieGroup.ChartCalculus Set
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

universe u

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a)

omit [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- A product of lifted commutators lies over the value of the relator. -/
theorem map_prod_commutatorLift {P Q : Type*} [Group P] [Group Q] (p : P →* Q) (q : G →* Q)
    {c : G → G → P} (hc : ∀ a b, p (c a b) = q ⁅a, b⁆) {g : ℕ} (x : Fin g ⊕ Fin g → G) :
    p (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod =
      q (FreeGroup.lift x (freeRelator g)) := by
  rw [freeRelator, map_commutatorPrefix, commutatorPrefix, List.take_of_length_le (by simp),
    map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp [comp_def, hc]

omit [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- The values of the relator lie in the commutator subgroup. -/
theorem lift_freeRelator_mem_commutator {g : ℕ} (x : Fin g ⊕ Fin g → G) :
    FreeGroup.lift x (freeRelator g) ∈ commutator G := by
  rw [lift_freeRelator_eq_commutatorMap]
  refine Subgroup.list_prod_mem _ fun u hu => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
  rw [← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

include hB hsym hpos in
/-- The defect from `s` to `u` vanishes exactly when they agree modulo the centre. -/
theorem adjointDefect_inv_mul_eq_zero_iff (s u : G) :
    adjointDefect E (s⁻¹ * u) = 0 ↔ ((s : G) : G ⧸ Subgroup.center G) = u := by
  rw [adjointDefect_eq_zero_iff B hB hsym hpos]
  exact QuotientGroup.eq.symm

/-- The defect only depends on the class modulo the centre. -/
theorem adjointDefect_inv_mul_eq_of_mk_eq (s : G) {u u' : G}
    (h : ((u : G) : G ⧸ Subgroup.center G) = u') :
    adjointDefect E (s⁻¹ * u) = adjointDefect E (s⁻¹ * u') := by
  conv_rhs => rw [← mul_inv_cancel_left u u', ← mul_assoc, adjointDefect, chartAd_mul,
    (LieGroup.mem_center_iff_chartAd_eq_id (E := E) _).1 (QuotientGroup.eq.1 h),
    ContinuousLinearMap.comp_id]
  rfl

include hB hsym hpos in
/-- **Connected fibres** of the products of lifted commutators. -/
theorem isConnected_preimage_prod_commutatorLift {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (p : P →* G ⧸ Subgroup.center G) (hp : IsCoveringMap p) {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2) (hpc : ∀ a b, p (c a b) = ((⁅a, b⁆ : G) : G ⧸ _))
    {g : ℕ} (hg : 1 ≤ g) (k : P) :
    IsConnected ((fun x : Fin g ⊕ Fin g → G =>
      (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace E G
  set m : (Fin g ⊕ Fin g → G) → P := fun x =>
    (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod with hm
  set q : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' _
  have hmc : Continuous m := by
    simp only [m, List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ => hc.comp (f := fun x : Fin g ⊕ Fin g → G =>
      (x (Sum.inl i), x (Sum.inr i))) (by fun_prop)
  have hpm : ∀ x, p (m x) = q (FreeGroup.lift x (freeRelator g)) := map_prod_commutatorLift p q hpc
  obtain ⟨ε, hε, hfib⟩ := exists_isConnected_component_inter_fibre B hB hsym hpos (g := g) hg
  refine isConnected_preimage_of_forall_component hmc (fun d => ?_) k
  -- a small ball over an evenly covered set, in the sheet of `d`
  obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) (p d)
  have : DiscreteTopology (p ⁻¹' {p d}) := (hp (p d)).1
  have : Nonempty (p ⁻¹' {p d}) := ⟨⟨d, rfl⟩⟩
  set T := (hp (p d)).toTrivialization with hT
  have hdT : p d ∈ T.baseSet := IsEvenlyCovered.mem_toTrivialization_baseSet _
  have hqc : Continuous q := continuous_quotient_mk'
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ u, q u ∉ T.baseSet → δ ≤ adjointDefect E (s⁻¹ * u) := by
    refine (T.open_baseSet.preimage hqc).isClosed_compl.isCompact.exists_forall_le'
      (continuous_adjointDefect.comp (continuous_const_mul s⁻¹)).continuousOn fun u hu =>
        (adjointDefect_nonneg B hB hsym hpos _).lt_of_ne fun h => hu ?_
    show q u ∈ T.baseSet
    rw [show q u = q s from ((adjointDefect_inv_mul_eq_zero_iff B hB hsym hpos s u).1 h.symm).symm,
      hs]
    exact hdT
  set r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  set V : Set G := {u | adjointDefect E (s⁻¹ * u) < r}
  have hVbase : ∀ u ∈ V, q u ∈ T.baseSet := fun u hu =>
    by_contra fun h => not_le.2 (lt_of_lt_of_le hu.out (min_le_right _ _)) (hδle u h)
  set O : Set P := T.source ∩ T ⁻¹' ((q '' V) ×ˢ {(T d).2})
  have hmem : ∀ {e}, e ∈ O ↔ p e ∈ q '' V ∧ (T e).2 = (T d).2 := fun {e} => by
    constructor
    · rintro ⟨he, h1, h2⟩
      exact ⟨(T.coe_fst he) ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩
      have he : e ∈ T.source := T.mem_source.2 <| by
        obtain ⟨u, hu, hue⟩ := h1
        exact hue ▸ hVbase u hu
      exact ⟨he, (T.coe_fst he).symm ▸ h1, h2⟩
  have hO : IsOpen O := T.toOpenPartialHomeomorph.isOpen_inter_preimage
    ((QuotientGroup.isOpenMap_coe V
      (isOpen_lt (continuous_adjointDefect.comp (continuous_const_mul s⁻¹)) continuous_const)).prod
      (isOpen_discrete _))
  have hmemV : ∀ u, q u ∈ q '' V → u ∈ V := by
    rintro u ⟨u', hu', h⟩
    show adjointDefect E (s⁻¹ * u) < r
    rw [adjointDefect_inv_mul_eq_of_mk_eq s h.symm]
    exact hu'
  refine ⟨O, hO, hmem.2 ⟨⟨s, ?_, hs⟩, rfl⟩, fun x hx y hy => ?_⟩
  · show adjointDefect E (s⁻¹ * s) < r
    rwa [(adjointDefect_inv_mul_eq_zero_iff B hB hsym hpos s s).2 rfl]
  obtain ⟨⟨t, ht, hty⟩, hy2⟩ := hmem.1 hy
  set U := {z : Fin g ⊕ Fin g → G | adjointDefect E (s⁻¹ * FreeGroup.lift z (freeRelator g)) < r}
  have hxU : x ∈ U := hmemV _ (hpm x ▸ (hmem.1 hx).1)
  have hsub : m ⁻¹' O ⊆ U := fun z hz => hmemV _ (hpm z ▸ (hmem.1 hz).1)
  -- a component of `U` stays in the sheet
  have hsheet : connectedComponentIn U x ⊆ m ⁻¹' O := fun z hz => by
    have hsrc : MapsTo m (connectedComponentIn U x) T.source := fun w hw =>
      T.mem_source.2 ((hpm w).symm ▸ hVbase _ (connectedComponentIn_subset U x hw))
    have hcs : ContinuousOn (fun w => (T (m w)).2) (connectedComponentIn U x) :=
      continuous_snd.comp_continuousOn
        (T.toOpenPartialHomeomorph.continuousOn.comp hmc.continuousOn hsrc)
    refine hmem.2 ⟨⟨_, connectedComponentIn_subset U x hz, (hpm z).symm⟩, ?_⟩
    exact (isPreconnected_connectedComponentIn.constant hcs hz
      (mem_connectedComponentIn hxU)).trans (hmem.1 hx).2
  have hcomp : connectedComponentIn (m ⁻¹' O) x = connectedComponentIn U x :=
    Subset.antisymm (connectedComponentIn_mono x hsub)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxU) hsheet)
  convert hfib s r hr (min_le_left _ _) x hxU t ht using 1
  rw [hcomp]
  ext z
  refine and_congr_right fun hz => ?_
  rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq,
    adjointDefect_inv_mul_eq_zero_iff B hB hsym hpos,
    show ((t : G) : G ⧸ Subgroup.center G) = p y from hty]
  refine ⟨fun h => (congrArg p h).symm.trans (hpm z), fun h => ?_⟩
  obtain ⟨hz1, hz2⟩ := hmem.1 (hsheet hz)
  have hsz : m z ∈ T.source := (hsheet hz).1
  have hsy : y ∈ T.source := hy.1
  refine T.toOpenPartialHomeomorph.injOn hsz hsy (Prod.ext ?_ (hz2.trans hy2.symm))
  show (T (m z)).1 = (T y).1
  rw [T.coe_fst hsz, T.coe_fst hsy, hpm, h]
  rfl

omit [ConnectedSpace G] in
include E in
/-- Tuples with one product of lifted commutators have one value of the relator: the quotient of
the two values is central and in the commutator subgroup, and the fibres are connected. -/
theorem lift_freeRelator_eq_of_prod_eq [IsTopologicalGroup G] {P : Type*} [Group P]
    (p : P →* G ⧸ Subgroup.center G) {c : G → G → P}
    (hpc : ∀ a b, p (c a b) = ((⁅a, b⁆ : G) : G ⧸ Subgroup.center G)) {g : ℕ}
    (hfib : ∀ k : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
      (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}))
    (x x' : Fin g ⊕ Fin g → G)
    (h : (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod =
      (List.ofFn fun i => c (x' (.inl i)) (x' (.inr i))).prod) :
    FreeGroup.lift x (freeRelator g) = FreeGroup.lift x' (freeRelator g) := by
  set u := FreeGroup.lift x (freeRelator g)
  have hcont : Continuous fun z : Fin g ⊕ Fin g → G =>
      u⁻¹ * FreeGroup.lift z (freeRelator g) := by
    simp only [lift_freeRelator_eq_commutatorMap]
    exact continuous_const.mul
      ((WittenVolume.continuous_commutatorMap g).comp (by fun_prop))
  have hsub := subsingleton_of_subset_center_inter_commutator E
    ((hfib _).isPreconnected.image _ hcont.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨QuotientGroup.eq.1 ?_,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (lift_freeRelator_mem_commutator x))
          (lift_freeRelator_mem_commutator z)⟩
      exact ((map_prod_commutatorLift p (QuotientGroup.mk' _) hpc x).symm.trans
        (congrArg p hz.out.symm)).trans
        (map_prod_commutatorLift p (QuotientGroup.mk' _) hpc z))
  simpa using hsub ⟨x, rfl, rfl⟩ ⟨x', h.symm, rfl⟩

include hB hsym hpos in
/-- **The commutator cover.**  The universal cover `P` of the quotient by the centre is compact;
the commutator lifts to a continuous `c`, through a continuous homomorphism `j : P →* G` with
discrete central kernel, and all fibres of products of lifted commutators are connected. -/
theorem exists_commutatorCover [IsTopologicalGroup G] :
    ∃ (P : Type u) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P)
      (_ : T2Space P) (_ : CompactSpace P) (_ : SimplyConnectedSpace P)
      (_ : LocallyPathConnectedSpace P) (p : P →* G ⧸ Subgroup.center G) (j : P →* G)
      (c : G → G → P),
      IsCoveringMap p ∧ Surjective p ∧ (∀ z, p z = 1 → z ∈ Subgroup.center P) ∧
      Continuous j ∧ (∀ z, ((j z : G) : G ⧸ Subgroup.center G) = p z) ∧ DiscreteTopology j.ker ∧
      (Continuous fun x : G × G => c x.1 x.2) ∧ (∀ a b, j (c a b) = ⁅a, b⁆) ∧
      (∀ a b a' b' : G, (a : G ⧸ Subgroup.center G) = a' → (b : G ⧸ Subgroup.center G) = b' →
        c a b = c a' b') ∧
      (∀ (k : P) (h : G), p k = h → ∀ a b,
        c (h * a * h⁻¹) (h * b * h⁻¹) = k * c a b * k⁻¹) ∧
      ∀ g, 1 ≤ g → ∀ k : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
        (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}) := by
  obtain ⟨P, _, _, _, _, _, _, p, hp, hs, hker⟩ := exists_universalCover_quotient_center E G
  obtain ⟨c', hc', hc'p, hpc'⟩ := hp.exists_commutator_lift hs (fun a b => map_mul p a b) hker
  set q : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' _
  set c : G → G → P := fun a b => c' (q a, q b)
  have hqc : Continuous q := continuous_quotient_mk'
  have hc : Continuous fun x : G × G => c x.1 x.2 :=
    hc'.comp ((hqc.comp continuous_fst).prodMk (hqc.comp continuous_snd))
  have hpc : ∀ a b, p (c a b) = q ⁅a, b⁆ := fun a b =>
    (hpc' _ _).trans (map_commutatorElement q a b).symm
  have hfib : ∀ g, 1 ≤ g → ∀ k : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
      (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}) := fun g hg =>
    isConnected_preimage_prod_commutatorLift B hB hsym hpos p hp hc hpc hg
  -- every element is one lifted commutator
  have hsurj : ∀ y, ∃ x : G × G, c x.1 x.2 = y := fun y => by
    obtain ⟨x, hx⟩ := (hfib 1 le_rfl y).nonempty
    exact ⟨(x (.inl 0), x (.inr 0)), by simpa [List.ofFn_succ] using hx⟩
  have : CompactSpace P := ⟨by
    rw [← (show Surjective fun x : G × G => c x.1 x.2 from hsurj).range_eq]
    exact isCompact_range hc⟩
  -- the relator is constant on the fibres
  have hconst := fun g hg => lift_freeRelator_eq_of_prod_eq (g := g) (E := E) p hpc (hfib g hg)
  have hconst₁ : ∀ a b a' b', c a b = c a' b' → ⁅a, b⁆ = ⁅a', b'⁆ := fun a b a' b' h => by
    simpa [freeRelator, commutatorPrefix, List.ofFn_succ, map_commutatorElement] using
      hconst 1 le_rfl (Sum.elim (fun _ => a) fun _ => b) (Sum.elim (fun _ => a') fun _ => b')
        (by simpa [List.ofFn_succ] using h)
  choose σ hσ using hsurj
  set j₀ : P → G := fun y => ⁅(σ y).1, (σ y).2⁆
  have hj₀ : ∀ a b, j₀ (c a b) = ⁅a, b⁆ := fun a b => hconst₁ _ _ _ _ (hσ (c a b))
  have hc11 : c 1 1 = 1 := by
    have := hc'p 1 1
    rw [map_one] at this
    simpa [c, commutatorElement_self] using this
  let j : P →* G := MonoidHom.mk' j₀ fun y y' => by
    have h := hconst 2 one_le_two
      (Sum.elim ![(σ (y * y')).1, 1] ![(σ (y * y')).2, 1])
      (Sum.elim ![(σ y).1, (σ y').1] ![(σ y).2, (σ y').2])
      (by simp [List.ofFn_succ, hσ, hc11])
    simpa [freeRelator, commutatorPrefix, List.ofFn_succ, map_commutatorElement, j₀] using h
  have hjc : Continuous j := by
    have hq : Topology.IsQuotientMap fun x : G × G => c x.1 x.2 :=
      IsClosedMap.isQuotientMap hc.isClosedMap hc fun y => ⟨σ y, hσ y⟩
    rw [hq.continuous_iff]
    simp only [comp_def, j, MonoidHom.mk'_apply, hj₀, commutatorElement_def]
    fun_prop
  have hjp : ∀ y, ((j y : G) : G ⧸ Subgroup.center G) = p y := fun y => by
    show q (j y) = p y
    rw [← hσ y, show j (c (σ y).1 (σ y).2) = _ from hj₀ _ _, hpc]
  refine ⟨P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, p, j, c, hp, hs, hker,
    hjc, hjp, ?_, hc, hj₀,
    fun a b a' b' ha hb => congrArg c' (Prod.ext ha hb), fun k h hk a b => ?_, hfib⟩
  · have : DiscreteTopology (p ⁻¹' {1}) := (hp 1).1
    have hz : ∀ z : j.ker, p z = 1 := fun z => by rw [← hjp, z.2, QuotientGroup.mk_one]
    exact DiscreteTopology.of_continuous_injective
      (f := fun z : j.ker => (⟨z, hz z⟩ : p ⁻¹' {1})) (continuous_subtype_val.subtype_mk hz)
      fun z w h => Subtype.ext (congrArg (fun v : p ⁻¹' {1} => (v : P)) h)
  · obtain ⟨a', ha⟩ := hs (q a)
    obtain ⟨b', hb⟩ := hs (q b)
    show c' (q (h * a * h⁻¹), q (h * b * h⁻¹)) = k * c' (q a, q b) * k⁻¹
    rw [← ha, ← hb, hc'p, map_mul, map_mul, map_mul, map_mul, map_inv, ← ha, ← hb,
      show q h = p k from hk.symm, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hc'p,
      ← MulAut.conj_apply, ← MulAut.conj_apply, ← MulAut.conj_apply, map_commutatorElement]

end Goldman.CompactErgodicity
