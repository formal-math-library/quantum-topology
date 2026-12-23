/-
The transfer of compactly supported cocycles along a regular covering of an open subset of an
oriented manifold.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.LiftSum
import Canon.Lemmas.Duality.Oriented.PairingCohomology

/-!
# The transfer of compactly supported cocycles

Let `X` be an oriented manifold, `U` an open subset and `p : E → U` the quotient covering of a group
that acts on `E`, with the orientation pulled back.  The lift of a fundamental chain of `q '' K`,
for a compact `K ⊆ E` and `q : E → X` the projection, is a fundamental chain of `K`.  Hence a
cocycle `φ` of `E` with compact support has a transfer `Φ`, a cocycle with compact support in `U`
whose cup pairing with a cocycle `ψ` of `X` is that of `φ` with `q^* ψ`; and `q^* Φ` pairs with
compactly supported cocycles as the sum of the translates of `φ`.

## Main results

* `CassonGordon.isOrientedFundamentalChain_liftChain`: lifts of fundamental chains.
* `CassonGordon.exists_transfer`: the transfer, with its two formulas.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace CassonGordon

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {G : Type*}
  [AddGroup G] [AddAction G E] {U : Set X} {p : E → ↥U} (hp : IsAddQuotientCoveringMap p G) {n : ℕ}
  {O : singularChain X n → X → Prop}

omit [T2Space X] in
/-- The projection of a covering of an open set is a local homeomorphism to the ambient space. -/
theorem isLocalHomeomorph_coverProj (hU : IsOpen U) : IsLocalHomeomorph (coverProj hp) :=
  hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.isCoveringMap.isLocalHomeomorph

omit [T2Space X] in
/-- The lift of a chain off the image of `K` is zero. -/
theorem liftChain_eq_zero {m : ℕ} {K : Set E} {c : singularChain X m} {S : Set X}
    (hc : c ∈ singularChainsIn X S m) (hS : ∀ x ∈ S, x ∉ coverProj hp '' K) :
    liftChain hp K c = 0 := by
  rw [liftChain, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [liftsMeeting_eq_empty_of_forall_notMem hp fun t =>
    hS _ ((mem_singularChainsIn_iff c).1 hc σ hσ t), finsum_mem_empty, smul_zero]

/-- The lift to a compact set and to one of its points agree off the point. -/
theorem liftChain_sub_liftChain_mem {K : Set E} (hK : IsCompact K) {x : E} (hx : x ∈ K)
    (c : singularChain X n) :
    liftChain hp K c - liftChain hp {x} c ∈ singularChainsIn E {x}ᶜ n := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | single σ r =>
    rw [← Finsupp.smul_single_one σ r, map_smul, map_smul, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have hsub : (finite_liftsMeeting hp (isCompact_singleton (x := x)) σ).toFinset ⊆
        (finite_liftsMeeting hp hK σ).toFinset := fun σ' => by
      simp only [Finite.mem_toFinset]
      rintro ⟨h, t, rfl⟩
      exact ⟨h, t, hx⟩
    rw [liftChain, liftChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul, finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp hK σ),
      finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp isCompact_singleton σ),
      ← Finset.sum_sdiff_eq_sub hsub]
    refine Submodule.sum_mem _ fun σ' hσ' => single_mem_singularChainsIn_of_forall_mem _
      (fun t ht => ?_) 1
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.1 hσ'
    exact hout ((Finite.mem_toFinset _).2 ⟨((Finite.mem_toFinset _).1 hin).1, t, ht⟩)

omit [T2Space X] in
/-- A set which meets none of its translates maps injectively. -/
theorem eq_of_coverProj_eq {V : Set E} (hV' : ∀ a ∈ V, ∀ j : G, j +ᵥ a ∈ V → j = 0) {a b : E}
    (ha : a ∈ V) (hb : b ∈ V) (hab : coverProj hp a = coverProj hp b) : a = b := by
  obtain ⟨j, hj : j +ᵥ b = a⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext hab)
  obtain rfl := hV' b hb j (hj.symm ▸ ha)
  rw [← hj, zero_vadd]

omit [T2Space X] in
/-- A lift through `x` of a simplex in the image of an open set around `x` that meets none of its
translates lies in this set. -/
theorem forall_mem_of_liftsMeeting {V : Set E} (hVo : IsOpen V) {x : E} (hxV : x ∈ V)
    (hV' : ∀ a ∈ V, ∀ j : G, j +ᵥ a ∈ V → j = 0) {m : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ coverProj hp '' V)
    {σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌} (hmem : σ' ∈ liftsMeeting hp {x} σ)
    (t : stdSimplex ℝ (Fin (m + 1))) : SingularSimplex.toMap σ' t ∈ V := by
  obtain ⟨hσ', t₀, ht₀⟩ := hmem
  have hcov : ∀ s, ∃ j : G, j +ᵥ SingularSimplex.toMap σ' s ∈ V := fun s => by
    obtain ⟨a, ha, hab⟩ := hσ s
    obtain ⟨j, hj : j +ᵥ SingularSimplex.toMap σ' s = a⟩ := hp.apply_eq_iff_mem_orbit.1
      (Subtype.ext (hab.trans (congrArg (fun τ => SingularSimplex.toMap τ s) hσ').symm))
    exact ⟨j, hj ▸ ha⟩
  let A : G → Set (stdSimplex ℝ (Fin (m + 1))) :=
    fun j => {s | j +ᵥ SingularSimplex.toMap σ' s ∈ V}
  have hA : ∀ j, IsOpen (A j) := fun j =>
    hVo.preimage ((hp.continuous_const_vadd j).comp (SingularSimplex.toMap σ').continuous)
  have hAA : ∀ s j, s ∈ A 0 → s ∈ A j → j = 0 := fun s j h0 hj =>
    hV' _ (by simpa [A] using h0) j hj
  have : ContractibleSpace (stdSimplex ℝ (Fin (m + 1))) :=
    (convex_stdSimplex ℝ (Fin (m + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have hclopen : IsClopen (A 0) := by
    refine ⟨⟨?_⟩, hA 0⟩
    have he : (A 0)ᶜ = ⋃ j ∈ ({0}ᶜ : Set G), A j := by
      ext s
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
      refine ⟨fun h => ?_, fun ⟨j, hj, hs⟩ h => hj (hAA s j h hs)⟩
      obtain ⟨j, hj⟩ := hcov s
      exact ⟨j, fun h0 => h (h0 ▸ hj), hj⟩
    rw [he]
    exact isOpen_biUnion fun j _ => hA j
  have h0 : t₀ ∈ A 0 := by
    simpa [A, mem_singleton_iff.1 ht₀] using hxV
  have ht : t ∈ A 0 := by rw [hclopen.eq_univ ⟨t₀, h0⟩]; exact mem_univ t
  simpa [A] using ht

omit [T2Space X] in
/-- The image of the lift at `x` of a chain in the image of a small open set around `x` is the
chain, up to simplices that miss the image of `x`. -/
theorem singularChainPush_liftChain_sub_mem {V : Set E} (hVo : IsOpen V) {x : E} (hxV : x ∈ V)
    (hV' : ∀ a ∈ V, ∀ j : G, j +ᵥ a ∈ V → j = 0) {m : ℕ} {z₀ : singularChain X m}
    (hz₀W : z₀ ∈ singularChainsIn X (coverProj hp '' V) m) :
    singularChainPush m (coverProj hp) (liftChain hp {x} z₀) - z₀ ∈
      singularChainsIn X {coverProj hp x}ᶜ m := by
  classical
  rw [← Finsupp.sum_single z₀, Finsupp.sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [← Finsupp.smul_single_one σ (z₀ σ), map_smul, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have hσV := (mem_singularChainsIn_iff z₀).1 hz₀W σ hσ
  rw [liftChain, Finsupp.linearCombination_single, one_smul]
  by_cases hxσ : ∃ t, SingularSimplex.toMap σ t = coverProj hp x
  · obtain ⟨t, ht⟩ := hxσ
    obtain ⟨σ', hσ', hσ't⟩ := exists_lift_simplex hp σ
      (fun s => image_subset_iff.2 (fun e _ => coverProj_mem hp e) (hσV s)) t x ht.symm
    have he : liftsMeeting hp {x} σ = {σ'} := by
      refine eq_singleton_iff_unique_mem.2 ⟨⟨hσ', t, hσ't⟩, fun τ hτ => ?_⟩
      refine lift_simplex_unique hp (hτ.1.trans hσ'.symm) (t₀ := t) ?_
      refine eq_of_coverProj_eq hp hV' (forall_mem_of_liftsMeeting hp hVo hxV hV' hσV hτ t)
        (hσ't.symm ▸ hxV) ?_
      exact congrArg (fun τ => SingularSimplex.toMap τ t) (hτ.1.trans hσ'.symm)
    rw [he, finsum_mem_singleton, singularChainPush_single, hσ', sub_self]
    exact Submodule.zero_mem _
  · rw [liftsMeeting_eq_empty_of_forall_notMem hp (by
      simpa [image_singleton] using hxσ), finsum_mem_empty, map_zero, zero_sub]
    exact Submodule.neg_mem _
      (single_mem_singularChainsIn_of_forall_mem σ
        (S := ({coverProj hp x} : Set X)ᶜ) (fun t ht => hxσ ⟨t, ht⟩) 1)

/-- Chains that are homologous in `U`, relative to the complement of the image of the compact set
`K`, have lifts that are homologous relative to the complement of `K`. -/
theorem homologousRel_liftChain {K : Set E} (hK : IsCompact K) {m : ℕ}
    {w : singularChain X (m + 1)} (hw : w ∈ singularChainsIn X U (m + 1))
    {a b u : singularChain X m} (heq : singularChainBoundary X (m + 1) w = b - a - u)
    (hu : liftChain hp K u = 0) : HomologousRel Kᶜ (liftChain hp K a) (liftChain hp K b) := by
  obtain ⟨c, hc⟩ : ∃ c : singularChain E m,
      c = singularChainBoundary E (m + 1) (liftChain hp K w) := ⟨_, rfl⟩
  have hmem : c - liftChain hp K (b - a - u) ∈ singularChainsIn E Kᶜ m := by
    have h := singularChainBoundary_liftChain hp hK hw
    rw [heq, ← hc] at h
    exact h
  refine ⟨liftChain hp K w, -(c - liftChain hp K (b - a - u)), Submodule.neg_mem _ hmem,
    hc.symm.trans ?_⟩
  rw [map_sub, map_sub, hu, sub_zero]
  abel

/-- **Lifts of fundamental chains.**  The lift to the compact set `K` of a fundamental chain of
its image, carried by `U`, is a fundamental chain of `K` for the pulled back orientation. -/
theorem isOrientedFundamentalChain_liftChain (hO : IsOrientation O) (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) {z : singularChain X n} (hzU : z ∈ singularChainsIn X U n)
    (hz : IsOrientedFundamentalChain O (coverProj hp '' K) z) :
    IsOrientedFundamentalChain (pullbackOrientation (coverProj hp) O) K (liftChain hp K z) := by
  classical
  refine ⟨?_, fun x hx => ?_⟩
  · have h0 : liftChain hp K (singularChainBoundary X n z) = 0 :=
      liftChain_eq_zero hp hz.1 fun _ h => h
    simpa [h0] using singularChainBoundary_liftChain hp hK hzU
  -- an open neighbourhood of `x` which misses its translates
  obtain ⟨V₀, hV₀, hV₀'⟩ := hp.disjoint x
  obtain ⟨V, hVV₀, hVo, hxV⟩ := mem_nhds_iff.1 hV₀
  have hV' : ∀ a ∈ V, ∀ j : G, j +ᵥ a ∈ V → j = 0 := fun a ha j hj =>
    hV₀' j ⟨_, ⟨a, hVV₀ ha, rfl⟩, hVV₀ hj⟩
  have hsep : ∀ a ∈ V, ∀ b ∈ V, coverProj hp a = coverProj hp b → a = b :=
    fun a ha b hb => eq_of_coverProj_eq hp hV' ha hb
  have hW : IsOpen (coverProj hp '' V) := (isLocalHomeomorph_coverProj hp hU).isOpenMap V hVo
  obtain ⟨z₀, hz₀W, hz₀⟩ := exists_isOrientedFundamentalChain_mem hO
    (isCompact_singleton (x := coverProj hp x)) hW (singleton_subset_iff.2 ⟨x, hxV, rfl⟩)
  have hz₀U : z₀ ∈ singularChainsIn X U n :=
    singularChainsIn_mono (image_subset_iff.2 fun e _ => coverProj_mem hp e) n hz₀W
  have hz' : liftChain hp {x} z₀ ∈ singularChainsIn E V n := by
    rw [liftChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp isCompact_singleton σ)]
    exact Submodule.sum_mem _ fun σ' hσ' => single_mem_singularChainsIn_of_forall_mem _
      (forall_mem_of_liftsMeeting hp hVo hxV hV' ((mem_singularChainsIn_iff z₀).1 hz₀W σ hσ)
        ((Finite.mem_toFinset _).1 hσ')) 1
  have hpush := singularChainPush_liftChain_sub_mem hp hVo hxV hV' hz₀W
  refine ⟨V, hVo, hxV, fun a ha b hb => hsep a ha b hb, _, hz', ?_, ?_⟩
  · -- compare `z` with the small chain inside `U`
    have hxU : ({coverProj hp x} : Set X) ⊆ U := singleton_subset_iff.2 (coverProj_mem hp x)
    obtain ⟨w, hw, u, hu, hwu⟩ := hz₀.exists_boundary_eq_of_mem hO isCompact_singleton hU hxU
      (hz.mono (singleton_subset_iff.2 ⟨x, hx, rfl⟩)) hz₀U hzU
    have h1 := homologousRel_liftChain hp (isCompact_singleton (x := x)) hw hwu
      (liftChain_eq_zero hp hu fun y hy hy' => hy.2 (by simpa [image_singleton] using hy'))
    refine HomologousRel.trans ⟨0, -(liftChain hp K z - liftChain hp {x} z),
      Submodule.neg_mem _ (liftChain_sub_liftChain_mem hp hK hx z), ?_⟩ h1
    rw [map_zero]
    abel
  · refine hO.of_homologousRel (hz₀.2 _ rfl) ⟨0, singularChainPush n (coverProj hp)
      (liftChain hp {x} z₀) - z₀, hpush, ?_⟩
    rw [map_zero]
    abel

/-- **The transfer of a cocycle.**  A cocycle `φ` of `E` that vanishes off the compact set `K` has a
transfer: a cocycle that vanishes off the image of `K` and is the sum over the lifts on the
simplices in `U`. -/
theorem exists_transferCochain {R : Type*} [CommRing R] (hU : IsOpen U) {q : ℕ} {K : Set E}
    (hK : IsCompact K) {φ : singularCochain E R q} (hφK : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary R E R q φ = 0) :
    ∃ Φ : singularCochain X R q, singularCoboundary R X R q Φ = 0 ∧
      IsVanishingOn Φ (coverProj hp '' K)ᶜ ∧
      ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ U) → Φ σ = liftSum hp K φ σ := by
  have hKc : IsCompact (coverProj hp '' K) := hK.image (coverProj hp).continuous
  have hKU : coverProj hp '' K ⊆ U := image_subset_iff.2 fun e _ => coverProj_mem hp e
  let 𝒰 : Set (Set X) := {U, (coverProj hp '' K)ᶜ}
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ coverProj hp '' K
    · exact mem_iUnion₂.2 ⟨U, Or.inl rfl, hU.interior_eq.symm ▸ hKU hy⟩
    · exact mem_iUnion₂.2 ⟨_, Or.inr rfl, hKc.isClosed.isOpen_compl.interior_eq.symm ▸ hy⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := (exists_small_cochain_operators (R := R) (A := R) h𝒰).1 q
    (liftSum hp K φ) fun σ hσ => by
      obtain ⟨V, hV | hV, hσV⟩ := hσ
      · exact singularCoboundary_liftSum hp hK hφK hφ σ fun t => hV ▸ hσV (mem_range_self t)
      · exact (isVanishingOn_liftSum hp K φ).singularCoboundary R σ fun t =>
          (mem_singleton_iff.1 hV) ▸ hσV (mem_range_self t)
  exact ⟨Φ, hΦ, fun σ hσ => (sub_eq_zero.1 (hΦ' σ ⟨_, Or.inr rfl, range_subset_iff.2 hσ⟩)).trans
    (isVanishingOn_liftSum hp K φ σ hσ), fun σ hσ =>
      sub_eq_zero.1 (hΦ' σ ⟨U, Or.inl rfl, range_subset_iff.2 hσ⟩)⟩

/-- **The cup pairing of a transfer.** -/
theorem cupPairing_transfer [T2Space E] (hO : IsOrientation O) (hU : IsOpen U) {q : ℕ} {K : Set E}
    (hK : IsCompact K) {φ : singularCochain E ℚ q} (hφK : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary ℚ E ℚ q φ = 0) {Φ : singularCochain X ℚ q}
    (hΦ : singularCoboundary ℚ X ℚ q Φ = 0) (hΦK : IsVanishingOn Φ (coverProj hp '' K)ᶜ)
    (hagree : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ U) → Φ σ = liftSum hp K φ σ)
    {j : ℕ} (hj : j + q = n) {ψ : singularCochain X ℚ j} (hψ : singularCoboundary ℚ X ℚ j ψ = 0) :
    Oriented.cupPairing O univ ψ Φ = Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
      (singularCochainMap ℚ ℚ j (coverProj hp) ψ) φ := by
  have hKc : IsCompact (coverProj hp '' K) := hK.image (coverProj hp).continuous
  have hKU : coverProj hp '' K ⊆ U := image_subset_iff.2 fun e _ => coverProj_mem hp e
  have hOE := hO.pullback (isLocalHomeomorph_coverProj hp hU)
  obtain ⟨z, hzU, hz⟩ := exists_isOrientedFundamentalChain_mem hO hKc hU hKU
  rw [Oriented.cupPairing_eq hO isOpen_univ hj (by rw [cocyclesOn_univ]; exact hψ) hΦ hKc
      (subset_univ _) hΦK ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz,
    Oriented.cupPairing_eq hOE isOpen_univ hj (by
        rw [cocyclesOn_univ]
        exact (singularCocycleMap ℚ ℚ j (coverProj hp) ⟨ψ, hψ⟩).2) hφ hK
      (subset_univ _) hφK ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
      (isOrientedFundamentalChain_liftChain hp hO hU hK hzU hz)]
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← Finsupp.smul_single_one σ (z σ), map_smul, map_smul, map_smul]
  congr 1
  have hσU := (mem_singularChainsIn_iff z).1 hzU σ hσ
  have hL := finite_liftsMeeting hp hK σ
  rw [linearCombination_liftChain_single hp hK, Finsupp.linearCombination_single, one_smul,
    cochainCupAux_apply, hagree _ fun t => by rw [SingularSimplex.toMap_map_op_apply]; exact hσU _,
    liftSum, liftSum, ← finsum_liftsMeeting_map hp (backFace q n) φ (fun ρ hρ => hφK ρ hρ) σ hσU,
    finsum_mem_eq_finite_toFinset_sum _ hL, finsum_mem_eq_finite_toFinset_sum _ hL, map_sum]
  refine Finset.sum_congr rfl fun σ' hσ' => ?_
  rw [cochainCupAux_apply]
  congr 2
  rw [← ((Finite.mem_toFinset _).1 hσ').1]
  exact (congrArg ψ (NatTrans.naturality_apply
    (TopCat.toSSet.map (TopCat.ofHom (coverProj hp))) (frontFace j n).op σ')).symm

variable [T2Space E]

omit [T2Space E] in
/-- The translates of `φ` whose support meets a given compact set are finitely many, and on the
chains in that set the pull-back of the transfer is their sum. -/
theorem exists_finset_liftSum_comp {q : ℕ} {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    {φ : singularCochain E ℚ q} (hφK : IsVanishingOn φ Kᶜ) :
    ∃ S : Finset G, (∀ j ∉ S, IsVanishingOn (singularCochainMap ℚ ℚ q (translate hp j) φ) L) ∧
      IsVanishingOn (singularCochainMap ℚ ℚ q (coverProj hp) (liftSum hp K φ) -
        ∑ j ∈ S, singularCochainMap ℚ ℚ q (translate hp j) φ) L := by
  classical
  have hfin := finite_setOf_vadd_mem hp (hK.union hL)
  refine ⟨hfin.toFinset, fun j hj σ hσ => hφK _ fun t ht => hj (hfin.mem_toFinset.2
    ⟨_, Or.inr (hσ t), Or.inl ht⟩), fun σ hσ => ?_⟩
  have hf : ∀ j, singularSimplexMap q (coverProj hp) (singularSimplexMap q (translate hp j) σ) =
      singularSimplexMap q (coverProj hp) σ := fun j =>
    SingularSimplex.ext_toMap fun t => coverProj_vadd hp j _
  have hinj : Function.Injective fun j : G => singularSimplexMap q (translate hp j) σ := by
    intro i j h
    have h1 : i +ᵥ SingularSimplex.toMap σ (stdSimplex.vertex 0) =
        j +ᵥ SingularSimplex.toMap σ (stdSimplex.vertex 0) :=
      congrArg (fun τ => SingularSimplex.toMap τ (stdSimplex.vertex 0)) h
    exact hp.isCancelVAdd.right_cancel' _ _ _ h1
  rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
  refine Eq.trans ?_ (Finset.sum_image (f := φ) fun i _ j _ h => hinj h)
  change ∑ᶠ σ' ∈ liftsMeeting hp K (singularSimplexMap q (coverProj hp) σ), φ σ' = _
  refine finsum_mem_eq_sum_of_inter_support_eq φ (Set.ext fun σ' => ?_)
  simp only [mem_inter_iff, Function.mem_support, Finset.coe_image, Finite.coe_toFinset, mem_image]
  refine and_congr_left fun hne => ⟨fun ⟨hσ', t, ht⟩ => ?_, ?_⟩
  · obtain ⟨j, hj : j +ᵥ SingularSimplex.toMap σ t = SingularSimplex.toMap σ' t⟩ :=
      hp.apply_eq_iff_mem_orbit.1 (Subtype.ext (congrArg (fun τ => SingularSimplex.toMap τ t) hσ'))
    exact ⟨j, ⟨_, Or.inr (hσ t), Or.inl (hj ▸ ht)⟩,
      lift_simplex_unique hp ((hf j).trans hσ'.symm) (t₀ := t) hj⟩
  · rintro ⟨j, -, rfl⟩
    refine ⟨hf j, ?_⟩
    by_contra hc
    exact hne (hφK _ fun t ht => hc ⟨t, ht⟩)

/-- **The transfer.**  A cocycle `φ` with compact support on `E` has a transfer `Φ`, with compact
support in `U`, whose cup pairing with a cocycle `ψ` of `X` is that of `φ` with `q^* ψ`, and
whose pull-back pairs with the cocycles with compact support of `E` as the sum of the translates
of `φ` does. -/
theorem exists_transfer (hO : IsOrientation O) (hU : IsOpen U) {q : ℕ}
    {φ : singularCochain E ℚ q} (hφ : φ ∈ compactSupportCocycles (univ : Set E) q) :
    ∃ Φ ∈ compactSupportCocycles U q,
      (∀ (j : ℕ), j + q = n → ∀ ψ ∈ singularCocyclesB ℚ X ℚ j,
        Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
          (singularCochainMap ℚ ℚ j (coverProj hp) ψ) φ = Oriented.cupPairing O univ ψ Φ) ∧
      ∀ (r : ℕ), q + r = n → ∀ φ' ∈ compactSupportCocycles (univ : Set E) r,
        (Function.support fun j : G => Oriented.cupPairing (pullbackOrientation (coverProj hp) O)
            univ (singularCochainMap ℚ ℚ q (translate hp j) φ) φ').Finite ∧
        Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
            (singularCochainMap ℚ ℚ q (coverProj hp) Φ) φ' =
          ∑ᶠ j : G, Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
            (singularCochainMap ℚ ℚ q (translate hp j) φ) φ' := by
  classical
  obtain ⟨⟨K, hK, -, hφK⟩, hδ⟩ := hφ
  have hδ' : singularCoboundary ℚ E ℚ q φ = 0 := hδ
  have hq := (coverProj hp).continuous
  have hKc : IsCompact (coverProj hp '' K) := hK.image hq
  have hKU : coverProj hp '' K ⊆ U := image_subset_iff.2 fun e _ => coverProj_mem hp e
  have hOE := hO.pullback (isLocalHomeomorph_coverProj hp hU)
  obtain ⟨Φ, hΦ, hΦK, hagree⟩ := exists_transferCochain hp hU hK hφK hδ'
  refine ⟨Φ, mem_compactSupportCocycles.2 ⟨⟨_, hKc, hKU, hΦK⟩, hΦ⟩, fun j hj ψ hψ => ?_,
    fun r hr φ' hφ' => ?_⟩
  · exact (cupPairing_transfer hp hO hU hK hφK hδ' hΦ hΦK hagree hj hψ).symm
  · obtain ⟨⟨K', hK', -, hφ'K⟩, hδK'⟩ := hφ'
    have hδK'' : singularCoboundary ℚ E ℚ r φ' = 0 := hδK'
    obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hOE hK'
    let L : Set E := ⋃ σ ∈ z.support, range (SingularSimplex.toMap σ)
    have hL : IsCompact L := z.support.isCompact_biUnion fun σ _ =>
      isCompact_range (SingularSimplex.toMap σ).continuous
    have hzL : z ∈ singularChainsIn E L n :=
      (mem_singularChainsIn_iff z).2 fun σ hσ t => mem_iUnion₂.2 ⟨σ, hσ, mem_range_self t⟩
    obtain ⟨S, hS, hS'⟩ := exists_finset_liftSum_comp hp hK hL hφK
    have hpair : ∀ a : singularCochain E ℚ q, a ∈ cocyclesOn (univ : Set E) q →
        Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ a φ' =
          Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) q r n a φ') z :=
      fun a ha => Oriented.cupPairing_eq hOE isOpen_univ hr ha hδK'' hK' (subset_univ _) hφ'K
        ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz
    have hdeck : ∀ i : G,
        singularCochainMap ℚ ℚ q (translate hp i) φ ∈ cocyclesOn (univ : Set E) q := fun i => by
      rw [cocyclesOn_univ]
      exact (singularCocycleMap ℚ ℚ q (translate hp i) ⟨φ, hδ⟩).2
    have hzero : ∀ i ∉ S, Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
        (singularCochainMap ℚ ℚ q (translate hp i) φ) φ' = 0 := fun i hi => by
      rw [hpair _ (hdeck i)]
      exact (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) r n φ' (hS i hi))
        |>.linearCombination_eq_zero hzL
    refine ⟨S.finite_toSet.subset fun i hi => by_contra fun h => hi (hzero i h), ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun i hi => by_contra fun h => hi (hzero i h),
      hpair _ (by rw [cocyclesOn_univ]; exact (singularCocycleMap ℚ ℚ q (coverProj hp) ⟨Φ, hΦ⟩).2),
      Finset.sum_congr rfl fun i _ => hpair _ (hdeck i)]
    have hvan : IsVanishingOn (singularCochainMap ℚ ℚ q (coverProj hp) Φ -
        ∑ i ∈ S, singularCochainMap ℚ ℚ q (translate hp i) φ) L := fun σ hσ => by
      rw [Pi.sub_apply, singularCochainMap_apply, hagree _ fun t => coverProj_mem hp _]
      exact hS' σ hσ
    have h0 := (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) r n φ'
      hvan).linearCombination_eq_zero hzL
    rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero, map_sum,
      LinearMap.sum_apply] at h0
    rw [h0]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm

end CassonGordon
