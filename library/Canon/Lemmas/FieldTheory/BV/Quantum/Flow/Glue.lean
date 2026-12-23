/-
The renormalisation group flow of every interaction exists.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.ExistsInteraction
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Local
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Cutoff
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.LocalFlow
import Canon.Lemmas.FurtherTheory.BV.FlowLaws
import Mathlib.Topology.Sets.Compacts

/-!
# Existence of the flow on every manifold

The flow of an interaction with compact supports is known.  An interaction on any manifold agrees
over larger and larger compact sets with interactions that have compact supports; over each compact
set the flows of these are equal from some point on, since the flow is local, and their limit is the
flow of the interaction.

## Main results

* `BVTheory.exists_isInteractionLine`: the line of the flow from an interaction.
* `BVTheory.existsUnique_isRGFlow_of_isInteraction`: the flow takes an interaction to exactly one.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {P : Kernel E 2} {A : Series E}

/-- A form on test kernels that is a functional on those in each compact set is one. -/
theorem isTestFunctional_of_forall_isCompact {H : Functional E k}
    (h : ∀ C : Set (Fin k → M), IsCompact C → ∃ F : Functional E k, IsTestFunctional F ∧
      ∀ s, IsTestKernel s → tsupport s ⊆ C → H s = F s) : IsTestFunctional H where
  map_add s t hs ht := by
    obtain ⟨F, hF, hHF⟩ := h _ (hs.2.isCompact.union ht.2.isCompact)
    rw [hHF _ (hs.add ht) (tsupport_add s t), hHF _ hs subset_union_left,
      hHF _ ht subset_union_right, hF.map_add s t hs ht]
  map_smul c s hs := by
    obtain ⟨F, hF, hHF⟩ := h _ hs.2.isCompact
    rw [hHF _ (hs.const_smul c) (tsupport_smul_subset_right (fun _ => c) s), hHF _ hs subset_rfl,
      hF.map_smul c s hs]
  apply_projectKernel s hs := by
    obtain ⟨F, hF, hHF⟩ := h _ (hs.2.isCompact.union hs.projectKernel.2.isCompact)
    rw [hHF _ hs.projectKernel subset_union_right, hHF _ hs subset_union_left,
      hF.apply_projectKernel s hs]
  contDiff_family m σ hσ hloc := by
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
    obtain ⟨F, hF, hHF⟩ := h C hC
    refine (hF.contDiff_family m σ hσ hloc).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    exact hHF _ ⟨hσ.comp (contMDiff_const.prodMk contMDiff_id),
      hC.of_isClosed_subset (isClosed_tsupport _) (hVC t ht)⟩ (hVC t ht)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The flow of interactions exists** from every interaction. -/
theorem exists_isInteractionLine (hP : IsContractionKernel P) (hA : IsInteraction A) :
    ∃ γ, IsInteractionLine P γ ∧ γ 0 = A := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  -- the lines of interactions with compact supports that agree with `A` over larger and larger sets
  choose A' hA' hAc hAs hAA' using fun K : Compacts M => hA.exists_hasCompactSupportIn K.isCompact
  choose γ' hγ'0 hγ' _ hd' using fun K => exists_interactionPath hP (hA' K) fun i m =>
    ⟨(hA' K).isDistribution i m, hAc K i m, (hA' K).isSymmetric i m, (hA' K).isOfDegree i m⟩
  have hline : ∀ K, IsInteractionLine P (γ' K) := fun K => ⟨hγ' K, hd' K⟩
  have hsupp : ∀ K (b : ℕ × ℕ), distSupport (γ' K 0 b.1 b.2) ⊆ distSupport (A b.1 b.2) :=
    fun K b => hγ'0 K ▸ hAs K b.1 b.2
  -- their limit
  let H : ℝ → Series E := fun t i m w => limUnder atTop fun K => γ' K t i m w
  have hH : ∀ (a : ℕ × ℕ) {K : Set M}, IsCompact K →
      ∀ᶠ K' in atTop, ∀ t, EqOver K (γ' K' t a.1 a.2) (H t a.1 a.2) := fun a K hK => by
    obtain ⟨L, hL, hloc⟩ := exists_eqOver_interactionLine hP hA.hasProperSupport a hK
    have h : ∀ K' ≥ (⟨L, hL⟩ : Compacts M), ∀ j l, EqOver L (A j l) (γ' K' 0 j l) :=
      fun K' hK' j l s hs hsL => by
        rw [hγ'0, hAA' K' j l s hs.1 fun x hx => (hsL x hx).imp fun _ hp => hK' hp]
    filter_upwards [eventually_ge_atTop (⟨L, hL⟩ : Compacts M)] with K₁ hK₁ t w hw hwK
    refine (tendsto_nhds_of_eventually_eq ?_).limUnder_eq.symm
    filter_upwards [eventually_ge_atTop (⟨L, hL⟩ : Compacts M)] with K₂ hK₂
    exact hloc _ _ (hline K₂) (hline K₁) (hsupp K₂)
      (fun b _ => (h K₂ hK₂ b.1 b.2).symm.trans (h K₁ hK₁ b.1 b.2)) t w hw hwK
  have hH0 : ∀ {i m}, (∀ B : Series E, IsInteraction B → B i m = 0) → ∀ t, H t i m = 0 :=
    fun {i m} h t => funext fun w => (tendsto_nhds_of_eventually_eq <|
      .of_forall fun K => by rw [h _ (hγ' K t)]).limUnder_eq
  have hHC : ∀ t i m (C : Set (Fin m → M)), IsCompact C → ∃ B : Series E, IsInteraction B ∧
      ∀ s, IsTestKernel s → tsupport s ⊆ C → H t i m s = B i m s := fun t i m C hC => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨_, hγ' ⊥ t, fun s _ _ => by
        rw [hH0 (fun B hB => hB.apply_zero i), (hγ' ⊥ t).apply_zero]⟩
    · obtain ⟨K, hK, hCK⟩ := exists_meets_compact hC hm
      obtain ⟨K', hK'⟩ := (hH (i, m) hK).exists
      exact ⟨_, hγ' K' t, fun s hs hsC => (hK' t s hs fun x hx => hCK x (hsC hx)).symm⟩
  have hHt : ∀ t i m, IsTestFunctional (H t i m) := fun t i m =>
    isTestFunctional_of_forall_isCompact fun C hC =>
      have ⟨B, hB, hHB⟩ := hHC t i m C hC
      ⟨B i m, (hB.isDistribution i m).isTestFunctional, hHB⟩
  let γ : ℝ → Series E := fun t i m => extendTest (H t i m)
  have hγH : ∀ t i m w, IsTestKernel w → γ t i m w = H t i m w := fun t i m w hw =>
    (hHt t i m).extendTest_apply_testKernel hw
  have hγ0 : ∀ {i m}, (∀ B : Series E, IsInteraction B → B i m = 0) → ∀ t, γ t i m = 0 :=
    fun {i m} h t => funext fun w => by simp [γ, hH0 h, extendTest]
  have hγ : ∀ t, IsInteraction (γ t) := fun t =>
    { isDistribution := fun i m => (hHt t i m).extendTest_spec.1
      isSymmetric := fun i m π s hs => by
        have hs' : IsTestKernel (reindex π s) :=
          ⟨hs.1.reindex π, (hs.2.image (f := fun y : Fin m → M => y ∘ (π⁻¹ : Equiv.Perm _))
            (continuous_pi fun i => continuous_apply _)).of_isClosed_subset (isClosed_tsupport _)
              fun x hx => ⟨x ∘ π, tsupport_reindex_subset π s hx, funext fun i => by simp⟩⟩
        obtain ⟨B, hB, hHB⟩ := hHC t i m _ (hs.2.isCompact.union hs'.2.isCompact)
        rw [hγH _ _ _ _ hs', hγH _ _ _ _ hs, hHB _ hs' subset_union_right,
          hHB _ hs subset_union_left, hB.isSymmetric i m π s hs]
      isOfDegree := fun i m s hs h0 => by
        obtain ⟨B, hB, hHB⟩ := hHC t i m _ hs.2.isCompact
        rw [hγH _ _ _ _ hs, hHB _ hs subset_rfl, hB.isOfDegree i m s hs h0]
      hasProperSupport := fun i m => hasProperSupport_of_isConfinedOver fun C hC => by
        obtain ⟨C₁, hC₁, hCC₁⟩ := exists_compact_superset hC
        obtain ⟨L, hL, hconf⟩ :=
          exists_isConfinedOver_interactionLine hP hA.hasProperSupport (i, m) hC₁
        refine ⟨L, hL, fun x hx p hp j => ?_⟩
        by_contra hj
        rw [(hHt t i m).extendTest_spec.2] at hx
        refine notMem_distSupport (W := (fun z : Fin m → M => z p) ⁻¹' interior C₁ ∩
            (fun z : Fin m → M => z j) ⁻¹' Lᶜ)
          ((isOpen_interior.preimage (continuous_apply p)).inter
            (hL.isClosed.isOpen_compl.preimage (continuous_apply j)))
          ⟨hCC₁ hp, hj⟩ (fun w hw hws => ?_) hx
        obtain ⟨K, hK⟩ := (hH (i, m) hC₁).exists
        rw [← hK t w hw fun z hz => ⟨p, interior_subset (hws hz).1⟩]
        exact ((hγ' K t).isDistribution i m).apply_eq_zero_of_disjoint (disjoint_left.2
          fun z hz hzF => (hws hz).2 (hconf _ (hline K) (hsupp K) t z hzF p
            (interior_subset (hws hz).1) j))
      apply_zero := fun i => hγ0 (fun B hB => hB.apply_zero i) t
      apply_of_lt := fun k hk => hγ0 (fun B hB => hB.apply_of_lt k hk) t }
  refine ⟨γ, ⟨hγ, fun i m hm w hw t => ?_⟩, funext fun i => funext fun m =>
    (hγ 0).ext_of_testKernel hA fun hm w hw => ?_⟩
  · obtain ⟨K, hK, hwK⟩ := exists_meets_compact hw.2 hm
    obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * i + m)
    choose Lb hLb hconf using fun b : s =>
      exists_isConfinedOver_interactionLine hP hA.hasProperSupport b.1 hK
    obtain ⟨K', hK', hfield⟩ := exists_eqOver_flowField hP.isSmoothKernel hP.isProper hK
      (isCompact_iUnion hLb)
    obtain ⟨K₁, hK₁, hK₁'⟩ := ((hH (i, m) hK).and
      ((eventually_all_finset s).2 fun b _ => hH b hK')).exists
    have e := hfield hm (hγ' K₁ t) (hγ t) (fun j l hjl =>
      (hconf ⟨(j, l), hs _ (weight_le_of_seriesRank_lt hjl)⟩ _ (hline K₁) (hsupp K₁) t).mono
        (subset_iUnion Lb _)) (fun j l hjl v hv hvK =>
      (hK₁' (j, l) (hs _ (weight_le_of_seriesRank_lt hjl)) t v hv hvK).trans
        (hγH t j l v hv).symm) w hw hwK
    simp only [flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [fun t => (hγH t i m w hw).trans (hK₁ t w hw hwK).symm]
    exact e ▸ hd' K₁ i m hm w hw t
  · obtain ⟨K, hK, hwK⟩ := exists_meets_compact hw.2 hm
    obtain ⟨K₁, hK₁, hK₁'⟩ := ((hH (i, m) hK).and
      (eventually_ge_atTop (⟨K, hK⟩ : Compacts M))).exists
    rw [hγH 0 i m w hw, ← hK₁ 0 w hw hwK, hγ'0,
      hAA' K₁ i m w hw.1 fun x hx => (hwK x hx).imp fun _ hp => hK₁' hp]

/-- **The renormalisation group flow exists on every manifold**: it takes every interaction to
exactly one. -/
theorem existsUnique_isRGFlow_of_isInteraction (hP : IsContractionKernel P)
    (hA : IsInteraction A) : ∃! B, IsRGFlow P A B :=
  have ⟨γ, hγ, h0⟩ := exists_isInteractionLine hP hA
  have h := isRGFlow_iff_isInteractionLine.2 ⟨γ, hγ, h0, rfl⟩
  ⟨γ 1, h, fun _ h' => h'.unique h⟩

end BVTheory
