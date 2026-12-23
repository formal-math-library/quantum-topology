/-
An embedding with a left inverse near a compact set of interior points.
-/
import Canon.Lemmas.Manifold.BumpEmbedding
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep

/-!
# An embedding with one left inverse near a compact set

`Manifold.exists_bumpMap_of_isCompact` gives, near a compact set of interior points, a map into a
normed space with a left inverse near each point. Here these left inverses are patched to one
smooth map, so that constructions in the normed space, such as affine interpolation, may be
brought back to the manifold.

## Main results

* `Skein.OtherBridge.exists_embedding_retraction`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Local left inverses of a map on a compact set may be patched to one left inverse, each being
applied to an interpolation of a point and of its image under what was patched so far. -/
theorem exists_leftInverse_of_local [Nonempty M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Set M} (hS : IsCompact S) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) ∞ ι)
    (hloc : ∀ p ∈ S, ∃ (σ : F → M) (W : Set F) (O : Set M), IsOpen W ∧ ι p ∈ W ∧
      ContMDiffOn 𝓘(ℝ, F) I ∞ σ W ∧ IsOpen O ∧ (∀ q ∈ O, σ (ι q) = q) ∧
      ∀ q ∈ S, ι q ∈ W → q ∈ O) :
    ∃ (r : F → M) (U : Set F), IsOpen U ∧ ι '' S ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, F) I ∞ r U ∧ ∀ q ∈ S, r (ι q) = q := by
  classical
  choose σ W O hW hpW hσ hO hσι hWO using fun p : S => hloc p p.2
  choose χ hχ hχ1 hχc hχW using fun p : S =>
    Canon.exists_contDiff_bump (isCompact_singleton (x := ι p)) (hW p)
      (singleton_subset_iff.2 (hpW p))
  choose V hV1 hV hpV using fun p : S =>
    eventually_nhds_iff.1 ((nhdsSet_singleton (x := ι p)) ▸ hχ1 p)
  obtain ⟨t, ht⟩ := (hS.image hι.continuous).elim_finite_subcover V hV
    (by rintro _ ⟨p, hp, rfl⟩; exact mem_iUnion.2 ⟨⟨p, hp⟩, hpV ⟨p, hp⟩⟩)
  suffices ∀ s : Finset S, ∃ (r : F → M) (U : Set F), IsOpen U ∧
      (∀ p ∈ s, ι '' S ∩ V p ⊆ U) ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ r U ∧
      ∀ q ∈ S, ι q ∈ U → r (ι q) = q by
    obtain ⟨r, U, hU, hsub, hr, hrι⟩ := this t
    have hcov : ι '' S ⊆ U := fun z hz => by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht hz)
      exact hsub p hp ⟨hz, hzp⟩
    exact ⟨r, U, hU, hcov, hr, fun q hq => hrι q hq (hcov (mem_image_of_mem ι hq))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary M, ∅, isOpen_empty, by simp, by simp, by simp⟩
  | @insert p s hps IH =>
    obtain ⟨r, U, hU, hsub, hr, hrι⟩ := IH
    let mix : F → F := fun z => (1 - χ p z) • ι (r z) + χ p z • z
    have hmix : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ mix U :=
      ((contDiff_const.sub (hχ p)).contMDiff.contMDiffOn.smul (hι.comp_contMDiffOn hr)).add
        ((hχ p).contMDiff.smul contMDiff_id).contMDiffOn
    let T : Set F := U ∩ mix ⁻¹' W p ∩ (U ∩ r ⁻¹' O p)
    have hTo : IsOpen T := (hmix.continuousOn.isOpen_inter_preimage hU (hW p)).inter
      (hr.continuousOn.isOpen_inter_preimage hU (hO p))
    let r' : F → M := fun z => if z ∈ tsupport (χ p) then σ p (mix z) else r z
    refine ⟨r', (U \ tsupport (χ p)) ∪ T ∪ (V p ∩ W p), ?_, ?_, ?_, ?_⟩
    · exact ((hU.sdiff (isClosed_tsupport _)).union hTo).union ((hV p).inter (hW p))
    · intro p' hp' z hz
      rcases Finset.mem_insert.1 hp' with rfl | hp'
      · exact .inr ⟨hz.2, hχW _ (subset_closure (by simp [hV1 _ z hz.2]))⟩
      · obtain ⟨q, hqS, rfl⟩ := hz.1
        have hzU := hsub p' hp' hz
        by_cases hs : ι q ∈ tsupport (χ p)
        · refine .inl (.inr ⟨⟨hzU, ?_⟩, hzU, ?_⟩)
          · show (1 - χ p (ι q)) • ι (r (ι q)) + χ p (ι q) • ι q ∈ W p
            rw [hrι q hqS hzU, ← add_smul, sub_add_cancel, one_smul]
            exact hχW p hs
          · show r (ι q) ∈ O p
            rw [hrι q hqS hzU]
            exact hWO p q hqS (hχW p hs)
        · exact .inl (.inl ⟨hzU, hs⟩)
    · have hout : ∀ z ∈ U, z ∉ tsupport (χ p) → ContMDiffAt 𝓘(ℝ, F) I ∞ r' z :=
        fun z hzU hs => (hr.contMDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq <| by
          filter_upwards [(isClosed_tsupport (χ p)).isOpen_compl.mem_nhds hs] with w hw
          exact if_neg hw
      rintro z ((⟨hzU, hs⟩ | hzT) | ⟨hzV, hzW⟩)
      · exact (hout z hzU hs).contMDiffWithinAt
      · by_cases hs : z ∈ tsupport (χ p)
        swap
        · exact (hout z hzT.1.1 hs).contMDiffWithinAt
        refine (((hσ p).comp (hmix.mono fun w hw => hw.1.1) fun w hw => hw.1.2).contMDiffAt
          (hTo.mem_nhds hzT)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
        filter_upwards [hTo.mem_nhds hzT] with w hw
        by_cases hw' : w ∈ tsupport (χ p)
        · exact if_pos hw'
        · have hmw : mix w = ι (r w) := by simp [mix, image_eq_zero_of_notMem_tsupport hw']
          show r' w = σ p (mix w)
          rw [hmw, hσι p (r w) hw.2.2]
          exact if_neg hw'
      · refine (((hσ p).contMDiffAt ((hW p).mem_nhds hzW)).congr_of_eventuallyEq ?_
          ).contMDiffWithinAt
        filter_upwards [(hV p).mem_nhds hzV] with w hw
        have h1 : χ p w = 1 := hV1 p w hw
        have hws : w ∈ tsupport (χ p) := subset_closure (by simp [h1])
        show r' w = σ p w
        rw [show r' w = σ p (mix w) from if_pos hws]
        simp [mix, h1]
    · intro q hqS hq
      by_cases hs : ι q ∈ tsupport (χ p)
      · show r' (ι q) = q
        rw [show r' (ι q) = σ p (mix (ι q)) from if_pos hs]
        suffices mix (ι q) = ι q by rw [this, hσι p q (hWO p q hqS (hχW p hs))]
        show (1 - χ p (ι q)) • ι (r (ι q)) + χ p (ι q) • ι q = ι q
        rcases hq with (⟨hqU, -⟩ | hqT) | ⟨hqV, -⟩
        · rw [hrι q hqS hqU, ← add_smul, sub_add_cancel, one_smul]
        · rw [hrι q hqS hqT.1.1, ← add_smul, sub_add_cancel, one_smul]
        · rw [hV1 p _ hqV]
          simp
      · show r' (ι q) = q
        rw [show r' (ι q) = r (ι q) from if_neg hs]
        rcases hq with (⟨hqU, -⟩ | hqT) | ⟨hqV, -⟩
        · exact hrι q hqS hqU
        · exact hrι q hqS hqT.1.1
        · exact absurd (subset_closure (by simp [hV1 p _ hqV])) hs

/-- A compact set of interior points has a smooth map into a normed space which embeds an open
neighbourhood of it, together with a smooth left inverse on that neighbourhood, defined on an
open set of the normed space. -/
theorem exists_embedding_retraction [Nonempty M] {K : Set M} (hK : IsCompact K)
    (hint : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ (N : ℕ) (j : M → Fin N → E × ℝ) (π : (Fin N → E × ℝ) → M) (W : Set (Fin N → E × ℝ))
      (U : Set M), ContMDiff I 𝓘(ℝ, Fin N → E × ℝ) ∞ j ∧ IsOpen U ∧ K ⊆ U ∧ IsOpen W ∧
      j '' U ⊆ W ∧ InjOn j U ∧ (∀ x ∈ U, Injective (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j x)) ∧
      ContMDiffOn 𝓘(ℝ, Fin N → E × ℝ) I ∞ π W ∧ ∀ x ∈ U, π (j x) = x := by
  obtain ⟨N, j, U, hj, hU, hKU, hsep, himm, hπ⟩ := Manifold.exists_bumpMap_of_isCompact hK hint
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  have hinj : InjOn j U := fun x hx y _ h => (hsep x hx y h.symm).symm
  obtain ⟨r, W, hW, hKW, hr, hrj⟩ := exists_leftInverse_of_local hK' hj (fun p hp => by
    obtain ⟨π, Ω, hΩ, hpΩ, hπΩ, hev⟩ := hπ p (hK'U hp)
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
    refine ⟨π, Ω \ j '' (K' \ O), O, hΩ.sdiff ((hK'.diff hOo).image hj.continuous).isClosed,
      ⟨hpΩ, ?_⟩, hπΩ.mono sdiff_subset, hOo, hO, fun q hq hqW => ?_⟩
    · rintro ⟨q, ⟨hqK, hqO⟩, hqp⟩
      exact hqO (hinj (hK'U hqK) (hK'U hp) hqp ▸ hpO)
    · by_contra hqO
      exact hqW.2 ⟨q, ⟨hq, hqO⟩, rfl⟩)
  have hsub : interior K' ⊆ U := interior_subset.trans hK'U
  exact ⟨N, j, r, W, interior K', hj, isOpen_interior, hKK', hW,
    (image_mono interior_subset).trans hKW, hinj.mono hsub, fun x hx => himm x (hsub hx), hr,
    fun x hx => hrj x (interior_subset hx)⟩

end Skein.OtherBridge
