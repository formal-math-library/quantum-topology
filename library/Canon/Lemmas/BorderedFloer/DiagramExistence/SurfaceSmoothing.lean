/-
Homeomorphisms of surfaces made smooth near a compact set by compactly supported motions.
-/
import Canon.Lemmas.Port.Manifold.Surface.IsotopicDiffeomorph

/-!
# Compactly supported smoothing on surfaces

A homeomorphism of surfaces which is a local diffeomorphism on a closed set is made one near a
compact set as well by a motion of the source with compact support, also when the surfaces are
not compact.  Such a motion of an open part of a compact space extends to the whole by the
identity.

## Main results

* `BorderedFloer.exists_compact_motion_localDiffeomorphAt`
* `BorderedFloer.exists_motion_extend`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BorderedFloer

/-- A continuous bijection that rests outside a compact set is a homeomorphism. -/
theorem isHomeomorph_of_eq_self_off_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} (hf : Continuous f) (hb : Bijective f) {K : Set X} (hK : IsCompact K)
    (hid : ∀ x ∉ K, f x = x) : IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf, fun A hA => ?_, hb⟩
  have hid' : ∀ x ∈ closure Kᶜ, f x = x := fun x hx =>
    (isClosed_eq hf continuous_id).closure_subset_iff.2 (fun y hy => hid y hy) hx
  have he : f '' A = f '' (A ∩ K) ∪ A ∩ closure Kᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K
      · exact .inl ⟨x, ⟨hx, hxK⟩, rfl⟩
      · exact .inr (by rw [hid x hxK]; exact ⟨hx, subset_closure hxK⟩)
    · rintro (⟨x, hx, rfl⟩ | hy)
      exacts [⟨x, hx.1, rfl⟩, ⟨y, hy.1, hid' y hy.2⟩]
  rw [he]
  exact ((hK.inter_left hA).image hf).isClosed.union (hA.inter isClosed_closure)

/-- A motion of an open part of a space with compact support extends by the identity. -/
theorem exists_motion_extend {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    {j : S → X} (hj : IsOpenEmbedding j) {T : I → S → S}
    (hT : Continuous fun p : I × S => T p.1 p.2) (hTb : ∀ s, Bijective (T s))
    {K : Set S} (hK : IsCompact K) (hTK : ∀ s, ∀ x ∉ K, T s x = x) :
    ∃ H : I → X ≃ₜ X, Continuous (fun p : I × X => H p.1 p.2) ∧
      (∀ s x, H s (j x) = j (T s x)) ∧ ∀ s, ∀ y ∉ j '' K, H s y = y := by
  classical
  let h : I → X → X := fun s => Function.extend j (j ∘ T s) id
  have hin : ∀ s x, h s (j x) = j (T s x) := fun s x => hj.injective.extend_apply _ _ _
  have hout : ∀ s, ∀ y ∉ j '' K, h s y = y := fun s y hy => by
    by_cases hr : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hin, hTK s x fun hx => hy (mem_image_of_mem j hx)]
    · exact Function.extend_apply' _ _ _ hr
  have hjK := hK.image hj.continuous
  have hcont : Continuous fun p : I × X => h p.1 p.2 := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p.2 ∈ range j
    · obtain ⟨x, hx⟩ := hp
      have hJ : IsOpenEmbedding (Prod.map id j : I × S → I × X) := IsOpenEmbedding.id.prodMap hj
      rw [show p = Prod.map id j (p.1, x) from Prod.ext rfl hx.symm, ← hJ.continuousAt_iff,
        show (fun p : I × X => h p.1 p.2) ∘ Prod.map id j = fun p : I × S => j (T p.1 p.2) from
          funext fun q => hin q.1 q.2]
      exact (hj.continuous.comp hT).continuousAt
    · exact continuousAt_snd.congr (eventually_of_mem
        ((hjK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds fun h' =>
          hp (image_subset_range j K h')) fun q hq => (hout q.1 q.2 hq).symm)
  have hb : ∀ s, Bijective (h s) := fun s => by
    refine ⟨fun y y' he => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ range j <;> by_cases hy' : y' ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨x', rfl⟩ := hy'
        rw [hin, hin] at he
        exact congrArg j ((hTb s).1 (hj.injective he))
      · obtain ⟨x, rfl⟩ := hy
        rw [hin, hout s y' fun h' => hy' (image_subset_range j K h')] at he
        exact absurd ⟨_, he⟩ hy'
      · obtain ⟨x', rfl⟩ := hy'
        rw [hin, hout s y fun h' => hy (image_subset_range j K h')] at he
        exact absurd ⟨_, he.symm⟩ hy
      · rwa [hout s y fun h' => hy (image_subset_range j K h'),
          hout s y' fun h' => hy' (image_subset_range j K h')] at he
    · by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨z, hz⟩ := (hTb s).2 x
        exact ⟨j z, (hin s z).trans (congrArg j hz)⟩
      · exact ⟨y, hout s y fun h' => hy (image_subset_range j K h')⟩
  have hh : ∀ s, IsHomeomorph (h s) := fun s => isHomeomorph_of_eq_self_off_compact
    (hcont.comp (continuous_const.prodMk continuous_id)) (hb s) hjK (hout s)
  exact ⟨fun s => (hh s).homeomorph (h s), hcont, hin, hout⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [LocallyCompactSpace S] [TopologicalSpace S'] [ChartedSpace H S']

/-- A homeomorphism of surfaces that is a local diffeomorphism on a closed set is made one on a
compact set as well, by a motion with compact support. -/
theorem exists_compact_motion_localDiffeomorphAt (b : S ≃ₜ S') {K C : Set S}
    (hK : IsClosed K) (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt J J ∞ b x) (hC : IsCompact C)
    (hchart : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source ∧
      IsCompact (closure c.source))
    (hchart' : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, b x ∈ c.source) :
    ∃ (T : I → S → S) (Q : Set S), IsCompact Q ∧ Continuous (fun p : I × S => T p.1 p.2) ∧
      (∀ s, Bijective (T s)) ∧ (∀ x, T 0 x = x) ∧ (∀ s, ∀ x ∉ Q, T s x = x) ∧
      ∀ x ∈ K ∪ C, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x := by
  classical
  choose c hc hcc using fun x : C => hchart x x.2
  choose c' hc' using fun x : C => hchart' x x.2
  have hD : ∀ x : C, ∃ D, IsCompact D ∧ D ∈ 𝓝 (x : S) ∧
      D ⊆ (c x).source ∩ b ⁻¹' (c' x).source := fun x => by
    obtain ⟨D, hD, hDs, hDc⟩ := local_compact_nhds
      (((c x).open_source.inter ((c' x).open_source.preimage b.continuous)).mem_nhds
        ⟨hc x, hc' x⟩)
    exact ⟨D, hDc, hD, hDs⟩
  choose D hDc hDn hDs using hD
  have hC' : ∀ x : C, ∃ C', IsCompact C' ∧ C' ∈ 𝓝 (x : S) ∧ C' ⊆ interior (D x) := fun x => by
    obtain ⟨C', hC', hCs, hCc⟩ := local_compact_nhds (interior_mem_nhds.2 (hDn x))
    exact ⟨C', hCc, hC', hCs⟩
  choose C' hCc hCn hCD using hC'
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => interior (C' x))
    (fun _ => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hCn ⟨x, hx⟩)⟩
  set Q := ⋃ i ∈ t, closure (c i).source
  have hQ : IsCompact Q := t.isCompact_biUnion fun i _ => hcc i
  suffices h : ∀ s : Finset C, s ⊆ t → ∃ T : I → S → S,
      Continuous (fun p : I × S => T p.1 p.2) ∧ (∀ r, Bijective (T r)) ∧ (∀ x, T 0 x = x) ∧
      (∀ r, ∀ x ∉ Q, T r x = x) ∧ (∀ i ∈ t, ∀ x ∈ D i, b (T 1 x) ∈ (c' i).source) ∧
      ∀ x ∈ K ∪ ⋃ i ∈ s, C' i, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x by
    obtain ⟨T, hT, hTb, hT0, hTQ, -, hTd⟩ := h t subset_rfl
    exact ⟨T, Q, hQ, hT, hTb, hT0, hTQ, fun x hx => hTd x
      (union_subset_union_right K (ht.trans (iUnion₂_mono fun _ _ => interior_subset)) hx)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun _ x => x, continuous_snd, fun _ => bijective_id, fun _ => rfl,
      fun _ _ _ => rfl, fun i _ x hx => (hDs i hx).2, fun x hx => hKreg x (by simpa using hx)⟩
  | insert a s _ ih =>
    intro hs
    obtain ⟨T, hT, hTb, hT0, hTQ, hTU, hTd⟩ := ih ((Finset.subset_insert a s).trans hs)
    let b₁ : S ≃ₜ S' := (IsHomeomorph.homeomorph _ (isHomeomorph_of_eq_self_off_compact
      (hT.comp (continuous_const.prodMk continuous_id)) (hTb 1) hQ (hTQ 1))).trans b
    obtain ⟨T', hT', hT'b, hT'0, hT'U', hT'U, hT'd⟩ := Port.exists_smoothing_step t hDc
      (fun i => (c' i).open_source) b₁
      (fun i hi => image_subset_iff.2 fun x hx => hTU i hi x hx)
      (K := K ∪ ⋃ i ∈ s, C' i) (hK.union (s.isCompact_biUnion fun i _ => hCc i).isClosed) hTd
      (c a) (c' a) (hDc a) (fun x hx => (hDs a hx).1)
      (image_subset_iff.2 fun x hx => hTU a (hs (Finset.mem_insert_self a s)) x hx) (hCc a) (hCD a)
    refine ⟨fun r x => T r (T' r x), hT.comp (continuous_fst.prodMk hT'),
      fun r => (hTb r).comp (hT'b r), fun x => by simp only [hT'0, hT0], fun r x hx => ?_, hT'U,
      fun x hx => hT'd x
        (by rwa [Finset.set_biUnion_insert, union_comm (C' a), ← union_assoc] at hx)⟩
    have hxa : x ∉ (c a).source := fun h =>
      hx (mem_iUnion₂.2 ⟨a, hs (Finset.mem_insert_self a s), subset_closure h⟩)
    simp only [hT'U' r x hxa, hTQ r x hx]

end BorderedFloer
