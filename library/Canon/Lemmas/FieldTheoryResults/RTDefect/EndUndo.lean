/-
Undoing the collapse of the rooms away from the ends.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndCollapse

/-!
# Undoing the collapse away from the ends

A compact set inside a bordism keeps a positive distance to the two ends along the collars.  So
there is a homeomorphism of the bordism that is the identity near the ends and agrees with the
collapse of the rooms over the set: read through it, the squeezed copy of the set is the set.

## Main results

* `FieldTheoryResults.RTDefect.exists_homeomorph_endCollapse`
-/

open Set Filter Topology Function Manifold BordismPresentation BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A profile that is the identity near zero and far out and is the collapse beyond the depth
`δ`. -/
private theorem exists_undoProfile {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMonoOn ψ (Ici 0) ∧ (∀ t ≤ δ / 4, 0 ≤ t → ψ t = t) ∧
      (∀ t, 2 ≤ t → ψ t = t) ∧
      ∀ t, 0 ≤ t → (δ < ψ t ∨ δ < collapseProfile t) → ψ t = collapseProfile t := by
  set h : ℝ → ℝ := fun t => min t (δ / 4 + δ / 4 * (t - δ / 4)) with hh
  have hmono : StrictMono h := fun s t hst =>
    lt_min ((min_le_left _ _).trans_lt hst) ((min_le_right _ _).trans_lt (by gcongr))
  have hc : Continuous collapseProfile := by unfold collapseProfile; fun_prop
  refine ⟨fun t => max (collapseProfile t) (h t), hc.max (by fun_prop), fun s hs t ht hst => ?_,
    fun t ht ht0 => ?_, fun t ht => ?_, fun t ht hor => max_eq_left ?_⟩
  · have hs0 : (0 : ℝ) ≤ s := hs
    refine max_lt ?_ (lt_max_of_lt_right (hmono hst))
    by_cases h1 : s ≤ 1
    · rw [collapseProfile_of_le h1]
      refine lt_max_of_lt_right (lt_min (hs0.trans_lt hst) ?_)
      nlinarith
    · refine lt_max_of_lt_left ?_
      rcases le_total 2 t with ht2 | ht2
      · rw [collapseProfile_of_ge ht2]
        exact max_lt (by linarith) ((min_le_right _ _).trans_lt hst)
      · unfold collapseProfile
        rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        linarith
  · show max (collapseProfile t) (h t) = t
    rw [collapseProfile_of_le (by linarith)]
    have : h t = t := min_eq_left (by nlinarith)
    rw [this, max_eq_right ht0]
  · show max (collapseProfile t) (h t) = t
    rw [collapseProfile_of_ge ht, max_eq_left (min_le_left _ _)]
  · rcases le_total 2 t with ht2 | ht2
    · rw [collapseProfile_of_ge ht2]
      exact min_le_left _ _
    · have hhd : h t ≤ 3 * δ / 4 := (min_le_right _ _).trans (by nlinarith)
      rcases hor with hor | hor
      · exact hhd.trans ((le_of_lt (by linarith : 3 * δ / 4 < δ)).trans
          ((lt_max_iff.1 hor).resolve_right (by linarith)).le)
      · linarith

section Collar

variable {N X : Type*} [TopologicalSpace N] [TopologicalSpace X] [T2Space X] [CompactSpace N]
  {c : EuclideanHalfSpace 1 × N → X}

omit [CompactSpace N] [T2Space X] in
/-- A compact set off an end lies deeper than some depth in its collar. -/
private theorem exists_depth [CompactSpace N] (hc : Continuous c) {K : Set X} (hK : IsClosed K)
    (hoff : ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 = 0 → c q ∉ K) :
    ∃ δ > (0 : ℝ), ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 ≤ δ → c q ∉ K := by
  set A := ({p : EuclideanHalfSpace 1 | halfLineCoord p ≤ 1} ×ˢ (univ : Set N)) ∩ c ⁻¹' K
  have hA : IsCompact A :=
    ((isCompact_halfLineCoord_le 1).prod isCompact_univ).inter_right (hK.preimage hc)
  rcases A.eq_empty_or_nonempty with hA0 | hne
  · exact ⟨1, one_pos, fun q hq hqK => (eq_empty_iff_forall_notMem.1 hA0) q ⟨⟨hq, mem_univ _⟩, hqK⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hA.exists_isMinOn hne
    (continuous_halfLineCoord.comp continuous_fst).continuousOn
  have hpos : 0 < halfLineCoord q₀.1 :=
    (halfLineCoord_nonneg _).lt_of_ne' fun h => hoff q₀ h hq₀.2
  refine ⟨halfLineCoord q₀.1 / 2, half_pos hpos, fun q hq hqK => ?_⟩
  have h1 : halfLineCoord q₀.1 ≤ 1 := hq₀.1.1
  have : halfLineCoord q₀.1 ≤ halfLineCoord q.1 :=
    hmin ⟨⟨show halfLineCoord q.1 ≤ 1 by linarith, mem_univ _⟩, hqK⟩
  linarith

/-- A twist by a strictly increasing profile that is the identity near zero and far out is a
continuous bijection. -/
private theorem bijective_collarTwist_profile (hc : IsOpenEmbedding c) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hmono : StrictMonoOn ψ (Ici 0)) (h0 : ψ 0 = 0)
    (hfar : ∀ t, 2 ≤ t → ψ t = t) :
    Bijective (collarTwist c ψ) ∧ Continuous (collarTwist c ψ) := by
  have hnn : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht =>
    h0 ▸ hmono.monotoneOn self_mem_Ici ht ht
  have hsurj : ∀ s, ψ 0 ≤ s → ∃ t, 0 ≤ t ∧ ψ t = s := fun s hs => by
    rw [h0] at hs
    have hM : ψ (max s 2) = max s 2 := hfar _ (le_max_right _ _)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (hs.trans (le_max_left s 2)) hψ.continuousOn
      (show s ∈ Icc (ψ 0) (ψ (max s 2)) by rw [h0, hM]; exact ⟨hs, le_max_left _ _⟩)
    exact ⟨t, ht.1, hts⟩
  refine ⟨⟨injective_collarTwist hc.injective hnn hmono.injOn, range_eq_univ.1 ?_⟩, ?_⟩
  · rw [range_collarTwist hc.injective h0.ge (fun t ht => h0.trans_le (hnn t ht)) hsurj, h0,
      compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
    exact fun q hq => (halfLineCoord_nonneg q.1).not_gt hq
  · have h : Continuous (uncurry fun (_ : Unit) (t : ℝ) => ψ t) := hψ.comp continuous_snd
    exact (continuous_collarTwist_family hc h (R := 2) fun _ _ ht => hfar _ ht).comp
      ((continuous_const (y := ())).prodMk continuous_id)

end Collar

variable {m : ℕ} {P Q : ClosedOrientedManifold m}

/-- **The collapse undone.**  For a closed set `K` inside a bordism a homeomorphism is the
identity near the ends, agrees with the collapse near the preimage of `K` and near its own
preimage of `K`, and preserves orientation at an interior point of every component. -/
theorem exists_homeomorph_endCollapse (V : BordismB P Q) {K : Set V.carrier} (hK : IsClosed K)
    (hint : K ⊆ (𝓡∂ (m + 1)).interior V.carrier) :
    ∃ g : V.carrier ≃ₜ V.carrier, (∀ y, g (V.inEnd y) = V.inEnd y) ∧
      (∀ y, g (V.outEnd y) = V.outEnd y) ∧
      (∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (m + 1)).IsInteriorPoint y ∧
        MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) g y ∧
          V.orientation.PreservesAt V.orientation g y) ∧
      (∀ x, g x ∈ K → endCollapse V x ∈ K) ∧
      ∀ x, endCollapse V x ∈ K → ∀ᶠ y in 𝓝 x, g y = endCollapse V y := by
  have hb : ∀ z ∈ K, z ∉ (𝓡∂ (m + 1)).boundary V.carrier := fun z hz =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (hint hz)
  obtain ⟨δ₁, hδ₁, hin⟩ := exists_depth V.continuous_inCollar hK fun q hq hqK =>
    hb _ hqK (V.boundary_eq ▸ Or.inl ⟨q, hq, rfl⟩)
  obtain ⟨δ₂, hδ₂, hout⟩ := exists_depth V.continuous_outCollar hK fun q hq hqK =>
    hb _ hqK (V.boundary_eq ▸ Or.inr ⟨q, hq, rfl⟩)
  set δ := min 1 (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ₁ hδ₂)
  obtain ⟨ψ, hψ, hmono, hnear, hfar, hagree⟩ := exists_undoProfile hδ (min_le_left _ _)
  have h0 : ψ 0 = 0 := hnear 0 (by linarith) le_rfl
  obtain ⟨hbi, hci⟩ := bijective_collarTwist_profile V.isOpenEmbedding_inCollar hψ hmono h0 hfar
  obtain ⟨hbo, hco⟩ := bijective_collarTwist_profile V.isOpenEmbedding_outCollar hψ hmono h0 hfar
  set T := collarTwist V.inCollar ψ ∘ collarTwist V.outCollar ψ with hT
  let g : V.carrier ≃ₜ V.carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective T (hbi.comp hbo)) (hci.comp hco)
  have hgi : ∀ q, g (V.inCollar q) = V.inCollar (halfLineMap ψ q.1, q.2) := fun q => by
    show T _ = _
    rw [hT, comp_apply, collarTwist_outCollar_inCollar, collarTwist_apply V.injective_inCollar]
  have hgo : ∀ q, g (V.outCollar q) = V.outCollar (halfLineMap ψ q.1, q.2) := fun q => by
    show T _ = _
    rw [hT, comp_apply, collarTwist_apply V.injective_outCollar, collarTwist_inCollar_outCollar]
  have hgid : ∀ x, x ∉ range V.inCollar → x ∉ range V.outCollar →
      g x = x ∧ endCollapse V x = x := fun x hi ho => by
    refine ⟨?_, ?_⟩
    · show T x = x
      rw [hT, comp_apply, collarTwist_of_notMem_range ho, collarTwist_of_notMem_range hi]
    · rw [endCollapse, collarTwist_of_notMem_range ho, collarTwist_of_notMem_range hi]
  -- beyond the depth the two maps agree
  set O := (V.inCollar '' {q | halfLineCoord q.1 ≤ δ} ∪
    V.outCollar '' {q | halfLineCoord q.1 ≤ δ})ᶜ
  have hO : IsOpen O := ((isClosed_image_halfLineCoord_le V.continuous_inCollar δ).union
    (isClosed_image_halfLineCoord_le V.continuous_outCollar δ)).isOpen_compl
  have hKO : K ⊆ O := fun z hz => by
    rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hin q (hq.trans ((min_le_right _ _).trans (min_le_left _ _))) hz
    · exact hout q (hq.trans ((min_le_right _ _).trans (min_le_right _ _))) hz
  have key : ∀ x, g x ∈ O ∨ endCollapse V x ∈ O → g x = endCollapse V x := by
    intro x hx
    have hval : ∀ φ : ℝ → ℝ, ∀ t : EuclideanHalfSpace 1, 0 ≤ φ (halfLineCoord t) →
        halfLineCoord (halfLineMap φ t) = φ (halfLineCoord t) := fun φ t h => halfLineCoord_map h
    have hψ0 : ∀ t : EuclideanHalfSpace 1, 0 ≤ ψ (halfLineCoord t) := fun t =>
      h0 ▸ hmono.monotoneOn self_mem_Ici (halfLineCoord_nonneg t) (halfLineCoord_nonneg t)
    have hcp0 : ∀ t : EuclideanHalfSpace 1, 0 ≤ collapseProfile (halfLineCoord t) :=
      fun t => le_max_left _ _
    by_cases hi : x ∈ range V.inCollar
    · obtain ⟨q, rfl⟩ := hi
      have hec : endCollapse V (V.inCollar q) =
          V.inCollar (halfLineMap collapseProfile q.1, q.2) := by
        rw [endCollapse, collarTwist_outCollar_inCollar, collarTwist_apply V.injective_inCollar]
      rw [hgi, hec] at hx ⊢
      rw [halfLineMap_congr (hagree _ (halfLineCoord_nonneg q.1) (hx.imp (fun h => ?_) fun h => ?_))]
      · exact not_le.1 fun hle => h (Or.inl ⟨_, (hval ψ q.1 (hψ0 _)).trans_le hle, rfl⟩)
      · exact not_le.1 fun hle => h (Or.inl ⟨_, (hval _ q.1 (hcp0 _)).trans_le hle, rfl⟩)
    by_cases ho : x ∈ range V.outCollar
    · obtain ⟨q, rfl⟩ := ho
      have hec : endCollapse V (V.outCollar q) =
          V.outCollar (halfLineMap collapseProfile q.1, q.2) := by
        rw [endCollapse, collarTwist_apply V.injective_outCollar, collarTwist_inCollar_outCollar]
      rw [hgo, hec] at hx ⊢
      rw [halfLineMap_congr (hagree _ (halfLineCoord_nonneg q.1) (hx.imp (fun h => ?_) fun h => ?_))]
      · exact not_le.1 fun hle => h (Or.inr ⟨_, (hval ψ q.1 (hψ0 _)).trans_le hle, rfl⟩)
      · exact not_le.1 fun hle => h (Or.inr ⟨_, (hval _ q.1 (hcp0 _)).trans_le hle, rfl⟩)
    obtain ⟨h1, h2⟩ := hgid x hi ho
    rw [h1, h2]
  refine ⟨g, fun y => ?_, fun y => ?_, fun x => ?_, fun x hx => key x (Or.inl (hKO hx)) ▸ hx,
    fun x hx => ?_⟩
  · show g (V.inCollar (halfLineMk 0, y)) = _
    rw [hgi, halfLineMap_eq_self (by rw [halfLineCoord_mk_of_nonneg le_rfl, h0])]
    rfl
  · show g (V.outCollar (halfLineMk 0, y)) = _
    rw [hgo, halfLineMap_eq_self (by rw [halfLineCoord_mk_of_nonneg le_rfl, h0])]
    rfl
  · have hid : ∀ y, g =ᶠ[𝓝 y] id → MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) g y ∧
        V.orientation.PreservesAt V.orientation g y := fun y h =>
      ⟨mdifferentiableAt_id.congr_of_eventuallyEq h,
        (V.orientation.preservesAt_id y).congr_of_eventuallyEq h.symm⟩
    have hhalf : ∀ {N : Type} [TopologicalSpace N] {c : EuclideanHalfSpace 1 × N → V.carrier},
        IsOpenEmbedding c → (∀ q, g (c q) = c (halfLineMap ψ q.1, q.2)) → ∀ p : N,
        g =ᶠ[𝓝 (c (halfLineMk (δ / 8), p))] id := by
      intro N _ c hc hgc p
      have ho : IsOpen {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 < δ / 4} :=
        isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      filter_upwards [(hc.isOpenMap _ ho).mem_nhds (mem_image_of_mem c
        (show (halfLineMk (δ / 8), p) ∈ _ from
          (halfLineCoord_mk_of_nonneg (by linarith)).trans_lt (by linarith)))]
      rintro _ ⟨q, hq, rfl⟩
      rw [hgc, halfLineMap_eq_self (hnear _ (le_of_lt hq) (halfLineCoord_nonneg _))]
      rfl
    have hpos : 0 < halfLineCoord (halfLineMk (δ / 8)) := by
      rw [halfLineCoord_mk_of_nonneg (by linarith)]; linarith
    have hcomp : ∀ {N : Type} [TopologicalSpace N] {c : EuclideanHalfSpace 1 × N → V.carrier},
        Continuous c → ∀ q, c q ∈ connectedComponent x →
          c (halfLineMk (δ / 8), q.2) ∈ connectedComponent x := by
      intro N _ c hc q hq
      have hpre : IsPreconnected ((fun t => c (t, q.2)) ''
          {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t}) :=
        (isPreconnected_setOf_lt_halfLineCoord (-1)).image _
          (hc.comp (Continuous.prodMk_left q.2)).continuousOn
      have hmem : ∀ t : EuclideanHalfSpace 1, t ∈ {t | -1 < halfLineCoord t} := fun t =>
        lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (halfLineCoord_nonneg t)
      rw [connectedComponent_eq hq]
      exact hpre.subset_connectedComponent ⟨q.1, hmem _, rfl⟩ ⟨_, hmem _, rfl⟩
    have hintc : ∀ y : V.carrier, y ∉ (𝓡∂ (m + 1)).boundary V.carrier →
        (𝓡∂ (m + 1)).IsInteriorPoint y := fun y hy =>
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).2 hy
    by_cases hmi : ∃ q, V.inCollar q ∈ connectedComponent x
    · obtain ⟨q, hq⟩ := hmi
      refine ⟨_, hcomp V.continuous_inCollar q hq, ?_,
        hid _ (hhalf V.isOpenEmbedding_inCollar hgi q.2)⟩
      exact V.isInteriorPoint_inCollar_halfLineMk (by linarith) q.2
    by_cases hmo : ∃ q, V.outCollar q ∈ connectedComponent x
    · obtain ⟨q, hq⟩ := hmo
      refine ⟨_, hcomp V.continuous_outCollar q hq, hintc _ fun hbd => ?_,
        hid _ (hhalf V.isOpenEmbedding_outCollar hgo q.2)⟩
      rcases V.boundary_eq.subset hbd with hb' | ⟨p, hp, hpq⟩
      · exact V.outCollar_notMem_image_inCollar _ _ hb'
      · rw [V.injective_outCollar hpq] at hp
        exact hpos.ne' hp
    refine ⟨x, mem_connectedComponent, hintc x fun hbd => ?_, hid x ?_⟩
    · rcases V.boundary_eq.subset hbd with ⟨q, -, hq⟩ | ⟨q, -, hq⟩
      · exact hmi ⟨q, hq ▸ mem_connectedComponent⟩
      · exact hmo ⟨q, hq ▸ mem_connectedComponent⟩
    · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) V.carrier
      filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy
      exact (hgid y (fun ⟨q, hq⟩ => hmi ⟨q, hq ▸ hy⟩) fun ⟨q, hq⟩ => hmo ⟨q, hq ▸ hy⟩).1
  · filter_upwards [(continuous_endCollapse V).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (hKO hx))] with y hy using key y (Or.inr hy)

end FieldTheoryResults.RTDefect

end
