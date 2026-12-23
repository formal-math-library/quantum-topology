/-
Births relative to the boundary give moves with compact support and at most one bend.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BirthPaths
import Canon.Bridge.Proofs.Sutured.Moves.RelativeCutSlide
import Canon.Bridge.Proofs.Sutured.Moves.RelativeIndependence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthInsertion
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthShrink
import Canon.Lemmas.Manifold.EmbeddedPushforward

/-!
# Births relative to the boundary

Across a birth of a family of heights with one germ at the boundary the splitting sets are joined
by moves with compact support and at most one bend: two members on the two sides are joined by
paths of relative heights to two which differ by an inserted birth in a compact part of the model,
and such a birth, shrunk to a point crossed by the cut, either leaves the cut or bends it.

## Main results

* `Sutured.Moves.eqvGen_of_isBirth`: an inserted birth.
* `Sutured.Moves.exists_eqvGen_of_isBirthPoint`: a birth of a family.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon Canon.BirthModel Canon.IsFlowCut EndFlow

universe u

/-- The field of a splitting can be replaced outside a compact set by any field which is as good
there. -/
theorem exists_isSplitting_of_eventually {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [T2Space P]
    [LocallyCompactSpace P] [SigmaCompactSpace P] {f h : P → ℝ}
    {X Y : P → EuclideanSpace ℝ (Fin 3)} (hs : IsSplitting f Y h)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) P))
    {C : Set P} (hC : IsCompact C) (hzero : ∀ x ∉ C, IsCriticalPoint (𝓡 3) f x → X x = 0)
    (hpos : ∀ x ∉ C, ¬IsCriticalPoint (𝓡 3) f x → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x))
    (hcut : ∀ x ∉ C, h x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h x (X x)) :
    ∃ Z, IsSplitting f Z h ∧ ∀ᶠ x in cocompact P, Z x = X x := by
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  obtain ⟨b, hb1, hb0, hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hC.isClosed hCK
  have hone : ∀ x ∈ C, b x = 1 := fun x hx => hb1.self_of_nhdsSet x hx
  set Z : P → EuclideanSpace ℝ (Fin 3) := fun x => (1 - b x) • X x + b x • Y x
  have hcomb : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (x : P), 0 < L (Y x) →
      (x ∉ C → 0 < L (X x)) → 0 < L (Z x) := fun L x hy hx => by
    simp only [Z, map_add, map_smul]
    by_cases hxC : x ∈ C
    · simpa [hone x hxC] using hy
    · exact convex_Ioi (0 : ℝ) (hx hxC) hy (sub_nonneg.2 (hb x).2) (hb x).1 (sub_add_cancel 1 _)
  refine ⟨Z, ⟨⟨((contMDiff_const (c := (1 : ℝ))).sub b.contMDiff).smul_section hX |>.add_section
      (b.contMDiff.smul_section hs.pseudoGradient.contMDiff_field), fun p hp => ?_,
      fun x hx => hcomb _ x (hs.pseudoGradient.pos x hx) fun hxC => hpos x hxC hx⟩,
    ⟨hs.cut.contMDiff, fun x hx => hcomb _ x (hs.cut.pos x hx) fun hxC => hcut x hxC hx⟩,
    hs.neg_iff⟩, mem_cocompact.2 ⟨K, hK, fun x hx => by simp [Z, hb0 x hx]⟩⟩
  by_cases hpC : p ∈ C
  · simp [Z, hone p hpC, hs.pseudoGradient.eq_zero p hp]
  · simp [Z, hzero p hpC hp, hs.pseudoGradient.eq_zero p hp]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ : M → EuclideanSpace ℝ (Fin 3)} {g f f' : M → ℝ}

omit [CompactSpace M] [T2Space M] [T2Space P] [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
/-- Two functions equal to the given height near the boundary and equal on the model are equal. -/
theorem eq_of_comp_eq (hι : IsInteriorModel (n := 3) ι) (hf : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g)
    (hf' : f' =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g) (h : f ∘ ι = f' ∘ ι) : f = f' := by
  funext q
  by_cases hq : q ∈ range ι
  · obtain ⟨y, rfl⟩ := hq
    exact congrFun h y
  · have hqb : q ∈ (𝓡∂ 3).boundary M := by
      rwa [← ModelWithCorners.compl_interior, mem_compl_iff, ← hι.range_eq]
    rw [hf.self_of_nhdsSet hqb, hf'.self_of_nhdsSet hqb]

omit [T2Space P] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
/-- A smooth path on the model which outside a compact set is a family with one germ at the
boundary, at smooth times, is one of functions on the manifold with this germ. -/
theorem exists_rel_lift (hι : IsInteriorModel (n := 3) ι) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) {O : Set M}
    (hO : IsOpen O) (hbO : (𝓡∂ 3).boundary M ⊆ O) (hFO : ∀ t, EqOn (F t) g O) {T : ℝ → ℝ}
    (hT : ContDiff ℝ ∞ T) {Q : ℝ → P → ℝ}
    (hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry Q)) {K : Set P} (hK : IsCompact K)
    (hQK : ∀ m, ∀ y ∉ K, Q m y = F (T m) (ι y)) :
    ∃ G : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => G q.1 q.2) ∧
      (∀ m, G m ∘ ι = Q m) ∧
      ∃ O' : Set M, IsOpen O' ∧ (𝓡∂ 3).boundary M ⊆ O' ∧ ∀ m, EqOn (G m) g O' := by
  have hinj := hι.isOpenEmbedding.injective
  set D : ℝ → P → ℝ := fun m y => Q m y - F (T m) (ι y)
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × P => D q.1 q.2 :=
    hQ.sub (hF.comp ((hT.contMDiff.comp contMDiff_fst).prodMk
      (hι.contMDiff.comp contMDiff_snd)))
  have hD0 : ∀ m, ∀ y ∉ K, D m y = 0 := fun m y hy => sub_eq_zero.2 (hQK m y hy)
  have hW : IsOpen (ι '' K)ᶜ := (hK.image hι.contMDiff.continuous).isClosed.isOpen_compl
  have hout : ∀ m, ∀ q ∉ ι '' K, extend ι (D m) 0 q = 0 := fun m q hq => by
    by_cases h : q ∈ range ι
    · obtain ⟨y, rfl⟩ := h
      rw [hinj.extend_apply]
      exact hD0 m y fun hy => hq (mem_image_of_mem ι hy)
    · exact extend_apply' _ _ _ h
  refine ⟨fun m q => F (T m) q + extend ι (D m) 0 q,
    (hF.comp ((hT.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add ?_,
    fun m => funext fun y => by simp [D, hinj.extend_apply],
    O ∩ (ι '' K)ᶜ, hO.inter hW, fun q hq => ⟨hbO hq, ?_⟩,
    fun m q hq => by simp [hout m q hq.2, hFO _ hq.1]⟩
  · rintro ⟨m, q⟩
    by_cases hq : q ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hq
      have hl := hι.isLocalDiffeomorph y
      refine ((hD _).comp (m, ι y) (contMDiffAt_fst.prodMk
        (hl.localInverse_contMDiffAt.comp (m, ι y) contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)] with w hw
      conv_lhs => rw [← hl.localInverse_right_inv hw]
      exact hinj.extend_apply _ _ _
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (mem_of_superset ((hW.preimage continuous_snd).mem_nhds hq) fun w hw => hout w.1 w.2 hw)
  · rintro ⟨y, -, rfl⟩
    rw [← ModelWithCorners.compl_interior] at hq
    exact hq (hι.mem_interior y)

/-- A path on the model between two relative heights, which outside a compact set is a family with
one germ at the boundary and stays between the ends, moves their splitting sets with compact
support. -/
theorem isCompactlyMovable_of_path (hB : IsBoundaryPair ι v₀ g) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) {O : Set M}
    (hO : IsOpen O) (hbO : (𝓡∂ 3).boundary M ⊆ O) (hFO : ∀ t, EqOn (F t) g O) {T : ℝ → ℝ}
    (hT : ContDiff ℝ ∞ T) {Q : ℝ → P → ℝ}
    (hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry Q)) {K : Set P} (hK : IsCompact K)
    (hQK : ∀ m, ∀ y ∉ K, Q m y = F (T m) (ι y))
    (hm : ∀ m ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 3) (Q m))
    (hlt : ∀ m ∈ Icc (0 : ℝ) 1, ∀ y, |Q m y| < 1) :
    ∃ G : ℝ → M → ℝ, (∀ m, G m ∘ ι = Q m) ∧
      (∀ m ∈ Icc (0 : ℝ) 1, IsRelFunction ι g (G m)) ∧
      ∀ U V, IsRelSplittingSet ι v₀ g (G 0) U → IsRelSplittingSet ι v₀ g (G 1) V →
        IsCompactlyMovable U V := by
  obtain ⟨G, hG, hGQ, O', hO', hbO', hGO⟩ :=
    exists_rel_lift hB.isInteriorModel hF hO hbO hFO hT hQ hK hQK
  have hrel : ∀ m ∈ Icc (0 : ℝ) 1, IsRelFunction ι g (G m) := fun m hm' =>
    ⟨hG.comp ((contMDiff_const (c := m)).prodMk contMDiff_id),
      eventually_of_mem (hO'.mem_nhdsSet.2 hbO') fun q hq => hGO m hq,
      fun y => (congrArg (|·|) (congrFun (hGQ m) y)).trans_lt (hlt m hm' y),
      (hGQ m).symm ▸ hm m hm'⟩
  exact ⟨G, hGQ, hrel, fun U V hU hV => isCompactlyMovable_of_isRelSplittingSet_path hB hG hO'
    hbO' hGO isPreconnected_Icc hrel (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    hU hV⟩

/-- **An inserted birth is moves and at most one bend.** Two relative heights differing by a
birth inserted in a compact part of the model have splitting sets joined by moves with compact
support and bends. -/
theorem eqvGen_of_isBirth (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f)
    (hf' : IsRelFunction ι g f') {s s' a c : ℝ} {ψ : OpenPartialHomeomorph P Space}
    (hb : IsBirth (f ∘ ι) (f' ∘ ι) s s' a c ψ) {C : Set P} (hC : IsCompact C)
    (hψC : ψ.source ⊆ C) (hroom : ∀ x ∈ C, |f (ι x)| + 92 * a < 1) :
    ∃ U W, IsRelSplittingSet ι v₀ g f U ∧ IsRelSplittingSet ι v₀ g f' W ∧
      Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ Bridge.Stable.IsBend A B) U W := by
  have hι := hB.isInteriorModel
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hι
  obtain ⟨W, hW⟩ := hf'.exists_isRelSplittingSet hB
  obtain ⟨-, v₁, h, hv₁, hs₁, hend, -⟩ := hf.exists_isRelSplittingSet hB
  obtain ⟨v, Θ, φ, hv, hs, hF, hdense⟩ := exists_dense_crossed hB hf hv₁ hs₁ hend
  set X := pullField ι v
  set G := f ∘ ι with hGdef
  have hG : IsMorseFunction (𝓡 3) G := hf.isMorse
  have h0t : (0 : Space) ∈ ψ.target := hb.closedBall_subset (mem_closedBall_self (by norm_num))
  have hO : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 1) := ψ.isOpen_inter_preimage isOpen_ball
  obtain ⟨p, hp, hpO⟩ := hdense.exists_mem_open hO
    ⟨ψ.symm 0, ψ.map_target h0t, by simp [ψ.right_inv h0t]⟩
  obtain ⟨h', hh', hq', hev', heq⟩ := exists_cut_eq_sub_nhds hs.pseudoGradient hG.1
    (hf.finite_critical hB) hF.isFlowOf hs.cut hp
  have hs' : IsSplitting G X h' := ⟨hs.pseudoGradient, hh', fun q hq => by
    rw [hq' q (hs.pseudoGradient.eq_zero q hq)]; exact hs.neg_iff q hq⟩
  have hend' : HasStandardEnd ι g h' :=
    (hend.and hev').mono fun y hy => by rw [hy.2]; exact hy.1
  have hmove := hv.isCompactlyMovable hB hf hs hend hs' hend'
  refine ⟨{y | h y < 0}, W, ⟨v, h, hv, hs, hend, rfl⟩, hW,
    .trans _ _ _ (.rel _ _ (.inl hmove)) ?_⟩
  -- the birth is shrunk to a point, keeping the function outside the chart
  have hshrink : ∀ q ∈ ψ.source ∩ ψ ⁻¹' ball 0 1, ∀ N ∈ 𝓝 q, ∃ (a' c' : ℝ)
      (ψ' : OpenPartialHomeomorph P Space) (f'' : M → ℝ), IsBirth G (f'' ∘ ι) s s' a' c' ψ' ∧
      IsRelFunction ι g f'' ∧ ψ'.source ⊆ C ∩ N ∧ ψ'.symm 0 = q ∧ (0 : Space) ∈ ψ'.target ∧
      ∀ U, IsRelSplittingSet ι v₀ g f'' U → IsCompactlyMovable U W := by
    rintro q ⟨hq, hqb⟩ N hN
    obtain ⟨Q, ψ', a', c', hQ, hQm, hoff, hsmall, hQ0, hb', hsub, hctr, h0⟩ :=
      HandleCalculus.exists_shrink_path hb hG hq (mem_ball_zero_iff.1 hqb) hN
    obtain ⟨O, hO', hbO, hfO⟩ : ∃ O : Set M, IsOpen O ∧ (𝓡∂ 3).boundary M ⊆ O ∧ EqOn f g O := by
      obtain ⟨O, hO', hbO, hfO⟩ := mem_nhdsSet_iff_exists.1 hf.eventuallyEq
      exact ⟨O, hO', hbO, fun x hx => hfO hx⟩
    obtain ⟨L, hLQ, hL, hLmove⟩ := isCompactlyMovable_of_path hB (F := fun _ => f)
      (hf.contMDiff.comp contMDiff_snd) hO' hbO (fun _ => hfO) (T := fun _ => 0)
      contDiff_const hQ hC (fun m y hy => (hoff m y fun h => hy (hψC h)).eq_of_nhds)
      (fun m _ => hQm m) fun m _ y => by
        by_cases hy : y ∈ C
        · have e : |G y| + 92 * a < 1 := hroom y hy
          linarith [hsmall m y, abs_sub_abs_le_abs_sub (Q m y) (G y)]
        · rw [(hoff m y fun h => hy (hψC h)).eq_of_nhds]
          exact hf.abs_lt y
    have hL0 : L 0 = f' := eq_of_comp_eq hι (hL 0 (left_mem_Icc.2 zero_le_one)).eventuallyEq
      hf'.eventuallyEq ((hLQ 0).trans hQ0)
    refine ⟨a', c', ψ', L 1, by rw [hLQ 1]; exact hb', hL 1 (right_mem_Icc.2 zero_le_one),
      fun x hx => ⟨hψC (hsub hx).1, (hsub hx).2⟩, hctr, h0, fun U hU => ?_⟩
    exact (hLmove W U (hL0.symm ▸ hW) hU).symm
  -- a cut of the function with the birth which is the old one outside a compact set is relative
  have hrel : ∀ {f'' : M → ℝ} {k : P → ℝ} {Y : P → EuclideanSpace ℝ (Fin 3)} {a' c' : ℝ}
      {ψ' : OpenPartialHomeomorph P Space}, IsBirth G (f'' ∘ ι) s s' a' c' ψ' → ψ'.source ⊆ C →
      IsSplitting (f'' ∘ ι) Y k → (∀ x ∉ C, k =ᶠ[𝓝 x] h') →
      IsRelSplittingSet ι v₀ g f'' {x | k x < 0} := by
    intro f'' k Y a' c' ψ' hb' hsub hY hk
    have hev : ∀ x ∉ C, f'' ∘ ι =ᶠ[𝓝 x] G := fun x hx => hb'.eventuallyEq fun ⟨y, hy, hyx⟩ =>
      hx (hsub (hyx ▸ ψ'.map_target
        (hb'.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy))))
    obtain ⟨Z, hZ, hZX⟩ := exists_isSplitting_of_eventually hY hs.pseudoGradient.contMDiff_field hC
      (fun x hx hc => hs.pseudoGradient.eq_zero x
        ((isCriticalPoint_iff_of_eventuallyEq (hev x hx)).1 hc))
      (fun x hx hc => by
        rw [differential_congr (hev x hx)]
        exact hs.pseudoGradient.pos x fun hc' =>
          hc ((isCriticalPoint_iff_of_eventuallyEq (hev x hx)).2 hc'))
      fun x hx h0 => by
        rw [differential_congr (hk x hx)]
        exact hh'.pos x ((hk x hx).eq_of_nhds ▸ h0)
    obtain ⟨v', hv', hpull⟩ := exists_isRelField_of_pullField hB hZ.pseudoGradient
      ((hZX.and (hv.eventually_eq hι)).mono fun y hy => hy.1.trans hy.2)
    exact ⟨v', k, hv', hpull.symm ▸ hZ, (hend'.and hC.compl_mem_cocompact).mono fun y hy => by
      rw [(hk y hy.2).eq_of_nhds]; exact hy.1, rfl⟩
  by_cases hss : s = s'
  · -- the birth is put beside the cut, on the side of its sign
    have hφ := hF.isFlowOf
    have hpc : ¬IsCriticalPoint (𝓡 3) G p := fun hc =>
      hs.cut.field_ne_zero hs.pseudoGradient.contMDiff_field hφ hp
        (hs.pseudoGradient.eq_zero p hc)
    have hmono := hs.pseudoGradient.strictMono_height hφ hG.1 hpc
    have hnear := ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 p
      (hφ.map_zero p)).eventually (heq.and (hO.eventually_mem hpO))
    obtain ⟨t, ⟨ht, htO⟩, hts⟩ : ∃ t, (h' (φ t p) = G (φ t p) - G p ∧
        φ t p ∈ ψ.source ∩ ψ ⁻¹' ball 0 1) ∧ s * t < 0 := by
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · obtain ⟨t, ht, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
        exact ⟨t, ht, by linarith [show t < 0 from ht0]⟩
      · obtain ⟨t, ht, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        exact ⟨t, ht, by linarith [show (0 : ℝ) < t from ht0]⟩
    have hside : s * h' (φ t p) < 0 := by
      rw [ht]
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · have : G (φ t p) < G (φ 0 p) := hmono (by linarith)
        rw [hφ.map_zero] at this
        linarith
      · have : G (φ 0 p) < G (φ t p) := hmono (by linarith)
        rw [hφ.map_zero] at this
        linarith
    obtain ⟨a', c', ψ', f'', hb', hf'', hsub, -, -, hmv⟩ := hshrink _ htO {x | s * h' x < 0}
      ((isOpen_lt (continuous_const.mul hh'.contMDiff.continuous) continuous_const).mem_nhds hside)
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_eq hG.1 hf''.isMorse.1 hs' hss
      fun x hx => (hsub hx).2
    exact .rel _ _ (.inl (hmv _ (hrel hb' (fun x hx => (hsub hx).1) hY fun x _ => .rfl)))
  · -- the birth sits on the cut and bends it
    obtain ⟨a', c', ψ', f'', hb', hf'', hsub, hctr, h0, hmv⟩ :=
      hshrink p hpO {x | h' x = G x - G p} heq
    have hc' : G p = c' := by
      have hpψ : p ∈ ψ'.source := hctr ▸ ψ'.map_target h0
      have h00 : ψ' p = 0 := hctr ▸ ψ'.right_inv h0
      rw [hb'.eq_flat p hpψ, h00]
      simp [flat]
    have hlevel : ∀ x ∈ ψ'.source, h' x = G x - c' := fun x hx => hc' ▸ (hsub hx).2
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_ne hG.1 hf''.isMorse.1 hs' hss hlevel
    refine .trans _ _ _ (.rel _ _ (.inr (Bridge.Stable.IsBirth.isBend hb' hss hlevel)))
      (.rel _ _ (.inl (hmv _ (hrel hb' (fun x hx => (hsub hx).1) hY fun x hx => ?_))))
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simpa [sub_eq_zero] using hb'.eq_outside y fun h => hy (hsub h).1

/-- **A birth of a family is moves and at most one bend.** Arbitrarily near the time of a birth
there are relative members on the two sides whose splitting sets are joined by moves with compact
support and bends. -/
theorem exists_eqvGen_of_isBirthPoint (hB : IsBoundaryPair ι v₀ g) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) {O : Set M}
    (hO : IsOpen O) (hbO : (𝓡∂ 3).boundary M ⊆ O) (hFO : ∀ t, EqOn (F t) g O) {c : ℝ} {z : P}
    (hlt : ∀ y, |F c (ι y)| < 1) (hrel : ∀ᶠ t in 𝓝[≠] c, IsRelFunction ι g (F t))
    (hb : IsBirthPoint 3 (fun t y => F t (ι y)) c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F c ∘ ι) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F c ∘ ι) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε), IsRelFunction ι g (F s) ∧
      IsRelFunction ι g (F t) ∧ ∃ U V, IsRelSplittingSet ι v₀ g (F s) U ∧
        IsRelSplittingSet ι v₀ g (F t) V ∧
        Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ Bridge.Stable.IsBend A B) U V := by
  have hι := hB.isInteriorModel
  obtain ⟨hloc, -⟩ := locallyCompact_and_sigmaCompact (P := P) hι
  set FP : ℝ → P → ℝ := fun t y => F t (ι y)
  have hFP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry FP) :=
    hF.comp (contMDiff_fst.prodMk (hι.contMDiff.comp contMDiff_snd))
  -- room between the values near the birth and the ends
  obtain ⟨C, hC, hzC⟩ := exists_compact_mem_nhds z
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ > (0 : ℝ), ∀ y ∈ C, |FP c y| < 1 - ρ := by
    obtain ⟨y, -, hy⟩ := hC.exists_isMaxOn ⟨z, mem_of_mem_nhds hzC⟩
      (hFP.continuous.comp (Continuous.prodMk_right c)).abs.continuousOn
    refine ⟨(1 - |FP c y|) / 2, by linarith [hlt y], fun x hx => ?_⟩
    have : |FP c x| ≤ |FP c y| := hy hx
    linarith [hlt y]
  have hev : ∀ᶠ t in 𝓝 c, ∀ y ∈ C, |FP t y| < 1 - ρ :=
    hC.eventually_forall_of_forall_eventually (P := fun t y => |FP t y| < 1 - ρ) fun y hy =>
      (hFP.continuous.abs.tendsto (c, y)).eventually (eventually_lt_nhds (hρC y hy))
  rw [eventually_nhdsWithin_iff] at hrel
  have hlt' : ∀ᶠ t in 𝓝 c, ∀ y, |FP t y| < 1 := hrel.mono fun t ht y => by
    rcases eq_or_ne t c with rfl | hne
    exacts [hlt y, (ht hne).abs_lt y]
  have hnd' : ∀ᶠ t in 𝓝 c, ∀ x, (t, x) ≠ (c, z) → IsCriticalPoint (𝓡 3) (FP t) x →
      IsNondegenerateCriticalPoint (𝓡 3) (FP t) x := hrel.mono fun t ht x hx hc => by
    rcases eq_or_ne t c with rfl | hne
    exacts [hnd x (fun h => hx (h ▸ rfl)) hc, (ht hne).isMorse.2 x hc]
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.1 (hrel.and (hlt'.and hev))
  obtain ⟨σ, σ', a, c', ψ, G, G', H, t₁, t₂, h₁, h₂, hopp, haε, hbirth, hψC, hGnear,
      ⟨T₁, Q₁, p₁⟩, ⟨T₂, Q₂, p₂⟩, ⟨T₃, Q₃, p₃⟩⟩ :=
    exists_isBirth_paths hFP hb hnd' (lt_min hδ hε) (show 0 < ρ / 100 by positivity) hzC
  have hnear : ∀ t, |t - c| < min δ ε → (t ≠ c → IsRelFunction ι g (F t)) ∧
      (∀ y, |FP t y| < 1) ∧ ∀ y ∈ C, |FP t y| < 1 - ρ := fun t ht => by
    have := hδall (y := t) (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
    exact ⟨fun hne => this.1 hne, this.2.1, this.2.2⟩
  have hlift : ∀ {q₀ q₁ : P → ℝ} {T : ℝ → ℝ} {Q : ℝ → P → ℝ},
      IsBirthPath FP c (min δ ε) (ρ / 100) C q₀ q₁ T Q → ∃ f₀ f₁ : M → ℝ, f₀ ∘ ι = q₀ ∧
        f₁ ∘ ι = q₁ ∧ IsRelFunction ι g f₀ ∧ IsRelFunction ι g f₁ ∧
        ∀ U V, IsRelSplittingSet ι v₀ g f₀ U → IsRelSplittingSet ι v₀ g f₁ V →
          IsCompactlyMovable U V := by
    intro q₀ q₁ T Q hQ
    obtain ⟨L, hLQ, hL, hmove⟩ := isCompactlyMovable_of_path hB hF hO hbO hFO hQ.contDiff_time
      hQ.contMDiff hC hQ.eq_outside hQ.isMorse fun m hm y => by
        obtain ⟨-, hball, hCy⟩ := hnear _ (hQ.time m hm)
        by_cases hy : y ∈ C
        · linarith [hCy y hy, hQ.near m hm y, abs_sub_abs_le_abs_sub (Q m y) (FP (T m) y)]
        · rw [hQ.eq_outside m y hy]
          exact hball y
    exact ⟨L 0, L 1, (hLQ 0).trans hQ.map_zero, (hLQ 1).trans hQ.map_one,
      hL 0 (left_mem_Icc.2 zero_le_one), hL 1 (right_mem_Icc.2 zero_le_one), hmove⟩
  obtain ⟨e₁, gG, he₁, hgG, hre₁, hrG, hm₁⟩ := hlift p₁
  obtain ⟨eH, gG', heH, hgG', hrH, hrG', hm₂⟩ := hlift p₂
  obtain ⟨eH', e₂, heH', he₂, hrH', hre₂, hm₃⟩ := hlift p₃
  have hne₁ : t₁ ≠ c := fun h => by simp [h] at hopp
  have hne₂ : t₂ ≠ c := fun h => by simp [h] at hopp
  have hrt₁ := (hnear t₁ h₁).1 hne₁
  have hrt₂ := (hnear t₂ h₂).1 hne₂
  obtain rfl := eq_of_comp_eq hι hre₁.eventuallyEq hrt₁.eventuallyEq he₁
  obtain rfl := eq_of_comp_eq hι hre₂.eventuallyEq hrt₂.eventuallyEq he₂
  obtain rfl := eq_of_comp_eq hι hrH'.eventuallyEq hrH.eventuallyEq (heH'.trans heH.symm)
  obtain ⟨U, W, hU, hW, hUW⟩ := eqvGen_of_isBirth hB hrG hrG'
    (hgG.symm ▸ hgG'.symm ▸ hbirth) hC hψC fun x hx => by
      have hx₁ := (hnear t₁ h₁).2.2 x hx
      have e : gG (ι x) = G x := congrFun hgG x
      rw [e]
      linarith [hGnear x, abs_sub_abs_le_abs_sub (G x) (FP t₁ x)]
  obtain ⟨U₁, hU₁⟩ := hrt₁.exists_isRelSplittingSet hB
  obtain ⟨U₂, hU₂⟩ := hrt₂.exists_isRelSplittingSet hB
  obtain ⟨UH, hUH⟩ := hrH'.exists_isRelSplittingSet hB
  have hchain : Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ Bridge.Stable.IsBend A B)
      U₁ U₂ :=
    .trans _ _ _ (.rel _ _ (.inl (hm₁ U₁ U hU₁ hU))) (.trans _ _ _ hUW
      (.rel _ _ (.inl ((hm₂ UH W hUH hW).symm.trans (hm₃ UH U₂ hUH hU₂)))))
  rw [lt_min_iff, abs_lt, abs_lt] at h₁ h₂
  rcases lt_or_gt_of_ne hne₁ with hlt₁ | hgt₁
  · have : c < t₂ := by
      by_contra hle
      exact hopp.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    exact ⟨t₁, ⟨by linarith, hlt₁⟩, t₂, ⟨this, by linarith⟩, hrt₁, hrt₂, U₁, U₂, hU₁, hU₂, hchain⟩
  · have : t₂ < c := by
      by_contra hle
      exact hopp.not_ge (mul_nonneg (by linarith) (by linarith))
    exact ⟨t₂, ⟨by linarith, this⟩, t₁, ⟨hgt₁, by linarith⟩, hrt₂, hrt₁, U₂, U₁, hU₂, hU₁,
      .symm _ _ hchain⟩

end Sutured.Moves

end
