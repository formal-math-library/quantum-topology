/-
Collapsing a neighbourhood of a closed submanifold and of finitely many points.
-/
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction
import Mathlib.Analysis.Complex.Tietze

/-!
# Collapsing neighbourhoods

Nearby points of a compact part of a manifold are joined by paths that depend continuously on
them.  With these paths a neighbourhood of a compact part of a closed submanifold, and of finitely
many other points, is collapsed to the submanifold and the points.  Hence surfaces with boundary in
the submanifold that are homologous up to such a neighbourhood are homologous relative to the
submanifold.

## Main results

* `BareCurves.exists_shortPaths`: paths between nearby points.
* `BareCurves.exists_collapse`: the collapse.
* `BareCurves.exists_homologousRel_range`: its consequence for chains.
-/

open AlgebraicTopology Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

/-- The points over which an open set contains all times form an open set. -/
theorem isOpen_setOf_forall_mem {Z : Type*} [TopologicalSpace Z] {S : Set (Z × unitInterval)}
    (hS : IsOpen S) : IsOpen {z | ∀ t, (z, t) ∈ S} := by
  convert (isClosedMap_fst_of_compactSpace _ hS.isClosed_compl).isOpen_compl using 1
  ext z
  simp

section Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

variable (E) in
include E in
/-- **Short paths**: near a compact subset, nearby points of a manifold are joined by paths that
depend continuously on them and are constant when the ends agree. -/
theorem exists_shortPaths [T2Space X] {K : Set X} (hK : IsCompact K) :
    ∃ (N : Set (X × X)) (Γ : (X × X) × unitInterval → X), IsOpen N ∧ (∀ x ∈ K, (x, x) ∈ N) ∧
      ContinuousOn Γ (N ×ˢ univ) ∧ (∀ p ∈ N, Γ (p, 0) = p.1 ∧ Γ (p, 1) = p.2) ∧
      ∀ x t, (x, x) ∈ N → Γ ((x, x), t) = x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, fun p => p.1.1, isOpen_empty, fun x => hX.elim x, by simp, by simp, by simp⟩
  obtain ⟨d, e, U, r, A, he, hU, hr, hA, hKA, hre⟩ :=
    Manifold.exists_smooth_retraction_near_isCompact (I := 𝓘(ℝ, E)) hK
  let s : (X × X) × unitInterval → EuclideanSpace ℝ (Fin d) := fun q =>
    (1 - (q.2 : ℝ)) • e q.1.1 + (q.2 : ℝ) • e q.1.2
  have he' := he.continuous
  have hs : Continuous s := by fun_prop
  have hself : ∀ x t, s ((x, x), t) = e x := fun x t => by simp [s, ← add_smul]
  refine ⟨A ×ˢ A ∩ {p | ∀ t, s (p, t) ∈ U}, fun p => r (s p), (hA.prod hA).inter
    (isOpen_setOf_forall_mem (hU.preimage hs)), fun x hx => ⟨⟨hKA hx, hKA hx⟩, fun t => ?_⟩,
      hr.continuousOn.comp hs.continuousOn fun q hq => hq.1.2 q.2, fun p hp => ⟨?_, ?_⟩,
        fun x t hx => ?_⟩
  · rw [hself]
    exact (hre x (hKA hx)).1
  · simp [s, (hre _ hp.1.1).2]
  · simp [s, (hre _ hp.1.2).2]
  · simp only [hself, (hre _ hx.1.1).2]

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

variable (F) in
include F in
/-- A closed submanifold is a retract of a neighbourhood of each of its compact parts. -/
theorem exists_retraction_range [T4Space X] {i : M → X} (hi : IsClosedEmbedding i) {K : Set X}
    (hK : IsCompact K) :
    ∃ (O : Set X) (f : X → X), IsOpen O ∧ range i ∩ K ⊆ O ∧ ContinuousOn f O ∧
      (∀ x ∈ O, f x ∈ range i) ∧ ∀ x ∈ O ∩ range i, f x = x := by
  have : T2Space M := hi.isEmbedding.t2Space
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨∅, id, isOpen_empty, by simp [range_eq_empty i], continuousOn_id, by simp, by simp⟩
  obtain ⟨d, e, U, r, A, he, hU, hr, hA, hKA, hre⟩ :=
    Manifold.exists_smooth_retraction_near_isCompact (I := 𝓘(ℝ, F)) (hi.isCompact_preimage hK)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' (Y := EuclideanSpace ℝ (Fin d)) hi
    ⟨e, he.continuous⟩
  replace hG : ∀ m, G (i m) = e m := fun m => congrFun hG m
  refine ⟨G ⁻¹' U ∩ (i '' Aᶜ)ᶜ, fun x => i (r (G x)), (hU.preimage G.continuous).inter
    (hi.isClosedMap _ hA.isClosed_compl).isOpen_compl, ?_, hi.continuous.comp_continuousOn
      (hr.continuousOn.comp G.continuous.continuousOn fun x hx => hx.1), fun x _ => ⟨_, rfl⟩, ?_⟩
  · rintro _ ⟨⟨m, rfl⟩, hm⟩
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hG]
      exact (hre m (hKA hm)).1
    · rintro ⟨m', hm', h⟩
      exact hm' (hi.injective h ▸ hKA hm)
  · rintro _ ⟨⟨-, hm⟩, m, rfl⟩
    have hmA : m ∈ A := by_contra fun h => hm ⟨m, h, rfl⟩
    simp only [hG, (hre m hmA).2]

variable (F) in
include F in
/-- A closed submanifold with finitely many further points is a retract of a neighbourhood of its
compact parts. -/
theorem exists_retraction_union [T4Space X] {i : M → X} (hi : IsClosedEmbedding i) {K Q : Set X}
    (hK : IsCompact K) (hQ : Q.Finite) (hQi : Disjoint (range i) Q) :
    ∃ (O : Set X) (f : X → X), IsOpen O ∧ range i ∩ K ∪ Q ⊆ O ∧ ContinuousOn f O ∧
      (∀ x ∈ O, f x ∈ range i ∪ Q) ∧ ∀ x ∈ O ∩ (range i ∪ Q), f x = x := by
  classical
  obtain ⟨O, f, hO, hKO, hf, hfi, hff⟩ := exists_retraction_range F hi hK
  obtain ⟨A, B, hA, hB, hiA, hQB, hAB⟩ := normal_separation hi.isClosed_range hQ.isClosed hQi
  obtain ⟨U, hU, hd⟩ := hQ.t2_separation
  let g : X → X := fun x => if h : ∃ q ∈ Q, x ∈ U q ∩ B then h.choose else f x
  have hgA : ∀ x ∈ A, g x = f x := fun x hx =>
    dif_neg fun ⟨q, _, hq⟩ => disjoint_left.1 hAB hx hq.2
  have hgU : ∀ q ∈ Q, ∀ x ∈ U q ∩ B, g x = q := fun q hq x hx => by
    have h : ∃ q ∈ Q, x ∈ U q ∩ B := ⟨q, hq, hx⟩
    rw [show g x = h.choose from dif_pos h]
    exact hd.elim_set h.choose_spec.1 hq x h.choose_spec.2.1 hx.1
  refine ⟨O ∩ A ∪ ⋃ q ∈ Q, U q ∩ B, g, (hO.inter hA).union (isOpen_biUnion fun q _ =>
    (hU q).2.inter hB), union_subset_union (fun x hx => ⟨hKO hx, hiA hx.1⟩) fun q hq =>
      mem_iUnion₂.2 ⟨q, hq, (hU q).1, hQB hq⟩, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact ((hf.continuousAt (hO.mem_nhds hx.1)).congr <| by
        filter_upwards [hA.mem_nhds hx.2] with y hy using (hgA y hy).symm).continuousWithinAt
    · obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
      exact (continuousAt_const.congr <| by
        filter_upwards [((hU q).2.inter hB).mem_nhds hx] with y hy
          using (hgU q hq y hy).symm).continuousWithinAt
  · rintro x (hx | hx)
    · rw [hgA x hx.2]
      exact Or.inl (hfi x hx.1)
    · obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
      rw [hgU q hq x hx]
      exact Or.inr hq
  · rintro x ⟨hx, hx' | hx'⟩
    · rw [hgA x (hiA hx')]
      refine hff x ⟨?_, hx'⟩
      rcases hx with hx | hx
      · exact hx.1
      · obtain ⟨q, -, hx⟩ := mem_iUnion₂.1 hx
        exact (disjoint_left.1 hAB (hiA hx') hx.2).elim
    · exact hgU x hx' x ⟨(hU x).1, hQB hx'⟩

variable (E F) in
include E F in
/-- **The collapse** of a neighbourhood of a compact part of a closed submanifold and of finitely
many points. -/
theorem exists_collapse [T4Space X] {i : M → X} (hi : IsClosedEmbedding i) {K Q : Set X}
    (hK : IsCompact K) (hQ : Q.Finite) (hQK : Q ⊆ K) :
    ∃ (G : C(unitInterval × X, X)) (Y : Set X), IsOpen Y ∧ range i ∩ K ∪ Q ⊆ Y ∧
      (∀ x, G (0, x) = x) ∧ (∀ t, ∀ x ∈ range i ∪ Q, G (t, x) = x) ∧
      ∀ x ∈ Y, G (1, x) ∈ range i ∪ Q := by
  classical
  obtain ⟨N, Γ, hN, hKN, hΓ, hΓ1, hΓx⟩ := exists_shortPaths E hK
  obtain ⟨O, f, hO, hKO, hf, hfi, hff⟩ := exists_retraction_union F hi hK
    (hQ.subset (sdiff_subset (t := range i))) disjoint_sdiff_right
  rw [union_sdiff_self] at hff hfi
  have hKQ : range i ∩ K ∪ Q ⊆ range i ∩ K ∪ Q \ range i := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · by_cases h : x ∈ range i
      exacts [Or.inl ⟨h, hQK hx⟩, Or.inr ⟨hx, h⟩]
  have hC : IsClosed (range i ∩ K ∪ Q) := (hi.isClosed_range.inter hK.isClosed).union hQ.isClosed
  set O' := O ∩ (fun x => (x, f x)) ⁻¹' N
  have hO' : IsOpen O' := (continuousOn_id.prodMk hf).isOpen_inter_preimage hO hN
  have hCO : range i ∩ K ∪ Q ⊆ O' := fun x hx => by
    have hx' := hKO (hKQ hx)
    have hxi : x ∈ range i ∪ Q := hx.imp_left fun h => h.1
    refine ⟨hx', ?_⟩
    rw [mem_preimage, hff x ⟨hx', hxi⟩]
    exact hKN x (hx.elim (fun h => h.2) fun h => hQK h)
  obtain ⟨Y₁, hY₁, hCY, hYO⟩ := normal_exists_closure_subset hC hO' hCO
  obtain ⟨Y, hY, hCY', hYY⟩ := normal_exists_closure_subset hC hY₁ hCY
  obtain ⟨χ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hY₁.isClosed_compl
    (isClosed_closure (s := Y)) (disjoint_compl_left_iff_subset.2 hYY)
  let G : unitInterval × X → X := fun q =>
    if q.2 ∈ O' then Γ ((q.2, f q.2), projIcc 0 1 zero_le_one ((q.1 : ℝ) * χ q.2)) else q.2
  have hG : ∀ q, q.2 ∈ O' →
      G q = Γ ((q.2, f q.2), projIcc 0 1 zero_le_one ((q.1 : ℝ) * χ q.2)) := fun q hq => if_pos hq
  have hG' : ∀ q, q.2 ∉ Y₁ → G q = q.2 := fun q hq => by
    by_cases h : q.2 ∈ O'
    · rw [hG q h, h0 hq, Pi.zero_apply, mul_zero, projIcc_left]
      exact (hΓ1 _ h.2).1
    · exact if_neg h
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ O'
    · have h : ContinuousOn (fun q : unitInterval × X =>
          Γ ((q.2, f q.2), projIcc 0 1 zero_le_one ((q.1 : ℝ) * χ q.2))) (Prod.snd ⁻¹' O') := by
        refine hΓ.comp (.prodMk (.prodMk continuousOn_snd
          (hf.comp continuousOn_snd fun q hq => hq.1)) ?_) fun q hq => ⟨hq.2, trivial⟩
        exact Continuous.continuousOn (by fun_prop)
      exact (h.continuousAt ((hO'.preimage continuous_snd).mem_nhds hq)).congr <| by
        filter_upwards [(hO'.preimage continuous_snd).mem_nhds hq] with q hq using (hG q hq).symm
    · refine continuousAt_snd.congr ?_
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hq (hYO h)] with q hq using (hG' q fun h => hq (subset_closure h)).symm
  refine ⟨⟨G, hGc⟩, Y, hY, hCY', fun x => ?_, fun t x hx => ?_, fun x hx => ?_⟩
  · show G (0, x) = x
    by_cases h : x ∈ O'
    · rw [hG (0, x) h]
      simp only [Icc.coe_zero, zero_mul, projIcc_left]
      exact (hΓ1 _ h.2).1
    · exact if_neg h
  · show G (t, x) = x
    by_cases h : x ∈ O'
    · have h1 := h.2
      rw [hG (t, x) h]
      simp only [mem_preimage, hff x ⟨h.1, hx⟩] at h1 ⊢
      exact hΓx x _ h1
    · exact if_neg h
  · have h : x ∈ O' := hYO (subset_closure (hYY (subset_closure hx)))
    show G (1, x) ∈ _
    rw [hG (1, x) h, h1 (subset_closure hx)]
    simp only [Icc.coe_one, Pi.one_apply, mul_one, projIcc_right]
    exact (hΓ1 _ h.2).2.symm ▸ hfi x h.1

end Manifold

section Chains

variable {X : Type} [TopologicalSpace X]

/-- Finitely many points carry no surfaces. -/
theorem _root_.AlgebraicTopology.HomologousRel.of_union_finite [T2Space X] {L Q : Set X}
    (hL : IsClosed L) (hQ : Q.Finite) {z z' : singularChain X 2}
    (hz : singularChainBoundary X 2 z ∈ singularChainsIn X L 1)
    (hz' : singularChainBoundary X 2 z' ∈ singularChainsIn X L 1)
    (h : HomologousRel (L ∪ Q) z z') : HomologousRel L z z' := by
  classical
  obtain ⟨w, c, hc, hw⟩ := h
  have hQL : IsClosed (Q \ L) := (hQ.subset sdiff_subset).isClosed
  rw [← union_sdiff_self] at hc
  -- each simplex of `c` lies in `L` or in `Q`
  have hσ : ∀ σ ∈ c.support, (∀ t, SingularSimplex.toMap σ t ∈ L) ∨
      ∀ t, SingularSimplex.toMap σ t ∈ Q \ L := fun σ hσ => by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (2 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
    have h := isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (SingularSimplex.toMap σ).continuous) L (Q \ L) hL hQL
        (range_subset_iff.2 ((mem_singularChainsIn_iff c).1 hc σ hσ)) (by simp)
    rwa [range_subset_iff, range_subset_iff] at h
  set a := c.filter fun σ => ∀ t, SingularSimplex.toMap σ t ∈ L
  set b := c.filter fun σ => ¬∀ t, SingularSimplex.toMap σ t ∈ L
  have hab : a + b = c := Finsupp.filter_add_filter_not c _
  have ha : a ∈ singularChainsIn X L 2 := (mem_singularChainsIn_iff a).2 fun σ h =>
    (Finset.mem_filter.1 h).2
  have hb : b ∈ singularChainsIn X (Q \ L) 2 := (mem_singularChainsIn_iff b).2 fun σ h =>
    (hσ σ (Finset.mem_filter.1 h).1).resolve_left (Finset.mem_filter.1 h).2
  let D : singularChain X 2 →ₗ[ℤ] singularChain X 1 := singularChainBoundary X 2
  have hD : D b = D z' - D z - D a := by
    have h : D (singularChainBoundary X 3 w) = 0 :=
      singularChainBoundary_singularChainBoundary 1 w
    rw [hw, ← hab, map_sub, map_sub, map_add] at h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  have hb0 : D b = 0 := by
    have h1 : D b ∈ singularChainsIn X L 1 := by
      rw [hD]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ hz' hz)
        (singularChainBoundary_mem_singularChainsIn (n := 2) ha)
    have h2 : D b ∈ singularChainsIn X (L ∩ (Q \ L)) 1 :=
      mem_singularChainsIn_inter h1 (singularChainBoundary_mem_singularChainsIn (n := 2) hb)
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
    have h3 := (mem_singularChainsIn_iff _).1 h2 σ hσ (Classical.arbitrary _)
    exact h3.2.2 h3.1
  -- a cycle of finitely many points bounds
  obtain ⟨e, he⟩ : ∃ e : singularChain X 3, singularChainBoundary X 3 e = b := by
    obtain ⟨ν, hν⟩ := hb
    let ι : C(↥(Q \ L), X) := (ContinuousMap.id X).restrict (Q \ L)
    have : Finite ↥(Q \ L) := hQ.subset sdiff_subset
    have hν0 : singularChainBoundary ↥(Q \ L) 2 ν = 0 := by
      refine singularChainPush_injective 1 (f := ι) Subtype.val_injective ?_
      rw [map_zero, ← hb0, ← hν]
      exact (singularChainBoundary_singularChainPush 2 ι ν).symm
    obtain ⟨e, he⟩ := exists_boundary_eq_of_subsingleton_homology 1
      (ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℤ) 2 (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of ↥(Q \ L)) two_ne_zero)) hν0
    exact ⟨singularChainPush 3 ι e, (singularChainBoundary_singularChainPush 3 ι e).trans
      (he ▸ hν)⟩
  exact ⟨w + e, a, ha, by rw [map_add, hw, he, ← hab]; abel⟩

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

variable (E F) in
include E F in
/-- **Surfaces with boundary in a closed submanifold** that are homologous up to a small
neighbourhood of a compact part of it and of finitely many points are homologous relative to it. -/
theorem exists_homologousRel_range [T4Space X] {i : M → X} (hi : IsClosedEmbedding i)
    {K Q : Set X} (hK : IsCompact K) (hQ : Q.Finite) (hQK : Q ⊆ K) :
    ∃ Y : Set X, IsOpen Y ∧ range i ∩ K ∪ Q ⊆ Y ∧ ∀ z z' : singularChain X 2,
      singularChainBoundary X 2 z ∈ singularChainsIn X (range i) 1 →
      singularChainBoundary X 2 z' ∈ singularChainsIn X (range i) 1 → HomologousRel Y z z' →
        HomologousRel (range i) z z' := by
  obtain ⟨G, Y, hY, hKY, h0, hi', h1⟩ := exists_collapse E F hi hK hQ hQK
  refine ⟨Y, hY, hKY, fun z z' hz hz' h => .of_union_finite hi.isClosed_range hQ hz hz'
    (.of_collapse G h0 (fun t x hx => (hi' t x hx).symm ▸ hx) h1 ?_ ?_ h)⟩
  exacts [singularChainsIn_mono subset_union_left _ hz,
    singularChainsIn_mono subset_union_left _ hz']

end Chains

end BareCurves
