/-
The closed pieces of a family of tori in a compact manifold in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.MatchedBoundary
import Canon.Diagram.MoveBound.Proofs.Tower.TorusCorrection
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The closed pieces of a family of tori

A family of `k` tori in the interior of a connected compact manifold in space cuts it into at most
`2 k + 1` pieces: each is adjacent to one of the two sides of a torus.  Their closures cover the
manifold and meet only in their frontiers, which lie on the frontier of the manifold and the tori.

## Main results

* `LowDimensionalTopology.Tower.subset_interior_of_mem`: the tori lie in the interior.
* `LowDimensionalTopology.Tower.exists_closed_pieces`: the closed pieces.
-/

open Set Topology TopManifold

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricFamily)

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {𝒯 : Set (Set M)}

/-- A torus of a geometric family of a compact manifold in space is compact, connected and lies
in the interior. -/
theorem subset_interior_of_mem (hc : IsCompact M) (hman : IsTopologicalManifold 3 M)
    (hfam : IsGeometricFamily 𝒯) {T : Set M} (hT : T ∈ 𝒯) :
    IsCompact T ∧ IsConnected T ∧ Subtype.val '' T ⊆ interior M := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have := hman.t2Space
  obtain ⟨⟨τ⟩, htwo, -⟩ := hfam.2.2.1 T hT
  have hT' : IsCompact T := isCompact_iff_compactSpace.2 τ.symm.compactSpace
  have : ConnectedSpace T := τ.symm.surjective.connectedSpace τ.symm.continuous
  have hd : Disjoint T (boundary 3 M) := htwo.disjoint_boundary hT' fun x => by
    obtain ⟨ψ, hψ⟩ := exists_chart_circle_prod_circle (τ x)
    exact ⟨τ.transOpenPartialHomeomorph ψ, hψ⟩
  refine ⟨hT', isConnected_iff_connectedSpace.2 this, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hint
  exact disjoint_left.1 hd hx
    ((mem_boundary_iff_mem_frontier hc.isClosed hman x).2 ⟨subset_closure x.2, hint⟩)

/-- A point off the tori in the closure of a piece lies in it. -/
theorem connectedComponentIn_eq_of_mem_closure {X : Type*} [TopologicalSpace X] {A : Set X}
    {x y : X} (hx : x ∉ A) (hy : y ∈ closure (connectedComponentIn Aᶜ x)) (hyA : y ∉ A) :
    connectedComponentIn Aᶜ y = connectedComponentIn Aᶜ x := by
  have h : IsPreconnected (connectedComponentIn Aᶜ x ∪ {y}) :=
    isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hy))
  exact (connectedComponentIn_eq (h.subset_connectedComponentIn
    (subset_union_left (mem_connectedComponentIn hx))
    (union_subset (connectedComponentIn_subset _ _) (singleton_subset_iff.2 hyA))
    (subset_union_right rfl))).symm

/-- **The two sides of a torus.**  Next to a torus of the family there are only two pieces, and
each point of the torus is a limit of the first. -/
theorem exists_side_points (hc : IsCompact M) (hman : IsTopologicalManifold 3 M)
    (hfam : IsGeometricFamily 𝒯) {T : Set M} (hT : T ∈ 𝒯) :
    ∃ p : Bool → M, p true ∉ ⋃₀ 𝒯 ∧ p false ∉ ⋃₀ 𝒯 ∧
      (∀ z ∈ T, z ∈ closure (connectedComponentIn (⋃₀ 𝒯)ᶜ (p true))) ∧
      ∀ z ∈ T, ∀ x ∉ ⋃₀ 𝒯, z ∈ closure (connectedComponentIn (⋃₀ 𝒯)ᶜ x) →
        ∃ b, connectedComponentIn (⋃₀ 𝒯)ᶜ x = connectedComponentIn (⋃₀ 𝒯)ᶜ (p b) := by
  have hin := fun {S} hS => subset_interior_of_mem hc hman hfam (T := S) hS
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    interior M \ ⋃ S ∈ 𝒯 \ {T}, Subtype.val '' S
  have hU : IsOpen U := isOpen_interior.sdiff (hfam.1.sdiff.isClosed_biUnion fun S hS =>
    ((hin hS.1).1.image continuous_subtype_val).isClosed)
  have hTU : Subtype.val '' T ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    refine ⟨(hin hT).2.2 ⟨z, hz, rfl⟩, fun hx => ?_⟩
    obtain ⟨S, hS, w, hw, hwz⟩ := mem_iUnion₂.1 hx
    exact (hfam.2.1 hS.1 hT hS.2).ne_of_mem hw hz (Subtype.ext hwz)
  have hUM : U ⊆ M := sdiff_subset.trans interior_subset
  obtain ⟨κ, hκ, hκ0, hκo, hκU⟩ :=
    exists_bicollar_subset (hin hT).1 (hfam.2.2.1 T hT).2.1 hU hUM hTU
  let κM : ↥(Subtype.val '' T) × Icc (-1 : ℝ) 1 → M := fun q =>
    ⟨κ q, hUM (hκU (mem_range_self q))⟩
  have hκM : Continuous κM := hκ.continuous.subtype_mk _
  have hoff : ∀ q, (q.2 : ℝ) ≠ 0 → κM q ∉ ⋃₀ 𝒯 := by
    rintro ⟨y, t⟩ ht ⟨S, hS, hyS⟩
    by_cases hST : S = T
    · subst hST
      have hy : (⟨κ (y, t), ⟨_, hyS, rfl⟩⟩ : ↥(Subtype.val '' S)).1 = κ (y, t) := rfl
      have := hκ.injective ((hκ0 _ ⟨0, by norm_num⟩ rfl).trans hy)
      exact ht (congrArg Subtype.val (Prod.ext_iff.1 this).2).symm
    · exact (hκU (mem_range_self (y, t))).2 (mem_biUnion ⟨hS, hST⟩ ⟨_, hyS, rfl⟩)
  have hTc : IsConnected (Subtype.val '' T) :=
    (hin hT).2.1.image _ continuous_subtype_val.continuousOn
  obtain ⟨y₀, hy₀⟩ := hTc.nonempty
  have := isConnected_iff_connectedSpace.1 hTc
  let σ : Bool → Icc (-1 : ℝ) 1 := fun b =>
    cond b ⟨1, by norm_num⟩ ⟨-1, by norm_num⟩
  have hσ : ∀ b, (σ b : ℝ) ≠ 0 := fun b => by cases b <;> simp [σ]
  let side : Bool → Set (Icc (-1 : ℝ) 1) := fun b =>
    cond b {t | 0 < (t : ℝ)} {t | (t : ℝ) < 0}
  have hside : ∀ b, IsPreconnected (side b) := fun b => by
    refine IsInducing.subtypeVal.isPreconnected_image.1 (OrdConnected.isPreconnected ?_)
    cases b
    · rw [show Subtype.val '' side false = Ico (-1 : ℝ) 0 from ext fun t =>
        ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨s.2.1, hs⟩,
          fun h => ⟨⟨t, h.1, h.2.le.trans zero_le_one⟩, h.2, rfl⟩⟩]
      exact ordConnected_Ico
    · rw [show Subtype.val '' side true = Ioc (0 : ℝ) 1 from ext fun t =>
        ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨hs, s.2.2⟩,
          fun h => ⟨⟨t, le_trans (by norm_num) h.1.le, h.2⟩, h.1, rfl⟩⟩]
      exact ordConnected_Ioc
  let p : Bool → M := fun b => κM (⟨y₀, hy₀⟩, σ b)
  have hsame : ∀ b, ∀ q : ↥(Subtype.val '' T) × Icc (-1 : ℝ) 1, q.2 ∈ side b →
      connectedComponentIn (⋃₀ 𝒯)ᶜ (κM q) = connectedComponentIn (⋃₀ 𝒯)ᶜ (p b) := by
    intro b q hq
    have hσb : σ b ∈ side b := by cases b <;> simp [σ, side]
    refine (connectedComponentIn_eq ((isPreconnected_univ.prod (hside b)).image κM
      hκM.continuousOn |>.subset_connectedComponentIn ⟨_, ⟨trivial, hσb⟩, rfl⟩ ?_
        ⟨q, ⟨trivial, hq⟩, rfl⟩)).symm
    rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
    refine hoff r ?_
    cases b <;> simp [side] at hr <;> linarith
  refine ⟨p, hoff _ (hσ true), hoff _ (hσ false), fun z hz => ?_, fun z hz x hx hzx => ?_⟩
  · have hlim : Filter.Tendsto (fun n : ℕ => κM (⟨z, z, hz, rfl⟩,
        projIcc (-1 : ℝ) 1 (by norm_num) (1 / ((n : ℝ) + 1)))) Filter.atTop (𝓝 z) := by
      have h0 : κM (⟨z, z, hz, rfl⟩, projIcc (-1 : ℝ) 1 (by norm_num) 0) = z :=
        Subtype.ext (hκ0 _ _ (by simp [projIcc_of_mem]))
      conv => arg 3; rw [← h0]
      exact (hκM.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        ((continuous_projIcc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat))
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    have hn : (1 : ℝ) / ((n : ℝ) + 1) ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)), ?_⟩
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hside' : projIcc (-1 : ℝ) 1 (by norm_num) (1 / ((n : ℝ) + 1)) ∈ side true := by
      rw [projIcc_of_mem _ hn]
      show (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
    rw [← hsame true (⟨z, z, hz, rfl⟩, _) hside']
    exact mem_connectedComponentIn (hoff _ (ne_of_gt hside'))
  · obtain ⟨w, hwN, hwC⟩ := mem_closure_iff.1 hzx
      (Subtype.val ⁻¹' (κ '' {q | |(q.2 : ℝ)| < 1})) (hκo.preimage continuous_subtype_val)
      ⟨(⟨z, z, hz, rfl⟩, ⟨0, by norm_num⟩), by simp, hκ0 _ _ rfl⟩
    obtain ⟨⟨y, t⟩, -, hwq⟩ := hwN
    obtain rfl : κM (y, t) = w := Subtype.ext hwq
    have ht : (t : ℝ) ≠ 0 := fun h0 => connectedComponentIn_subset _ _ hwC
      ⟨T, hT, by
        obtain ⟨v, hv, hvy⟩ := y.2
        rwa [show κM (y, t) = v from Subtype.ext ((hκ0 y t h0).trans hvy.symm)]⟩
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨false, (connectedComponentIn_eq hwC).trans (hsame false (y, t) h)⟩
    · exact ⟨true, (connectedComponentIn_eq hwC).trans (hsame true (y, t) h)⟩

/-- **The closed pieces.**  The closures of the at most `2 k + 1` pieces cover the manifold, meet
only in their frontiers, and these lie on the frontier and on the `k` tori. -/
theorem exists_closed_pieces (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (hfam : IsGeometricFamily 𝒯) :
    ∃ (l : ℕ) (x : Fin l → M), l ≤ 2 * 𝒯.ncard + 1 ∧ (∀ i, x i ∉ ⋃₀ 𝒯) ∧
      M = ⋃ i, closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ (x i)) ∧
      (∀ i j, i ≠ j →
        closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ (x i)) ∩
            closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ (x j)) ⊆
          frontier (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ (x i)))) ∧
      ∀ i, frontier (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ (x i))) ⊆
        frontier M ∪ ⋃ T ∈ 𝒯, Subtype.val '' T := by
  classical
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  have := hman.t2Space
  have := hman.locallyPathConnectedSpace
  have hv := hc.isClosed.isClosedEmbedding_subtypeVal
  set A := ⋃₀ 𝒯 with hA
  have hAcl : IsClosed A :=
    (hfam.1.isCompact_sUnion fun T hT => (subset_interior_of_mem hc hman hfam hT).1).isClosed
  have hopen : ∀ z, IsOpen (connectedComponentIn Aᶜ z) := fun z =>
    hAcl.isOpen_compl.connectedComponentIn
  choose p hp1 hp2 hpT hpside using fun T (hT : T ∈ 𝒯) => exists_side_points hc hman hfam hT
  let side : Set M × Bool → Set M := fun q =>
    if h : q.1 ∈ 𝒯 then connectedComponentIn Aᶜ (p q.1 h q.2) else ∅
  set 𝒞 : Set (Set M) := connectedComponentIn Aᶜ '' Aᶜ
  have hsub : 𝒞 ⊆ insert univ (side '' (𝒯 ×ˢ (univ : Set Bool))) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : ∃ y ∈ closure (connectedComponentIn Aᶜ z), y ∈ A
    · obtain ⟨y, hy, T, hT, hyT⟩ := h
      obtain ⟨b, hb⟩ := hpside T hT y hyT z hz hy
      exact Or.inr ⟨(T, b), ⟨hT, trivial⟩, by simp only [side, dif_pos hT]; exact hb.symm⟩
    · refine Or.inl (IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 fun y hy => ?_, hopen z⟩
        ⟨z, mem_connectedComponentIn hz⟩)
      have hyA : y ∉ A := fun h' => h ⟨y, hy, h'⟩
      exact connectedComponentIn_eq_of_mem_closure hz hy hyA ▸ mem_connectedComponentIn hyA
  have hfin' : (side '' (𝒯 ×ˢ (univ : Set Bool))).Finite :=
    (hfam.1.prod finite_univ).image _
  have hfin : 𝒞.Finite := (hfin'.insert univ).subset hsub
  have hcard : 𝒞.ncard ≤ 2 * 𝒯.ncard + 1 :=
    (ncard_le_ncard hsub (hfin'.insert univ)).trans ((ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((ncard_image_le (hfam.1.prod finite_univ)).trans
        (by simp [ncard_prod, mul_comm])) 1))
  have : Finite ↥𝒞 := hfin.to_subtype
  let e : Fin 𝒞.ncard ≃ ↥𝒞 := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq 𝒞)).symm
  choose x hx hxC using fun i => (e i).2
  have hmem : ∀ y, ∃ i, y ∈ closure (connectedComponentIn Aᶜ (x i)) := fun y => by
    by_cases hy : y ∈ A
    · obtain ⟨T, hT, hyT⟩ := hy
      refine ⟨e.symm ⟨_, p T hT true, hp1 T hT, rfl⟩, ?_⟩
      rw [hxC, e.apply_symm_apply]
      exact hpT T hT y hyT
    · refine ⟨e.symm ⟨_, y, hy, rfl⟩, ?_⟩
      rw [hxC, e.apply_symm_apply]
      exact subset_closure (mem_connectedComponentIn hy)
  refine ⟨_, x, hcard, fun i => hx i, ?_, fun i j hij => ?_, fun i y hy => ?_⟩
  · simp only [hv.closure_image_eq]
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, hi⟩ := hmem ⟨y, hy⟩
      exact mem_iUnion.2 ⟨i, ⟨y, hy⟩, hi, rfl⟩
    · exact (image_subset_range _ _).trans Subtype.range_coe.subset
  · rintro y ⟨hyi, hyj⟩
    refine ⟨subset_closure hyi, fun hint => ?_⟩
    obtain ⟨N, hNP, hN, hyN⟩ := mem_interior.1 hint
    obtain ⟨_, hwN, w, hw, rfl⟩ := mem_closure_iff.1 hyj N hN hyN
    have hwA : w ∉ A := connectedComponentIn_subset _ _ hw
    have hwi : w ∈ closure (connectedComponentIn Aᶜ (x i)) := by
      obtain ⟨w', hw', hww⟩ := (closure_val_image hc.isClosed _).subset (hNP hwN)
      rwa [← Subtype.ext hww]
    exact hij (e.injective (Subtype.ext ((hxC i).symm.trans
      ((connectedComponentIn_eq_of_mem_closure (hx i) hwi hwA).symm.trans
        ((connectedComponentIn_eq hw).symm.trans (hxC j))))))
  · rw [hv.closure_image_eq] at hy
    obtain ⟨z, hz, rfl⟩ := (hv.isClosedMap _ isClosed_closure).frontier_subset hy
    by_cases hzM : (z : EuclideanSpace ℝ (Fin 3)) ∈ interior M
    · refine Or.inr ?_
      by_contra hzT
      have hzA : z ∉ A := fun ⟨T, hT, hzT'⟩ => hzT (mem_biUnion hT ⟨z, hzT', rfl⟩)
      have hcomp := connectedComponentIn_eq_of_mem_closure (hx i) hz hzA
      obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 (hopen z)
      refine hy.2 (mem_interior.2 ⟨O ∩ interior M, fun w hw => ?_, hO.inter isOpen_interior,
        ⟨hOC.ge (mem_connectedComponentIn hzA), hzM⟩⟩)
      exact ⟨⟨w, interior_subset hw.2⟩, subset_closure (hcomp ▸ hOC.le hw.1), rfl⟩
    · exact Or.inl ⟨subset_closure z.2, hzM⟩

end LowDimensionalTopology.Tower
