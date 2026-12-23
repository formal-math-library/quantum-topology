/-
The bundle part has at most as much negative Euler characteristic as there are steps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Chains
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Rank
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Changes
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.BlockSpans
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.Components
import Canon.Knot.StateSurfaceGuts.Proofs.Count.WordInjective
import Canon.Lemmas.CategoryTheory.GroupoidGenerators
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product

/-!
# Steps bound the bundle part

Let the loops of each bundle component at the parabolic annuli have the words of chains of
parabolic paths and of given steps inside the fibred submanifold.  A component is injective on
fundamental groups and the word of a path determines its class, so the group of the component is
generated along a graph with an annulus for each vertex and a step for each edge.  It therefore
has one generator more than there are steps in the component, and a union of `b` blocks glued
along `k` pairs needs more than `k - b` of them.

Route: Futer–Kalfagianni–Purcell, proof of Proposition 4.18.  Departure: the count is made with
generators of fundamental groups in place of a spanning family of product discs.

## Main results

* `SkeinStructure.Guts.disjoint_parabolic_frontier`
* `SkeinStructure.Guts.neg_eulerCharacteristic_intervalBundlePart_le_natCard`
-/

open Set Topology Metric AlgebraicTopology Manifold3 CategoryTheory
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The group of an annulus is cyclic. -/
theorem exists_forall_mem_zpowers_annulus (p : Circle × I) :
    ∃ c : FundamentalGroup (Circle × I) p, ∀ g, g ∈ Subgroup.zpowers c := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  let E := FundamentalGroup.prodMulEquiv p.1 p.2
  refine ⟨E.symm ((Circle.fundamentalGroupEquiv p.1).symm (Multiplicative.ofAdd 1), 1), fun g => ?_⟩
  refine Subgroup.mem_zpowers_iff.2
    ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv p.1 (E g).1), E.injective ?_⟩
  rw [map_zpow, MulEquiv.apply_symm_apply]
  refine Prod.ext ((Circle.fundamentalGroupEquiv p.1).injective ?_) (Subsingleton.elim _ _)
  rw [Prod.pow_fst, map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul]
  simp

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C W : Set X} {m : ℕ}
  {D : DiscSystem P m}

omit [T2Space X] in
/-- The frontier of a fibred submanifold misses the parabolic part: an essential annulus meets
the boundary in its two circles, which lie off that part. -/
theorem disjoint_parabolic_frontier (hX : IsPared P) (hC : IsFibredSubmanifold P C) :
    Disjoint (parabolic P) (frontier C) := by
  refine disjoint_left.2 fun x hx hxfr => hxfr.2 ?_
  exact interior_mono (connectedComponentIn_subset C x) (mem_interior_component_of_mem_parabolic hX
    hC (mem_connectedComponentIn (hC.1.frontier_subset hxfr)) hx)

omit [T2Space X] in
/-- A connected part of the parabolic locus that meets a component of a fibred submanifold lies
in it, when no parabolic point is in the frontier. -/
theorem subset_component_of_isPreconnected_parabolic
    (hpar : Disjoint (parabolic P) (frontier C)) (hCc : IsClosed C) {x₁ : X}
    (hW : W = connectedComponentIn C x₁) {S : Set X} (hS : IsPreconnected S)
    (hSP : S ⊆ parabolic P) (hne : (S ∩ W).Nonempty) : S ⊆ W := by
  obtain ⟨u, huS, huW⟩ := hne
  have hint : ∀ v ∈ S, v ∈ C → v ∈ interior C := fun v hv hvC =>
    by_contra fun h => disjoint_left.1 hpar (hSP hv) ⟨subset_closure hvC, h⟩
  have huC := (hW ▸ connectedComponentIn_subset C x₁) huW
  have hSC : S ⊆ C := (hS.subset_left_of_subset_union isOpen_interior hCc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
    (fun v hv => (em (v ∈ C)).imp (hint v hv) id) ⟨u, huS, hint u huS huC⟩).trans interior_subset
  subst hW
  rw [connectedComponentIn_eq huW]
  exact hS.subset_connectedComponentIn huS hSC

/-- **One component.**  When the loops of a component at a parabolic point have the words of
chains of parabolic paths and steps, a union of blocks has at most as much negative Euler
characteristic as there are steps in it. -/
theorem neg_eulerCharacteristic_le_natCard_of_generated (hX : IsPared P)
    (hC : IsFibredSubmanifold P C) (hpar : Disjoint (parabolic P) (frontier C)) {x₁ : X}
    (hx₁ : x₁ ∈ C) (hW : W = connectedComponentIn C x₁) {b k : ℕ} (B : Blocks P W b k)
    {κ : Type*} [Finite κ] {x y : κ → X} (δ : ∀ j, Path (x j) (y j))
    (hδ : ∀ j t, δ j t ∈ C) (hx : ∀ j, x j ∈ parabolic P) (hy : ∀ j, y j ∈ parabolic P) {a : X}
    (haW : a ∈ W) (ha : a ∈ parabolic P)
    (hgen : ∀ γ : Path a a, (∀ t, γ t ∈ W) →
      D.Generated (fun u v g => ∃ j, u = x j ∧ v = y j ∧ g = D.word (δ j)) a a (D.word γ)) :
    -eulerCharacteristic ↥W ≤ Nat.card {j // x j ∈ W} := by
  classical
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨n, A, hAe, hAd, hApar, -, -, -⟩ := hX.exists_annuli
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hAc : ∀ i, IsClosed (range (A i)) := fun i => (isCompact_range (A i).continuous).isClosed
  have hsub : ∀ S : Set X, IsPreconnected S → S ⊆ parabolic P → (S ∩ W).Nonempty → S ⊆ W :=
    fun S => subset_component_of_isPreconnected_parabolic hpar hC.1 hW
  have hAW : ∀ u ∈ W, u ∈ parabolic P → ∃ i : {i // range (A i) ⊆ W}, u ∈ range (A i) := by
    intro u huW hu
    rw [hApar] at hu
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact ⟨⟨i, hsub _ (isPreconnected_range (A i).continuous)
      (hApar ▸ subset_iUnion (fun i => range (A i)) i) ⟨u, hi, huW⟩⟩, hi⟩
  have hstep : ∀ j, (x j ∈ W ↔ y j ∈ W) ∧ (x j ∈ W → ∀ t, δ j t ∈ W) := by
    intro j
    have hmem : ∀ s, δ j s ∈ W → ∀ t, δ j t ∈ W := fun s hs t => by
      rw [hW] at hs ⊢
      rw [connectedComponentIn_eq hs]
      exact (isPreconnected_range (δ j).continuous).subset_connectedComponentIn (mem_range_self s)
        (range_subset_iff.2 (hδ j)) (mem_range_self t)
    exact ⟨⟨fun h => (δ j).target ▸ hmem 0 ((δ j).source.symm ▸ h) 1,
      fun h => (δ j).source ▸ hmem 1 ((δ j).target.symm ▸ h) 0⟩,
      fun h => hmem 0 ((δ j).source.symm ▸ h)⟩
  -- paths of `W`
  let incl : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let lift : ∀ {u v : X} (γ : Path u v) (hu : u ∈ W) (hv : v ∈ W), (∀ t, γ t ∈ W) →
      Path (⟨u, hu⟩ : ↥W) ⟨v, hv⟩ := fun γ _ _ h =>
    { toFun := fun t => ⟨γ t, h t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  -- the annuli and the steps in `W`
  let M : ∀ ⦃u v : FundamentalGroupoid ↥W⦄, (u ⟶ v) → Prop := fun u v f =>
    ∃ (i : {i // range (A i) ⊆ W}) (γ : Path u.as v.as),
      (∀ t, (γ t : X) ∈ range (A i)) ∧ f = Path.Homotopic.Quotient.mk γ
  let δ' : ∀ j : {j // x j ∈ W}, FundamentalGroupoid.mk (⟨x j, j.2⟩ : ↥W) ⟶
      FundamentalGroupoid.mk (⟨y j, (hstep j).1.1 j.2⟩ : ↥W) := fun j =>
    Path.Homotopic.Quotient.mk (lift (δ j) j.2 ((hstep j).1.1 j.2) ((hstep j).2 j.2))
  let a₀ : ↥W := ⟨a, haW⟩
  obtain ⟨s, hs, Q, hQM, hQδ, hQinv, hQcomp, hQ⟩ :=
    Groupoid.exists_generators_of_cyclic_pieces
      (fun i : {i // range (A i) ⊆ W} => {w : FundamentalGroupoid ↥W | (w.as : X) ∈ range (A i)})
      (fun i j hij => disjoint_left.2 fun w hi hj =>
        disjoint_left.1 (hAd (Subtype.coe_ne_coe.2 hij)) hi hj)
      _ _ δ'
      (fun j => mem_iUnion.2 (hAW _ j.2 (hx j)))
      (fun j => mem_iUnion.2 (hAW _ ((hstep j).1.1 j.2) (hy j)))
      M
      (by
        rintro u v w _ _ ⟨i, γ, hγ, rfl⟩ ⟨i', γ', hγ', rfl⟩
        have hii : i' = i := by
          refine Subtype.ext (by_contra fun h => disjoint_left.1 (hAd h) (hγ' 0) ?_)
          simpa using hγ 1
        subst hii
        refine ⟨i', γ.trans γ', fun t => ?_, (Path.Homotopic.Quotient.mk_trans γ γ').symm⟩
        rw [Path.trans_apply]
        split_ifs
        exacts [hγ _, hγ' _])
      (by
        rintro u v _ ⟨i, γ, hγ, rfl⟩
        exact ⟨i, γ.symm, fun t => hγ _, (Path.Homotopic.Quotient.mk_symm γ).symm⟩)
      (by
        rintro u v _ ⟨i, γ, hγ, rfl⟩
        exact ⟨i, by simpa using hγ 0, by simpa using hγ 1⟩)
      (by
        rintro i ⟨u⟩ ⟨p, hp : A i p = (u : X)⟩ ⟨v⟩ ⟨q, hq : A i q = (v : X)⟩
        obtain rfl : (⟨A i p, i.2 (mem_range_self p)⟩ : ↥W) = u := Subtype.ext hp
        obtain rfl : (⟨A i q, i.2 (mem_range_self q)⟩ : ↥W) = v := Subtype.ext hq
        let F : C(Circle × I, ↥W) :=
          ⟨fun r => ⟨A i r, i.2 (mem_range_self r)⟩, (A i).continuous.subtype_mk _⟩
        exact ⟨_, i, (PathConnectedSpace.somePath p q).map F.continuous,
          fun t => mem_range_self _, rfl⟩)
      (by
        rintro i ⟨u⟩ ⟨p, hp : A i p = (u : X)⟩
        obtain rfl : (⟨A i p, i.2 (mem_range_self p)⟩ : ↥W) = u := Subtype.ext hp
        let F : C(Circle × I, ↥W) :=
          ⟨fun r => ⟨A i r, i.2 (mem_range_self r)⟩, (A i).continuous.subtype_mk _⟩
        obtain ⟨c, hc⟩ := exists_forall_mem_zpowers_annulus p
        refine ⟨FundamentalGroup.map F p c, ?_⟩
        rintro f ⟨i', γ, hγ, rfl⟩
        have hii : i' = i := by
          refine Subtype.ext (by_contra fun h => disjoint_left.1 (hAd h) (hγ 0) ?_)
          simp
        subst hii
        let γ' : Path p p :=
          { toFun := fun t => (hAe i').toHomeomorph.symm ⟨γ t, hγ t⟩
            continuous_toFun := (hAe i').toHomeomorph.symm.continuous.comp
              ((continuous_subtype_val.comp γ.continuous).subtype_mk _)
            source' := by
              rw [Homeomorph.symm_apply_eq]
              exact Subtype.ext (congrArg Subtype.val γ.source :)
            target' := by
              rw [Homeomorph.symm_apply_eq]
              exact Subtype.ext (congrArg Subtype.val γ.target :) }
        obtain ⟨e, he'⟩ := Subgroup.mem_zpowers_iff.1
          (hc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')))
        refine Subgroup.mem_zpowers_iff.2 ⟨e, ?_⟩
        rw [← map_zpow, he']
        show Path.Homotopic.Quotient.mk (γ'.map F.continuous) = _
        refine congrArg _ (Path.ext (funext fun t => Subtype.ext ?_))
        exact (congrArg Subtype.val ((hAe i').toHomeomorph.apply_symm_apply ⟨γ t, hγ t⟩) :))
      (a := FundamentalGroupoid.mk a₀) (mem_iUnion.2 (hAW a haW ha))
  -- a chain of the steps is one of paths of `W`
  have hchain : ∀ {u v g}, D.Generated
      (fun u v g => ∃ j, u = x j ∧ v = y j ∧ g = D.word (δ j)) u v g →
      (u ∈ W ↔ v ∈ W) ∧ ∀ (hu : u ∈ W) (hv : v ∈ W), ∃ η : Path (⟨u, hu⟩ : ↥W) ⟨v, hv⟩,
        Q (u := FundamentalGroupoid.mk ⟨u, hu⟩) (v := FundamentalGroupoid.mk ⟨v, hv⟩)
          (Path.Homotopic.Quotient.mk η) ∧ D.word (η.map incl.continuous) = g := by
    intro u v g h
    induction h with
    | of h =>
      obtain ⟨j, rfl, rfl, rfl⟩ := h
      exact ⟨(hstep j).1, fun hu hv => ⟨lift (δ j) hu hv ((hstep j).2 hu), hQδ ⟨j, hu⟩, rfl⟩⟩
    | @parabolic u v γ hγ =>
      have key : u ∈ W ∨ v ∈ W → ∀ t, γ t ∈ W := fun h t =>
        hsub _ (isPreconnected_range γ.continuous) (range_subset_iff.2 hγ)
          (h.elim (fun h => ⟨u, ⟨0, γ.source⟩, h⟩) fun h => ⟨v, ⟨1, γ.target⟩, h⟩)
          (mem_range_self t)
      refine ⟨⟨fun h => γ.target ▸ key (Or.inl h) 1, fun h => γ.source ▸ key (Or.inr h) 0⟩,
        fun hu hv => ⟨lift γ hu hv (key (Or.inl hu)), hQM _ ?_, rfl⟩⟩
      obtain ⟨i, hsubi⟩ := exists_subset_of_isPreconnected hAc hAd
        (isPreconnected_range γ.continuous) (range_nonempty γ)
        (range_subset_iff.2 fun t => hApar ▸ hγ t)
      have hi : ∀ t, γ t ∈ range (A i) := fun t => hsubi (mem_range_self t)
      exact ⟨⟨i, hsub _ (isPreconnected_range (A i).continuous)
        (hApar ▸ subset_iUnion (fun i => range (A i)) i)
        ⟨u, by simpa using hi 0, hu⟩⟩, lift γ hu hv (key (Or.inl hu)), fun t => hi t, rfl⟩
    | symm _ ih =>
      refine ⟨ih.1.symm, fun hu hv => ?_⟩
      obtain ⟨η, hη, hw⟩ := ih.2 hv hu
      refine ⟨η.symm, ?_, ?_⟩
      · rw [Path.Homotopic.Quotient.mk_symm]
        exact hQinv _ hη
      · rw [← Path.map_symm, D.word_symm, hw]
    | trans _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hu hw => ?_⟩
      obtain ⟨η, hη, hg⟩ := ih.2 hu (ih.1.1 hu)
      obtain ⟨η', hη', hg'⟩ := ih'.2 (ih.1.1 hu) hw
      refine ⟨η.trans η', ?_, ?_⟩
      · rw [Path.Homotopic.Quotient.mk_trans]
        exact hQcomp _ _ hη hη'
      · rw [Path.map_trans, D.word_trans, hg, hg']
  -- so the generators generate the group of `W`
  have hinj := isPi1Injective_component_of_isFibredSubmanifold hX.isManifold hC x₁
  rw [← hW] at hinj
  have htop : Subgroup.closure (s : Set (FundamentalGroup ↥W a₀)) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun q => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    obtain ⟨η, hη, hword⟩ := (hchain (hgen (γ.map incl.continuous) fun t => (γ t).2)).2 haW haW
    have he : (Path.Homotopic.Quotient.mk η : Path.Homotopic.Quotient a₀ a₀) =
        Path.Homotopic.Quotient.mk γ :=
      hinj a₀ (Path.Homotopic.Quotient.eq.2 (D.homotopic_of_word_eq hword))
    exact he ▸ hQ _ hη
  have hWc : IsConnected W := by
    rw [hW]
    exact isConnected_connectedComponentIn_iff.2 hx₁
  have hlt := B.lt_add_of_closure_eq_top hWc a₀
    (fun i => ((s.equivFin.symm i : ↥s) : FundamentalGroup ↥W a₀)) (by
      rw [show (range fun i => ((s.equivFin.symm i : ↥s) : FundamentalGroup ↥W a₀)) = ↑s by
        ext g
        exact ⟨by rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2,
          fun hg => ⟨s.equivFin ⟨g, hg⟩, by simp⟩⟩]
      exact htop)
  rw [B.eulerCharacteristic_eq]
  omega

/-- **Steps bound the bundle part.**  When the loops of the bundle components at parabolic points
have the words of chains of parabolic paths and steps inside a fibred submanifold, minus the Euler
characteristic of the bundle part is at most the number of steps. -/
theorem neg_eulerCharacteristic_intervalBundlePart_le_natCard (hX : IsPared P)
    (hC : IsFibredSubmanifold P C) {κ : Type*} [Finite κ] {x y : κ → X}
    (δ : ∀ j, Path (x j) (y j)) (hδ : ∀ j t, δ j t ∈ C)
    (hx : ∀ j, x j ∈ parabolic P) (hy : ∀ j, y j ∈ parabolic P)
    (hblocks : ∀ x₁ ∈ intervalBundlePart P C, eulerCharacteristic ↥(connectedComponentIn C x₁) < 0 →
      ∃ b k, Nonempty (Blocks P (connectedComponentIn C x₁) b k))
    (hmeet : ∀ x₁ ∈ intervalBundlePart P C, eulerCharacteristic ↥(connectedComponentIn C x₁) < 0 →
      (connectedComponentIn C x₁ ∩ parabolic P).Nonempty)
    (hgen : ∀ x₁ ∈ intervalBundlePart P C, ∀ a ∈ connectedComponentIn C x₁, a ∈ parabolic P →
      a ∉ D.middle → ∀ γ : Path a a, (∀ t, γ t ∈ connectedComponentIn C x₁) →
      D.Generated (fun u v g => ∃ j, u = x j ∧ v = y j ∧ g = D.word (δ j)) a a (D.word γ)) :
    -eulerCharacteristic ↥(intervalBundlePart P C) ≤ Nat.card κ := by
  classical
  have hpar := disjoint_parabolic_frontier hX hC
  have := hX.compactSpace
  cases nonempty_fintype κ
  obtain ⟨S, hS, hsum⟩ := exists_finset_eulerCharacteristic_intervalBundlePart hX.isManifold hC
  rw [hsum, ← Finset.sum_neg_distrib]
  have hW : ∀ W ∈ S, -eulerCharacteristic ↥W ≤ Nat.card {j // x j ∈ W} := by
    intro W hWS
    obtain ⟨x₁, hx₁, rfl⟩ := (hS W).1 hWS
    by_cases hneg : eulerCharacteristic ↥(connectedComponentIn C x₁) < 0
    · obtain ⟨b, k, ⟨B⟩⟩ := hblocks x₁ hx₁ hneg
      obtain ⟨a, haW, ha⟩ := hmeet x₁ hx₁ hneg
      obtain ⟨a', haW', ha', ham⟩ : ∃ a' ∈ connectedComponentIn C x₁, a' ∈ parabolic P ∧
          a' ∉ D.middle := by
        by_cases ham : a ∈ D.middle
        swap
        · exact ⟨a, haW, ha, ham⟩
        obtain ⟨i, ⟨z, t⟩, ht : t = 0, rfl⟩ := mem_iUnion.1 ham
        have hline : ∀ r : ℝ, D.slab i (z, r) ∈ parabolic P := fun r =>
          (DiscSystem.slab_mem_parabolic_iff i _).2 ((DiscSystem.slab_mem_parabolic_iff i _).1 ha :)
        refine ⟨D.slab i (z, 1), subset_component_of_isPreconnected_parabolic hpar hC.1 rfl
          (isPreconnected_range ((D.isOpenEmbedding_slab i).continuous.comp
            (continuous_const.prodMk continuous_id) : Continuous fun r : ℝ => D.slab i (z, r)))
          (range_subset_iff.2 hline) ⟨_, ⟨t, rfl⟩, haW⟩ ⟨1, rfl⟩, hline 1, fun h => ?_⟩
        obtain ⟨i', q, hq : q.2 = 0, he⟩ := mem_iUnion.1 h
        obtain rfl : i' = i := by
          by_contra hne
          exact disjoint_left.1 (D.disjoint_range hne) ⟨q, he⟩ ⟨_, rfl⟩
        simp [(D.isOpenEmbedding_slab i').injective he] at hq
      exact neg_eulerCharacteristic_le_natCard_of_generated hX hC hpar hx₁.1 rfl B δ hδ hx hy
        haW' ha' (hgen x₁ hx₁ a' haW' ha' ham)
    · omega
  refine (Finset.sum_le_sum hW).trans ?_
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_biUnion fun W hW W' hW' hne => Finset.disjoint_left.2 fun j hj hj' => hne ?_]
  · exact Finset.card_le_univ _
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    obtain ⟨x₁, -, rfl⟩ := (hS W).1 hW
    obtain ⟨x₂, -, rfl⟩ := (hS W').1 hW'
    rw [connectedComponentIn_eq hj, connectedComponentIn_eq hj']

end SkeinStructure.Guts

end
