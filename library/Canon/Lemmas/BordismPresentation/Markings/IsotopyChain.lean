/-
Isotopic markings are joined by steps supported in discs.
-/
import Canon.Lemmas.BordismPresentation.Markings.VertexDisc
import Canon.Lemmas.MarkedSurface.Moves.SmallMotion
import Canon.Lemmas.MarkedSurface.Moves.Partition

/-!
# Fragmentation of isotopies of markings

A homeomorphism fixing the boundary and close to the identity moves a marking by finitely many
disc steps: first the vertices of its diagram are pushed to their images, then the diagram is
matched near its vertices and changed by crosscut moves.  Cutting an isotopy finely gives a
chain of disc steps between any two markings of one class.

## Main results

* `BordismPresentation.Markings.exists_chain_of_fixed`: small motions fixing the vertices.
* `BordismPresentation.Markings.exists_chain_of_small`: small motions.
* `BordismPresentation.Markings.exists_chain_isDiscStep`: isotopic markings.
-/

open scoped Manifold ContDiff Uniformity
open Set Metric Topology Filter MarkedSurface

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {g n : ℕ}

/-- A preconnected part of the diagram off the distinguished points which meets a curve or seam
lies in it. -/
theorem subset_piece_of_isPreconnected (M : Marking X) (hS : IsOfType S g n 0) {s A : Set S}
    (hs : IsPreconnected s) (hsub : s ⊆ ⋃₀ (M.curves ∪ M.seams) \ (M.points ∪ X.markedPoints))
    (hA : A ∈ M.curves ∪ M.seams) (hne : (s ∩ A).Nonempty) : s ⊆ A := by
  have := X.t2Space
  have hcl : ∀ B ∈ M.curves ∪ M.seams, IsClosed B := fun B hB => by
    obtain ⟨γ, hγ, rfl, -⟩ := exists_piecePath hB
    exact (isCompact_range hγ).isClosed
  have hfin : ((M.curves ∪ M.seams) \ {A}).Finite :=
    (M.finite_curves.union (finite_seams M hS)).subset sdiff_subset
  intro x hx
  by_contra hxA
  obtain ⟨B, hB, hxB⟩ := (hsub hx).1
  obtain ⟨y, hy, hyA, hyR⟩ := isPreconnected_closed_iff.1 hs A
    (⋃ B ∈ (M.curves ∪ M.seams) \ {A}, B) (hcl A hA)
    (hfin.isClosed_biUnion fun B hB => hcl B hB.1) (fun z hz => by
      obtain ⟨B, hB, hzB⟩ := (hsub hz).1
      by_cases h : B = A
      · exact Or.inl (h ▸ hzB)
      · exact Or.inr (mem_iUnion₂.2 ⟨B, ⟨hB, h⟩, hzB⟩))
    hne ⟨x, hx, mem_iUnion₂.2 ⟨B, ⟨hB, fun h => hxA ((mem_singleton_iff.1 h) ▸ hxB)⟩, hxB⟩⟩
  obtain ⟨B', hB', hyB'⟩ := mem_iUnion₂.1 hyR
  exact (hsub hy).2 (inter_subset_vertices hA hB'.1 (fun h => hB'.2 h.symm) ⟨hyA, hyB'⟩)

/-- A homeomorphism which keeps the diagram and fixes the distinguished points and a middle
point of each curve and seam keeps each of them. -/
theorem image_piece_eq (M : Marking X) (hS : IsOfType S g n 0) {T : S ≃ₜ S}
    (hT : T '' ⋃₀ (M.curves ∪ M.seams) = ⋃₀ (M.curves ∪ M.seams))
    (hV : ∀ x ∈ M.points ∪ X.markedPoints, T x = x) {A : Set S} (hA : A ∈ M.curves ∪ M.seams)
    {m : S} (hmA : m ∈ A) (hmV : m ∉ M.points ∪ X.markedPoints) (hm : T m = m) : T '' A = A := by
  have key : ∀ f : S ≃ₜ S, f '' ⋃₀ (M.curves ∪ M.seams) = ⋃₀ (M.curves ∪ M.seams) →
      (∀ x ∈ M.points ∪ X.markedPoints, f x = x) → f m = m → f '' A ⊆ A := by
    intro f hf hfV hfm
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxV : x ∈ M.points ∪ X.markedPoints
    · rwa [hfV x hxV]
    refine subset_piece_of_isPreconnected M hS
      ((isPreconnected_piece_diff hA).image f f.continuous.continuousOn) ?_ hA
      ⟨m, ⟨m, ⟨hmA, hmV⟩, hfm⟩, hmA⟩ (mem_image_of_mem f ⟨hx, hxV⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hf.subset (mem_image_of_mem f ⟨A, hA, hy.1⟩),
      fun h => hy.2 (f.injective (hfV _ h) ▸ h)⟩
  refine (key T hT hV hm).antisymm fun x hx => ⟨T.symm x, ?_, T.apply_symm_apply x⟩
  refine key T.symm ?_ (fun y hy => by rw [T.symm_apply_eq, hV y hy])
    (by rw [T.symm_apply_eq, hm]) (mem_image_of_mem _ hx)
  rw [T.image_symm]
  conv_lhs => rw [← hT, T.preimage_image]

variable [FiniteDimensional ℝ E]

/-- **Small motions fixing the vertices.**  A homeomorphism close to the identity which fixes
the boundary and the vertices of the diagram of a marking moves it by disc steps. -/
theorem exists_chain_of_fixed (M : Marking X) (hS : IsOfType S g n 0) {Q : Set S} (hQ : Q.Finite)
    (hVQ : M.points ∪ X.markedPoints ⊆ Q)
    (hmid : ∀ A ∈ M.curves ∪ M.seams, ∃ m ∈ A, m ∈ Q ∧ m ∉ M.points ∪ X.markedPoints)
    (hL : IsSimpleDiagram Q (⋃₀ (M.curves ∪ M.seams))) :
    ∃ V ∈ 𝓝ˢ (diagonal S), ∀ σ : S ≃ₜ S, (∀ x ∈ I.boundary S, σ x = x) → (∀ x ∈ Q, σ x = x) →
      (∀ x, (x, σ x) ∈ V) →
      ∀ N : Marking X, Marking.IsImage σ M N → Relation.ReflTransGen IsDiscStep M N := by
  classical
  have := X.t2Space
  have := X.compactSpace
  set L := ⋃₀ (M.curves ∪ M.seams) with hLdef
  obtain ⟨U, hU, hUdisj⟩ := hQ.t2_separation
  have hdiscs : ∀ q ∈ Q, ∃ W D : Set S, IsOpen W ∧ IsPreconnected W ∧ q ∈ W ∧ W ⊆ D ∧ D ⊆ U q ∧
      IsCompact D ∧ IsConnected (D \ I.boundary S) ∧
      {c | c ∈ M.curves ∧ (c ∩ D).Nonempty}.Subsingleton ∧
      ∀ G : S ≃ₜ S, ∀ A : Set S, IsCompact A → A ⊆ W → (∀ x, x ∉ A → G x = x) → G q = q →
        ∃ u : S ≃ₜ S, Homeomorph.IsotopicThrough (Homeomorph.fixing (Dᶜ ∪ I.boundary S)) u 1 ∧
          u q = q ∧ ∀ x ∈ L, u x = G x := by
    intro q hq
    obtain ⟨O, hO, hone⟩ := exists_nhds_subsingleton M q
    obtain ⟨W, D, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_vertexDisc hS X hL.1 hq
      (inter_mem ((hU q).2.mem_nhds (hU q).1) hO)
    exact ⟨W, D, h1, h2, h3, h4, h5.trans inter_subset_left, h6, h7, hone.anti fun c hc =>
      ⟨hc.1, hc.2.mono (inter_subset_inter_right _ (h5.trans inter_subset_right))⟩, h8⟩
  choose! W D hWo hWc hqW hWD hDU hDc hDconn hone hmove using hdiscs
  have hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → Disjoint (D q) (D q') := fun q hq q' hq' hne =>
    (hUdisj hq hq' hne).mono (hDU q hq) (hDU q' hq')
  have hWdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → Disjoint (W q) (W q') := fun q hq q' hq' hne =>
    (hdisj q hq q' hq' hne).mono (hWD q hq) (hWD q' hq')
  obtain ⟨V, hV, hVσ⟩ := exists_nhdsSet_forall_chain_isCrosscutMove hQ hL
    (isOpen_biUnion hWo) fun q hq => mem_iUnion₂.2 ⟨q, hq, hqW q hq⟩
  refine ⟨V, hV, fun σ hσb hσQ hσV N hN => ?_⟩
  obtain ⟨G, k, Λ, hGQ, ⟨A, hA, hAW, hG⟩, hΛ0, hΛk, hΛ⟩ := hVσ σ hσQ hσV
  -- the homeomorphism keeps each vertex set
  have hGW : ∀ q ∈ Q, G '' W q = W q := by
    intro q hq
    have key : ∀ f : S ≃ₜ S, (∀ x, x ∉ A → f x = x) → f q = q → f '' W q ⊆ W q := by
      intro f hf hfq
      refine ((hWc q hq).image f f.continuous.continuousOn).subset_left_of_subset_union
        (v := ⋃ q' ∈ Q \ {q}, W q') (hWo q hq)
        (isOpen_biUnion fun q' hq' => hWo q' hq'.1)
        (disjoint_iUnion₂_right.2 fun q' hq' => hWdisj q hq q' hq'.1 (Ne.symm hq'.2))
        ?_ ⟨q, ⟨q, hqW q hq, hfq⟩, hqW q hq⟩
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxA : x ∈ A
      · obtain ⟨q', hq', hfx⟩ := mem_iUnion₂.1
          (hAW (apply_mem_of_forall_notMem f hf hxA))
        by_cases h : q' = q
        · exact Or.inl (h ▸ hfx)
        · exact Or.inr (mem_iUnion₂.2 ⟨q', ⟨hq', h⟩, hfx⟩)
      · rw [hf x hxA]
        exact Or.inl hx
    refine (key G hG (hGQ q hq)).antisymm fun x hx => ⟨G.symm x, ?_, G.apply_symm_apply x⟩
    exact key G.symm (fun y hy => by rw [G.symm_apply_eq, hG y hy])
      (by rw [G.symm_apply_eq, hGQ q hq]) (mem_image_of_mem _ hx)
  -- the moves at the vertices
  have hmoves : ∀ q ∈ Q, ∃ u : S ≃ₜ S,
      Homeomorph.IsotopicThrough (Homeomorph.fixing ((D q)ᶜ ∪ I.boundary S)) u 1 ∧
      u q = q ∧ ∀ x ∈ L, x ∈ D q → u x = G x := by
    intro q hq
    set R := ⋃ q' ∈ Q \ {q}, W q' with hR
    have hA' : A \ R ⊆ W q := fun x hx => by
      obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1 (hAW hx.1)
      by_cases h : q' = q
      · exact h ▸ hxq'
      · exact absurd (mem_iUnion₂.2 ⟨q', ⟨hq', h⟩, hxq'⟩) hx.2
    have hNfix : ∀ x ∈ (⋃ q' ∈ Q \ {q}, D q')ᶜ, x ∉ W q → G x = x := fun x hx hxW => hG x
      fun hxA => hxW (hA' ⟨hxA, fun hxR => by
        obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1 hxR
        exact hx (mem_iUnion₂.2 ⟨q', hq', hWD q' hq'.1 hxq'⟩)⟩)
    obtain ⟨Gq, hGq, hGqW⟩ := exists_homeomorph_restrict G (W := W q)
      (N := (⋃ q' ∈ Q \ {q}, D q')ᶜ)
      ((hQ.subset sdiff_subset).isClosed_biUnion fun q' hq' =>
        (hDc q' hq'.1).isClosed).isOpen_compl
      ((closure_minimal (hWD q hq) (hDc q hq).isClosed).trans fun x hx h => by
        obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hdisj q hq q' hq'.1 (Ne.symm hq'.2)) hx hxq')
      (hGW q hq) hNfix
    obtain ⟨u, hu, huq, huL⟩ := hmove q hq Gq (A \ R)
      (hA.diff (isOpen_biUnion fun q' hq' => hWo q' hq'.1)) hA' (fun x hx => by
        by_cases hxW : x ∈ W q
        · rw [hGqW x hxW]
          refine hG x fun hxA => hx ⟨hxA, fun hxR => ?_⟩
          obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1 hxR
          exact disjoint_left.1 (hWdisj q hq q' hq'.1 (Ne.symm hq'.2)) hxW hxq'
        · exact hGq x hxW)
      (by rw [hGqW q (hqW q hq), hGQ q hq])
    refine ⟨u, hu, huq, fun x hxL hxD => (huL x hxL).trans ?_⟩
    by_cases hxW : x ∈ W q
    · exact hGqW x hxW
    · refine (hGq x hxW).trans (hNfix x ?_ hxW).symm
      intro h
      obtain ⟨q', hq', hxq'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hdisj q hq q' hq'.1 (Ne.symm hq'.2)) hxD hxq'
  choose! u hu huq huG using hmoves
  have hmem : ∀ q, q ∈ hQ.toFinset ↔ q ∈ Q := fun q => hQ.mem_toFinset
  obtain ⟨w, N₀, hw, hwD, hwout, hN₀, hchain₀⟩ := exists_chain_of_discs M hQ.toFinset D u
    (fun q hq q' hq' => hdisj q ((hmem q).1 hq) q' ((hmem q').1 hq'))
    (fun q hq => ⟨hDc q ((hmem q).1 hq), hDconn q ((hmem q).1 hq), hone q ((hmem q).1 hq)⟩)
    fun q hq => hu q ((hmem q).1 hq)
  have hwG : ∀ x ∈ L ∪ Q, w x = G x := by
    intro x hx
    by_cases h : ∃ q ∈ Q, x ∈ D q
    · obtain ⟨q, hq, hxq⟩ := h
      rw [hwD q ((hmem q).2 hq) x hxq]
      rcases hx with hx | hx
      · exact huG q hq x hx hxq
      · obtain rfl : x = q := by_contra fun hne =>
          disjoint_left.1 (hUdisj hx hq hne) (hU x).1 (hDU q hq hxq)
        rw [huq x hq, hGQ x hq]
    · rw [hwout x fun q hq hxq => h ⟨q, (hmem q).1 hq, hxq⟩]
      refine (hG x fun hxA => ?_).symm
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hAW hxA)
      exact h ⟨q, hq, hWD q hq hxq⟩
  -- the crosscut moves
  have hsteps : ∀ i ≤ k, ∃ (w : S ≃ₜ S) (N : Marking X),
      Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) w 1 ∧
      (∀ q ∈ Q, w q = q) ∧ w '' L = Λ i ∧ Marking.IsImage w M N ∧
      Relation.ReflTransGen IsDiscStep M N := by
    intro i
    induction i with
    | zero =>
      exact fun _ => ⟨w, N₀, hw, fun q hq => (hwG q (Or.inr hq)).trans (hGQ q hq),
        (image_congr fun x hx => hwG x (Or.inl hx)).trans hΛ0.symm, hN₀, hchain₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨w, Ni, hw, hwQ, hwL, hNi, hchain⟩ := ih (by omega)
      obtain ⟨B, C, hmv⟩ := hΛ i (by omega)
      obtain ⟨v, hv, hvL⟩ := hmv.exists_homeomorph
      obtain ⟨e, he⟩ := hmv.chart
      have hBb : ∀ x ∈ B, x ∉ I.boundary S := fun x hx =>
        notMem_boundary_of_planarChart X e (he hx)
      have hv' : Homeomorph.IsotopicThrough (Homeomorph.fixing (Bᶜ ∪ I.boundary S)) v 1 :=
        isotopicThrough_fixing_mono (by
          rintro x (hx | hx) h
          · exact hx h.1
          · exact hBb x h.1 hx)
          (isotopicThrough_of_isDisk hmv.isDisk (hmv.isDisk.isOpen_diff_of_subset_source e he) hv)
      obtain ⟨f, hf, hfB, -⟩ := hmv.isDisk
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      have hBconn : IsConnected B := by
        have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
          isConnected_iff_connectedSpace.1 (isConnected_closedBall zero_le_one)
        exact hfB ▸ isConnected_range hf.continuous
      have hBc : IsCompact B := hfB ▸ isCompact_range hf.continuous
      have hvb := isotopicThrough_fixing_mono subset_union_right hv'
      obtain ⟨N', hN'⟩ := exists_isImage Ni hvb
      refine ⟨v * w, N', hvb.mul_one hw, fun q hq => ?_, ?_, hNi.trans hN',
        hchain.tail ⟨B, hBc, ?_, ?_, v, hv', hN'⟩⟩
      · rw [Homeomorph.mul_apply, hwQ q hq]
        exact hv q fun h => disjoint_left.1 hmv.disjoint h.1 hq
      · rw [show ⇑(v * w) = v ∘ w from funext fun x => Homeomorph.mul_apply v w x, image_comp,
          hwL, hvL]
      · rwa [Disjoint.sdiff_eq_left (disjoint_left.2 hBb)]
      · -- the disc meets at most one curve
        obtain ⟨a, b, -, -, harc, -⟩ := hmv.arcs
        rw [← hwL] at harc
        have hs : IsPreconnected (w.symm '' (w '' L ∩ B)) :=
          harc.isPreconnected.image _ w.symm.continuous.continuousOn
        have hsV : w.symm '' (w '' L ∩ B) ⊆ L \ (M.points ∪ X.markedPoints) := by
          rintro _ ⟨x, ⟨⟨y, hy, rfl⟩, hx⟩, rfl⟩
          rw [w.symm_apply_apply]
          exact ⟨hy, fun h => disjoint_left.1 hmv.disjoint hx (by
            rw [hwQ y (hVQ h)]; exact hVQ h)⟩
        rintro _ ⟨hc, hcB⟩ _ ⟨hc', hc'B⟩
        rw [hNi.1] at hc hc'
        obtain ⟨c, hc, rfl⟩ := hc
        obtain ⟨c', hc', rfl⟩ := hc'
        have hmeets : ∀ c ∈ M.curves, (w '' c ∩ B).Nonempty →
            (w.symm '' (w '' L ∩ B) ∩ c).Nonempty := by
          rintro c hc ⟨_, ⟨y, hy, rfl⟩, hyB⟩
          exact ⟨y, ⟨w y, ⟨mem_image_of_mem w ⟨c, Or.inl hc, hy⟩, hyB⟩, w.symm_apply_apply y⟩, hy⟩
        have h1 := subset_piece_of_isPreconnected M hS hs hsV (Or.inl hc) (hmeets c hc hcB)
        obtain ⟨z, hz, hzc'⟩ := hmeets c' hc' hc'B
        by_contra hne
        exact disjoint_left.1 (M.pairwise_disjoint hc hc' fun h => hne (by rw [h])) (h1 hz) hzc'
  -- the last marking is the image under the given homeomorphism
  obtain ⟨w, Nk, hw, hwQ, hwL, hNk, hchain⟩ := hsteps k le_rfl
  have hpiece : ∀ A ∈ M.curves ∪ M.seams, σ '' A = w '' A := by
    intro A hA
    obtain ⟨m, hmA, hmQ, hmV⟩ := hmid A hA
    have hfix : ∀ x ∈ Q, (w⁻¹ * σ) x = x := fun x hx => by
      rw [Homeomorph.mul_apply, hσQ x hx, Homeomorph.inv_def, w.symm_apply_eq, hwQ x hx]
    have hT : (w⁻¹ * σ) '' L = L := by
      rw [show ⇑(w⁻¹ * σ) = w.symm ∘ σ from funext fun x => Homeomorph.mul_apply w⁻¹ σ x,
        image_comp, ← hΛk, ← hwL, w.image_symm, w.preimage_image]
    have h := image_piece_eq M hS hT (fun x hx => hfix x (hVQ hx)) hA hmA hmV (hfix m hmQ)
    conv_rhs => rw [← h]
    rw [← image_comp]
    exact image_congr fun x _ => (w.apply_symm_apply (σ x)).symm
  have hN' : Marking.IsImage σ M Nk := by
    refine ⟨hNk.1.trans (image_congr fun c hc => (hpiece c (Or.inl hc)).symm),
      hNk.2.1.trans (image_congr fun p hp => ?_),
      hNk.2.2.trans (image_congr fun A hA => (hpiece A (Or.inr hA)).symm)⟩
    rw [hwQ p (hVQ (Or.inl hp)), hσQ p (hVQ (Or.inl hp))]
  rwa [isImage_unique hN hN']

/-- **Small motions.**  A homeomorphism fixing the boundary and close to the identity moves a
marking by disc steps. -/
theorem exists_chain_of_small (M : Marking X) (hS : IsOfType S g n 0) :
    ∃ V ∈ 𝓝ˢ (diagonal S), ∀ σ : S ≃ₜ S, (∀ x ∈ I.boundary S, σ x = x) →
      (∀ x, (x, σ x) ∈ V) →
      ∀ N : Marking X, Marking.IsImage σ M N → Relation.ReflTransGen IsDiscStep M N := by
  classical
  have := X.t2Space
  have := X.compactSpace
  let _ := uniformSpaceOfCompactR1 (γ := S)
  obtain ⟨Q, hQ, hVQ, hmid, hL⟩ := exists_diagram M hS
  obtain ⟨V₁, hV₁, hchain₁⟩ := exists_chain_of_fixed M hS hQ hVQ hmid hL
  rw [nhdsSet_diagonal_eq_uniformity] at hV₁
  obtain ⟨U₂, hU₂, hU₂symm, hU₂comp⟩ := comp_symm_of_uniformity hV₁
  have hQ' : {q ∈ Q | q ∉ I.boundary S}.Finite := hQ.subset fun q hq => hq.1
  obtain ⟨O, hO, hOdisj⟩ := hQ.t2_separation
  have hdiscs : ∀ q ∈ {q ∈ Q | q ∉ I.boundary S}, ∃ W D : Set S, IsOpen W ∧ q ∈ W ∧
      W ⊆ D ∧ D ⊆ O q ∧ IsCompact D ∧ IsConnected (D \ I.boundary S) ∧
      {c | c ∈ M.curves ∧ (c ∩ D).Nonempty}.Subsingleton ∧ D ×ˢ D ⊆ U₂ ∧
      ∀ y ∈ W, ∃ u : S ≃ₜ S, u q = y ∧
        Homeomorph.IsotopicThrough (Homeomorph.fixing (Dᶜ ∪ I.boundary S)) u 1 := by
    intro q hq
    obtain ⟨O₁, hO₁, hone⟩ := exists_nhds_subsingleton M q
    have hU : U₂ ∈ 𝓝 (q, q) := nhds_le_uniformity q hU₂
    rw [nhds_prod_eq, mem_prod_iff] at hU
    obtain ⟨a, ha, b, hb, hab⟩ := hU
    obtain ⟨W, D, h1, h2, h2', h3, h4, h5, h6⟩ := exists_pushDisc X hq.2
      (inter_mem (inter_mem ((hO q).2.mem_nhds (hO q).1) hO₁) (inter_mem ha hb))
    exact ⟨W, D, h1, h2, h2', h3.trans (inter_subset_left.trans inter_subset_left), h4, h5,
      hone.anti fun c hc => ⟨hc.1, hc.2.mono (inter_subset_inter_right _
        (h3.trans (inter_subset_left.trans inter_subset_right)))⟩,
      fun p hp => hab ⟨((h3 hp.1).2).1, ((h3 hp.2).2).2⟩, h6⟩
  choose! W D hWo hqW hWD hDO hDc hDconn hone hDU hpush using hdiscs
  refine ⟨U₂ ∩ ⋂ q ∈ {q ∈ Q | q ∉ I.boundary S}, {p : S × S | p.1 ∈ ({q} : Set S) → p.2 ∈ W q},
    inter_mem (by rwa [nhdsSet_diagonal_eq_uniformity]) ((biInter_mem hQ').2 fun q hq =>
      mem_nhdsSet_diagonal_of_subset isClosed_singleton (hWo q hq)
        (singleton_subset_iff.2 (hqW q hq))), fun σ hσb hσV N hN => ?_⟩
  have hpushes : ∀ q ∈ {q ∈ Q | q ∉ I.boundary S}, ∃ u : S ≃ₜ S, u q = σ q ∧
      Homeomorph.IsotopicThrough (Homeomorph.fixing ((D q)ᶜ ∪ I.boundary S)) u 1 := fun q hq =>
    hpush q hq (σ q) ((mem_iInter₂.1 (hσV q).2 q hq) rfl)
  choose! u huq hu using hpushes
  have hmem : ∀ q, q ∈ hQ'.toFinset ↔ q ∈ {q ∈ Q | q ∉ I.boundary S} :=
    fun q => hQ'.mem_toFinset
  obtain ⟨d, M₁, hd, hdD, hdout, hM₁, hchain⟩ := exists_chain_of_discs M hQ'.toFinset D u
    (fun q hq q' hq' hne => (hOdisj ((hmem q).1 hq).1 ((hmem q').1 hq').1 hne).mono
      (hDO q ((hmem q).1 hq)) (hDO q' ((hmem q').1 hq')))
    (fun q hq => ⟨hDc q ((hmem q).1 hq), hDconn q ((hmem q).1 hq), hone q ((hmem q).1 hq)⟩)
    fun q hq => hu q ((hmem q).1 hq)
  -- the pushes match the vertices and stay close to the identity
  have hdQ : ∀ q ∈ Q, d q = σ q := fun q hq => by
    by_cases hqb : q ∈ I.boundary S
    · rw [hd.mem_left q hqb, hσb q hqb]
    · rw [hdD q ((hmem q).2 ⟨hq, hqb⟩) q (hWD q ⟨hq, hqb⟩ (hqW q ⟨hq, hqb⟩)), huq q ⟨hq, hqb⟩]
  have hdU : ∀ y, (y, d y) ∈ U₂ := fun y => by
    by_cases h : ∃ q ∈ hQ'.toFinset, y ∈ D q
    · obtain ⟨q, hq, hy⟩ := h
      rw [hdD q hq y hy]
      exact hDU q ((hmem q).1 hq) ⟨hy, apply_mem_of_forall_notMem (u q)
        (fun z hz => (hu q ((hmem q).1 hq)).mem_left z (Or.inl hz)) hy⟩
    · rw [hdout y fun q hq hy => h ⟨q, hq, hy⟩]
      exact refl_mem_uniformity hU₂
  obtain ⟨N₁, hN₁⟩ := exists_isImage N hd.inv_one
  refine hchain.trans (chain_image (hchain₁ (d⁻¹ * σ) (fun x hx => ?_) (fun q hq => ?_)
    (fun y => ?_) N₁ (hN.trans hN₁)) hd hM₁ (by simpa using hN₁.symm))
  · rw [Homeomorph.mul_apply, hσb x hx]
    exact (Homeomorph.fixing (I.boundary S)).inv_mem hd.mem_left x hx
  · rw [Homeomorph.mul_apply, ← hdQ q hq, Homeomorph.inv_def, d.symm_apply_apply]
  · refine hU₂comp (SetRel.prodMk_mem_comp (hσV y).1 (hU₂symm ?_))
    have := hdU ((d⁻¹ * σ) y)
    rwa [Homeomorph.mul_apply, Homeomorph.inv_def, d.apply_symm_apply] at this

/-- **Isotopic markings are joined by disc steps.** -/
theorem exists_chain_isDiscStep (hS : IsOfType S g n 0) {M N : Marking X}
    (h : M.toClass = N.toClass) : Relation.ReflTransGen IsDiscStep M N := by
  have := X.t2Space
  have := X.compactSpace
  obtain ⟨V, hV, hsmall⟩ := exists_chain_of_small M hS
  obtain ⟨⟨f, hf⟩, hfiso, hfM⟩ := (Quotient.exact h : Marking.Isotopic M N)
  obtain ⟨F, hF0, hF1, hF⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hfiso).symm
  choose k hk hkF using hF
  have hkc : Continuous fun p : unitInterval × S => k p.1 p.2 := by
    convert F.continuous using 1
    exact funext fun p => hkF p.1 p.2
  have hk0 : k 0 = 1 := Homeomorph.ext fun x => by rw [hkF 0 x, hF0]
  have hk1 : k 1 = f := Homeomorph.ext fun x => by rw [hkF 1 x, hF1]
  have hkiso : ∀ t,
      Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) (k t) 1 := fun t =>
    (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => F (p.1 * t, p.2), by fun_prop⟩,
      fun x => by simp [hF0], fun x => by simp [hkF], fun s => ⟨k (s * t), hk _,
        fun x => by simp [hkF]⟩⟩).symm
  obtain ⟨m, t, ht0, htm, ht⟩ := exists_partition_forall_mem k hkc hV
  have key : ∀ i ≤ m, ∀ P : Marking X, Marking.IsImage (k (t i)) M P →
      Relation.ReflTransGen IsDiscStep M P := by
    intro i
    induction i with
    | zero =>
      intro _ P hP
      rw [ht0, hk0] at hP
      rw [isImage_unique (Marking.isImage_one M) hP]
    | succ i ih =>
      intro hi P hP
      have hτ : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S))
          ((k (t i))⁻¹ * k (t (i + 1))) 1 := (hkiso _).inv_one.mul_one (hkiso _)
      obtain ⟨P₁, hP₁⟩ := exists_isImage M hτ
      obtain ⟨P₀, hP₀⟩ := exists_isImage M (hkiso (t i))
      have hsm := hsmall _ hτ.mem_left (fun x => by simpa [Homeomorph.inv_def] using ht i hi x)
        P₁ hP₁
      obtain ⟨P₂, hP₂⟩ := exists_isImage P₁ (hkiso (t i))
      have h12 : P₂ = P := isImage_unique (hP₁.trans hP₂) (by
        rwa [← mul_assoc, mul_inv_cancel, one_mul])
      exact (ih (by omega) P₀ hP₀).trans (chain_image hsm (hkiso _) hP₀ (h12 ▸ hP₂))
  exact key m le_rfl N (by rw [htm, hk1]; exact hfM)

end BordismPresentation.Markings
