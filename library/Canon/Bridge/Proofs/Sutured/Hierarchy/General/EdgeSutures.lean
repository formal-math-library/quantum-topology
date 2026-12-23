import Canon.Bridge.Proofs.Sutured.Hierarchy.General.NoCoherentLeaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.DiscChild
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Sutures on every component of the edge through a cut

If every component of the edge of a piece has a suture and a sheet has no coherent leaf, every
component of the edge of each child has a suture: one on which the cut suture function had one
sign would lie, below a small height, over a coherent leaf. So no part of the edge of such a child
has a sphere.

The manifold need not be simply connected, the edge need not be connected and the piece need not be
taut.

## Main definitions

* `Canon.Sutured.Piece.HasEdgeSutures`

## Main results

* `Canon.Sutured.Piece.IsChildOfWidth.hasEdgeSutures`
* `Canon.Sutured.Piece.HasEdgeSutures.sphereFree`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace Piece

/-- Every component of the edge contains a suture. -/
def HasEdgeSutures (P : Piece N) : Prop :=
  ∀ x ∈ P.edge, (connectedComponentIn P.edge x ∩ P.sutures).Nonempty

end Piece

open Piece

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

namespace CutCollar.Bounds.IsFine

variable {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}
  (hB : B.IsFine c ε)
include hB

omit [IsManifold (𝓡 3) ∞ N] in
/-- A connected part of the edge of a fine cut with positive cut suture function comes down to the
small height: above it, it would be a copy of an open and compact part of the sheet. -/
private theorem exists_height_le_of_meetsEdge (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) {K U : Set N}
    (hK : IsConnected K) (hKc : IsCompact K) (hU : IsOpen U)
    (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U) (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) :
    ∃ z ∈ K, P.height z ≤ c := by
  by_contra! hhigh
  obtain ⟨E, -, hEh⟩ := hB.exists_copy_pos hφ
  have hA : MapsTo id K {z | z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} := fun z hz =>
    ⟨⟨(hKU.subset hz).1, (hhigh z hz).le⟩, hpos z hz⟩
  -- the copy of the part
  set T : Set (P.sheetAbove φ c) := E '' {w | w.1 ∈ K}
  have hTc : IsCompact T := by
    refine IsCompact.image (Subtype.isCompact_iff.2 ?_) E.continuous
    rwa [show Subtype.val '' {w : {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} | w.1 ∈ K} = K
      from Set.ext fun z => ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hz => ⟨⟨z, hA hz⟩, hz, rfl⟩⟩]
  obtain ⟨V, hV, hVT⟩ : ∃ V : Set N, IsOpen V ∧ Subtype.val ⁻¹' V = T := by
    refine isOpen_induced_iff.1 (E.isOpenMap _ ?_)
    rw [show {w : {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} | w.1 ∈ K} = Subtype.val ⁻¹' U
      from Set.ext fun w => ⟨fun h => (hKU.subset h).2, fun h => hKU.symm.subset ⟨w.2.1.1, h⟩⟩]
    exact hU.preimage continuous_subtype_val
  have hTh : ∀ w ∈ T, c < P.height w.1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact (show c ≤ P.height (E v).1 from (E v).2.2).lt_of_ne fun h =>
      (hhigh v.1 hv).ne' ((hEh v).1 h.symm)
  -- it is open and closed in the sheet
  obtain ⟨z, hz⟩ := hK.nonempty
  set y := E ⟨z, hA hz⟩
  have hyT : y ∈ T := mem_image_of_mem E hz
  obtain ⟨u, hu, hu0⟩ := hm y.1 y.2.1
  obtain ⟨v, hv, ⟨hvV, hvc⟩, hvT⟩ := isPreconnected_connectedComponentIn
    (V ∩ {x | c < P.height x}) (Subtype.val '' T)ᶜ
    (hV.inter (isOpen_lt continuous_const P.continuous_height))
    (hTc.image continuous_subtype_val).isClosed.isOpen_compl
    (fun x _ => (em (x ∈ Subtype.val '' T)).imp
      (by rintro ⟨w, hw, rfl⟩; exact ⟨hVT.ge hw, hTh w hw⟩) id)
    ⟨y.1, mem_connectedComponentIn y.2.1, hVT.ge hyT, hTh y hyT⟩
    ⟨u, hu, fun ⟨w, hw, hwu⟩ => by
      have := hTh w hw
      rw [hwu, show P.height u = 0 from hu0] at this
      linarith [hB.height_pos]⟩
  exact hvT ⟨⟨v, connectedComponentIn_subset _ _ hv, le_of_lt hvc⟩, hVT.le hvV, rfl⟩

variable [SigmaCompactSpace N]

/-- A connected part of the edge of a fine cut with positive cut suture function lies over a
coherent leaf of the plus part, when every component of the edge has a suture. -/
theorem exists_coherent_leaf_of_cutSign_pos (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hE : P.HasEdgeSutures) {K U : Set N} (hK : IsConnected K)
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U)
    (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) :
    ∃ L, P.IsLeaf φ L ∧ L ⊆ P.rPlus ∧ ∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, (φ y).im < 0 := by
  have hBt := hB.toIsThin
  obtain ⟨w, hw, hwc⟩ := hB.exists_height_le_of_meetsEdge hφ hm hK hKc hU hKU hpos
  set F := connectedComponentIn (P.cutBelow φ c ε) w
  have hwG : w ∈ P.cutBelow φ c ε := ⟨(hKU.subset hw).1, hwc⟩
  have hFK : F ⊆ K := fun v hv => by
    by_contra hvK
    obtain ⟨u, huF, huU, huK⟩ := isPreconnected_connectedComponentIn U Kᶜ hU
      hKc.isClosed.isOpen_compl
      (fun u _ => (em (u ∈ K)).elim (fun h => .inl (hKU.subset h).2) .inr)
      ⟨w, mem_connectedComponentIn hwG, (hKU.subset hw).2⟩ ⟨v, hv, hvK⟩
    exact huK (hKU.symm.subset ⟨(connectedComponentIn_subset _ _ huF).1, huU⟩)
  -- the feet have positive suture function
  have hσ : ∀ x ∈ C.feet c ε F, 0 < P.sign x.1 := fun x hx =>
    hB.sign_pos_of_component hφ (fun z hz h => absurd (hpos z (hFK hz)) h.not_gt) hx
  -- a component of the edge has a suture, so the feet are not all of it
  obtain ⟨v, hv, hvc⟩ : ∃ v ∈ F, P.height v = c := by
    by_contra! hno
    obtain ⟨O, hO, hFO⟩ := hB.exists_isOpen_feet_component hφ hwG
    obtain ⟨f, hf⟩ := hBt.exists_homeomorph_feet hφ (connectedComponentIn_subset _ _ : F ⊆ _)
    set F' := C.feet c ε F
    have hopen : IsOpen F' := by
      rw [show F' = {x | ε / c < cutGauge φ x.1} ∩ O from Set.ext fun x =>
        ⟨fun hx => ⟨(hFO.subset hx).1.lt_of_ne fun h => by
          obtain ⟨z, hz, hxz⟩ := hx
          obtain ⟨x', hx', -, hge⟩ := hBt.exists_foot (connectedComponentIn_subset _ _ hz)
          rw [hx'.foot_unique hxz] at hge
          exact hno z hz (hge.2 h.symm), (hFO.subset hx).2⟩,
        fun hx => hFO.symm.subset ⟨le_of_lt (show ε / c < cutGauge φ x.1 from hx.1), hx.2⟩⟩]
      exact (isOpen_lt continuous_const ((contMDiff_cutGauge hφ.contMDiff).continuous.comp
        continuous_subtype_val)).inter hO
    have hcpt : IsCompact F' := by
      obtain ⟨hcl, -⟩ := (hB.isLevelPart_below hφ).exists_isOpen_component (x := w) hwG
      have : CompactSpace F := isCompact_iff_compactSpace.1
        ((hB.isLevelPart_below hφ).isCompact.of_isClosed_subset hcl
          (connectedComponentIn_subset _ _))
      exact isCompact_iff_compactSpace.2 f.compactSpace
    obtain ⟨x, hx⟩ : F'.Nonempty := ⟨_, (f ⟨w, mem_connectedComponentIn hwG⟩).2⟩
    obtain ⟨a, ha, has⟩ := hE x.1 x.2
    rw [connectedComponentIn_eq_image x.2] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact (hσ a' (IsClopen.connectedComponent_subset ⟨hcpt.isClosed, hopen⟩ hx ha')).ne' has.2
  have hside : ∀ z ∈ F, P.height z = c → 0 < -1 * (φ z).im := fun z hz hzc => by
    rw [neg_one_mul, neg_pos]
    exact neg_of_mul_neg_right (hB.cutSign_mul_im_neg hφ (hKU.subset (hFK hz)).1
      (by linarith [hB.height_pos])) (hpos z (hFK hz)).le
  obtain ⟨L, -, hL, ⟨hLR, hco⟩, -⟩ :=
    hB.exists_leaf_component hN hφ hσ (Or.inr rfl) hside ⟨v, hv, hvc⟩
  exact ⟨L, hL, hLR, fun p hp => (hco p hp).mono fun y hy => by linarith⟩

end CutCollar.Bounds.IsFine

namespace Piece

variable [SigmaCompactSpace N] {P Q : Piece N} {φ : N → ℂ} {ε : ℝ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Exchanging the parts of the edge keeps a suture in every component of the edge. -/
theorem HasEdgeSutures.neg (hE : P.HasEdgeSutures) : P.neg.HasEdgeSutures := fun x hx => by
  rw [sutures_neg]
  exact hE x hx

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The conjugate of a sheet without coherent leaf has none on the exchanged piece. -/
theorem HasNoCoherentLeaf.neg (h : P.HasNoCoherentLeaf φ) :
    P.neg.HasNoCoherentLeaf (starRingEnd ℂ ∘ φ) := by
  intro a ha L hL hside hco
  obtain ⟨x, hx, hd, hne⟩ := hL
  rw [rPlus_neg, rMinus_neg, rim_neg] at hx
  rw [sutures_neg] at hd
  rw [rim_neg] at hne
  refine h (-a) (by rcases ha with rfl | rfl <;> norm_num) L ⟨x, hx.symm, hd, hne⟩
    (fun y hy => ?_) fun p hp => ?_
  · have := hside y hy
    rwa [show P.neg.sign y = -P.sign y from rfl, ← neg_mul_comm] at this
  · filter_upwards [hco p (by rwa [rim_neg])] with y hy
    rwa [comp_apply, Complex.conj_im, ← neg_mul_comm] at hy

/-- No connected part of the edge of an admissible cut has positive cut suture function, if the
sheet has no coherent leaf and every component of the edge has a suture. -/
private theorem HasEdgeSutures.exists_cutSign_nonpos (hE : P.HasEdgeSutures)
    (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hleaf : P.HasNoCoherentLeaf φ) (h : P.IsAdmissibleWidth φ ε) {K U : Set N}
    (hK : IsConnected K) (hKc : IsCompact K) (hU : IsOpen U)
    (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U) : ∃ z ∈ K, P.cutSign φ z ≤ 0 := by
  by_contra! hpos
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hsmall⟩ := B.exists_isFine hφ
  obtain ⟨ε₀, hε₀, hfine⟩ := hsmall c ⟨hc, le_rfl⟩
  obtain ⟨e, -, he, hsign, -⟩ := h.exists_homeomorph hφ ⟨lt_min h.1 hε₀, min_le_left _ _⟩
  obtain ⟨L, hL, hLR, hco⟩ := (hfine _ ⟨lt_min h.1 hε₀,
    min_le_right _ _⟩).exists_coherent_leaf_of_cutSign_pos hN hφ hm hE
      (hK.image e e.continuous.continuousOn) (hKc.image e.continuous) (e.isOpenMap U hU)
      (by rw [hKU, image_inter e.injective, he]) (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hsign z (hKU.subset hz).1).1.2 (hpos z hz))
  exact hleaf 1 (Or.inl rfl) L hL (fun y hy => by simpa using (hLR hy).2) fun p hp =>
    (hco p hp).mono fun y hy => by simpa using hy

/-- Every component of the edge of a child has a suture, if every component of the edge of the
piece has one and the sheet has no coherent leaf. -/
theorem IsChildOfWidth.hasEdgeSutures (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hE : P.HasEdgeSutures) (hleaf : P.HasNoCoherentLeaf φ)
    (hc : P.IsChildOfWidth φ ε Q) : Q.HasEdgeSutures := by
  intro x hx
  by_contra hno
  set K := connectedComponentIn Q.edge x
  have hKE : K ⊆ Q.edge := connectedComponentIn_subset _ _
  have hK : IsConnected K := isConnected_connectedComponentIn_iff.2 hx
  have hKc : IsCompact K := Q.isCompact_edge.of_isClosed_subset
    (isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (Q.isCompact_edge.isClosed.closure_subset_iff.2 hKE))) hKE
  -- a component of the edge of the child is open in the zero set of the cut height
  obtain ⟨U, hU, hKU⟩ : ∃ U, IsOpen U ∧ K = {z | P.cutHeight φ ε z = 0} ∩ U := by
    obtain ⟨U₀, hU₀, hsU, heU⟩ := hc.2.2.1
    have := Q.hasPlaneCharts_edge.locallyPathConnectedSpace
    obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x, hx⟩ : Q.edge)))
    refine ⟨U₀ ∩ O, hU₀.inter hO, ?_⟩
    rw [show K = connectedComponentIn Q.edge x from rfl, connectedComponentIn_eq_image hx, ← hOK]
    refine Set.ext fun w => ⟨?_, fun ⟨hw0, hwU, hwO⟩ => ?_⟩
    · rintro ⟨⟨w, hw⟩, hwO, rfl⟩
      exact ⟨(hc.edge_eq.subset hw).2, hsU (show 0 ≤ Q.height w from (show _ = _ from hw).ge), hwO⟩
    · have hw : w ∈ Q.edge := show Q.height w = 0 by rw [heU hwU]; exact hw0
      exact ⟨⟨w, hw⟩, hwO, rfl⟩
  have hne : ∀ w ∈ K, P.cutSign φ w ≠ 0 := fun w hw h0 =>
    hno ⟨w, hw, hc.sutures_eq.symm.subset ⟨hKE hw, h0⟩⟩
  obtain ⟨u, hu, hu0⟩ := hE.exists_cutSign_nonpos hN hφ hm hleaf hc.1 hK hKc hU hKU
  obtain ⟨v, hv, hv0⟩ := hE.neg.exists_cutSign_nonpos hN hφ.neg
    (fun y hy => by rw [sheet_neg] at hy ⊢; exact hm y hy) hleaf.neg (hc.1.neg hφ) hK hKc hU
    (by rw [cutHeight_neg]; exact hKU)
  rw [cutSign_neg, neg_nonpos] at hv0
  obtain ⟨w, hw, hw0⟩ := hK.isPreconnected.intermediate_value hu hv
    (P.contMDiff_cutSign hφ.contMDiff).continuous.continuousOn ⟨hu0, hv0⟩
  exact hne w hw hw0

/-- A part of one sign of an edge with a suture in every component has no sphere. -/
private theorem HasEdgeSutures.sphereFree_part (hE : P.HasEdgeSutures) {a : ℝ} (ha : |a| = 1) :
    SphereFree {y | P.height y = 0 ∧ 0 ≤ a * P.sign y} := by
  intro q hq
  refine ⟨fun h => ?_⟩
  set A := {y | P.height y = 0 ∧ 0 ≤ a * P.sign y}
  set C := connectedComponentIn A q
  have hCA : C ⊆ A := connectedComponentIn_subset _ _
  have hC : C ⊆ P.edge := fun y hy => (hCA hy).1
  set S : Set P.edge := Subtype.val ⁻¹' C
  let g : S ≃ₜ C :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hC y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hSo : IsOpen S := isOpen_of_homeomorph_sphere P.hasPlaneCharts_edge (g.trans h)
  have : CompactSpace S := (g.trans h).symm.compactSpace
  have hS : IsClopen S := ⟨(isCompact_iff_compactSpace.2 ‹_›).isClosed, hSo⟩
  obtain ⟨s, hs, hsS⟩ := hE q hq.1
  rw [connectedComponentIn_eq_image (show q ∈ P.edge from hq.1)] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  have hsC : s' ∈ S :=
    hS.connectedComponent_subset (show ⟨q, hq.1⟩ ∈ S from mem_connectedComponentIn hq) hs'
  -- near a suture the other part is met
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 hSo
  obtain ⟨V, hV, T, hTE, -, hTneg, -, hcl⟩ :=
    P.exists_nhds_isPreconnected_part (a := -a) (by rw [abs_neg, ha]) hsS
  obtain ⟨y, hyO, hyT⟩ := mem_closure_iff.1
    (hcl s'.1 (mem_of_mem_nhds hV) s'.2 (by rw [hsS.2, mul_zero])) O hO (hOS.ge hsC)
  have h1 := (hCA (show y ∈ C from hOS.le (show (⟨y, hTE hyT⟩ : P.edge) ∈ _ from hyO))).2
  linarith [hTneg y hyT]

/-- If every component of the edge has a suture, neither part of the edge has a sphere. -/
theorem HasEdgeSutures.sphereFree (hE : P.HasEdgeSutures) :
    SphereFree P.rPlus ∧ SphereFree P.rMinus := by
  refine ⟨?_, ?_⟩
  · rw [show P.rPlus = {y | P.height y = 0 ∧ 0 ≤ 1 * P.sign y} by simp [rPlus]]
    exact hE.sphereFree_part abs_one
  · rw [show P.rMinus = {y | P.height y = 0 ∧ 0 ≤ -1 * P.sign y} by simp [rMinus]]
    exact hE.sphereFree_part (by simp)

end Piece

end Canon.Sutured

end
