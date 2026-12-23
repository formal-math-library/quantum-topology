/-
The split of a manifold along the bands at the piece of its boundary torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Near
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.TorusBands
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly

/-!
# The split at the boundary torus

Let bands cut a manifold in which bicollared tori separate.  An end of a band gives a collar of
that end with its two sides, and every connected part of the cut manifold lies in one of them.  So
the piece at the boundary torus and the far sides of the ends in it are a split, and the bands in a
far side, fewer in number, cut it into pieces that are homeomorphic to pieces of the manifold.

## Main definitions

* `Manifold3.CyclicSurgery.endCollar`

## Main results

* `Manifold3.CyclicSurgery.IsTorusBands.exists_torusSplit`
* `Manifold3.CyclicSurgery.IsTorusBands.exists_bands_right`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal IsToralPiece)

namespace Manifold3.CyclicSurgery

variable {M : Type} [TopologicalSpace M] {ι : Type} {b : ι → (Circle × Circle) × ℝ → M}

/-- The collar of the end at height `σ` of a band, its negative heights lying beyond the end. -/
def endCollar (b : ι → (Circle × Circle) × ℝ → M) (i : ι) (σ : ℝ) :
    (Circle × Circle) × ℝ → M :=
  fun p => b i (p.1, σ * (1 - p.2))

omit [TopologicalSpace M] in
theorem endCollar_zero (i : ι) (σ : ℝ) (x : Circle × Circle) :
    endCollar b i σ (x, 0) = b i (x, σ) := by
  simp [endCollar]

/-- A preconnected set covered by two disjoint closed sets lies in one of them. -/
private theorem subset_or_subset_of_isClosed {X : Type*} [TopologicalSpace X] {K A C : Set X}
    (hK : IsPreconnected K) (hA : IsClosed A) (hC : IsClosed C) (hd : Disjoint A C)
    (hsub : K ⊆ A ∪ C) : K ⊆ A ∨ K ⊆ C := by
  by_contra h
  simp only [not_or, not_subset] at h
  obtain ⟨⟨y, hy, hyA⟩, z, hz, hzC⟩ := h
  obtain ⟨w, -, hwA, hwC⟩ := isPreconnected_closed_iff.1 hK A C hA hC hsub
    ⟨z, hz, (hsub hz).resolve_right hzC⟩ ⟨y, hy, (hsub hy).resolve_left hyA⟩
  exact disjoint_left.1 hd hwA hwC

namespace IsTorusBands

variable (hb : IsTorusBands b)

include hb

/-- The collar of an end is an open embedding. -/
theorem isOpenEmbedding_endCollar (i : ι) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsOpenEmbedding (endCollar b i σ) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact (hb.isOpenEmbedding i).comp (IsOpenEmbedding.id.prodMap
    ((Homeomorph.subLeft (1 : ℝ)).trans (Homeomorph.mulLeft₀ σ hσ0)).isOpenEmbedding)

/-- The heights of the collar of an end inside the open band. -/
theorem endCollar_mem_bandCut_iff (i : ι) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (p : (Circle × Circle) × ℝ) :
    endCollar b i σ p ∈ bandCut b ↔ p.2 ∉ Ioo (0 : ℝ) 2 := by
  rw [endCollar, hb.apply_mem_bandCut_iff]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩ <;> rcases hσ with rfl | rfl <;>
    simp only [mem_Ioo] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

/-- A preconnected part of the cut space lies in one side of an end, and then off the open
unit band about the end if it is the second. -/
theorem subset_left_or_subset {i : ι} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A B : Set M}
    (hc : IsTorusCut (endCollar b i σ) A B) {K : Set M} (hK : IsPreconnected K)
    (hKcut : K ⊆ bandCut b) :
    K ⊆ A ∨ K ⊆ B ∩ (endCollar b i σ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  set e := endCollar b i σ
  have hU : IsOpen (e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :=
    hc.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)
  refine subset_or_subset_of_isClosed hK hc.isClosed_left
    (hc.isClosed_right.inter hU.isClosed_compl) ?_ fun y hy => ?_
  · refine disjoint_left.2 fun y hyA ⟨hyB, hyU⟩ => ?_
    obtain ⟨x, rfl⟩ := hc.inter_eq.subset ⟨hyA, hyB⟩
    exact hyU ⟨(x, 0), by norm_num, rfl⟩
  · by_cases hyA : y ∈ A
    · exact Or.inl hyA
    refine Or.inr ⟨(eq_univ_iff_forall.1 hc.union_eq y).resolve_left hyA, ?_⟩
    rintro ⟨p, hp, rfl⟩
    have h := (hb.endCollar_mem_bandCut_iff i hσ p).1 (hKcut hy)
    have h' : 0 < p.2 := not_le.1 (mt (hc.mem_left_iff p).2 hyA)
    exact h ⟨h', hp.2.trans one_lt_two⟩

/-- The part of a band beyond an end lies in the piece of the end. -/
theorem endCollar_mem_piece {i : ι} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x₀ : M}
    (hP : b i ((1, 1), σ) ∈ connectedComponentIn (bandCut b) x₀) (p : (Circle × Circle) × ℝ)
    (hp : p.2 ≤ 0) : endCollar b i σ p ∈ connectedComponentIn (bandCut b) x₀ := by
  have hK : IsPreconnected (endCollar b i σ '' univ ×ˢ Iic (0 : ℝ)) :=
    (isPreconnected_univ.prod isPreconnected_Iic).image _
      (hb.isOpenEmbedding_endCollar i hσ).continuous.continuousOn
  rw [connectedComponentIn_eq hP]
  refine hK.subset_connectedComponentIn ⟨((1, 1), 0), ⟨trivial, mem_Iic.2 le_rfl⟩, ?_⟩ ?_
    ⟨p, ⟨trivial, hp⟩, rfl⟩
  · exact endCollar_zero i σ (1, 1)
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact (hb.endCollar_mem_bandCut_iff i hσ q).2 fun h => (not_lt.2 hq) h.1

/-- The piece of an end lies on the near side of the end, and meets the collar of the end in
the heights beyond it. -/
theorem piece_subset_left {i : ι} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x₀ : M} {A B : Set M}
    (hc : IsTorusCut (endCollar b i σ) A B)
    (hP : b i ((1, 1), σ) ∈ connectedComponentIn (bandCut b) x₀) :
    connectedComponentIn (bandCut b) x₀ ⊆ A ∧
      ∀ p, endCollar b i σ p ∈ connectedComponentIn (bandCut b) x₀ ↔ p.2 ≤ 0 := by
  have hend := hb.endCollar_mem_piece hσ hP
  have hsub : connectedComponentIn (bandCut b) x₀ ⊆ A :=
    (hb.subset_left_or_subset hσ hc isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _)).resolve_right fun h => by
        have h' := (hc.mem_right_iff ((1, 1), -1)).1 (h (hend ((1, 1), -1) (by norm_num))).1
        norm_num at h'
  exact ⟨hsub, fun p => ⟨fun h => (hc.mem_left_iff p).1 (hsub h), hend p⟩⟩

variable [Finite ι] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The split at the boundary torus.**  The piece at the boundary torus is a toral piece and,
with the far sides of the ends in it, a split with at least one far side. -/
theorem exists_torusSplit (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsep : SeparatesTori M) [Nonempty ι] (TM : BoundaryTori M 1)
    (hTM : ∀ x, Injective
      (FundamentalGroup.map ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩ x))
    (hat : ∀ x ∈ bandCut b, IsGeomAtoroidal ↥(connectedComponentIn (bandCut b) x)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : SecondCountableTopology P)
      (_ : CompactSpace P) (_ : ConnectedSpace P) (_ : ChartedSpace (EuclideanHalfSpace 3) P)
      (_ : IsManifold (𝓡∂ 3) ∞ P) (k : ℕ) (T : BoundaryTori P (k + 1)) (S : TorusSplit TM T),
      1 ≤ k ∧ Manifold.IsOrientableB (𝓡∂ 3) P ∧ IsToralPiece P ∧ IsGeomAtoroidal P ∧
      ∀ l, ∃ (i : ι) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ S.collar l = endCollar b i σ := by
  classical
  have hbdM : (𝓡∂ 3).boundary M = range (TM.torus 0) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact TM.boundary_eq_range
  set z₀ := TM.torus 0 (1, 1)
  have hTMcut : range (TM.torus 0) ⊆ bandCut b := by
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hx
    refine notMem_boundary_band (hb.isOpenEmbedding i) p ?_
    rw [hp, TopManifold.boundary_eq_modelBoundary, hbdM]
    exact mem_range_self x
  have hz₀ : z₀ ∈ bandCut b := hTMcut (mem_range_self _)
  set P := connectedComponentIn (bandCut b) z₀ with hPdef
  have hTMP : range (TM.torus 0) ⊆ P :=
    (isPreconnected_range (TM.isEmbedding 0).continuous).subset_connectedComponentIn
      (mem_range_self _) hTMcut
  -- the ends in the piece
  let κ := {i : ι // ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ b i ((1, 1), σ) ∈ P}
  have : Fintype κ := Fintype.ofFinite κ
  let en : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  choose σ hσ hσP using fun l => (en l).2
  set ix : Fin (Fintype.card κ) → ι := fun l => (en l).1 with hix
  have hix_inj : Injective ix := Subtype.val_injective.comp en.injective
  choose A B hc using fun l => hsep _ (hb.isOpenEmbedding_endCollar (ix l) (hσ l))
  have hPA := fun l => (hb.piece_subset_left (hσ l) (hc l) (hσP l)).1
  have hmemP := fun l => (hb.piece_subset_left (hσ l) (hc l) (hσP l)).2
  have hendP : ∀ l x, endCollar b (ix l) (σ l) (x, 0) ∈ P := fun l x =>
    (hmemP l (x, 0)).2 le_rfl
  -- all ends in the piece
  have hends : ∀ y ∈ bandEnds b, y ∈ P → ∃ l x, endCollar b (ix l) (σ l) (x, 0) = y := by
    intro y hy hyP
    obtain ⟨i, ⟨x, s⟩, hs, rfl⟩ := mem_iUnion.1 hy
    have hs' : s = 1 ∨ s = -1 := hs
    have hx1 : b i ((1, 1), s) ∈ P := by
      rw [hPdef, connectedComponentIn_eq hyP]
      refine (isPreconnected_range (bandTorus (hb.isOpenEmbedding i) s).continuous
        ).subset_connectedComponentIn ⟨x, rfl⟩ ?_ ⟨(1, 1), rfl⟩
      rintro _ ⟨x', rfl⟩
      refine (hb.apply_mem_bandCut_iff (p := (x', s))).2 fun h => ?_
      rcases hs' with rfl | rfl <;> simp at h
    obtain ⟨l, hl⟩ : ∃ l, ix l = i :=
      ⟨en.symm ⟨i, s, hs', hx1⟩, congrArg Subtype.val (en.apply_symm_apply _)⟩
    subst hl
    refine ⟨l, x, ?_⟩
    rw [endCollar_zero]
    by_contra hne
    -- the other end of the band is beyond the end in the piece
    have h2 : endCollar b (ix l) (σ l) (x, 2) ∈ P := by
      simp only [endCollar]
      rcases hs' with rfl | rfl <;> rcases hσ l with h | h <;> rw [h] at hne ⊢
      exacts [absurd rfl hne, by norm_num; exact hyP, by norm_num; exact hyP, absurd rfl hne]
    exact absurd ((hmemP l (x, 2)).1 h2) (by norm_num)
  -- the bands of two ends in the piece are on the near sides of each other
  have hband : ∀ l l', l ≠ l' → range (b (ix l')) ⊆ (B l)ᶜ := fun l l' hll' => by
    have hd : Disjoint (range (b (ix l))) (range (b (ix l'))) :=
      hb.pairwise_disjoint (hix_inj.ne hll')
    refine ((hc l).subset_left_or_right (isPreconnected_range
      (hb.isOpenEmbedding (ix l')).continuous) fun x hx =>
        disjoint_left.1 hd ⟨_, rfl⟩ hx).resolve_right fun h => ?_
    exact h ⟨_, rfl⟩ (hPA l (hσP l'))
  have hfar : ∀ l l', l ≠ l' → Disjoint (B l) (B l') := fun l l' hll' => by
    have hM := TopManifold.IsTopologicalManifold.of_chartedSpace (n := 3) (X := M)
    have := hM.locallyPathConnectedSpace
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hBc : IsPreconnected (B l') := isPreconnected_iff_preconnectedSpace.2
      (hc l').pathConnectedSpace_right.connectedSpace.toPreconnectedSpace
    refine (disjoint_left.2 fun y hy' hy => ?_).symm
    rcases (hc l).subset_left_or_right hBc fun x hx =>
        hband l' l hll'.symm ⟨_, rfl⟩ hx with h | h
    · exact h hy' hy
    · exact h ((hc l').mem_right_iff ((1, 1), 0) |>.2 le_rfl) (hPA l (hendP l' _))
  -- the piece and the far sides cover the manifold
  have hPcl : IsClosed P := hb.isClosed_piece hz₀
  have hBcl : ∀ l, IsClosed (B l) := fun l => (hc l).isClosed_right
  have hcov : P ∪ ⋃ l, B l = univ := by
    refine IsClopen.eq_univ ⟨hPcl.union (isClosed_iUnion_of_finite hBcl),
      isOpen_iff_mem_nhds.2 fun y hy => ?_⟩ ⟨z₀, Or.inl (mem_connectedComponentIn hz₀)⟩
    have hend : ∀ l x, P ∪ ⋃ l, B l ∈ 𝓝 (endCollar b (ix l) (σ l) (x, 0)) := fun l x =>
      Filter.mem_of_superset ((hc l).isOpenEmbedding.isOpen_range.mem_nhds ⟨_, rfl⟩) <| by
        rintro _ ⟨p, rfl⟩
        rcases le_total p.2 0 with h | h
        · exact Or.inl ((hmemP l p).2 h)
        · exact Or.inr (mem_iUnion.2 ⟨l, ((hc l).mem_right_iff p).2 h⟩)
    rcases hy with hy | hy
    · by_cases hye : y ∈ bandEnds b
      · obtain ⟨l, x, rfl⟩ := hends y hye hy
        exact hend l x
      · exact Filter.mem_of_superset (hb.mem_nhds_piece hz₀ hy hye) subset_union_left
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
      by_cases hA : y ∈ A l
      · obtain ⟨x, rfl⟩ := (hc l).inter_eq.subset ⟨hA, hl⟩
        exact hend l x
      · exact Filter.mem_of_superset ((hc l).isClosed_left.isOpen_compl.mem_nhds hA) fun z hz =>
          Or.inr (mem_iUnion.2 ⟨l, (eq_univ_iff_forall.1 (hc l).union_eq z).resolve_left hz⟩)
  -- there is an end in the piece
  have hk : 1 ≤ Fintype.card κ := by
    by_contra hk
    have : IsEmpty (Fin (Fintype.card κ)) := ⟨fun l => hk (Nat.one_le_of_lt l.2)⟩
    rw [iUnion_of_empty, union_empty] at hcov
    let i := Classical.arbitrary ι
    exact (hb.apply_mem_bandCut_iff (p := ((1, 1), 0))).1
      (connectedComponentIn_subset _ _ (hcov.superset (mem_univ (b i ((1, 1), 0))))) (by norm_num)
  -- the piece as a manifold
  obtain ⟨cs, hsm, horP⟩ := hb.exists_orientedStructure_piece hor hz₀
  let _ : ChartedSpace (EuclideanHalfSpace 3) P := cs
  have : IsManifold (𝓡∂ 3) ∞ P := hsm
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPcl.isCompact
  have : ConnectedSpace P :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hz₀)
  let t₀ : Circle × Circle → P := fun x => ⟨TM.torus 0 x, hTMP (mem_range_self x)⟩
  let tl : Fin (Fintype.card κ) → Circle × Circle → P := fun l x => ⟨_, hendP l x⟩
  have hmix : ∀ l, Disjoint (range t₀) (range (tl l)) := fun l => by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    refine (hc l).notMem_boundary (y, 0) ?_
    rw [show endCollar b (ix l) (σ l) (y, 0) = TM.torus 0 x from congrArg Subtype.val hy,
      TopManifold.boundary_eq_modelBoundary, hbdM]
    exact mem_range_self x
  have hll : ∀ l l', l ≠ l' → Disjoint (range (tl l)) (range (tl l')) := fun l l' hne => by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hne (hix_inj (hb.eq_of_apply_eq (congrArg Subtype.val hy)).1).symm
  let T : BoundaryTori P (Fintype.card κ + 1) :=
    { torus := Fin.cons t₀ tl
      isEmbedding := Fin.cases ((TM.isEmbedding 0).codRestrict P fun x => hTMP (mem_range_self x))
        fun l => ((hc l).isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
          ).codRestrict P (hendP l)
      disjoint := fun i j hij => by
        induction i using Fin.cases with
        | zero => induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ l' => exact hmix l'
        | succ l => induction j using Fin.cases with
          | zero => exact (hmix l).symm
          | succ l' => exact hll l l' fun h => hij (congrArg Fin.succ h)
      iUnion_range := by
        have hB := hb.boundary_piece hz₀
        rw [Canon.manifoldBoundary_eq_boundary, hbdM] at hB
        rw [hB]
        ext y
        simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_preimage,
          mem_union]
        constructor
        · rintro (⟨x, rfl⟩ | ⟨l, x, rfl⟩)
          · exact Or.inr (mem_range_self x)
          · refine Or.inl (mem_iUnion.2 ⟨ix l, (x, σ l), hσ l, ?_⟩)
            exact (endCollar_zero (ix l) (σ l) x).symm
        · rintro (hy | ⟨x, hx⟩)
          · obtain ⟨l, x, hx⟩ := hends y hy y.2
            exact Or.inr ⟨l, x, Subtype.ext hx⟩
          · exact Or.inl ⟨x, Subtype.ext hx⟩ }
  let ι' : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hend₀ : ∀ l, bandTorus (hc l).isOpenEmbedding 0 =
      bandTorus (hb.isOpenEmbedding (ix l)) (σ l) := fun l =>
    ContinuousMap.ext fun z => endCollar_zero (ix l) (σ l) z
  have hinjP : ∀ (l : Fin (Fintype.card κ + 1)) (x : Circle × Circle), Injective
      (FundamentalGroup.map ⟨T.torus l, (T.isEmbedding l).continuous⟩ x) := by
    intro l x
    refine Canon.fundamentalGroup_map_injective_of_comp (g := ι') ?_
    induction l using Fin.cases with
    | zero => exact hTM x
    | succ l =>
      have h := injective_map_bandTorus (hb.isOpenEmbedding (ix l)) (hb.injective (ix l)) (σ l) x
      rw [← hend₀ l] at h
      exact h
  have hirrP : IsIrreducible P :=
    (isIrreducible_iff_other TopManifold.IsTopologicalManifold.of_chartedSpace).2
      (hb.isIrreducible_piece
        (hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace) hz₀)
  let S : TorusSplit TM T :=
    { incl := ι'
      isClosedEmbedding_incl := hPcl.isClosedEmbedding_subtypeVal
      incl_torus_zero := fun _ => rfl
      far := B
      isClosed_far := hBcl
      pairwise_disjoint_far := hfar
      range_union_far := by rw [show range ι' = P from Subtype.range_coe, hcov]
      range_inter_far := fun l => by
        rw [show range ι' = P from Subtype.range_coe, ← range_comp]
        refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun x =>
          ⟨hendP l x, ((hc l).mem_right_iff (x, 0)).2 le_rfl⟩)
        obtain ⟨x, rfl⟩ := (hc l).inter_eq.subset ⟨hPA l hy.1, hy.2⟩
        exact ⟨x, rfl⟩
      collar := fun l => endCollar b (ix l) (σ l)
      isOpenEmbedding_collar := fun l => (hc l).isOpenEmbedding
      collar_zero := fun _ _ => rfl
      collar_mem_range_iff := fun l p => by
        rw [show range ι' = P from Subtype.range_coe]
        exact hmemP l p
      collar_mem_far_iff := fun l p => (hc l).mem_right_iff p }
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, cs, hsm,
    Fintype.card κ, T, S, hk, horP, isToralPiece_of_boundaryTori horP hirrP T hinjP,
    hat z₀ hz₀, fun l => ⟨ix l, σ l, hσ l, rfl⟩⟩

omit [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **The bands in a far side** are fewer and cut it into geometrically atoroidal pieces. -/
theorem exists_bands_right (hat : ∀ x ∈ bandCut b,
      IsGeomAtoroidal ↥(connectedComponentIn (bandCut b) x)) {i : ι} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {A B : Set M} (hc : IsTorusCut (endCollar b i σ) A B) :
    ∃ (J : Type) (_ : Finite J) (b' : J → (Circle × Circle) × ℝ → B),
      Nat.card J < Nat.card ι ∧ IsTorusBands b' ∧
        ∀ x ∈ bandCut b', IsGeomAtoroidal ↥(connectedComponentIn (bandCut b') x) := by
  classical
  set e := endCollar b i σ with hedef
  have he : IsOpenEmbedding e := hc.isOpenEmbedding
  have hoff : ∀ j, j ≠ i → range (b j) ⊆ Bᶜ ∨ range (b j) ⊆ Aᶜ := fun j hj =>
    hc.subset_left_or_right (isPreconnected_range (hb.isOpenEmbedding j).continuous) fun x hx =>
      disjoint_left.1 (hb.pairwise_disjoint hj.symm) ⟨_, rfl⟩ hx
  let J := {j : ι // j ≠ i ∧ b j ((1, 1), 0) ∈ B}
  have hJB : ∀ (j : J) p, b j p ∈ B := fun j p => by
    rcases hoff j j.2.1 with h | h
    · exact absurd j.2.2 (h (mem_range_self _))
    · exact (eq_univ_iff_forall.1 hc.union_eq _).resolve_left (h (mem_range_self p))
  let b' : J → (Circle × Circle) × ℝ → B := fun j p => ⟨b j p, hJB j p⟩
  have hb'e : ∀ j, IsOpenEmbedding (b' j) := fun j => by
    refine ⟨(hb.isOpenEmbedding j).isEmbedding.codRestrict B (hJB j), ?_⟩
    convert (hb.isOpenEmbedding j).isOpen_range.preimage
      (continuous_subtype_val (p := (· ∈ B))) using 1
    ext y
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have hb' : IsTorusBands b' :=
    { isOpenEmbedding := hb'e
      pairwise_disjoint := fun j l hjl => disjoint_left.2 <| by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact hjl (Subtype.ext (hb.eq_of_apply_eq (congrArg Subtype.val hq)).1).symm
      injective := fun j x => Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))) (hb.injective j x) }
  refine ⟨J, inferInstance, b', Finite.card_subtype_lt (x := i) (fun h => h.1 rfl), hb', ?_⟩
  -- the other bands
  let O : Set M := (⋃ j : {j // j ≠ i}, b j '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hcut : bandCut b' = Subtype.val ⁻¹' O := by
    ext y
    simp only [bandCut, O, mem_compl_iff, mem_preimage, mem_iUnion, mem_image]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨j, p, hp, rfl⟩
      exact ⟨⟨j, j.2.1⟩, p, hp, rfl⟩
    · rintro ⟨⟨j, hj⟩, p, hp, hpy⟩
      have hjB : b j ((1, 1), 0) ∈ B := by
        rcases hoff j hj with h | h
        · exact absurd y.2 (h ⟨p, hpy⟩)
        · exact (eq_univ_iff_forall.1 hc.union_eq _).resolve_left (h (mem_range_self _))
      exact ⟨⟨j, hj, hjB⟩, p, hp, Subtype.ext hpy⟩
  -- the push of the end to the other end of its band
  let hmap : Icc (-2 : ℝ) 4 ≃ₜ Icc (-2 : ℝ) 4 :=
    { toFun := fun t => ⟨min (2 * (t : ℝ) + 2) ((t : ℝ) / 2 + 2),
        le_min (by linarith [t.2.1]) (by linarith [t.2.1]),
        (min_le_right _ _).trans (by linarith [t.2.2])⟩
      invFun := fun t => ⟨max (((t : ℝ) - 2) / 2) (2 * (t : ℝ) - 4),
        (show (-2 : ℝ) ≤ ((t : ℝ) - 2) / 2 by linarith [t.2.1]).trans (le_max_left _ _),
        max_le (by linarith [t.2.2]) (by linarith [t.2.2])⟩
      left_inv := fun t => Subtype.ext <| by
        show max ((min (2 * (t : ℝ) + 2) (t / 2 + 2) - 2) / 2)
          (2 * min (2 * (t : ℝ) + 2) (t / 2 + 2) - 4) = t
        rcases le_total (t : ℝ) 0 with h | h
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      right_inv := fun t => Subtype.ext <| by
        show min (2 * max (((t : ℝ) - 2) / 2) (2 * t - 4) + 2)
          (max (((t : ℝ) - 2) / 2) (2 * t - 4) / 2 + 2) = t
        rcases le_total (t : ℝ) 2 with h | h
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let κ : (Circle × Circle) × Icc (-2 : ℝ) 4 → M := fun p => e (p.1, (p.2 : ℝ))
  have hκc : Continuous κ :=
    he.continuous.comp (continuous_id.prodMap continuous_subtype_val)
  have hκ : IsClosedEmbedding κ := hκc.isClosedEmbedding fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.injective h)
    exact Prod.ext h1 (Subtype.ext h2)
  let V : Set ((Circle × Circle) × Icc (-2 : ℝ) 4) := {p | (p.2 : ℝ) ∈ Ioo (-2 : ℝ) 4}
  have hV : IsOpen (κ '' V) := by
    rw [show κ '' V = e '' {p | p.2 ∈ Ioo (-2 : ℝ) 4} from
      Subset.antisymm (image_subset_iff.2 fun p hp => ⟨_, hp, rfl⟩) (image_subset_iff.2
        fun p hp => ⟨(p.1, ⟨p.2, Ioo_subset_Icc_self hp⟩), hp, rfl⟩)]
    exact he.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)
  obtain ⟨φ, hφκ, hφfix⟩ := GluePieces.exists_homeomorph_extend_fixing hκ hV
    ((Homeomorph.refl (Circle × Circle)).prodCongr hmap) fun p hp => by
      refine Prod.ext rfl (Subtype.ext ?_)
      show min (2 * (p.2 : ℝ) + 2) ((p.2 : ℝ) / 2 + 2) = p.2
      obtain h | h : (p.2 : ℝ) = -2 ∨ (p.2 : ℝ) = 4 := by
        by_contra hne
        exact hp ⟨p.2.2.1.lt_of_ne' (not_or.1 hne).1, p.2.2.2.lt_of_ne (not_or.1 hne).2⟩
      all_goals rw [h]; norm_num
  -- the pushed heights at and above the end are those at and above the other end
  have hφe : ∀ x t, ∃ t', φ (e (x, t)) = e (x, t') ∧ (0 ≤ t ↔ 2 ≤ t') := fun x t => by
    by_cases ht : t ∈ Icc (-2 : ℝ) 4
    · refine ⟨min (2 * t + 2) (t / 2 + 2), hφκ (x, ⟨t, ht⟩), ?_⟩
      rw [le_min_iff]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h, -⟩; linarith
    · refine ⟨t, hφfix _ fun ⟨p, hp⟩ => ht ?_, ?_⟩
      · rw [show t = p.2 from (congrArg Prod.snd (he.injective hp)).symm]
        exact p.2.2
      · simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h <;> constructor <;> intro h' <;> linarith
  set Z := bandCut b ∩ (B ∩ (e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
  have hφmem : ∀ y, φ y ∈ Z ↔ y ∈ O ∩ B := fun y => by
    by_cases hy : y ∈ range e
    · obtain ⟨⟨x, t⟩, rfl⟩ := hy
      obtain ⟨t', ht', hiff⟩ := hφe x t
      have hO : e (x, t) ∈ O := fun h => by
        obtain ⟨⟨j, hj⟩, p, -, hp⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hb.pairwise_disjoint hj) ⟨p, rfl⟩ ⟨_, hp.symm⟩
      rw [ht']
      simp only [Z, mem_inter_iff, hO, true_and]
      rw [hb.endCollar_mem_bandCut_iff i hσ, hc.mem_right_iff, hc.mem_right_iff]
      simp only [mem_compl_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine hiff.2 (not_lt.1 fun hlt => ?_)
        rcases h2.lt_or_eq with h | h
        · exact h1 ⟨h, hlt⟩
        · exact h3 ⟨(x, t'), by simp [← h], rfl⟩
      · intro h
        have h2 := hiff.1 h
        refine ⟨fun h' => h'.2.not_ge h2, zero_le_two.trans h2, ?_⟩
        rintro ⟨p, hp, hpe⟩
        rw [he.injective hpe] at hp
        exact (not_lt.2 (one_le_two.trans h2)) hp.2
    · rw [hφfix y fun ⟨p, hp⟩ => hy ⟨_, hp⟩]
      have hyi : ∀ p, b i p ≠ y := fun p hp => hy ⟨(p.1, 1 - σ * p.2), by
        rw [hedef, endCollar, ← hp]
        rcases hσ with rfl | rfl <;> simp⟩
      constructor
      · rintro ⟨h1, h2, -⟩
        refine ⟨fun h => h1 ?_, h2⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨l.1, hl⟩
      · refine fun ⟨h1, h2⟩ => ⟨fun h => ?_, h2, fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩⟩
        obtain ⟨j, p, hp, hpy⟩ := mem_iUnion.1 h
        rcases eq_or_ne j i with rfl | hj
        · exact hyi p hpy
        · exact h1 (mem_iUnion.2 ⟨⟨j, hj⟩, p, hp, hpy⟩)
  intro x hx
  rw [hcut] at hx ⊢
  have hxO : (x : M) ∈ O ∩ B := ⟨hx, x.2⟩
  have hφx : φ x ∈ Z := (hφmem x).2 hxO
  have himg : φ '' (O ∩ B) = Z := Subset.antisymm
    (image_subset_iff.2 fun y hy => (hφmem y).2 hy) fun z hz =>
      ⟨φ.symm z, (hφmem _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply z⟩
  have hZ : connectedComponentIn Z (φ x) = connectedComponentIn (bandCut b) (φ x) := by
    refine Subset.antisymm (connectedComponentIn_mono _ inter_subset_left)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hφx.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
    refine ((hb.subset_left_or_subset hσ hc isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ (φ x))).resolve_left fun h => ?_) hy
    obtain ⟨z, hz⟩ := hc.inter_eq.subset ⟨h (mem_connectedComponentIn hφx.1), hφx.2.1⟩
    exact hφx.2.2 ⟨(z, 0), by norm_num, hz⟩
  refine (hat (φ x) hφx.1).of_homeomorph ?_
  have hval : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' O) x =
      connectedComponentIn (O ∩ B) (x : M) :=
    NormalSurfaces.TorusUniqueness.image_connectedComponentIn_preimage hx
  exact (Homeomorph.setCongr (by
    rw [← hZ, ← himg, ← φ.image_connectedComponentIn hxO, hval])).trans
    ((φ.image _).symm.trans (IsEmbedding.subtypeVal.homeomorphImage _).symm)

end IsTorusBands

end Manifold3.CyclicSurgery

end
