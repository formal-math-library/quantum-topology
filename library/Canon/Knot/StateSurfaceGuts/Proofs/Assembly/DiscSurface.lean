/-
The guts theorems when the state surface is a disc, and when it is not.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.Clauses
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.FurtherTheory.Manifold3.FibredComponents
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler

/-!
# State surfaces that are discs

When the penultimate coefficient is not zero, or the diagram is reduced alternating with a
crossing, the all-`A` state surface is no disc: there are at least as many crossings as circles.
The round circle is left.  Its cut exterior is one prism, which is its own characteristic
submanifold, and no complex disc is needed to span it.

## Main results

* `SkeinStructure.Guts.natCard_circle_le_numCrossings_of_coeff_ne_zero`,
  `SkeinStructure.Guts.natCard_circle_le_numCrossings_of_alternating`.
* `SkeinStructure.Guts.exists_isCharacteristicSubmanifold_of_isPrism`,
  `SkeinStructure.Guts.isLeastComplexDiscs_zero_of_isPrism`.
-/

open Set Metric Topology Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

open Diagram SkeinStructure.StateGraph

variable {P : PD}

/-- If the penultimate coefficient is not zero there are as many crossings as state circles. -/
theorem natCard_circle_le_numCrossings_of_coeff_ne_zero (o : P.Orientation) (hc : P.IsConnected)
    (hA : P.IsAAdequate) {k : ℤ} (hk : IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k)
    (hne : (LinkPoly.jones P o).coeff (k + 2) ≠ 0) :
    Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings := by
  have h := abs_coeff_jones_add_two o hc hA hk
  have hpos := abs_pos.2 hne
  have he := ncard_edgeSet_reducedStateGraph P
  have hle : (Finset.univ.image (linkEnds P)).card ≤ P.numCrossings :=
    Finset.card_image_le.trans_eq (Fintype.card_fin _)
  omega

/-- A connected reduced alternating planar diagram with a crossing has as many crossings as
all-`A` state circles. -/
theorem natCard_circle_le_numCrossings_of_alternating (hpl : P.IsPlanar) (hc : P.IsConnected)
    (hr : P.IsReduced) (ha : P.IsAlternating) (h0 : P.numCrossings ≠ 0) :
    Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings := by
  have h := ha.numCircles_add_numCircles hpl
  have h1 := P.isConnected_iff_numPieces_add_loops.1 hc
  let x : P.Crossing := ⟨0, Nat.pos_of_ne_zero h0⟩
  have hlt := ha.numCircles_erase_lt (hr x)
  have hge := LinkPoly.one_le_numCircles P hc.crossing_or_loop
    (LinkPoly.stateOf P (Finset.univ.erase x))
  have hu : LinkPoly.stateOf P (Finset.univ : Finset P.Crossing) = fun _ => true := by
    funext c
    simp [LinkPoly.stateOf]
  rw [hu] at hlt
  have hn : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) =
      P.numCircles fun _ : P.Crossing => false := P.natCard_circle_eq_numCircles _
  omega

variable {X : Type} [TopologicalSpace X] {S C : Set X}

/-- The swap of the two ends of a product makes it an interval bundle piece. -/
theorem isIntervalBundlePiece_univ_of_homeomorph {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space X] (e : K × I ≃ₜ X) (hgS : ∀ p, e p ∈ S ↔ p.2 = 0 ∨ p.2 = 1) :
    IsIntervalBundlePiece S univ := by
  classical
  let g := e
  have hg : IsEmbedding g := e.isEmbedding
  have he : ∀ p, e p = g p := fun p => rfl
  have hend : ∀ y : ↥(univ ∩ S), (e.symm y).2 = 0 ∨ (e.symm y).2 = 1 := fun y =>
    (hgS _).1 (by rw [← he, e.apply_symm_apply]; exact y.2.2)
  let τ : ↥(univ ∩ S) → ↥(univ ∩ S) := fun y =>
    ⟨g ((e.symm y).1, σ (e.symm y).2), trivial,
      (hgS _).2 ((hend y).symm.imp (fun h => by simp [h]) (fun h => by simp [h]))⟩
  let height : I × I → I := fun p =>
    projIcc 0 1 zero_le_one ((1 / 2 : ℝ) + ((p.1 : ℝ) - 1 / 2) * p.2)
  have hh : ∀ u s : I, ((u : ℝ) = 0 ∨ (u : ℝ) = 1) →
      (height (u, s) : ℝ) = 1 / 2 + ((u : ℝ) - 1 / 2) * s := by
    intro u s hu
    simp only [height]
    rw [projIcc_of_mem]
    rcases hu with hu | hu <;> rw [hu] <;> constructor <;> linarith [s.2.1, s.2.2]
  have hreal : ∀ y : ↥(univ ∩ S), ((e.symm y).2 : ℝ) = 0 ∨ ((e.symm y).2 : ℝ) = 1 := fun y =>
    (hend y).imp (fun h => by simp [h]) (fun h => by simp [h])
  let H : ↥(univ ∩ S) × I → X := fun p => g ((e.symm p.1).1, height ((e.symm p.1).2, p.2))
  have hHc : Continuous H := by
    refine hg.continuous.comp ?_
    simp only [height]
    fun_prop
  have hcs : CompactSpace X := e.compactSpace
  have hScl : IsClosed (univ ∩ S) := by
    have : univ ∩ S = e '' {p | p.2 = 0 ∨ p.2 = 1} := by
      ext y
      refine ⟨fun hy => ⟨e.symm y, hend ⟨y, hy⟩, e.apply_symm_apply y⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      exact ⟨trivial, (hgS p).2 hp⟩
    rw [this]
    exact e.isClosedMap _ ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  have : CompactSpace ↥(univ ∩ S) := isCompact_iff_compactSpace.1 hScl.isCompact
  refine ⟨τ, H, by fun_prop, fun y h => ?_, hHc, hHc.isClosedMap, fun y => ?_,
    fun y z s t => ?_, ?_⟩
  · have h' := congrArg (fun z : ↥(univ ∩ S) => (e.symm z).2) h
    have hτ : e.symm (τ y : X) = ((e.symm y).1, σ (e.symm y).2) := by
      rw [Homeomorph.symm_apply_eq, he]
    simp only [hτ] at h'
    rcases hend y with h0 | h0 <;> simp [h0] at h'
  · show g _ = _
    have : height ((e.symm y).2, 1) = (e.symm y).2 := Subtype.ext (by
      rw [hh _ _ (hreal y)]
      simp)
    rw [this, ← he, Prod.mk.eta, e.apply_symm_apply]
  · have hτ : e.symm (τ y : X) = ((e.symm y).1, σ (e.symm y).2) := by
      rw [Homeomorph.symm_apply_eq, he]
    constructor
    · intro h
      obtain ⟨hb, hH⟩ := Prod.ext_iff.1 (hg.injective h)
      have hH' := congrArg Subtype.val hH
      simp only [hh _ _ (hreal y), hh _ _ (hreal z)] at hH'
      have hst : (s : ℝ) = t := by
        rcases hreal y with hy | hy <;> rcases hreal z with hz | hz <;> rw [hy, hz] at hH' <;>
          linarith [s.2.1, t.2.1]
      refine ⟨Subtype.ext hst, ?_⟩
      by_cases hyz : (e.symm y).2 = (e.symm z).2
      · exact Or.inl (Subtype.ext (e.symm.injective (Prod.ext hb hyz)))
      · refine Or.inr ⟨Subtype.ext ?_, Subtype.ext (e.symm.injective ?_)⟩
        · have hne : ((e.symm y).2 : ℝ) ≠ (e.symm z).2 := fun h => hyz (Subtype.ext h)
          rcases hreal y with hy | hy <;> rcases hreal z with hz | hz <;>
            rw [hy, hz] at hH' hne <;> first
              | exact absurd rfl hne | (rw [Icc.coe_zero]; linarith)
        · rw [hτ]
          refine Prod.ext hb.symm ?_
          rcases hend y with hy | hy <;> rcases hend z with hz | hz <;>
            simp_all
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · rfl
      · show g _ = g _
        rw [hτ]
        refine congrArg g (Prod.ext rfl (Subtype.ext ?_))
        rw [hh _ _ (hreal y), hh _ _ ((hreal y).symm.imp (fun h => by simp [h])
          (fun h => by simp [h]))]
        simp
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨q, u⟩, rfl⟩ := e.surjective x
    let v : I := if (u : ℝ) ≤ 1 / 2 then 0 else 1
    have hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1 := by simp only [v]; split_ifs <;> simp
    let s : I := projIcc 0 1 zero_le_one |2 * (u : ℝ) - 1|
    refine ⟨(⟨g (q, v), trivial, (hgS _).2 (hv.imp (fun h => Subtype.ext h)
      (fun h => Subtype.ext h))⟩, s), ?_⟩
    show g _ = _
    have : e.symm (g (q, v)) = (q, v) := by rw [Homeomorph.symm_apply_eq, he]
    simp only [this, he]
    refine congrArg g (Prod.ext rfl (Subtype.ext ?_))
    rw [hh _ _ hv]
    have habs : |2 * (u : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    simp only [s, projIcc_of_mem zero_le_one ⟨abs_nonneg _, habs⟩, v]
    split_ifs with hu
    · rw [abs_of_nonpos (by linarith)]; simp; ring
    · rw [abs_of_nonneg (by linarith)]; simp; ring

/-- A prism is an interval bundle piece. -/
theorem isIntervalBundlePiece_univ_of_isPrism [T2Space X] (h : IsPrism S univ) :
    IsIntervalBundlePiece S univ := by
  obtain ⟨g, hg, hgu, hgS⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact isIntervalBundlePiece_univ_of_homeomorph
    (hg.toHomeomorph.trans ((Homeomorph.setCongr hgu).trans (Homeomorph.Set.univ X))) hgS

/-- A prism has no fundamental group. -/
theorem simplyConnectedSpace_of_isPrism (h : IsPrism S univ) : SimplyConnectedSpace X := by
  obtain ⟨g, hg, hgu, -⟩ := h
  let e : closedBall (0 : ℂ) 1 × I ≃ₜ X :=
    hg.toHomeomorph.trans ((Homeomorph.setCongr hgu).trans (Homeomorph.Set.univ X))
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  have : ContractibleSpace X := e.symm.toHomotopyEquiv.contractibleSpace
  infer_instance

/-- A prism is its own characteristic submanifold. -/
theorem exists_isCharacteristicSubmanifold_of_isPrism (hP : IsIncompressiblePair S)
    (h : IsPrism S univ) : ∃ C, IsCharacteristicSubmanifold S C := by
  have := hP.1.t2Space
  have := simplyConnectedSpace_of_isPrism h
  refine ⟨univ, hP, ⟨isClosed_univ, by simp, fun x _ => Or.inl ?_, ∅, by simp, by simp, by simp⟩,
    ⟨fun x _ => ?_, isFull_of_isClopen isClopen_univ⟩,
    fun C' _ => ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl,
      fun _ => image_id _, subset_univ _⟩⟩
  · rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact isIntervalBundlePiece_univ_of_isPrism h
  · rintro ⟨k, -, -, -, hk⟩
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ, sdiff_self] at hk
    exact hk (mem_image_of_mem _ (mem_univ x))

/-- **No complex disc is needed for a prism.** -/
theorem isLeastComplexDiscs_zero_of_isPrism
    {S : Set X} {𝓛 : Set (Set X)}
    (hC : IsCharacteristicSubmanifold S C) (h : IsPrism S univ) :
    IsLeastComplexDiscs S (intervalBundlePart S C) 𝓛 0 := by
  obtain ⟨hP, ⟨hcl, -, -, 𝒜, h𝒜, -, hfr⟩, -⟩ := id hC
  have := hP.1.t2Space
  have := simplyConnectedSpace_of_isPrism h
  have h0 : frontier C = ∅ := by
    rw [hfr]
    simp only [iUnion_eq_empty]
    intro A hA
    obtain ⟨c, hc, rfl, -, hinj, -⟩ := h𝒜 A hA
    exfalso
    refine not_isOfFinOrder_annulus_loop (f := ⟨fun p => c (p, 0), hc.continuous.comp
      (by fun_prop)⟩) (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))) hinj 0 ?_
    rw [Subsingleton.elim (FundamentalGroup.fromPath _) (1 : FundamentalGroup X _)]
    exact IsOfFinOrder.one
  have hclopen : IsClopen C := isClopen_iff_frontier_eq_empty.2 h0
  have hbase : ∀ B : Set X, (B = ∅ ∨ B = univ) → Spans S B ∅ := by
    intro B hB
    have hE : IsEmpty ↥(⋃ Q ∈ (∅ : Finset (Set X)), Q) := by simp
    refine ⟨by simp, by simp, fun p => p.1, ?_, ?_, fun _ => rfl, fun p _ => hE.elim p, fun y hy => ?_⟩
    · refine ⟨.of_subsingleton _, ?_⟩
      rw [range_eq_empty]
      exact isOpen_empty
    · rw [range_eq_empty]
      exact empty_subset _
    · rcases hB with rfl | rfl
      · exact absurd hy.1 (notMem_empty y)
      · refine Or.inl ?_
        have : ∀ c : Set (↥(⋃ Q ∈ (∅ : Finset (Set X)), Q) × ℝ), c = ∅ := fun c =>
          Subsingleton.elim _ _
        rwa [this {p | p.2 ∈ Ioo (-1 : ℝ) 1}, image_empty, sdiff_empty, connectedComponentIn_univ,
          PreconnectedSpace.connectedComponent_eq_univ]
  have hB : intervalBundlePart S C = ∅ ∨ intervalBundlePart S C = univ := by
    rcases isClopen_iff.1 hclopen with hC' | hC'
    · exact Or.inl (eq_empty_of_forall_notMem fun x hx => by simp [hC'] at hx; exact hx.1.elim)
    · refine Or.inr (eq_univ_of_forall fun x => ⟨hC' ▸ mem_univ x, ?_⟩)
      rw [hC', connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact isIntervalBundlePiece_univ_of_isPrism h
  exact isLeastComplexDiscs_iff.2
    ⟨⟨∅, hbase _ hB, by simp [complexDiscs]⟩, fun _ _ => Nat.zero_le _⟩

end SkeinStructure.Guts

end
