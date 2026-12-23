/-
Sums of stacks are stacks of sums.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.InterchangeSide
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeAssoc

/-!
# The interchange law

For cobordisms `M` on `M'` and `N` on `N'` the stack of `M ⊗ N` on `M' ⊗ N'` and the sum of the two
stacks are glued from the same four pieces, and differ only by the course of the seam on the side,
so they are equivalent.

## Main results

* `FiniteTypeFoundations.Cobordism.IsComposite.equivalent_interchange`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g h m n f k : ℕ}

/-- **The interchange law**: a stack of sums is equivalent to the sum of the stacks. -/
theorem IsComposite.equivalent_interchange {M : Cobordism g m} {M' : Cobordism m f}
    {N : Cobordism h n} {N' : Cobordism n k} {P : Cobordism (g + h) (m + n)}
    {P' : Cobordism (m + n) (f + k)} {Q : Cobordism (g + h) (f + k)} {A : Cobordism g f}
    {B : Cobordism h k} {T : Cobordism (g + h) (f + k)} (hQ : IsComposite P P' Q)
    (hP : IsTensor M N P) (hP' : IsTensor M' N' P') (hA : IsComposite M M' A)
    (hB : IsComposite N N' B) (hT : IsTensor A B T) : Q.Equivalent T := by
  obtain ⟨iP, jP, hiP, hjP, hcP, hmP, pt1, pt2, pb1, pb2, ps1, ps2⟩ := hP
  obtain ⟨iP', jP', hiP', hjP', hcP', hmP', qt1, qt2, qb1, qb2, qs1, qs2⟩ := hP'
  obtain ⟨iQ, jQ, hiQ, hjQ, hcQ, hmQ, tQ, bQ, uQ, dQ⟩ := hQ
  obtain ⟨iA, jA, hiA, hjA, hcA, hmA, tA, bA, uA, dA⟩ := hA
  obtain ⟨iB, jB, hiB, hjB, hcB, hmB, tB, bB, uB, dB⟩ := hB
  obtain ⟨iT, jT, hiT, hjT, hcT, hmT, tt1, tt2, tb1, tb2, ts1, ts2⟩ := hT
  have gQ := isSeamGluing_of_isComposite hiQ hjQ hcQ hmQ
  have gA := isSeamGluing_of_isComposite hiA hjA hcA hmA
  have gB := isSeamGluing_of_isComposite hiB hjB hcB hmB
  have := M.compactSpace
  have := M'.compactSpace
  have := N.compactSpace
  have := N'.compactSpace
  have := A.compactSpace
  have := B.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := P'.isTopologicalManifold.t2Space
  have := T.isTopologicalManifold.t2Space
  have := Q.isTopologicalManifold.t2Space
  -- from the sum of the stacks to the stack of the sums
  obtain ⟨u, huM, huM'⟩ := gA.exists_map (iQ.comp iP) (jQ.comp iP') fun x => by
    show iQ (iP (M.bottom x)) = jQ (iP' (M'.top x))
    rw [← pb1, ← qt1]
    exact gQ.glue _
  obtain ⟨v, hvN, hvN'⟩ := gB.exists_map (iQ.comp jP) (jQ.comp jP') fun x => by
    show iQ (jP (N.bottom x)) = jQ (jP' (N'.top x))
    rw [← pb2, ← qt2]
    exact gQ.glue _
  obtain ⟨G, hGA, hGB⟩ := exists_map_of_two_pieces hiT.injective hjT.injective hcT u v
    fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hmT a b).1 e
      rcases le_total 0 (z : ℝ) with hz | hz
      · rw [(side_eq uA dA _).1 hz, (side_eq uB dB _).1 hz, huM, hvN]
        have hI : (2 * (z : ℝ) - 1) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [z.2.2]⟩
        refine congrArg iQ ((hmP _ _).2 ⟨y, ⟨_, hI⟩, congrArg M.side ?_, congrArg N.side ?_⟩)
        · obtain ⟨a0, a1, a2⟩ := coe_sideAt (rightFace y z) hI
          exact Subtype.ext (space_ext a0 a1 a2)
        · obtain ⟨a0, a1, a2⟩ := coe_sideAt (leftFace y z) hI
          exact Subtype.ext (space_ext a0 a1 a2)
      · rw [(side_eq uA dA _).2 hz, (side_eq uB dB _).2 hz, huM', hvN']
        have hI : (2 * (z : ℝ) + 1) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [z.2.1], by linarith⟩
        refine congrArg jQ ((hmP' _ _).2 ⟨y, ⟨_, hI⟩, congrArg M'.side ?_, congrArg N'.side ?_⟩)
        · obtain ⟨a0, a1, a2⟩ := coe_sideAt (rightFace y z) hI
          exact Subtype.ext (space_ext a0 a1 a2)
        · obtain ⟨a0, a1, a2⟩ := coe_sideAt (leftFace y z) hI
          exact Subtype.ext (space_ext a0 a1 a2)
  -- and back
  obtain ⟨u', hu'M, hu'N⟩ := exists_map_of_two_pieces hiP.injective hjP.injective hcP
    (iT.comp iA) (jT.comp iB) fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hmP a b).1 e
      have hI : ((z : ℝ) + 1) / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
      show iT (iA (M.side _)) = jT (iB (N.side _))
      rw [← uA (rightFace y ⟨_, hI⟩) (rightFace y z) rfl rfl (by simp [rightFace]; ring),
        ← uB (leftFace y ⟨_, hI⟩) (leftFace y z) rfl rfl (by simp [leftFace]; ring)]
      exact (hmT _ _).2 ⟨y, ⟨_, hI⟩, rfl, rfl⟩
  obtain ⟨v', hv'M, hv'N⟩ := exists_map_of_two_pieces hiP'.injective hjP'.injective hcP'
    (iT.comp jA) (jT.comp jB) fun a b e => by
      obtain ⟨y, z, rfl, rfl⟩ := (hmP' a b).1 e
      have hI : ((z : ℝ) - 1) / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
      show iT (jA (M'.side _)) = jT (jB (N'.side _))
      rw [← dA (rightFace y ⟨_, hI⟩) (rightFace y z) rfl rfl (by simp [rightFace]; ring),
        ← dB (leftFace y ⟨_, hI⟩) (leftFace y z) rfl rfl (by simp [leftFace]; ring)]
      exact (hmT _ _).2 ⟨y, ⟨_, hI⟩, rfl, rfl⟩
  obtain ⟨G', hG'P, hG'P'⟩ := gQ.exists_map u' v' fun x => by
    rcases (range_sumLeft_union_range_sumRight m n).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [pb1, qt1, hu'M, hv'M]
      exact congrArg iT (gA.glue y)
    · rw [pb2, qt2, hu'N, hv'N]
      exact congrArg jT (gB.glue y)
  have hleft : ∀ z, G' (G z) = z := fun z => by
    rcases hcT.symm.subset (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases hcA.symm.subset (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hGA, huM, ContinuousMap.comp_apply, hG'P, hu'M]; rfl
      · rw [hGA, huM', ContinuousMap.comp_apply, hG'P', hv'M]; rfl
    · rcases hcB.symm.subset (mem_univ b) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hGB, hvN, ContinuousMap.comp_apply, hG'P, hu'N]; rfl
      · rw [hGB, hvN', ContinuousMap.comp_apply, hG'P', hv'N]; rfl
  have hright : ∀ z, G (G' z) = z := fun z => by
    rcases hcQ.symm.subset (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases hcP.symm.subset (mem_univ a) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hG'P, hu'M, ContinuousMap.comp_apply, hGA, huM]; rfl
      · rw [hG'P, hu'N, ContinuousMap.comp_apply, hGB, hvN]; rfl
    · rcases hcP'.symm.subset (mem_univ b) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hG'P', hv'M, ContinuousMap.comp_apply, hGA, huM']; rfl
      · rw [hG'P', hv'N, ContinuousMap.comp_apply, hGB, hvN']; rfl
  let F : Q.carrier ≃ₜ T.carrier :=
    { toFun := G'
      invFun := G
      left_inv := hright
      right_inv := hleft
      continuous_toFun := G'.continuous
      continuous_invFun := G.continuous }
  obtain ⟨Ψ, hbij, h12, hrim, h1, hsL, hsR⟩ := exists_seamIsotopy g h m n f k
  refine equivalent_of_sideIsotopy Ψ hbij (fun p t => (h12 p t).2) hrim h1 F (fun x => ?_)
    (fun x => ?_) fun p => ?_
  · show G' (Q.top x) = T.top x
    rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [tQ, pt1, hG'P, hu'M, tt1, tA]; rfl
    · rw [tQ, pt2, hG'P, hu'N, tt2, tB]; rfl
  · show G' (Q.bottom x) = T.bottom x
    rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [bQ, qb1, hG'P', hv'M, tb1, bA]; rfl
    · rw [bQ, qb2, hG'P', hv'N, tb2, bB]; rfl
  show G' (Q.side (Ψ (p, 0))) = T.side p
  obtain ⟨e1, e2⟩ := h12 p 0
  rcases exists_sideLeftCoord_or_sideRightCoord g f h k p with ⟨q, h0, hq1, hq2⟩ | ⟨q, h0, hq1, hq2⟩
  · rw [ts1 p q h0 hq1 hq2]
    have e0 := hsL p q h0 hq2
    rcases le_total 0 ((q : Space) 2) with hz | hz
    · have hI : (2 * (q : Space) 2 - 1) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith, by linarith [(abs_le.1 q.2.2).2]⟩
      obtain ⟨b0, b1, b2⟩ := coe_sideAt q hI
      rw [stackedLeftCoord_of_nonneg hz, ← b0, ← b2] at e0
      rw [(side_eq uQ dQ _).1 (by rw [e2, hq2]; exact hz), hG'P, e2, hq2,
        (side_eq uA dA q).1 hz]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt (Ψ (p, 0)) hI
      rw [ps1 _ _ (a0.trans e0) (a1.trans (e1.trans (hq1.trans b1.symm))) (a2.trans b2.symm),
        hu'M]
      rfl
    · have hI : (2 * (q : Space) 2 + 1) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [(abs_le.1 q.2.2).1], by linarith⟩
      obtain ⟨b0, b1, b2⟩ := coe_sideAt q hI
      rw [stackedLeftCoord_of_nonpos hz, ← b0, ← b2] at e0
      rw [(side_eq uQ dQ _).2 (by rw [e2, hq2]; exact hz), hG'P', e2, hq2,
        (side_eq uA dA q).2 hz]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt (Ψ (p, 0)) hI
      rw [qs1 _ _ (a0.trans e0) (a1.trans (e1.trans (hq1.trans b1.symm))) (a2.trans b2.symm),
        hv'M]
      rfl
  · rw [ts2 p q h0 hq1 hq2]
    have e0 := hsR p q h0 hq2
    rcases le_total 0 ((q : Space) 2) with hz | hz
    · have hI : (2 * (q : Space) 2 - 1) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith, by linarith [(abs_le.1 q.2.2).2]⟩
      obtain ⟨b0, b1, b2⟩ := coe_sideAt q hI
      rw [stackedRightCoord_of_nonneg hz, ← b0, ← b2] at e0
      rw [(side_eq uQ dQ _).1 (by rw [e2, hq2]; exact hz), hG'P, e2, hq2,
        (side_eq uB dB q).1 hz]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt (Ψ (p, 0)) hI
      rw [ps2 _ _ (a0.trans e0) (a1.trans (e1.trans (hq1.trans b1.symm))) (a2.trans b2.symm),
        hu'N]
      rfl
    · have hI : (2 * (q : Space) 2 + 1) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [(abs_le.1 q.2.2).1], by linarith⟩
      obtain ⟨b0, b1, b2⟩ := coe_sideAt q hI
      rw [stackedRightCoord_of_nonpos hz, ← b0, ← b2] at e0
      rw [(side_eq uQ dQ _).2 (by rw [e2, hq2]; exact hz), hG'P', e2, hq2,
        (side_eq uB dB q).2 hz]
      obtain ⟨a0, a1, a2⟩ := coe_sideAt (Ψ (p, 0)) hI
      rw [qs2 _ _ (a0.trans e0) (a1.trans (e1.trans (hq1.trans b1.symm))) (a2.trans b2.symm),
        hv'N]
      rfl

end FiniteTypeFoundations.Cobordism

end
