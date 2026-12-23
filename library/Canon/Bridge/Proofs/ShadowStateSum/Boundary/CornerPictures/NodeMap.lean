/-
The map of a node onto the mirrored node of the finger it is joined to.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowFigure
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.NodeCoord
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Ends

/-!
# Maps of nodes at the joints

A twist undone by an isotopy of the boundary of the cone gives a map of nodes; reflected in the
middle of the finger it carries the node of a finger onto that of the finger joined to it.  In
coordinates it is the twist, the end of the isotopy and the mirror, the two halves kept or
exchanged; at the bottom of a slot it keeps the parameter across the band or reverses it with
the halves.

## Main definitions

* `Canon.ShadowRow.nodeMap`: the map of the nodes.

## Main results

* `Canon.CraneYetter.IsUntwist.bijOn_nodeMap`, `continuousOn_nodeMap`: it is a map of the discs;
* `Canon.CraneYetter.IsUntwist.nodeMap_band`: it carries ends of bands to ends of bands.
-/

open Set Metric Function

noncomputable section

namespace Canon.CraneYetter

/-- The mirror carries the bottom of a column to that of the mirrored column. -/
theorem nodeFoot_mirror (S : Finset (Fin 4)) (m : Fin 4) (r : ℝ) :
    (-(nodeFoot S m r).1, (nodeFoot S m r).2) = nodeFoot (S.image Fin.rev) m.rev (-r) := by
  have e : (strandPlace m.rev).1 + tubeRadius * -r = -((strandPlace m).1 + tubeRadius * r) := by
    rw [(strandPlace_rev m).1]; ring
  simp only [nodeFoot, e, slotDepth, slotShare_mirror]
  simp only [capHalf, neg_sq]

variable {τ : ℂ × ℝ → ℂ × ℝ} {S : Finset (Fin 4)} {π : Equiv.Perm (Fin 4)} {swap : Bool}
  {turns : Fin 4 → ℤ} {g : ℝ × ℝ → ℝ × ℝ} {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}

/-- At the end of the isotopy the circle of a slot is kept or turned by half. -/
theorem IsUntwist.apply_slotPoint (h : IsUntwist τ S π swap turns g H H') {n : Fin 4} (hn : n ∈ S)
    {w : ℂ} (hw : ‖w‖ = 1) :
    H 1 (slotPoint (π n) w, -1) = (slotPoint (π n) (cond swap (-w) w), -1) := by
  have h1 := ((h.keeps n hn 1).1.apply_slotTurn false hw.le).1
  obtain ⟨φ, -, -, hφ, hφ'⟩ := h.rigid n hn
  have hturn : slotTurn (H 1) (π n) false w = cond swap (-w) w := by
    rw [hφ' 1 w hw, hφ, show ((Real.pi * turns n : ℝ) : ℂ) * Complex.I =
      (turns n : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
    cases swap
    · rw [(Int.not_odd_iff_even.1 fun ho => by simpa using (h.turns_parity n hn).1 ho).neg_one_zpow]
      simp
    · rw [((h.turns_parity n hn).2 rfl).neg_one_zpow]
      simp
  simpa [slotFlip, hturn] using h1

/-- **The map at the bottom of a slot**: the slot goes to its image, the part of the column kept or
reversed with the halves. -/
theorem IsUntwist.map_nodeFoot (h : IsUntwist τ S π swap turns g H H')
    (hτ : ∀ n ∈ S, ∀ e : ℂ, ‖e‖ = 1 → τ (slotPoint n e, -1) = (slotPoint (π n) e, -1))
    {n : Fin 4} (hn : n ∈ S) {r : ℝ} (hr : |r| ≤ 1) :
    g (nodeFoot S n r) = nodeFoot (S.image π) (π n) (ShadowRow.endSign swap r) := by
  have hr' : |ShadowRow.endSign swap r| ≤ 1 := by cases swap <;> simpa [ShadowRow.endSign] using hr
  have hw : ‖(⟨r, √(1 - r ^ 2)⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply,
      Real.mul_self_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hr))]
    ring
  refine (bijOn_usedNodeCoord (S.image π) (xor true swap)).injOn
    (h.bijOn_node.mapsTo (usedNodeCoord_foot hn hr true).1) (usedNodeCoord_foot (Finset.mem_image_of_mem _ hn) hr' true).1 ?_
  rw [← h.coord true _ (usedNodeCoord_foot hn hr true).1, (usedNodeCoord_foot hn hr _).2,
    (usedNodeCoord_foot (Finset.mem_image_of_mem _ hn) hr' _).2,
    show sideSign true = 1 from rfl, one_mul, hτ n hn _ hw, h.apply_slotPoint hn hw]
  cases swap
  · simp [ShadowRow.endSign, sideSign]
  · refine congrArg (fun w => (slotPoint (π n) w, (-1 : ℝ))) (Complex.ext ?_ ?_) <;>
      simp [ShadowRow.endSign, sideSign]

end Canon.CraneYetter

namespace Canon.ShadowRow

open CraneYetter

/-- An end of a rim is the bottom of the column of its slot. -/
theorem rimPoint_endTime {B : BlockArcs} {J : Finset (Fin 10)} {j : Fin 10} (hj : j ∈ J) (up : Bool)
    {a : ℝ} (ha : |a| ≤ 1) :
    rimPoint B j (rimParam (endTime up, a)) = fingerPlace (B.endAt j up).1
      (nodeFoot (usedSlots B J (B.endAt j up).1) (B.endAt j up).2 (endSign up a)) := by
  have e : (strandShift up (a : ℂ)).1 = tubeRadius * endSign up a := by
    cases up <;> simp [strandShift, endSign]
  rw [rimParam_endTime, rimPoint_end hj up ha, e]
  rfl

/-- The map `g` of nodes, seen from the finger `k` and mirrored at the finger `l`. -/
def nodeMap (S : Finset (Fin 4)) (k l : Fin 5) (g : ℝ × ℝ → ℝ × ℝ) (y : TwoSphere) : TwoSphere :=
  planeToSphere (fingerPlace l
    (-(g (invFunOn (fun p => planeToSphere (fingerPlace k p)) (nodePatch S) y)).1,
      (g (invFunOn (fun p => planeToSphere (fingerPlace k p)) (nodePatch S) y)).2))

theorem nodeMap_apply {S : Finset (Fin 4)} {k l : Fin 5} {g : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hp : p ∈ nodePatch S) :
    nodeMap S k l g (planeToSphere (fingerPlace k p)) =
      planeToSphere (fingerPlace l (-(g p).1, (g p).2)) := by
  have hi : InjOn (fun p => planeToSphere (fingerPlace k p)) (nodePatch S) :=
    fun p _ q _ e => injective_fingerPlace k (injective_planeToSphere e)
  rw [nodeMap, hi.leftInvOn_invFunOn hp]

open Geometry Geometry.SimplicialComplex in
/-- The disc of a node of the figure of a block. -/
theorem image_node_rowFigure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
    (ξ : RowBlock ε F) (k : BlockNode ε F ξ) :
    (rowFigure ε F ξ).node k '' closedBall 0 1 =
      (fun p => planeToSphere (fingerPlace k p)) '' nodePatch (planarSlots ε F ξ k) := by
  rw [← (bijOn_nodeChart _).image_eq, image_image]
  rfl

end Canon.ShadowRow

namespace Canon.CraneYetter

open ShadowRow

variable {τ : ℂ × ℝ → ℂ × ℝ} {S : Finset (Fin 4)} {π : Equiv.Perm (Fin 4)} {swap : Bool}
  {turns : Fin 4 → ℤ} {g : ℝ × ℝ → ℝ × ℝ} {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}

/-- **The map of a node onto the mirrored node** is a bijection of the discs. -/
theorem IsUntwist.bijOn_nodeMap (h : IsUntwist τ S π swap turns g H H') (k l : Fin 5) :
    BijOn (nodeMap S k l g) ((fun p => planeToSphere (fingerPlace k p)) '' nodePatch S)
      ((fun p => planeToSphere (fingerPlace l p)) '' nodePatch ((S.image π).image Fin.rev)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, (mem_nodePatch_mirror_iff _ _ _).2 (h.bijOn_node.mapsTo hp), (nodeMap_apply hp).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    rw [nodeMap_apply hp, nodeMap_apply hq] at e
    have e' := injective_fingerPlace l (injective_planeToSphere e)
    simp only [Prod.mk.injEq, neg_inj] at e'
    rw [h.bijOn_node.injOn hp hq (Prod.ext e'.1 e'.2)]
  · rintro _ ⟨⟨x, y⟩, hq, rfl⟩
    obtain ⟨p, hp, e⟩ := h.bijOn_node.surjOn ((mem_nodePatch_mirror_iff (S.image π) (-x) y).1
      (by rwa [neg_neg]))
    exact ⟨_, mem_image_of_mem _ hp, by simp [nodeMap_apply hp, e]⟩

/-- It is continuous on the disc. -/
theorem IsUntwist.continuousOn_nodeMap (h : IsUntwist τ S π swap turns g H H') (k l : Fin 5) :
    ContinuousOn (nodeMap S k l g) ((fun p => planeToSphere (fingerPlace k p)) '' nodePatch S) := by
  have hf : ∀ k, Continuous (fingerPlace k) := fun k => by unfold fingerPlace; fun_prop
  have hc : IsCompact (nodePatch S) := by
    rw [← (bijOn_nodeChart S).image_eq]
    exact (isCompact_closedBall 0 1).image (continuous_nodeChart S)
  have hinv := continuousOn_invFunOn hc (continuous_planeToSphere.comp (hf k)).continuousOn
    fun p _ q _ e => injective_fingerPlace k (injective_planeToSphere e)
  have hg := h.continuousOn_node.comp hinv fun y hy => invFunOn_mem hy
  exact (continuous_planeToSphere.comp (hf l)).comp_continuousOn
    ((continuous_fst.comp_continuousOn hg).neg.prodMk (continuous_snd.comp_continuousOn hg))

/-- **Ends of bands go to ends of bands**: the band at the slot `n` to the band at the mirror of
the image, with the opposite end there, turned over exactly when the halves are exchanged. -/
theorem IsUntwist.nodeMap_band (h : IsUntwist τ S π swap turns g H H')
    (hτ : ∀ n ∈ S, ∀ e : ℂ, ‖e‖ = 1 → τ (slotPoint n e, -1) = (slotPoint (π n) e, -1))
    {B B' : BlockArcs} {J J' : Finset (Fin 10)} {j j' : Fin 10} (hj : j ∈ J) (hj' : j' ∈ J')
    {k l : Fin 5} {n : Fin 4} {up : Bool} (hend : B.endAt j up = (k, n))
    (hend' : B'.endAt j' (!up) = (l, (π n).rev)) (hS : usedSlots B J k = S)
    (hS' : usedSlots B' J' l = (S.image π).image Fin.rev) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    nodeMap S k l g (planeToSphere (rimPoint B j (rimParam (endTime up, a)))) =
      planeToSphere (rimPoint B' j' (rimParam (bandFlip swap (endTime (!up), a)))) := by
  have hn : n ∈ S := by
    rw [← hS]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, up, hend⟩
  have ha' : |endSign swap a| ≤ 1 := abs_le.2 (endSign_mem ha)
  have hr : |endSign up a| ≤ 1 := abs_le.2 (endSign_mem ha)
  rw [bandFlip_end, ← endSign, rimPoint_endTime hj up (abs_le.2 ha), rimPoint_endTime hj' _ ha',
    hend, hend', hS, hS', nodeMap_apply (usedNodeCoord_foot hn hr true).1, h.map_nodeFoot hτ hn hr,
    nodeFoot_mirror]
  congr 3
  cases up <;> cases swap <;> simp [endSign]

end Canon.CraneYetter

end
