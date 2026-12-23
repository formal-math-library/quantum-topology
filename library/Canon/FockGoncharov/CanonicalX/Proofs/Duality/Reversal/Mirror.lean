import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Atlases
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Relabel
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice

/-!
# The mirror image of a ribbon graph

The mirror image of a ribbon graph has the opposite cyclic order at every vertex, hence the left
and the right turns exchanged. It has the same charts on the `A`-space and the same horocycle
lengths, and the point with the opposite coordinates on it has the same curves with every end
winding in the other direction: the sums around all the holes change their sign.

## Main definitions

* `ConjectureProofs.FGDuality.Reversal.mirror`, `mirrorHole`.

## Main statements

* `curveValue_mirror`, `holeSum_mirror`, `aAtlas_mirror`.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The mirror image of a ribbon graph: the opposite order at every vertex. -/
def mirror : TrivalentRibbonGraph E where
  rot := Γ.rot⁻¹
  rot_rot_rot d := by
    simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_eq]
    exact (Γ.rot_rot_rot d).symm
  rot_ne d h := Γ.rot_ne d (by
    rw [Equiv.Perm.coe_inv, Equiv.symm_apply_eq] at h
    exact h.symm)

/-- The rotation of the mirror image is two rotations of the graph. -/
theorem rot_mirror (y : E × Bool) : (mirror Γ).rot y = Γ.rot (Γ.rot y) := by
  simp only [mirror, Equiv.Perm.coe_inv, Equiv.symm_apply_eq]
  exact (Γ.rot_rot_rot y).symm

/-- The loops of the mirror image are those of the graph. -/
theorem isLoop_mirror (k : E) : (mirror Γ).IsLoop k ↔ Γ.IsLoop k := by
  simp only [IsLoop, mirror, Equiv.Perm.coe_inv, Equiv.symm_apply_eq]
  tauto

/-- The turns of the mirror image are the turns of the graph exchanged. -/
theorem left_mirror : (mirror Γ).left = Γ.right ∧ (mirror Γ).right = Γ.left :=
  ⟨by simp [mirror, TrivalentRibbonGraph.left, TrivalentRibbonGraph.right],
    by simp [mirror, TrivalentRibbonGraph.left, TrivalentRibbonGraph.right]⟩

/-- Turning right, read on the opposite oriented edges, is turning left backwards. -/
theorem semiconj_otherEnd_right (d : E × Bool) :
    otherEnd (Γ.right d) = Γ.left⁻¹ (otherEnd d) := by
  rw [Equiv.Perm.eq_inv_iff_eq]
  exact left_otherEnd_right d

/-- The left turns of the mirror image are those of the graph on the opposite oriented edges. -/
theorem sameCycle_mirror (d d' : E × Bool) :
    (mirror Γ).left.SameCycle d d' ↔ Γ.left.SameCycle (otherEnd d) (otherEnd d') := by
  have h : Γ.left⁻¹ = otherEnd * (mirror Γ).left * otherEnd⁻¹ := by
    refine Equiv.ext fun y => ?_
    obtain ⟨d, rfl⟩ := otherEnd.surjective y
    simp [(left_mirror Γ).1, semiconj_otherEnd_right]
  rw [← Equiv.Perm.sameCycle_inv (f := Γ.left), h, Equiv.Perm.sameCycle_conj]
  simp

/-- The holes of the mirror image are the holes of the graph: the hole on the left of an oriented
edge is the hole on the right of it in the graph. -/
def mirrorHole : (mirror Γ).Hole ≃ Γ.Hole :=
  Quotient.congr otherEnd (sameCycle_mirror Γ)

/-- The value of the bijection of the holes on the hole of an oriented edge. -/
theorem mirrorHole_hole (d : E × Bool) :
    mirrorHole Γ ((mirror Γ).hole d) = Γ.hole (otherEnd d) :=
  rfl

/-- A connected graph has a connected mirror image. -/
theorem isConnected_mirror (h : Γ.IsConnected) : (mirror Γ).IsConnected := by
  refine ⟨h.1, fun d d' => ?_⟩
  induction h.2 d d' with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    refine ih.trans ?_
    rcases hab with rfl | rfl
    · refine .head (Or.inl rfl) (.single (Or.inl ?_))
      show Γ.rot a = Γ.rot⁻¹ (Γ.rot⁻¹ a)
      simp only [Equiv.Perm.eq_inv_iff_eq]
      exact Γ.rot_rot_rot a
    · exact .single (Or.inr rfl)

variable [DecidableEq E] [Fintype E] (x : E → ℤ)

/-- The sum around a hole of the opposite coordinates on the mirror image. -/
theorem holeSum_mirror (p : (mirror Γ).Hole) :
    (ofCoord (-x) : XTropicalPoint (mirror Γ)).holeSum p =
      -(ofCoord x : XTropicalPoint Γ).holeSum (mirrorHole Γ p) := by
  unfold XTropicalPoint.holeSum
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv otherEnd _ _ fun d => ?_
  have hiff : Γ.hole (otherEnd d) = mirrorHole Γ p ↔ (mirror Γ).hole d = p := by
    rw [← mirrorHole_hole, (mirrorHole Γ).apply_eq_iff_eq]
  by_cases h : (mirror Γ).hole d = p
  · rw [if_pos h, if_pos (hiff.2 h)]; rfl
  · rw [if_neg h, if_neg (hiff.not.2 h)]; rfl

/-- **The mirror image of a point has the same curves.** -/
theorem curveValue_mirror {K : Type*} [Field K] (a : E → K) :
    (ofCoord (-x) : XTropicalPoint (mirror Γ)).curveValue a =
      (ofCoord x : XTropicalPoint Γ).curveValue a := by
  obtain ⟨hl, hr⟩ := left_mirror Γ
  refine curveValue_of_equiv (ofCoord x) (ofCoord (-x)) a
    ((Equiv.refl _).prodCongr (Equiv.subLeft (-1))) 1 (fun v => rfl) (fun d => rfl) (fun d => rfl)
    ?_ ?_ ?_ ?_
  · rintro ⟨d, j⟩
    simp only [XTropicalPoint.next, ofCoord, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl,
      id_eq, Equiv.subLeft_apply, hl, hr, Pi.neg_apply]
    split_ifs <;> simp only [Prod.map_apply, id_eq, Equiv.subLeft_apply, Prod.mk.injEq, true_and]
      <;> omega
  · rintro ⟨d, j⟩
    simp only [XTropicalPoint.rev, ofCoord, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl,
      id_eq, Equiv.subLeft_apply, Pi.neg_apply]
    refine Prod.ext rfl ?_
    simp only
    omega
  · rintro ⟨d, j⟩
    simp only [XTropicalPoint.IsSwitch, ofCoord, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_refl, id_eq, Equiv.subLeft_apply, Pi.neg_apply]
    omega
  · rintro ⟨d, j⟩
    simp only [cornerTerm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq,
      Equiv.subLeft_apply, hl, hr]
    split_ifs <;> first | rfl | omega

omit [Fintype E] in
/-- The flips commute with taking the mirror image, up to the ends of the flipped edge. -/
theorem sameUpToEnds_mirror_flip (k : E) :
    SameUpToEnds ((mirror Γ).flip k) (mirror (Γ.flip k)) := by
  have hloop := isLoop_mirror Γ k
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, flip_of_isLoop _ k (hloop.2 h)]
    exact SameUpToEnds.refl _
  have h' : ¬ (mirror Γ).IsLoop k := hloop.not.2 h
  refine ⟨Equiv.swap (k, false) (k, true), fun d => ?_, eq_of_rot_eq (Equiv.ext fun y => ?_)⟩
  · simp only [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp [*]
  generalize hσ : Equiv.swap (k, false) (k, true) = σ at *
  obtain ⟨d, rfl⟩ := σ.surjective y
  rw [conj_rot]
  show (Γ.flip k).rot⁻¹ (σ d) = σ (((mirror Γ).flip k).rot d)
  rw [Equiv.Perm.inv_eq_iff_eq]
  -- the vertices of both graphs, computed from those of `Γ`
  have hm := rot_mirror Γ
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := flip_rot (mirror Γ) k h'
  simp only [hm, Γ.rot_rot_rot] at m1 m2 m3 m4 m5 m6
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  have keep : ∀ y : E × Bool, y.1 ≠ k → σ y = y := fun y hy =>
    hσ ▸ Equiv.swap_apply_of_ne_of_ne (fun e => hy (congrArg Prod.fst e))
      (fun e => hy (congrArg Prod.fst e))
  have hσf : σ (k, false) = (k, true) := hσ ▸ Equiv.swap_apply_left _ _
  have hσt : σ (k, true) = (k, false) := hσ ▸ Equiv.swap_apply_right _ _
  have kp := keep _ hp
  have kq := keep _ hq
  have kr := keep _ hr
  have ks := keep _ hs
  by_cases d1 : d = (k, false)
  · subst d1; simp [*]
  by_cases d2 : d = (k, true)
  · subst d2; simp [*]
  by_cases d3 : d = Γ.rot (k, false)
  · subst d3; simp [*]
  by_cases d4 : d = Γ.rot (Γ.rot (k, false))
  · subst d4; simp [*]
  by_cases d5 : d = Γ.rot (k, true)
  · subst d5; simp [*]
  by_cases d6 : d = Γ.rot (Γ.rot (k, true))
  · subst d6; simp [*]
  have hk : d.1 ≠ k := fst_ne_of_ne k d d1 d2
  have hne : ∀ c : Bool, d ≠ Γ.rot (k, c) ∧ d ≠ Γ.rot (Γ.rot (k, c)) := by
    rintro (_ | _) <;> exact ⟨‹_›, ‹_›⟩
  have hd : (mirror Γ).rot d = Γ.rot (Γ.rot d) := hm d
  have g : ((mirror Γ).flip k).rot d = Γ.rot (Γ.rot d) := by
    rw [flip_rot_of_ne (mirror Γ) k d d1 d2 ?_ ?_ ?_ ?_, hd] <;> simp [Γ.rot_rot_rot, *]
  have hrd : (Γ.rot (Γ.rot d)).1 ≠ k := by
    refine fst_ne_of_ne k _ (fun e => ?_) (fun e => ?_) <;>
    · have e' := congrArg Γ.rot e
      rw [Γ.rot_rot_rot] at e'
      first | exact (hne false).1 e' | exact (hne true).1 e'
  have back : ∀ y, Γ.rot (Γ.rot d) = y → d = Γ.rot y := fun y e => by
    rw [← e, Γ.rot_rot_rot]
  rw [keep d hk, g, keep _ hrd, flip_rot_of_ne Γ k _
    (fun e => d3 (back _ e)) (fun e => d5 (back _ e)) (fun e => d4 (back _ e))
    (fun e => d1 ((back _ e).trans (Γ.rot_rot_rot _))) (fun e => d6 (back _ e))
    (fun e => d2 ((back _ e).trans (Γ.rot_rot_rot _))), Γ.rot_rot_rot]

omit [Fintype E] in
/-- The flips along a list commute with the mirror image, up to the ends of edges. -/
theorem sameUpToEnds_flips_mirror (w : List E) :
    SameUpToEnds (flips (mirror Γ) w) (mirror (flips Γ w)) := by
  induction w using List.reverseRecOn with
  | nil => exact SameUpToEnds.refl _
  | append_singleton w k ih =>
    rw [flips_concat, flips_concat]
    exact (ih.flip k).trans (sameUpToEnds_mirror_flip _ k)

omit [Fintype E] in
/-- The flip of the `A`-coordinates is the same in the mirror image. -/
theorem aFlip_mirror {K : Type*} [Field K] (k : E) (a : E → K) :
    aFlip (mirror Γ) k a = aFlip Γ k a := by
  have hloop := isLoop_mirror Γ k
  have hm := rot_mirror Γ
  unfold aFlip
  split_ifs with h h' h'
  · rfl
  · exact absurd (hloop.1 h) h'
  · exact absurd (hloop.2 h') h
  · congr 2
    simp only [hm, Γ.rot_rot_rot]
    ring

omit [Fintype E] in
/-- The mirror image has the same charts on the `A`-space. -/
theorem aAtlas_mirror (w : List E) : aAtlas (mirror Γ) w = aAtlas Γ w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    show aChart _ coord _ = aChart Γ coord _
    rw [aChart_concat, aChart_concat, ← (sameUpToEnds_flips_mirror Γ w).aFlip_eq k, aFlip_mirror]
    exact congrArg _ ih

end ConjectureProofs.FGDuality.Reversal
