/-
The face map of a node whose circle is turned round.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.CrossCircle
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.PieceMaps
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Topology.SphereCone

/-!
# Exchanging the sides of a node by a reversal of its circle

A reversal of the circle of a node that carries the foot of each slot, turned round, onto that of
another extends by cones to a map of the boundary of the cone.  It exchanges the two sides and
carries each slot, half turned, onto its image; on both sides it is one map of the plane.

## Main results

* `Canon.CraneYetter.exists_rim_of_nodeShellPoint`: where a node meets the circle of a slot;
* `Canon.CraneYetter.exists_reversedNode`: the map.
-/

open Set Function Metric
open unitInterval

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

private abbrev Ball : Type := closedBall (0 : ℂ) 1

private abbrev Circ : Type := sphere (0 : ℂ) 1

variable {S : Finset (Fin 4)}

theorem nodeShellPoint_rimLoop {m : Fin 4} (hm : m ∈ S) {a : ℝ} (ha : |a| ≤ 1) (b : Bool) :
    nodeShellPoint S b (rimLoop (slotAt m + 8 * a) : ℂ) =
      (slotPoint m ⟨a, sideSign b * √(1 - a ^ 2)⟩, -1) := by
  rw [nodeShellPoint, nodeChart_rimLoop S m ha, (usedNodeCoord_foot hm ha b).2]

/-- A node meets the circle of a slot in its foot. -/
theorem exists_rim_of_nodeShellPoint {b : Bool} {z : Ball} {m : Fin 4} (hm : m ∈ S) {e : ℂ}
    (he : ‖e‖ = 1) (h : nodeShellPoint S b z = (slotPoint m e, -1)) :
    |e.re| ≤ 1 ∧ z = rimBall (rimLoop (slotAt m + 8 * e.re)) ∧
      e = ⟨e.re, sideSign b * √(1 - e.re ^ 2)⟩ := by
  have ha : |e.re| ≤ 1 := (Complex.abs_re_le_norm e).trans he.le
  have hside : 0 ≤ sideSign b * e.im := by
    refine (slotPoint_mem_half_iff m he.le b).1 (h ▸ ?_)
    exact ((sideHoles_eq_inter _ _).subset (nodeShellPoint_mem b z)).1
  have him : e.im = sideSign b * √(1 - e.re ^ 2) := by
    have h2 : 1 - e.re ^ 2 = e.im ^ 2 := by
      have := Complex.sq_norm e
      rw [he, Complex.normSq_apply] at this
      nlinarith
    rw [h2, Real.sqrt_sq_eq_abs]
    cases b <;> simp [sideSign] at hside ⊢
    · rw [abs_of_nonpos hside, neg_neg]
    · exact (abs_of_nonneg hside).symm
  refine ⟨ha, ?_, Complex.ext rfl him⟩
  refine Subtype.ext (((bijOn_usedNodeCoord S b).comp (bijOn_nodeChart S)).injOn z.2
    (rimBall _).2 ?_)
  show nodeShellPoint S b z = nodeShellPoint S b _
  rw [h, show ((rimBall (rimLoop (slotAt m + 8 * e.re)) : Ball) : ℂ) =
    rimLoop (slotAt m + 8 * e.re) from rfl, nodeShellPoint_rimLoop hm ha, ← him]

/-- The charts of the pieces of the boundary for the slots of `S`. -/
def slotChart (S : Finset (Fin 4)) (q : (Bool ⊕ {m // m ∈ S}) × Ball) : Shell :=
  match q with
  | (.inl b, z) => ⟨nodeShellPoint S b z, coneHalf_subset b
      ((sideHoles_eq_inter _ _).subset (nodeShellPoint_mem b z)).1⟩
  | (.inr m, z) => ⟨(slotPoint m.1 z, -1), (slotPoint_mem m.1 (mem_closedBall_zero_iff.1 z.2)).2⟩

theorem continuous_slotChart : Continuous (slotChart S) := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  rcases i with b | m
  · exact (((continuous_usedNodeCoord S b).comp (continuous_nodeChart S)).comp
      continuous_subtype_val).subtype_mk _
  · exact ((continuous_slotPoint m.1).comp continuous_subtype_val).subtype_mk _

theorem surjective_slotChart : Surjective (slotChart S) := fun x => by
  by_cases hd : ∃ m ∈ S, (x : ℂ × ℝ) ∈ slotOpenDisc m
  · obtain ⟨m, hm, hx⟩ := hd
    obtain ⟨e, he, hxe⟩ := mem_slotDisc_iff.1 (slotOpenDisc_subset m hx)
    exact ⟨(.inr ⟨m, hm⟩, ⟨e, mem_closedBall_zero_iff.2 he⟩), Subtype.ext hxe.symm⟩
  · obtain ⟨b, hb⟩ : ∃ b, (x : ℂ × ℝ) ∈ sideHoles S b := by
      rcases (sideHoles_union S).symm.subset
        (show (x : ℂ × ℝ) ∈ slotHoles S from ⟨x.2, fun m hm hx => hd ⟨m, hm, hx⟩⟩) with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨z, hz, e⟩ := ((bijOn_usedNodeCoord S b).comp (bijOn_nodeChart S)).surjOn hb
    exact ⟨(.inl b, ⟨z, hz⟩), Subtype.ext e⟩

theorem slotChart_meet (q q' : (Bool ⊕ {m // m ∈ S}) × Ball)
    (h : slotChart S q = slotChart S q') :
    q = q' ∨ ‖(q.2 : ℂ)‖ = 1 ∧ ‖(q'.2 : ℂ)‖ = 1 := by
  obtain ⟨i, z⟩ := q
  obtain ⟨j, w⟩ := q'
  have h' : (slotChart S (i, z) : ℂ × ℝ) = slotChart S (j, w) := congrArg Subtype.val h
  rcases i with b | m <;> rcases j with c | n <;> simp only [slotChart] at h'
  · rcases eq_or_ne b c with rfl | hbc
    · exact .inl (Prod.ext rfl (Subtype.ext (((bijOn_usedNodeCoord S b).comp
        (bijOn_nodeChart S)).injOn z.2 w.2 h')))
    · obtain rfl : c = !b := by cases b <;> cases c <;> simp at hbc ⊢
      refine .inr ⟨norm_eq_one_of_node (S := S) (b := b) (.inl ?_),
        norm_eq_one_of_node (S := S) (b := !b) (.inl ?_)⟩
      · rw [h']
        exact ((sideHoles_eq_inter _ _).subset (nodeShellPoint_mem (!b) w)).1
      · rw [← h', Bool.not_not]
        exact ((sideHoles_eq_inter _ _).subset (nodeShellPoint_mem b z)).1
  · have hd : nodeShellPoint S b z ∈ slotDisc n.1 :=
      mem_slotDisc_iff.2 ⟨w, mem_closedBall_zero_iff.1 w.2, h'⟩
    obtain ⟨e, he, hze⟩ :=
      mem_slotCircle_iff.1 (mem_slotCircle_of_mem_holes n.2 (nodeShellPoint_mem b z).1 hd)
    refine .inr ⟨norm_eq_one_of_node (.inr ⟨n.1, n.2, hd⟩), ?_⟩
    rwa [slotPoint_injective n.1 (Prod.ext_iff.1 (h'.symm.trans hze)).1]
  · have hd : nodeShellPoint S c w ∈ slotDisc m.1 :=
      mem_slotDisc_iff.2 ⟨z, mem_closedBall_zero_iff.1 z.2, h'.symm⟩
    obtain ⟨e, he, hze⟩ :=
      mem_slotCircle_iff.1 (mem_slotCircle_of_mem_holes m.2 (nodeShellPoint_mem c w).1 hd)
    refine .inr ⟨?_, norm_eq_one_of_node (.inr ⟨m.1, m.2, hd⟩)⟩
    rwa [slotPoint_injective m.1 (Prod.ext_iff.1 (h'.trans hze)).1]
  · have hmn : m.1 = n.1 := eq_of_mem_slotDisc
      (mem_slotDisc_iff.2 ⟨z, mem_closedBall_zero_iff.1 z.2, rfl⟩)
      (mem_slotDisc_iff.2 ⟨w, mem_closedBall_zero_iff.1 w.2, h'⟩)
    obtain rfl : m = n := Subtype.ext hmn
    exact .inl (Prod.ext rfl (Subtype.ext (slotPoint_injective m.1 (Prod.ext_iff.1 h').1)))

/-- The half turn of the ball. -/
private def turnedBall : Ball ≃ₜ Ball where
  toFun z := ⟨-z, mem_closedBall_zero_iff.2
    (by rw [norm_neg]; exact mem_closedBall_zero_iff.1 z.2)⟩
  invFun z := ⟨-z, mem_closedBall_zero_iff.2
    (by rw [norm_neg]; exact mem_closedBall_zero_iff.1 z.2)⟩
  left_inv z := Subtype.ext (neg_neg _)
  right_inv z := Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _

/-- **The map exchanging the sides.** -/
theorem exists_reversedNode {π : Fin 4 → Fin 4} (hπ : ∀ m ∈ S, π m ∈ S)
    (hππ : ∀ m, π (π m) = m) (G : Circ ≃ₜ Circ) (hG : ∀ z, G (G z) = z)
    (hfoot : ∀ m ∈ S, ∀ a : ℝ, |a| ≤ 1 →
      G (rimLoop (slotAt m + 8 * a)) = rimLoop (slotAt (π m) + 8 * -a)) :
    ∃ (plane : ℝ × ℝ → ℝ × ℝ) (R : Shell ≃ₜ Shell), ContinuousOn plane (nodePatch S) ∧
      BijOn plane (nodePatch S) (nodePatch S) ∧
      (∀ b, ∀ q ∈ nodePatch S,
        shellExtend R (usedNodeCoord S b q) = usedNodeCoord S (!b) (plane q)) ∧
      (∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 →
        shellExtend R (slotPoint m e, -1) = (slotPoint (π m) (-e), -1)) ∧
      (∀ m ∈ S, ∀ a : ℝ, |a| ≤ 1 → plane (nodeFoot S m a) = nodeFoot S (π m) (-a)) ∧
      ∀ z : Circ, plane (nodeChart S z) = nodeChart S (G z) := by
  set φ : Ball ≃ₜ Ball := Homeomorph.SphereCone.coneHomeomorph G
  have hφ : ∀ z : Circ, φ (rimBall z) = rimBall (G z) := fun z =>
    Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one G (norm_rimBall z))
  set π' : Bool ⊕ {m // m ∈ S} → Bool ⊕ {m // m ∈ S} :=
    Sum.map (fun b => !b) fun m => ⟨π m.1, hπ m.1 m.2⟩
  have hπ' : Bijective π' := Involutive.bijective fun i => by
    rcases i with b | m <;> simp [π', hππ]
  set ψ : Bool ⊕ {m // m ∈ S} → Ball ≃ₜ Ball := Sum.elim (fun _ => φ) fun _ => turnedBall
  -- the circle of a node, turned round, keeps what is free and carries feet to feet
  have hfree : ∀ (b : Bool) (z : Circ), nodeShellPoint S b z = nodeShellPoint S (!b) z →
      nodeShellPoint S b (G z) = nodeShellPoint S (!b) (G z) := fun b z hz => by
    rcases node_cases (S := S) (b := b) (norm_rimBall (G z)) with h | ⟨m, hm, hc⟩
    · exact (node_flip (z := rimBall (G z)) h).symm
    obtain ⟨e, he, hze⟩ := mem_slotCircle_iff.1 hc
    obtain ⟨ha, hw, -⟩ := exists_rim_of_nodeShellPoint hm he hze
    have hw' : G z = rimLoop (slotAt m + 8 * e.re) := Subtype.ext (congrArg Subtype.val hw :)
    have hz' : z = rimLoop (slotAt (π m) + 8 * -e.re) := by rw [← hG z, hw', hfoot m hm _ ha]
    rw [hz', nodeShellPoint_rimLoop (hπ m hm) (by rwa [abs_neg]),
      nodeShellPoint_rimLoop (hπ m hm) (by rwa [abs_neg])] at hz
    have h0 := congrArg Complex.im (slotPoint_injective _ (Prod.ext_iff.1 hz).1)
    simp only [neg_sq] at h0
    rw [hw', nodeShellPoint_rimLoop hm ha, nodeShellPoint_rimLoop hm ha]
    exact Prod.ext (congrArg (slotPoint m) (Complex.ext rfl h0)) rfl
  have hnd : ∀ (b : Bool) (z : Circ) (m : {m // m ∈ S}) (e : ℂ), ‖e‖ = 1 →
      nodeShellPoint S b z = (slotPoint m.1 e, -1) →
      nodeShellPoint S (!b) (G z) = (slotPoint (π m.1) (-e), -1) := fun b z m e he h => by
    obtain ⟨ha, hw, hform⟩ := exists_rim_of_nodeShellPoint (z := rimBall z) m.2 he h
    have hw' : z = rimLoop (slotAt m.1 + 8 * e.re) := Subtype.ext (congrArg Subtype.val hw :)
    rw [hw', hfoot m.1 m.2 _ ha, nodeShellPoint_rimLoop (hπ m.1 m.2) (by rwa [abs_neg])]
    refine Prod.ext (congrArg (slotPoint (π m.1)) ?_) rfl
    conv_rhs => rw [hform]
    apply Complex.ext <;> cases b <;> simp [sideSign]
  have himg : ∀ q q' : (Bool ⊕ {m // m ∈ S}) × Ball, ‖(q.2 : ℂ)‖ = 1 → ‖(q'.2 : ℂ)‖ = 1 →
      slotChart S q = slotChart S q' →
      slotChart S (π' q.1, ψ q.1 q.2) = slotChart S (π' q'.1, ψ q'.1 q'.2) := by
    rintro ⟨i, z⟩ ⟨j, w⟩ hz hw h
    obtain ⟨z, rfl⟩ : ∃ u : Circ, z = rimBall u := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ u : Circ, w = rimBall u := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
    have h' := congrArg Subtype.val h
    refine Subtype.ext ?_
    rcases i with b | m <;> rcases j with c | n <;>
      simp only [π', ψ, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, hφ, slotChart]
        at h' ⊢
    · rcases eq_or_ne b c with rfl | hbc
      · rw [Subtype.ext (((bijOn_usedNodeCoord S b).comp (bijOn_nodeChart S)).injOn
          (rimBall z).2 (rimBall w).2 h') |> fun e : rimBall z = rimBall w =>
            (Subtype.ext (congrArg Subtype.val e :) : z = w)]
      · obtain rfl : c = !b := by cases b <;> cases c <;> simp at hbc ⊢
        have hhalf : nodeShellPoint S b (rimBall z) ∈ coneHalf (!b) :=
          h' ▸ ((sideHoles_eq_inter _ _).subset (nodeShellPoint_mem (!b) (rimBall w))).1
        have hflip := node_flip hhalf
        have e : z = w := Subtype.ext (((bijOn_usedNodeCoord S (!b)).comp
          (bijOn_nodeChart S)).injOn (rimBall z).2 (rimBall w).2 (hflip.trans h'))
        subst e
        rw [Bool.not_not]
        exact (hfree b z hflip.symm).symm
    · exact hnd b z n _ (norm_rimBall w) h'
    · exact (hnd c w m _ (norm_rimBall z) h'.symm).symm
    · have hmn : m.1 = n.1 := eq_of_mem_slotDisc
        (mem_slotDisc_iff.2 ⟨_, (norm_rimBall z).le, rfl⟩)
        (mem_slotDisc_iff.2 ⟨_, (norm_rimBall w).le, h'⟩)
      obtain rfl : m = n := Subtype.ext hmn
      rw [slotPoint_injective m.1 (Prod.ext_iff.1 h').1 |> fun e => show rimBall z = rimBall w
        from Subtype.ext e]
  have := compactSpace_shell
  obtain ⟨F, -, hF⟩ := exists_chartGlue continuous_slotChart surjective_slotChart slotChart_meet
    hπ' (fun _ => ψ) (fun i => (ψ i).continuous.comp continuous_snd) fun _ q q' h1 h2 => by
      refine ⟨fun h => ?_, himg q q' h1 h2⟩
      have hn : ∀ q : (Bool ⊕ {m // m ∈ S}) × Ball, ‖(q.2 : ℂ)‖ = 1 →
          ‖(ψ q.1 q.2 : ℂ)‖ = 1 ∧ (π' (π' q.1), ψ (π' q.1) (ψ q.1 q.2)) = q := by
        rintro ⟨i, z⟩ hz
        refine ⟨Homeomorph.norm_apply_closedBall_eq_one _ _ hz, ?_⟩
        obtain ⟨z, rfl⟩ : ∃ u : Circ, z = rimBall u := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
        rcases i with b | m
        · simp [π', ψ, hφ, hG]
        · refine Prod.ext (by simp [π', hππ]) (Subtype.ext ?_)
          simp [π', ψ, turnedBall]
      have h'' := himg _ _ (hn q h1).1 (hn q' h2).1 h
      rwa [(hn q h1).2, (hn q' h2).2] at h''
  set R := F 0
  -- the map of the plane
  let φ' : ℂ → ℂ := Homeomorph.SphereCone.cone G
  set plane : ℝ × ℝ → ℝ × ℝ := fun q =>
    nodeChart S (φ' (invFunOn (nodeChart S) (closedBall 0 1) q))
  have hpl : ∀ z : Ball, plane (nodeChart S z) = nodeChart S (φ z : ℂ) := fun z => by
    show nodeChart S (φ' _) = nodeChart S (φ' z)
    rw [(bijOn_nodeChart S).injOn.leftInvOn_invFunOn z.2]
  have hex : ∀ q ∈ nodePatch S, ∃ z : Ball, nodeChart S z = q := fun q hq => by
    obtain ⟨z, hz, rfl⟩ := (bijOn_nodeChart S).surjOn hq
    exact ⟨⟨z, hz⟩, rfl⟩
  refine ⟨plane, R, ?_, ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun q hq => ?_⟩,
    fun b q hq => ?_, fun m hm e he => ?_, fun m hm a ha => ?_, fun z => ?_⟩
  · refine (continuous_nodeChart S).comp_continuousOn
      ((Homeomorph.SphereCone.continuous_cone G.continuous).comp_continuousOn ?_)
    rw [← (bijOn_nodeChart S).image_eq]
    exact Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1)
      (continuous_nodeChart S).continuousOn (bijOn_nodeChart S).injOn
  · obtain ⟨z, rfl⟩ := hex q hq
    rw [hpl]
    exact (bijOn_nodeChart S).mapsTo (φ z).2
  · obtain ⟨z, rfl⟩ := hex q hq
    obtain ⟨z', rfl⟩ := hex q' hq'
    rw [hpl, hpl] at h
    rw [φ.injective (Subtype.ext ((bijOn_nodeChart S).injOn (φ z).2 (φ z').2 h))]
  · obtain ⟨z, rfl⟩ := hex q hq
    exact ⟨nodeChart S (φ.symm z : ℂ), (bijOn_nodeChart S).mapsTo (φ.symm z).2,
      by rw [hpl, φ.apply_symm_apply]⟩
  · obtain ⟨z, rfl⟩ := hex q hq
    have h := congrArg Subtype.val (hF 0 (.inl b, z))
    rw [hpl, shellExtend_of_mem _ (coneHalf_subset b
      ((sideHoles_eq_inter _ _).subset ((bijOn_usedNodeCoord S b).mapsTo hq)).1)]
    exact h
  · have h := congrArg Subtype.val (hF 0 (.inr ⟨m, hm⟩, ⟨e, mem_closedBall_zero_iff.2 he⟩))
    rw [shellExtend_of_mem _ (slotPoint_mem m he).2]
    exact h
  · rw [← nodeChart_rimLoop S m ha, show ((rimLoop (slotAt m + 8 * a) : Circ) : ℂ) =
      (rimBall (rimLoop (slotAt m + 8 * a)) : ℂ) from rfl, hpl, hφ, hfoot m hm a ha,
      ← nodeChart_rimLoop S (π m) (a := -a) (by rwa [abs_neg])]
    rfl
  · rw [show (z : ℂ) = (rimBall z : ℂ) from rfl, hpl, hφ]
    rfl

end Canon.CraneYetter

end
