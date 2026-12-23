/-
The bigons on two crossings.
-/
import Canon.Bridge.Proofs.BarNatan.BigonTwist
import Canon.Bridge.Proofs.BarNatan.BigonReading

/-!
# The bigons on two crossings

Two readings of one second move that take away different bigons have these bigons on the same two
crossings, beside one another or opposite.  Opposite bigons have two more between them, so in each
case the second reading can be moved to the bigon of the first in one or two steps between
adjacent bigons, and the maps differ by the twists.

## Main definitions

* `Canon.LinkHomology.ReidemeisterTwoData.IsPartner`.

## Main results

* `Canon.LinkHomology.ReidemeisterTwoData.exists_isPartner`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology.ReidemeisterTwoData

open DressedStep (DiffersByTwists)

variable {A A' A'' A₃ : LinkDiagram}

/-- Two data of one second move at different bigons: they have the same relations, the second has
its points off its bigon, and dressed alike their maps differ by the twists. -/
structure IsPartner (N : ReidemeisterTwoData A A') (N₂ : ReidemeisterTwoData A A'')
    (T : A''.Relabelling A') : Prop where
  /-- The two have the same relations. -/
  stepRel_eq : (ReidemeisterMove.two N₂).stepRel.comp (relabelRel T) =
    (ReidemeisterMove.two N).stepRel
  /-- The points on the free circles are off the bigon. -/
  outer : ∀ j x, N₂.freeCircle j = .inl x → ¬ N₂.IsInner x
  /-- The maps differ by twists. -/
  move : ∀ (X Y : LinkDiagram) (pre : X.Relabelling A) (post : A'.Relabelling Y)
    (post₂ : A''.Relabelling Y), (∀ c, post₂.crossing c = post.crossing (T.crossing c)) →
    (∀ l, post₂.circle l = post.circle (T.circle l)) →
      DiffersByTwists ⟨A, A', pre, .move (.two N), post⟩ ⟨A, A'', pre, .move (.two N₂), post₂⟩
  /-- The maps of the undone moves differ by twists. -/
  unmove : ∀ (X Y : LinkDiagram) (pre : X.Relabelling A') (pre₂ : X.Relabelling A'')
    (post : A.Relabelling Y), (∀ c, pre.crossing c = T.crossing (pre₂.crossing c)) →
    (∀ l, pre.circle l = T.circle (pre₂.circle l)) →
      DiffersByTwists ⟨A', A, pre, .unmove (.two N), post⟩
        ⟨A'', A, pre₂, .unmove (.two N₂), post⟩

variable {N : ReidemeisterTwoData A A'} {N₂ : ReidemeisterTwoData A A''}
  {R : A''.Relabelling A'} {k : Fin A.numFreeCircles}

theorem IsAdjacent.isPartner (H : N.IsAdjacent N₂ R k)
    (hrel : (ReidemeisterMove.two N₂).stepRel.comp (relabelRel R) =
      (ReidemeisterMove.two N).stepRel)
    (ho : ∀ j x, N₂.freeCircle j = .inl x → ¬ N₂.IsInner x) : N.IsPartner N₂ R :=
  ⟨hrel, ho, fun _ _ pre post post₂ hq hl =>
      DressedStep.differsByTwists_of_isAdjacent H pre post post₂ hq hl,
    fun _ _ pre pre₂ post hq hl =>
      DressedStep.differsByTwists_of_isAdjacent_undone H pre pre₂ post hq hl⟩

/-- An adjacent bigon and a partner of it give a partner. -/
theorem IsAdjacent.trans_isPartner (H : N.IsAdjacent N₂ R k)
    (hrel : (ReidemeisterMove.two N₂).stepRel.comp (relabelRel R) =
      (ReidemeisterMove.two N).stepRel)
    {N₃ : ReidemeisterTwoData A A₃} {S : A₃.Relabelling A''} (P : N₂.IsPartner N₃ S)
    (T : A₃.Relabelling A') (hc : ∀ c, T.crossing c = R.crossing (S.crossing c))
    (hk : ∀ l, T.circle l = R.circle (S.circle l)) : N.IsPartner N₃ T := by
  refine ⟨?_, P.outer, fun X Y pre post post₃ hq hl => ?_, fun X Y pre pre₃ post hq hl => ?_⟩
  · rw [← hrel, ← P.stepRel_eq]
    simp only [StepRel.comp, relabelRel, StepRel.mk.injEq, hc, hk]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext a b <;> apply propext <;> aesop
  · let post₂ := LinkDiagram.Relabelling.between post R.inverse
    refine DiffersByTwists.trans
      (DressedStep.differsByTwists_of_isAdjacent H pre post post₂ (fun _ => rfl) fun _ => rfl)
      (P.move X Y pre post₂ post₃ (fun c => (hq c).trans (congrArg post.crossing (hc c)))
        fun l => (hl l).trans (congrArg post.circle (hk l)))
      fun hX hY c c' g hg hcol hcol' hcc => ?_
    obtain ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, -⟩ := hg
    obtain ⟨c₁, c₂, hp, hs, hr⟩ := hcc
    have hc₁ := isLeftColouring_of_point pre hcol hp
    have hc₂ : A'.IsLeftColouring c₂ := by
      have := hcol'.comp_point post
      rwa [funext hr] at this
    have hP : A''.toUnorientedDiagram.IsIso A'.toUnorientedDiagram :=
      ⟨Fin.equiv_iff_eq.1 ⟨R.circle⟩, R.crossing, fun _ => false, fun x => by
        simp only [Bool.false_eq_true, if_false, add_zero]
        exact R.edge_eq x⟩
    have h₂' : (VirtualTangleDiagram.ofLinkDiagram A'').IsPlanar :=
      (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
        (C := (VirtualTangleDiagram.ofLinkDiagram A'').toUnorientedVirtualTangleDiagram)).1
        (hP.isPlanar_iff.2 (isPlanar_of_ofLinkDiagram h₂))
    obtain ⟨χ₂, hχ₂, -⟩ := (N₂.exists_isFormalMoveMap ℤ h₁ h₂').1
    obtain ⟨ψ₂, hψ₂⟩ := exists_isFormalStepMap_relabel ℤ h₂' hY post₂
    refine ⟨_, fun p => c₁ (pre.point p) ^^ circleLabel k (pre.point p), c',
      ⟨h₁, h₂', φ, χ₂, ψ₂, hφ, hχ₂, hψ₂, rfl⟩,
      (isLeftColouring_xor_circleLabel hc₁ k).comp_point pre, hcol',
      ⟨fun p => c₁ p ^^ circleLabel k p, fun p => c₂ (R.point p), fun _ => rfl,
        show (ReidemeisterMove.two N₂).Compat _ _ from H.compat_other h₂ h₂' hc₂ hs, fun p => ?_⟩⟩
    rw [point_of_comp (M := R) (N := post) (P := post₂) (fun _ => rfl) (fun _ => rfl) p]
    exact hr _
  · let pre₂ := LinkDiagram.Relabelling.between R.inverse pre.inverse
    refine DiffersByTwists.trans
      (DressedStep.differsByTwists_of_isAdjacent_undone H pre pre₂ post
        (fun c => (R.crossing.apply_symm_apply _).symm) fun l => (R.circle.apply_symm_apply _).symm)
      (P.unmove X Y pre₂ pre₃ post (fun c => R.crossing.injective
          ((R.crossing.apply_symm_apply _).trans ((hq c).trans (hc _))))
        fun l => R.circle.injective ((R.circle.apply_symm_apply _).trans ((hl l).trans (hk _))))
      fun hX hY c c' g hg hcol hcol' hcc => ?_
    obtain ⟨h₂, h₁, φ, χ, ψ, hφ, hχ, hψ, -⟩ := hg
    obtain ⟨c₂, c₁, hp, hs, hr⟩ := hcc
    have hc₂ := isLeftColouring_of_point pre hcol hp
    have hc₁ : A.IsLeftColouring c₁ := by
      have := hcol'.comp_point post
      rwa [funext hr] at this
    have hP : A''.toUnorientedDiagram.IsIso A'.toUnorientedDiagram :=
      ⟨Fin.equiv_iff_eq.1 ⟨R.circle⟩, R.crossing, fun _ => false, fun x => by
        simp only [Bool.false_eq_true, if_false, add_zero]
        exact R.edge_eq x⟩
    have h₂' : (VirtualTangleDiagram.ofLinkDiagram A'').IsPlanar :=
      (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
        (C := (VirtualTangleDiagram.ofLinkDiagram A'').toUnorientedVirtualTangleDiagram)).1
        (hP.isPlanar_iff.2 (isPlanar_of_ofLinkDiagram h₂))
    obtain ⟨χ₂, hχ₂, -⟩ := (N₂.exists_isFormalMoveMap ℤ h₁ h₂').2
    obtain ⟨φ₂, hφ₂⟩ := exists_isFormalStepMap_relabel ℤ hX h₂' pre₂
    refine ⟨_, c, fun p => c₁ (post.inverse.point p) ^^ circleLabel k (post.inverse.point p),
      ⟨h₂', h₁, φ₂, χ₂, ψ, hφ₂, hχ₂, hψ, rfl⟩, hcol,
      (isLeftColouring_xor_circleLabel hc₁ k).comp_point post.inverse,
      ⟨fun p => c₂ (R.point p), fun p => c₁ p ^^ circleLabel k p, fun p => ?_,
        show (ReidemeisterMove.two N₂).Compat _ _ from H.compat_other h₂ h₂' hc₂ hs, fun p => ?_⟩⟩
    · show c₂ (R.point (pre₂.point p)) = c p
      rw [← point_of_comp (M := pre₂) (N := R) (P := pre)
        (fun c => (R.crossing.apply_symm_apply _).symm)
        (fun l => (R.circle.apply_symm_apply _).symm) p]
      exact hp p
    · show (c₁ _ ^^ circleLabel k _) = _
      rw [DressedStep.point_inverse]

section Classes

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') (N : ReidemeisterTwoData A A')
  (hA : (VirtualTangleDiagram.ofLinkDiagram A').IsPlanar)
  (hN : ∀ j x, N.freeCircle j = .inl x → ¬ N.IsInner x) (R : A'.Relabelling D')

include hA hN in
/-- The corners come in the other order: the bigons are adjacent. -/
theorem exists_isPartner_of_swap (hAB : R.crossing N.crossingA = M.crossingB)
    (hBA : R.crossing N.crossingB = M.crossingA) :
    ∃ (A'' : LinkDiagram) (N₂ : ReidemeisterTwoData A A'') (T : A''.Relabelling A'),
      N.IsPartner N₂ T ∧ R.crossing (T.crossing N₂.crossingA) = M.crossingA ∧
        R.crossing (T.crossing N₂.crossingB) = M.crossingB ∧ N₂.s = M.s ∧ N₂.t = M.t := by
  have hinj : Function.Injective (Prod.map R.crossing id :
      Fin A'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4) :=
    R.crossing.injective.prodMap Function.injective_id
  have e₁ : A'.edge (N.crossingB, M.s) = (N.crossingA, M.t) := hinj (by
    rw [R.edge_eq]; simp only [Prod.map_apply, id, hBA, hAB]; exact M.edge_s)
  have e₂ : A'.edge (N.crossingB, M.s + 3) = (N.crossingA, M.t + 1) := hinj (by
    rw [R.edge_eq]; simp only [Prod.map_apply, id, hBA, hAB]; exact M.edge_s_add_three)
  have hu : M.s = N.t ∨ M.s = N.t + 2 := by
    have h₁ := M.s_even; have h₂ := N.t_even
    revert h₁ h₂; generalize M.s = u; generalize N.t = t; revert u t; decide
  have hadj : (M.s = N.t ∧ M.t = N.s ∧
      A'.edge (N.crossingA, N.s + 1) = (N.crossingB, N.t + 3)) ∨
      (M.s = N.t + 2 ∧ M.t = N.s + 2 ∧
        A'.edge (N.crossingA, N.s + 2) = (N.crossingB, N.t + 2)) := by
    rcases hu with hu | hu
    · have hv : M.t = N.s := by
        have := e₁.symm.trans (hu ▸ N.edge_t)
        exact (Prod.ext_iff.1 this).2
      refine .inl ⟨hu, hv, ?_⟩
      rw [← hu, ← hv, ← e₂, A'.edge_edge]
    · have hv : M.t = N.s + 2 := by
        have h₃ : M.s + 3 = N.t + 1 := by
          rw [hu]; generalize N.t = t; revert t; decide
        have : M.t + 1 = N.s + 3 := (Prod.ext_iff.1 (e₂.symm.trans (h₃ ▸ N.edge_t_add_one))).2
        revert this; generalize M.t = v; generalize N.s = s; revert v s; decide
      refine .inr ⟨hu, hv, ?_⟩
      rw [← hu, ← hv, ← e₁, A'.edge_edge]
  obtain ⟨N₂, k, H, hs, ht, ho, hrel⟩ := N.exists_isAdjacent hA hN hadj
  exact ⟨_, N₂, _, H.isPartner hrel ho, by rw [H.crossing_a, hBA], by rw [H.crossing_b, hAB],
    hs, ht⟩

variable {X Y : LinkDiagram} {pre : X.Relabelling D} {post : D'.Relabelling Y}
  {pre' : X.Relabelling A} {post' : A'.Relabelling Y}
  (h : DressedStep.stepRel ⟨D, D', pre, .move (.two M), post⟩ =
    DressedStep.stepRel ⟨A, A', pre', .move (.two N), post'⟩)
  (hside : ¬ ∀ x, (ReidemeisterMove.two N).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
    (Prod.map (LinkDiagram.Relabelling.betweenSources post post').crossing id x))

include hA hN h hside in
/-- **A reading with another bigon has a partner at the bigon of the first.** -/
theorem exists_isPartner :
    ∃ (A'' : LinkDiagram) (N₂ : ReidemeisterTwoData A A'') (T : A''.Relabelling A'),
      N.IsPartner N₂ T ∧
        ∀ x, (ReidemeisterMove.two N₂).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
          (Prod.map (LinkDiagram.Relabelling.betweenSources post post').crossing id
            (Prod.map T.crossing id x)) := by
  set R := LinkDiagram.Relabelling.betweenSources post post' with hR
  have sides : ∀ {A'' : LinkDiagram} (N₂ : ReidemeisterTwoData A A'') (T : A''.Relabelling A'),
      R.crossing (T.crossing N₂.crossingA) = M.crossingA →
      R.crossing (T.crossing N₂.crossingB) = M.crossingB → N₂.s = M.s → N₂.t = M.t →
      ∀ x, (ReidemeisterMove.two N₂).IsNewSide x ↔ (ReidemeisterMove.two M).IsNewSide
        (Prod.map R.crossing id (Prod.map T.crossing id x)) := by
    intro A'' N₂ T hA hB hs ht x
    rw [isNewSide_iff, isNewSide_iff]
    simp only [IsInner, Prod.ext_iff, Prod.map_fst, Prod.map_snd, id, hs, ht,
      ← hA, ← hB, R.crossing.injective.eq_iff, T.crossing.injective.eq_iff]
  have old : ∀ c, R.crossing (N.old (pre'.crossing c)) = M.old (pre.crossing c) := fun c =>
    post.crossing.injective ((LinkDiagram.Relabelling.crossing_betweenSources post post' _).trans
      (M.old_reading N h c))
  have corner : ∀ c, c = N.crossingA ∨ c = N.crossingB →
      R.crossing c = M.crossingA ∨ R.crossing c = M.crossingB := by
    intro c hc
    by_contra hne
    obtain ⟨d, hd⟩ := M.exists_old_of_ne (fun e => hne (.inl e)) fun e => hne (.inr e)
    obtain ⟨d, rfl⟩ := pre.crossing.surjective d
    rw [← old] at hd
    rcases hc with rfl | rfl
    · exact N.old_ne_crossingA _ (R.crossing.injective hd)
    · exact N.old_ne_crossingB _ (R.crossing.injective hd)
  have hne := R.crossing.injective.ne N.crossingA_ne_crossingB
  rcases corner _ (.inl rfl) with hAA | hAB
  swap
  · have hBA := (corner _ (.inr rfl)).resolve_right fun e => hne (hAB.trans e.symm)
    obtain ⟨A'', N₂, T, P, ha, hb, hs, ht⟩ := M.exists_isPartner_of_swap N hA hN R hAB hBA
    exact ⟨A'', N₂, T, P, sides N₂ T ha hb hs ht⟩
  have hBB := (corner _ (.inr rfl)).resolve_left fun e => hne (hAA.trans e.symm)
  have hinj : Function.Injective (Prod.map R.crossing id :
      Fin A'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4) :=
    R.crossing.injective.prodMap Function.injective_id
  have e₁ : A'.edge (N.crossingA, M.s) = (N.crossingB, M.t) := hinj (by
    rw [R.edge_eq]; simp only [Prod.map_apply, id, hBB, hAA]; exact M.edge_s)
  have e₂ : A'.edge (N.crossingA, M.s + 3) = (N.crossingB, M.t + 1) := hinj (by
    rw [R.edge_eq]; simp only [Prod.map_apply, id, hBB, hAA]; exact M.edge_s_add_three)
  have hs : M.s = N.s + 2 := by
    have h₁ := M.s_even; have h₂ := N.s_even
    have : M.s = N.s ∨ M.s = N.s + 2 := by
      revert h₁ h₂; generalize M.s = u; generalize N.s = s; revert u s; decide
    refine this.resolve_left fun e => hside fun x => ?_
    have et : M.t = N.t := (Prod.ext_iff.1 (e₁.symm.trans (e ▸ N.edge_s))).2
    have := sides N (identityRelabelling A') hAA hBB e.symm et.symm x
    simpa [identityRelabelling] using this
  have ht : M.t = N.t + 2 := by
    have h₁ := M.t_even; have h₂ := N.t_even
    have : M.t = N.t ∨ M.t = N.t + 2 := by
      revert h₁ h₂; generalize M.t = u; generalize N.t = t; revert u t; decide
    refine this.resolve_left fun e => ?_
    have := A'.edge.injective (e₁.trans (e ▸ N.edge_s.symm))
    have h₃ : M.s = N.s := (Prod.ext_iff.1 this).2
    rw [hs] at h₃
    revert h₃; generalize N.s = s; revert s; decide
  have side : A'.edge (N.crossingA, N.s + 1) = (N.crossingB, N.t + 3) := by
    have h₃ : M.s + 3 = N.s + 1 := by rw [hs]; generalize N.s = s; revert s; decide
    have h₄ : M.t + 1 = N.t + 3 := by rw [ht]; generalize N.t = t; revert t; decide
    rw [← h₃, ← h₄]; exact e₂
  obtain ⟨N₂, k, H, hs₂, ht₂, ho, hrel⟩ :=
    N.exists_isAdjacent hA hN (u := N.t) (v := N.s) (.inl ⟨rfl, rfl, side⟩)
  let R₂ := LinkDiagram.Relabelling.between R N.swapBack.inverse
  obtain ⟨A₃, N₃, S, P, ha, hb, hs₃, ht₃⟩ := M.exists_isPartner_of_swap N₂
    (N.isPlanar_swapped hA) ho R₂ ((congrArg R.crossing H.crossing_a).trans hBB)
    ((congrArg R.crossing H.crossing_b).trans hAA)
  exact ⟨A₃, N₃, LinkDiagram.Relabelling.between N.swapBack S.inverse,
    H.trans_isPartner hrel P _ (fun _ => rfl) fun _ => rfl, sides N₃ _ ha hb hs₃ ht₃⟩

end Classes

end Canon.LinkHomology.ReidemeisterTwoData

end
