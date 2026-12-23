import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Horseshoe
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.SlideUp
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Union

/-!
# Slab members have inverses

Let `0 < i` and let `W` lie between the heights `a` and `b`.  Bent into a horseshoe it lies
between `a` and `2 b - a` and slides away along the first coordinate; with the horseshoe
compressed it is the union of a lower leg, which straightens to `W`, and an upper one `W'`.  So
the union of `W` and `W'` is joined to the empty member between these heights.

## Main results

* `CobordismProgram.Delooping.exists_isJoined_join_empty`: the inverse of a slab member.
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {x i : Fin N} {d : ℕ}
  {V : Set ((ℝ × ℝ) × ℝ)} {F F' : (ℝ × ℝ) × ℝ → ℝ × ℝ} {t t' : ℝ} {μ : Member D}

/-- Pulled back along the identity of the plane a member is only restricted. -/
theorem planeMember_of_eq_id (h : ∀ z, F (z, t) = z) :
    planeMember x i V F t μ = Submanifolds.restrict {e | planePoint x i t e ∈ V} μ := by
  have hg : changePlane x i F t = (id : EuclideanSpace ℝ (Fin N) → _) :=
    funext fun e => by simp [changePlane, planePoint, h]
  funext e
  by_cases he : e ∈ {e | planePoint x i t e ∈ V}
  · rw [restrict_of_mem _ he, planeMember, pullMember, if_pos he, hg,
      fderiv_id, ContinuousLinearMap.inverse_id, id_eq]
    cases μ e with
    | none => rfl
    | some y => simp [D.map_id]
  · rw [restrict_of_notMem _ he, planeMember, pullMember]
    exact if_neg he

/-- Only the map at the time matters. -/
theorem planeMember_eq_restrict (h : ∀ z, F (z, t) = F' (z, t')) :
    planeMember x i V F t μ = Submanifolds.restrict {e | planePoint x i t e ∈ V}
      (planeMember x i univ F' t' μ) := by
  have hg : changePlane x i F t = changePlane x i F' t' :=
    funext fun e => by simp [changePlane, planePoint, h]
  funext e
  by_cases he : e ∈ {e | planePoint x i t e ∈ V}
  · rw [restrict_of_mem _ he, planeMember, planeMember, pullMember, pullMember, hg,
      if_pos he]
    exact (if_pos (mem_univ _)).symm
  · rw [restrict_of_notMem _ he, planeMember, pullMember]
    exact if_neg he

variable {P : Type} [TopologicalSpace P] {v w : P → Member D} {a b c : ℝ}

/-- Unions of families in adjacent slabs. -/
theorem isMember_slot_join (hab : a ≤ b) (hbc : b ≤ c) (hv : (slotClass D i d a b).IsMember v)
    (hw : (slotClass D i d b c).IsMember w) :
    (slotClass D i d a c).IsMember fun s => joinMember (v s) (w s) := by
  refine ⟨isMember_joinMember hv.1 hw.1 fun s => Set.disjoint_left.2 fun e he he' =>
    ((hv.2 s e he).2.trans (hw.2 s e he').1).false, fun s e he => ?_⟩
  rw [carrier_joinMember] at he
  rcases he with he | he
  · exact ⟨(hv.2 s e he).1, (hv.2 s e he).2.trans_le hbc⟩
  · exact ⟨hab.trans_lt (hw.2 s e he).1, (hw.2 s e he).2⟩

/-- A slab member on `-1 < e x` slides away along the coordinate `x`. -/
theorem isJoined_empty_of_bddBelow (hx : (x : ℕ) < i)
    (hμ : (slotClass D i d a c).IsMember fun _ : Unit => μ) (hb : ∀ e ∈ carrier μ, -1 < e x) :
    IsJoined (slotClass D i d a c) μ (emptyMember D) := by
  refine ⟨fun u => slideUp x u μ, ⟨?_, fun u e he => ?_⟩, slideUp_zero x μ, slideUp_one x μ⟩
  · exact FamilyClass.comp _ (isMember_slideUp hx hμ.1 fun _ _ =>
      ⟨-1, Eventually.of_forall fun _ e he _ => (hb e he).le⟩)
      (⟨fun u => ((), u), continuous_const.prodMk continuous_id⟩ : C(I, Unit × I))
  · obtain ⟨-, z, hz, -, hzj⟩ := exists_of_mem_slideUp he
    rw [← hzj i fun h => hx.ne (congrArg Fin.val h).symm]
    exact hμ.2 () z hz

/-- A member between `a` and `b` has one between `b` and `2 b - a` whose union with it is joined
to the empty member. -/
theorem exists_isJoined_join_empty (hi : 0 < (i : ℕ)) (hab : a < b) {W : Member D}
    (hW : (slotClass D i d a b).IsMember fun _ : Unit => W) :
    ∃ W', (slotClass D i d b (b + (b - a))).IsMember (fun _ : Unit => W') ∧
      IsJoined (slotClass D i d a (b + (b - a))) (joinMember W W') (emptyMember D) := by
  let x : Fin N := ⟨0, i.pos⟩
  have hx : (x : ℕ) < i := hi
  have hxi : x ≠ i := fun h => hx.ne (congrArg Fin.val h)
  let B : I → Member D := fun s => planeMember x i univ (bendMap a b) s W
  let S : I → Member D := fun s => planeMember x i {q | q.1.2 < b} (straightenMap a b) s W
  have hB : (slotClass D i d a (b + (b - a))).IsMember B :=
    isMember_planeMember (isPlaneChange_bendMap hab) (f := fun _ : I => ()) hx hW continuous_const
      continuous_subtype_val
  have hS : (slotClass D i d a b).IsMember S :=
    isMember_planeMember (isPlaneChange_straightenMap hab) (f := fun _ : I => ()) hx hW
      continuous_const continuous_subtype_val
  have hslot : ∀ (s : I), ∀ e ∈ carrier (B s),
      (bendMap a b (planePoint x i s e)).2 ∈ Ioo a b := fun s e he => by
    rw [← changePlane_height hxi]
    exact hW.2 () _ (mem_carrier_planeMember.1 he).2
  have hempty : EmptyAt (height i) b (B 1) := fun e he hei => by
    refine (hslot 1 e he).2.not_ge ?_
    have hei' : e i = b := hei
    simpa [bendMap, planePoint, compressLine, hei'] using le_horseshoe_squeezeLine hab (e x)
  let W' := cutAbove (height i) b (B 1)
  have hB1 : (slotClass D i d a (b + (b - a))).IsMember fun _ : Unit => B 1 :=
    FamilyClass.comp _ hB (ContinuousMap.const Unit 1)
  have hW' : (slotClass D i d b (b + (b - a))).IsMember fun _ : Unit => W' := by
    refine ⟨⟨hB1.1.1.cutAbove fun _ => hempty, IsConfined.of_carrier_subset hB1.1.2 fun _ => ?_⟩,
      fun _ e he => ?_⟩
    · exact carrier_cutAbove.trans_subset inter_subset_left
    · rw [carrier_cutAbove] at he
      exact ⟨he.2, (hB.2 1 e he.1).2⟩
  have hS1 : S 1 = W := by
    refine (planeMember_of_eq_id (straightenMap_one a b)).trans (funext fun e => ?_)
    by_cases he : e i < b
    · exact restrict_of_mem _ he
    · exact (restrict_of_notMem _ (show e ∉ {e | planePoint x i (1 : ℝ) e ∈
        {q | q.1.2 < b}} from he)
        ).trans (eq_none_of_notMem fun h => he (hW.2 () e h).2).symm
  have hS0 : S 0 = cutBelow (height i) b (B 1) :=
    planeMember_eq_restrict (t := 0) (t' := 1) (straightenMap_zero a b)
  refine ⟨W', hW', IsJoined.trans (ν := joinMember (S 0) W') ?_ ?_⟩
  · refine IsJoined.symm ⟨fun s => joinMember (S s) W', isMember_slot_join hab.le
      (by linarith) hS (FamilyClass.comp _ hW' (ContinuousMap.const I ())), rfl, by
        simp only [hS1]⟩
  · rw [hS0, joinMember_cut hempty]
    refine IsJoined.trans (ν := B 0) (IsJoined.symm ⟨B, hB, rfl, rfl⟩)
      (isJoined_empty_of_bddBelow hx (FamilyClass.comp _ hB (ContinuousMap.const Unit 0))
        fun e he => ?_)
    simpa [bendMap, planePoint, compressLine] using (horseshoe_bounds hab (hslot 0 e he)).2

end CobordismProgram.Delooping
