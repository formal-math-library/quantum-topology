/-
A step of a movie beside a still record.
-/
import Canon.Lemmas.BarNatan.MovieRelabelDegree
import Canon.Lemmas.BarNatan.Union.StepCode
import Canon.Lemmas.BarNatan.Union.StepEntry
import Canon.Lemmas.BarNatan.Union.StepRelabel
import Canon.Lemmas.BarNatan.Union.StepSign

/-!
# A step beside a still record

Every step of a movie can be taken beside a still record: its code is the step beside the code of
the record, and its entries are those of the step beside product cobordisms, with the sign
`(-1) ^ (n |t|)`, `n` the negative crossings before and after and `t` the state of the still
record, corrected by the signs of the unions.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.toKnot_relabel_crossingMap`: a relabelling of both parts,
  between codes.
* `BarNatan.exists_union_step`: a step beside a still record.
-/

noncomputable section

namespace BarNatan

namespace OrientedTangleDiagram

/-- A record is a relabelling of itself. -/
theorem isRelabelling_id (Y : OrientedTangleDiagram []) :
    Y.IsRelabelling Y (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
  have h : ∀ x : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0,
      TangleDiagram.relabel (Equiv.refl (Fin Y.numCrossings)) (fun _ => 0) x = x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p : Fin 4 =>
        (Sum.inr ⟨c, p⟩ : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0)) (add_zero p)
  exact ⟨fun x => by rw [h, h], fun _ => (Bool.xor_false _).symm, fun x => by rw [h],
    Equiv.refl _, fun x => by rw [h]; rfl, rfl, fun l => by simp, fun _ => rfl⟩

namespace Union

variable {X Y Z X' Y' Z' : OrientedTangleDiagram []} (u : Union X Y Z) (u' : Union X' Y' Z')
  {e : Fin X.numCrossings ≃ Fin X'.numCrossings} {f : Fin Y.numCrossings ≃ Fin Y'.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
  {s : Fin Y.numCrossings → Fin 4} {ρ : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops}
  (hX : X.IsRelabelling X' e r π) (hY : Y.IsRelabelling Y' f s ρ)

/-- **A relabelling of both parts**, between codes: an isotopy that carries each part by its
relabelling. -/
theorem toKnot_relabel_crossingMap :
    (MovieStep.relabel _ _ _ (u.isRelabelling u' hX hY)).toKnot =
      ((Knot.MoveKind.isotopy,
        fun x y => Sum.LiftRel (MovieStep.relabel e r π hX).toKnot.dart
          (MovieStep.relabel f s ρ hY).toKnot.dart (u.toCodeUnion.dart.symm x)
          (u'.toCodeUnion.dart.symm y),
        fun n n' => Sum.LiftRel (fun a b => π a = b) (fun a b => ρ a = b)
          (u.toCodeUnion.loop.symm n) (u'.toCodeUnion.loop.symm n'),
        fun _ _ => False, fun _ _ => False) : Knot.MovieStep Z.toCode Z'.toCode) := by
  refine Prod.ext rfl (Prod.ext (funext₂ fun x y => propext ?_)
    (Prod.ext (funext₂ fun x y => propext ?_) (Prod.ext rfl rfl)))
  · obtain ⟨x, rfl⟩ := u.toCodeUnion.dart.surjective x
    obtain ⟨y, rfl⟩ := u'.toCodeUnion.dart.surjective y
    show _ ↔ Sum.LiftRel _ _ (u.toCodeUnion.dart.symm _) (u'.toCodeUnion.dart.symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with ⟨c, p⟩ | ⟨c, p⟩
    · have hd : dartOf (TangleDiagram.relabel (u.crossingMap u' e f) (u.turnMap r s)
          (Sum.inr ⟨u.crossing (Sum.inl c), p⟩)) =
            u'.toCodeUnion.dart (Sum.inl (e c, ((show Fin 4 from p) + r c))) :=
        congrArg dartOf (u.relabel_left u' e f r s (Sum.inr ⟨c, p⟩))
      refine (show _ ↔ u'.toCodeUnion.dart y =
        u'.toCodeUnion.dart (Sum.inl (e c, ((show Fin 4 from p) + r c))) from
          Iff.of_eq (congrArg (u'.toCodeUnion.dart y = ·) hd)).trans ?_
      rw [EmbeddingLike.apply_eq_iff_eq]
      rcases y with y | y
      · exact ⟨fun h => Sum.LiftRel.inl (Sum.inl_injective h),
          fun h => by cases h with | inl h => exact congrArg Sum.inl h⟩
      · exact iff_of_false Sum.inr_ne_inl fun h => nomatch h
    · have hd : dartOf (TangleDiagram.relabel (u.crossingMap u' e f) (u.turnMap r s)
          (Sum.inr ⟨u.crossing (Sum.inr c), p⟩)) =
            u'.toCodeUnion.dart (Sum.inr (f c, ((show Fin 4 from p) + s c))) :=
        congrArg dartOf (u.relabel_right u' e f r s (Sum.inr ⟨c, p⟩))
      refine (show _ ↔ u'.toCodeUnion.dart y =
        u'.toCodeUnion.dart (Sum.inr (f c, ((show Fin 4 from p) + s c))) from
          Iff.of_eq (congrArg (u'.toCodeUnion.dart y = ·) hd)).trans ?_
      rw [EmbeddingLike.apply_eq_iff_eq]
      rcases y with y | y
      · exact iff_of_false Sum.inl_ne_inr fun h => nomatch h
      · exact ⟨fun h => Sum.LiftRel.inr (Sum.inr_injective h),
          fun h => by cases h with | inr h => exact congrArg Sum.inr h⟩
  · obtain ⟨x, rfl⟩ := u.toCodeUnion.loop.surjective x
    obtain ⟨y, rfl⟩ := u'.toCodeUnion.loop.surjective y
    show u.loopMap u' π ρ (u.loop x) = u'.loop y ↔
      Sum.LiftRel _ _ (u.loop.symm (u.loop x)) (u'.loop.symm (u'.loop y))
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (Sum.LiftRel _ _) (u.loop.symm_apply_apply x)
      (u'.loop.symm_apply_apply y))).symm
    refine u'.loop.apply_eq_iff_eq.trans ((Iff.of_eq
      (congrArg (fun w => Sum.map π ρ w = y) (u.loop.symm_apply_apply x))).trans ?_)
    rcases x with x | x <;> rcases y with y | y
    · exact ⟨fun h => Sum.LiftRel.inl (Sum.inl_injective h),
        fun h => by cases h with | inl h => exact congrArg Sum.inl h⟩
    · exact iff_of_false Sum.inl_ne_inr fun h => nomatch h
    · exact iff_of_false Sum.inr_ne_inl fun h => nomatch h
    · exact ⟨fun h => Sum.LiftRel.inr (Sum.inr_injective h),
        fun h => by cases h with | inr h => exact congrArg Sum.inr h⟩

end Union

end OrientedTangleDiagram

/-- A relabelling beside a still record, between codes, is the relabelling beside. -/
theorem OrientedTangleDiagram.Union.toKnot_relabel_still {X X' Y Z Z' : OrientedTangleDiagram []}
    (u : Union X Y Z) (u' : Union X' Y Z') {e : Fin X.numCrossings ≃ Fin X'.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
    (hX : X.IsRelabelling X' e r π) :
    (MovieStep.relabel _ _ _ (u.isRelabelling u' hX (isRelabelling_id Y))).toKnot =
      (MovieStep.relabel e r π hX).toKnot.beside u.toCodeUnion u'.toCodeUnion := by
  rw [u.toKnot_relabel_crossingMap u' hX (isRelabelling_id Y)]
  have hdart : (MovieStep.relabel _ _ _ (isRelabelling_id Y)).toKnot.dart = Eq :=
    funext₂ fun x y => by
      have hx : dartOf (TangleDiagram.relabel (Equiv.refl (Fin Y.numCrossings))
          (fun _ => (0 : Fin 4)) (Sum.inr ⟨x.1, x.2⟩)) = x :=
        Prod.ext rfl (add_zero (show Fin 4 from x.2))
      exact propext ⟨fun h => (h.trans hx).symm, fun h => h.symm.trans hx.symm⟩
  refine Prod.ext rfl (Prod.ext (funext₂ fun x y => ?_) (Prod.ext rfl (Prod.ext
    (funext₂ fun x y => propext ⟨False.elim, fun ⟨_, _, _, _, h⟩ => h⟩)
    (funext₂ fun x y => propext ⟨False.elim, fun ⟨_, _, _, _, h⟩ => h⟩))))
  exact congrArg (fun R => Sum.LiftRel _ R _ _) hdart

/-- **The entries of a relabelling beside a still record**: those of the relabelling beside
product cobordisms, with the signs of the unions. -/
theorem OrientedTangleDiagram.Union.relabelEntry_still {X X' Y Z Z' : OrientedTangleDiagram []}
    (u : Union X Y Z) (u' : Union X' Y Z') {e : Fin X.numCrossings ≃ Fin X'.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
    (hX : X.IsRelabelling X' e r π) (a : X.State) (a' : X'.State) (t : Y.State)
    (z : Cobordism (X.smoothing a) (X'.smoothing a') →₀ ℤ)
    (hz : (CategoryTheory.Quotient.functor (localRel 0)).map (X := Cob3.freeOf (X.smoothing a))
      (Y := Cob3.freeOf (X'.smoothing a')) z = relabelEntry e r π a a') :
    relabelEntry (u.crossingMap u' e (Equiv.refl _)) (u.turnMap r fun _ => 0)
        (u.loopMap u' π (Equiv.refl _)) (u.state a t) (u'.state a' t) =
      ((-1 : ℤ) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) * u.stateSign a t *
          u'.stateSign a' t) •
        (CategoryTheory.Quotient.functor (localRel 0)).map
          (X := Cob3.freeOf (Z.smoothing (u.state a t)))
          (Y := Cob3.freeOf (Z'.smoothing (u'.state a' t)))
          (z.mapDomain fun C => (C.disjointUnion (Y.cubeCob t t)).transport
            (u.smoothingIso a t) (u'.smoothingIso a' t)) := by
  have hneg : X'.numNegative = X.numNegative := hX.numNegative_eq.1
  have hsign : cubeInvSign inferInstance (LinearOrder.lift' (Equiv.refl (Fin Y.numCrossings))
      (Equiv.refl _).injective) t = 1 := cubeInvSign_eq_one _ _ (fun i j h => h) t
  have hcob : Cobordism.ofRel (RelabelCurve (Equiv.refl (Fin Y.numCrossings))
      (fun _ => (0 : Fin 4)) (Equiv.refl _) t t) = Y.cubeCob t t := by
    refine (Cobordism.ofRel_eq_ofIso (Smoothing.Iso.refl _) (relabelCurve_refl_iff t)).trans ?_
    rw [Cobordism.ofIso_refl]
    exact (Y.toTangleDiagram.cubeCob_self (fun s => Y.planar.smoothing_pair _) t).symm
  have hev : (-1 : ℤ) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) = 1 := by
    rw [hneg, pow_mul, Even.neg_one_pow ⟨X.numNegative, rfl⟩, one_pow]
  refine (u.relabelEntry_state u' hX Y.isRelabelling_id (t := t) (t' := t) (fun _ => rfl) z
    hz).trans ?_
  rw [hsign, hev, one_mul, mul_one, hcob]

/-- **A step beside a still record.** -/
theorem exists_union_step {X X' : OrientedTangleDiagram []} (st : MovieStep X X')
    (Y : OrientedTangleDiagram []) :
    ∃ (Z Z' : OrientedTangleDiagram []) (tau : MovieStep Z Z')
      (u : OrientedTangleDiagram.Union X Y Z) (u' : OrientedTangleDiagram.Union X' Y Z'),
      tau.toKnot = st.toKnot.beside u.toCodeUnion u'.toCodeUnion ∧
      (∀ (a : X.State) (a' : X'.State) (t t' : Y.State), t ≠ t' →
        tau.entry (u.state a t) (u'.state a' t') = 0) ∧
      ∀ (a : X.State) (a' : X'.State) (t : Y.State)
        (z : Cobordism (X.smoothing a) (X'.smoothing a') →₀ ℤ),
        (CategoryTheory.Quotient.functor (localRel 0)).map (X := Cob3.freeOf (X.smoothing a))
            (Y := Cob3.freeOf (X'.smoothing a')) z = st.entry a a' →
        tau.entry (u.state a t) (u'.state a' t) =
          ((-1 : ℤ) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) * u.stateSign a t *
              u'.stateSign a' t) •
            (CategoryTheory.Quotient.functor (localRel 0)).map
              (X := Cob3.freeOf (Z.smoothing (u.state a t)))
              (Y := Cob3.freeOf (Z'.smoothing (u'.state a' t)))
              (z.mapDomain fun C => (C.disjointUnion (Y.cubeCob t t)).transport
                (u.smoothingIso a t) (u'.smoothingIso a' t)) := by
  classical
  cases st with
  | @act d s₀ ss D L L' σ T m J ν hJ m' J' ν' hJ' =>
    obtain ⟨m₂, J₂, hJ₂⟩ := D.addHole.exists_isRegionGluing (withActive L (withStill Y T))
    obtain ⟨m₂', J₂', hJ₂'⟩ :=
      D.addHole.exists_isRegionGluing (withActive L' (withStill Y T))
    let ν₂ := (Fintype.equivFin (D.addHole.SeamLoop (withActive L (withStill Y T)))).symm
    let ν₂' := (Fintype.equivFin (D.addHole.SeamLoop (withActive L' (withStill Y T)))).symm
    refine ⟨_, _, .act D.addHole σ (withStill Y T) J₂ ν₂ hJ₂ J₂' ν₂' hJ₂',
      OrientedPlanarArcCode.addHoleUnion ν ν₂ hJ hJ₂,
      OrientedPlanarArcCode.addHoleUnion ν' ν₂' hJ' hJ₂',
      OrientedPlanarArcCode.toKnot_act_addHole hJ hJ₂ hJ' hJ₂' σ,
      fun a a' t t' h =>
        OrientedPlanarArcCode.actEntry_addHole_of_ne σ.entry hJ hJ₂ hJ' hJ₂' a a' h,
      fun a a' t z hz => ?_⟩
    obtain ⟨Φ, hΦ⟩ := Cob3l.exists_disjointUnion_hom (Y.cubeCob t t)
      ((OrientedPlanarArcCode.addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t)
      ((OrientedPlanarArcCode.addHoleUnion ν' ν₂' hJ' hJ₂').smoothingIso a' t)
    refine (OrientedPlanarArcCode.actEntry_addHole σ.entry hJ hJ₂ hJ' hJ₂' a a' t Φ hΦ).trans
      (Eq.trans ?_ (congrArg (HSMul.hSMul _)
        ((Cob3l.map_mapDomain Φ _ hΦ z).trans (congrArg Φ hz))).symm)
    by_cases hT : ∀ j : Fin d, (pieceState (withActive L T) a j.succ : (T j).State) =
        pieceState (withActive L' T) a' j.succ
    · rw [mul_assoc, OrientedPlanarArcCode.stateSign_addHoleUnion_mul hJ hJ₂ hJ' hJ₂' a a' t hT,
        mul_one, OrientedPlanarArcCode.neg_one_pow_numNegative_composite hJ hJ']
      rfl
    · obtain ⟨j, hj⟩ := not_forall.1 hT
      have h0 : (MovieStep.act D σ T J ν hJ J' ν' hJ').entry a a' = 0 :=
        D.actEntry_eq_zero_of_ne σ.entry T J ν hJ J' ν' hJ' a a' hj
      show _ • Φ ((MovieStep.act D σ T J ν hJ J' ν' hJ').entry a a') = _
      rw [h0, map_zero]
      exact (smul_zero _).trans (smul_zero _).symm
  | relabel e r π h =>
    obtain ⟨Z, ⟨u⟩⟩ := OrientedTangleDiagram.exists_union X Y
    obtain ⟨Z', ⟨u'⟩⟩ := OrientedTangleDiagram.exists_union X' Y
    refine ⟨Z, Z', .relabel _ _ _ (u.isRelabelling u' h Y.isRelabelling_id), u, u',
      u.toKnot_relabel_still u' h, fun a a' t t' hne => ?_, fun a a' t z hz => ?_⟩
    · exact u.relabelEntry_state_of_not u' fun hc => hne (funext fun c => (hc.2 c).symm)
    · exact u.relabelEntry_still u' h a a' t z hz

end BarNatan

end
