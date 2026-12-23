import Canon.CobordismProgram.SphereGamma.Proofs.Turn
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeLoops

/-!
# The suspension isomorphism on infinite loop spaces

For every spectrum `E`, smashing with the identity of the circle is a weak homotopy equivalence
from the infinite loop space of `E` to the loops of that of `E ∧ S¹`, both read as colimits of
loop spaces. An inverse after one stage is the structure map of `E`; on one side the two composites
are equal to the transition maps, on the other they differ by a quarter turn of two coordinates.
Neither homotopy groups nor connectivity enter.

The extra loop coordinate is the last one; suspensions put their coordinate first.

## Main definitions

* `CobordismProgram.SphereGamma.shiftedSequence`: the loops of the stages of `E ∧ S¹`.
* `CobordismProgram.SphereGamma.smashCircle`: smashing loops with the circle.

## Main results

* `CobordismProgram.SphereGamma.isWeakEquivalence_smashCircle`: the suspension isomorphism.
-/

open CategoryTheory Limits MonoidalCategory Simplicial
open scoped unitInterval Topology

namespace CobordismProgram.SphereGamma

open SequentialSpectrum

variable (E : SequentialSpectrum.{0})

/-- The loops of one more coordinate in a level of `E ∧ S¹`. -/
abbrev shiftedStage (q : ℕ) : TopCat.{0} :=
  TopCat.of (GenLoop (Fin (q + 1)) ((suspended E).space q) ((suspended E).base q))

/-- The suspension of the loops of one more coordinate. -/
def shiftedSuspension (q : ℕ) : shiftedStage E q ⟶ shiftedStage E (q + 1) :=
  TopCat.ofHom ((reparamLoop (suspended E) ⟨fun r => r.2, continuous_snd⟩ (fun _ => rfl)
    (fun _ => rfl) (q + 1) q).comp ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _)))

/-- The sequence of the loops of one more coordinate of `E ∧ S¹`. -/
noncomputable def shiftedSequence : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun q => TopCat.toSSet.map (shiftedSuspension E q)

instance kanComplex_shiftedSequence (q : ℕ) : SSet.KanComplex ((shiftedSequence E).obj q) :=
  TopCat.kanComplex_toSSet_obj _

/-- A transition of the shifted sequence is a suspension. -/
theorem shiftedSequence_map_succ (q : ℕ) :
    (shiftedSequence E).map (homOfLE q.le_succ) = TopCat.toSSet.map (shiftedSuspension E q) :=
  Functor.ofSequence_map_homOfLE_succ (fun q => TopCat.toSSet.map (shiftedSuspension E q)) q

/-- A loop smashed with the identity of the circle, in a new last coordinate. -/
def smashCircleStage (q : ℕ) : loopStage E q ⟶ shiftedStage E q :=
  TopCat.ofHom
    ⟨fun γ => ⟨⟨fun z => suspendedMk E q (γ (Fin.init z)) (z (Fin.last q)),
        (continuous_suspendedMk E q).comp
          (f := fun z : Fin (q + 1) → I => (γ (Fin.init z), z (Fin.last q)))
          ((γ.1.continuous.comp
            (continuous_pi fun l => continuous_apply l.castSucc)).prodMk (continuous_apply _))⟩,
      fun z ⟨l, hl⟩ => by
        change suspendedMk E q (γ (Fin.init z)) (z (Fin.last q)) = _
        induction l using Fin.lastCases with
        | last => exact suspendedMk_end E q _ hl
        | cast l =>
          rw [show γ (Fin.init z) = E.base q from γ.2 _ ⟨l, hl⟩]
          exact suspendedMk_base E q _⟩,
      (ContinuousMap.continuous_of_continuous_uncurry _ (by
        refine (continuous_suspendedMk E q).comp (f := fun r : loopStage E q × (Fin (q + 1) → I) =>
          (r.1 (Fin.init r.2), r.2 (Fin.last q))) ?_
        exact (continuous_eval.comp (continuous_fst.prodMk
            (continuous_pi fun l => (continuous_apply l.castSucc).comp continuous_snd))).prodMk
          ((continuous_apply _).comp continuous_snd))).subtype_mk _⟩

/-- The last coordinate of the cube becomes that of the circle. -/
@[simp]
theorem smashCircleStage_apply (q : ℕ) (γ : loopStage E q) (z : Fin (q + 1) → I) :
    DFunLike.coe (smashCircleStage E q γ) z =
      suspendedMk E q (γ (Fin.init z)) (z (Fin.last q)) :=
  rfl

/-- The suspension of a shifted loop, pointwise. -/
theorem shiftedSuspension_apply (q : ℕ) (β : shiftedStage E q) (z : Fin (q + 2) → I) :
    DFunLike.coe (shiftedSuspension E q β) z =
      (suspended E).structMap q (z 0, β fun l => z l.succ) :=
  rfl

/-- Smashing with the circle, as a map of sequences. -/
noncomputable def smashCircle : loopSystem E ⟶ shiftedSequence E :=
  NatTrans.ofSequence (fun q => TopCat.toSSet.map (smashCircleStage E q)) fun q => by
    rw [loopSystem_map_succ, shiftedSequence_map_succ]
    refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
      (TopCat.hom_ext (ContinuousMap.ext fun γ => ?_))).trans (TopCat.toSSet.map_comp _ _))
    refine GenLoop.ext _ _ fun z => ?_
    rfl

/-- The structure map of `E` applied to a loop in `E ∧ S¹`, its new coordinate being read last. -/
def collapseStage (q : ℕ) : shiftedStage E q ⟶ loopStage E (q + 1) :=
  let Φ : C((suspended E).space q, E.space (q + 1)) :=
    ⟨Quot.lift (fun p : E.space q × I => E.structMap q (p.2, p.1)) fun p p' hp => by
        have key : ∀ p : E.space q × I, E.IsCollapsed I ({0, 1} : Set I) q p →
            E.structMap q (p.2, p.1) = E.base (q + 1) := by
          rintro ⟨x, v⟩ (rfl | rfl | rfl)
          exacts [E.structMap_base q v, E.structMap_zero q x, E.structMap_one q x]
        exact (key p hp.1).trans (key p' hp.2).symm,
      continuous_quot_lift _ (by fun_prop)⟩
  have hΦ : Φ ((suspended E).base q) = E.base (q + 1) := E.structMap_base q 0
  TopCat.ofHom
    ⟨fun β => ⟨⟨fun z => Φ (β (Fin.snoc (Fin.tail z) (z 0))),
        (map_continuous Φ).comp (β.1.continuous.comp (Continuous.finSnoc (continuous_pi fun l =>
          continuous_apply l.succ) (continuous_apply 0)))⟩,
      fun z ⟨l, hl⟩ => by
        refine Eq.trans (congrArg Φ (β.2 _ ?_)) hΦ
        induction l using Fin.cases with
        | zero => exact ⟨Fin.last q, by simpa using hl⟩
        | succ l => exact ⟨l.castSucc, by simpa [Fin.tail] using hl⟩⟩,
      (ContinuousMap.continuous_of_continuous_uncurry _ (by
        refine (map_continuous Φ).comp (continuous_eval.comp
          (f := fun r : shiftedStage E q × (Fin (q + 1) → I) =>
            (r.1, Fin.snoc (α := fun _ => I) (Fin.tail r.2) (r.2 0))) ?_)
        exact (continuous_fst.prodMk (Continuous.finSnoc (continuous_pi fun l =>
            (continuous_apply l.succ).comp continuous_snd)
              ((continuous_apply 0).comp continuous_snd))))).subtype_mk _⟩

/-- The collapse of a shifted loop, on a represented value. -/
theorem collapseStage_apply (q : ℕ) (β : shiftedStage E q) (z : Fin (q + 1) → I) {x : E.space q}
    {v : I} (h : β (Fin.snoc (Fin.tail z) (z 0)) = suspendedMk E q x v) :
    DFunLike.coe (collapseStage E q β) z = E.structMap q (v, x) := by
  change Quot.lift _ _ (β (Fin.snoc (Fin.tail z) (z 0))) = _
  rw [h]

/-- The turned pair of the first and the last coordinate. -/
noncomputable def turnedEnds (q : ℕ) : C(I × (Fin (q + 2) → I), I × I) :=
  turn.comp (ContinuousMap.fst.prodMk
    (⟨fun r => (r.2 0, r.2 (Fin.last (q + 1))), by fun_prop⟩ : C(I × (Fin (q + 2) → I), I × I)))

/-- The cube coordinates at which the exchange reads a loop. -/
noncomputable def turnedPoint (q : ℕ) : C(I × (Fin (q + 2) → I), Fin (q + 1) → I) :=
  ⟨fun r => Fin.snoc (α := fun _ => I) (Fin.init (Fin.tail r.2)) (turnedEnds q r).2,
    Continuous.finSnoc (continuous_pi fun l => (continuous_apply l.castSucc.succ).comp
      continuous_snd) (map_continuous (turnedEnds q)).snd⟩

/-- The two turned coordinates, pointwise. -/
theorem turnedEnds_apply (q : ℕ) (s : I) (z : Fin (q + 2) → I) :
    turnedEnds q (s, z) = turn (s, (z 0, z (Fin.last (q + 1)))) :=
  rfl

/-- The turned point, pointwise. -/
theorem turnedPoint_apply (q : ℕ) (s : I) (z : Fin (q + 2) → I) :
    turnedPoint q (s, z) =
      Fin.snoc (α := fun _ => I) (Fin.init (Fin.tail z)) (turnedEnds q (s, z)).2 :=
  rfl

/-- The exchange of the suspension coordinate and the circle's coordinate, as a homotopy. -/
noncomputable def exchange (q : ℕ) : C(I × shiftedStage E q, shiftedStage E (q + 1)) :=
  ⟨fun r => ⟨⟨fun z => turnValue E q ((r.1, (turnedEnds q (r.1, z)).1),
        r.2 (turnedPoint q (r.1, z))),
      (map_continuous (turnValue E q)).comp
        (f := fun z : Fin (q + 2) → I =>
          ((r.1, (turnedEnds q (r.1, z)).1), r.2 (turnedPoint q (r.1, z))))
        ((continuous_const.prodMk ((map_continuous (turnedEnds q)).comp
          (continuous_const.prodMk continuous_id)).fst).prodMk
          (r.2.1.continuous.comp ((map_continuous (turnedPoint q)).comp
            (continuous_const.prodMk continuous_id))))⟩,
      fun z ⟨l, hl⟩ => by
        change turnValue E q ((r.1, (turnedEnds q (r.1, z)).1), r.2 (turnedPoint q (r.1, z))) = _
        have hbase : ∀ a : I, turnValue E q ((r.1, a), (suspended E).base q) =
            (suspended E).base (q + 1) := fun a => by
          rw [← suspendedMk_base E q 0, turnValue_mk, E.structMap_base, suspendedMk_base]
        have hin : turnedPoint q (r.1, z) ∈ Cube.boundary (Fin (q + 1)) ∨
            OnEdge (z 0, z (Fin.last (q + 1))) := by
          induction l using Fin.cases with
          | zero => exact Or.inr (Or.inl hl)
          | succ l =>
            induction l using Fin.lastCases with
            | last => exact Or.inr (Or.inr (by simpa using hl))
            | cast l =>
              exact Or.inl ⟨l.castSucc, by simpa [turnedPoint, Fin.init, Fin.tail] using hl⟩
        rcases hin with hin | hin
        · rw [show r.2 (turnedPoint q (r.1, z)) = (suspended E).base q from r.2.2 _ hin]
          exact hbase _
        · rcases onEdge_turn r.1 hin with ha | hb
          · obtain ⟨⟨x, v⟩, e⟩ := Quot.exists_rep (r.2 (turnedPoint q (r.1, z)))
            rw [← e, turnValue_mk]
            exact suspendedMk_structMap_of_onEdge E q x (onEdge_turnBack _ (Or.inl ha))
          · rw [show r.2 (turnedPoint q (r.1, z)) = (suspended E).base q from r.2.2 _
              ⟨Fin.last q, by simpa [turnedPoint, turnedEnds] using hb⟩]
            exact hbase _⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (by
      refine (map_continuous (turnValue E q)).comp
        (f := fun p : (I × shiftedStage E q) × (Fin (q + 2) → I) =>
          ((p.1.1, (turnedEnds q (p.1.1, p.2)).1), p.1.2 (turnedPoint q (p.1.1, p.2)))) ?_
      have hs := continuous_fst.comp (continuous_fst (X := I × shiftedStage E q)
        (Y := Fin (q + 2) → I))
      refine (hs.prodMk ((map_continuous (turnedEnds q)).comp
        (hs.prodMk continuous_snd)).fst).prodMk ?_
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        ((map_continuous (turnedPoint q)).comp (hs.prodMk continuous_snd))))).subtype_mk _⟩

/-- The exchange of a shifted loop, pointwise. -/
theorem exchange_apply (q : ℕ) (s : I) (β : shiftedStage E q) (z : Fin (q + 2) → I) :
    DFunLike.coe (exchange E q (s, β)) z =
      turnValue E q ((s, (turnedEnds q (s, z)).1), β (turnedPoint q (s, z))) :=
  rfl

/-- Smashing with the circle induces a weak homotopy equivalence of the colimits. -/
theorem isWeakEquivalence_smashCircle {cE : Cocone (loopSystem E)} (hE : IsColimit cE)
    {cS : Cocone (shiftedSequence E)} (hS : IsColimit cS) (g : cE.pt ⟶ cS.pt)
    (hg : ∀ q, cE.ι.app q ≫ g = (smashCircle E).app q ≫ cS.ι.app q) :
    HigherCat.IsWeakEquivalence g := by
  let H (q : ℕ) : C(I × loopStage E q, loopStage E (q + 1)) :=
    (loopStageSucc E q).hom.comp ContinuousMap.snd
  refine isWeakEquivalence_of_interleaving (smashCircle E) hE hS g hg
    (fun q => TopCat.toSSet.map (collapseStage E q))
    (fun q => singFamily (H q)) (fun q => singFamily (exchange E q))
    (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) fun q => ?_
  · rw [loopSystem_map_succ]
    exact ι₀_singFamily (X := loopStage E q) _ _ fun γ => rfl
  · refine (ι₁_singFamily (X := loopStage E q) _ (_ ≫ _) fun γ => ?_).trans
      (TopCat.toSSet.map_comp _ _)
    refine GenLoop.ext _ _ fun z => ?_
    refine Eq.trans ?_ (collapseStage_apply E q _ z (x := γ fun l => z l.succ) (v := z 0) ?_).symm
    · rfl
    · exact (smashCircleStage_apply E q γ _).trans (by rw [Fin.init_snoc, Fin.snoc_last]; rfl)
  · rw [shiftedSequence_map_succ]
    refine ι₀_singFamily (X := shiftedStage E q) _ _ fun β => GenLoop.ext _ _ fun z => ?_
    have hz : turnedPoint q (0, z) = fun l => z l.succ := by
      rw [turnedPoint_apply, turnedEnds_apply, turn_zero]
      exact Fin.snoc_init_self (α := fun _ => I) (Fin.tail z)
    rw [exchange_apply, shiftedSuspension_apply, hz]
    obtain ⟨⟨x, v⟩, e⟩ := Quot.exists_rep (β fun l => z l.succ)
    rw [← e, turnValue_mk, turnBack_zero]
    rw [turnedEnds_apply, turn_zero]
    rfl
  · refine (ι₁_singFamily (X := shiftedStage E q) _ (_ ≫ _) fun β => ?_).trans
      (TopCat.toSSet.map_comp _ _)
    refine GenLoop.ext _ _ fun z => ?_
    have hz : turnedPoint q (1, z) = Fin.snoc (Fin.tail (Fin.init z)) (Fin.init z 0) := by
      rw [turnedPoint_apply, turnedEnds_apply, turn_one]
      rfl
    rw [exchange_apply, TopCat.comp_app, smashCircleStage_apply, hz]
    obtain ⟨⟨x, v⟩, e⟩ := Quot.exists_rep (β (Fin.snoc (Fin.tail (Fin.init z)) (Fin.init z 0)))
    rw [collapseStage_apply E q β (Fin.init z) e.symm, ← e, turnValue_mk]
    simp [turnedEnds_apply, turn_one, turnBack_one]
  · refine singFamily_naturality (X := loopStage E q) _ _ _ _ fun s γ =>
      GenLoop.ext _ _ fun z => ?_
    rw [exchange_apply, smashCircleStage_apply, smashCircleStage_apply, turnValue_mk]
    have e : turnBack (s, ((turnedEnds q (s, z)).1, turnedPoint q (s, z) (Fin.last q))) =
        (z 0, z (Fin.last (q + 1))) := by
      rw [turnedPoint_apply, Fin.snoc_last, Prod.mk.eta, turnedEnds_apply]
      exact turnBack_turn _ _
    rw [e]
    simp [turnedPoint]
    rfl

end CobordismProgram.SphereGamma
