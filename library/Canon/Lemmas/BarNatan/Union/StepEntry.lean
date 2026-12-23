/-
The entries of a step with a still record in one more hole.
-/
import Canon.Lemmas.BarNatan.ActEntry
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.RenamingCoherence
import Canon.Lemmas.BarNatan.Union.DisjointHom
import Canon.Lemmas.BarNatan.Union.StepSmoothing

/-!
# An interaction beside a still record

The entries of an interaction in the code with one more hole are, up to the sign
`(-1)^(n * |t|)`, those of the interaction beside the product over the smoothing `t` of the still
record, and zero between different states of that record.

## Main results

* `BarNatan.OrientedPlanarArcCode.actEntry_addHole_of_ne`: zero off the diagonal.
* `BarNatan.OrientedPlanarArcCode.actEntry_addHole`: the entries on the diagonal.
-/

noncomputable section

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace TangleDiagram

variable {k : ℕ} (P : TangleDiagram k)

/-- Equal states give the same smoothing. -/
def stateIso {s s' : P.State} (h : s = s') : (P.smoothing s).Iso (P.smoothing s') :=
  ⟨fun q => ((P.stateReading h).pair_map q).symm, (P.stateReading h).loop⟩

theorem stateIso_rfl (s : P.State) : P.stateIso (rfl : s = s) = Smoothing.Iso.refl _ :=
  Smoothing.Iso.ext rfl

/-- A cobordism between smoothings, read between those in equal states. -/
theorem isReading_stateIso {P' : TangleDiagram k} {s s' : P.State} {r r' : P'.State} (h : s = s')
    (h' : r = r') (C : Cobordism (P.smoothing s) (P'.smoothing r)) :
    Cobordism.IsReading (P.stateReading h) (P'.stateReading h') C
      (C.transport (P.stateIso h) (P'.stateIso h')) := by
  subst h h'
  rw [stateIso_rfl, stateIso_rfl, Cobordism.transport_refl]
  exact Cobordism.IsReading.refl C

/-- The identity entries between equal states are products. -/
theorem cubeDelta_eq_stateIso {s r : P.State} (h : s = r) :
    cubeDelta (fun v => Cob3l.of (P.smoothing v)) s r =
      Cob3l.homMk (Cobordism.ofIso (P.stateIso h)) := by
  subst h
  rw [stateIso_rfl, Cobordism.ofIso_refl, Cob3l.homMk_id]
  exact cubeDelta_self (fun v => Cob3l.of (P.smoothing v)) s

/-- Products read between equal states are products. -/
theorem transport_ofIso_stateIso {s s' r r' : P.State} (h : s = r) (h₁ : s = s') (h₂ : r = r')
    (h₃ : s' = r') :
    (Cobordism.ofIso (P.stateIso h)).transport (P.stateIso h₁) (P.stateIso h₂) =
      Cobordism.ofIso (P.stateIso h₃) := by
  subst h h₁ h₂
  rw [stateIso_rfl, Cobordism.transport_refl]

end TangleDiagram

/-- Entries at equal states agree up to the identifications of the states. -/
theorem entry_congr_state {k : ℕ} {P P' : TangleDiagram k}
    (f : ∀ (b : P.State) (b' : P'.State), Cob3l.of (P.smoothing b) ⟶ Cob3l.of (P'.smoothing b'))
    {b c : P.State} {b' c' : P'.State} (h : b = c) (h' : b' = c') :
    f c c' = Cob3l.homMk (Cobordism.ofIso (P.stateIso h).symm) ≫ f b b' ≫
      Cob3l.homMk (Cobordism.ofIso (P'.stateIso h')) := by
  subst h h'
  rw [TangleDiagram.stateIso_rfl, TangleDiagram.stateIso_rfl,
    show (Smoothing.Iso.refl (P.smoothing b)).symm = Smoothing.Iso.refl _ from rfl,
    Cobordism.ofIso_refl, Cobordism.ofIso_refl, Cob3l.homMk_id, Cob3l.homMk_id]
  simp

/-- A morphism between two fixed morphisms, additively. -/
def sandwichHom {C : Type*} [Category C] [Preadditive C] {W X Z V : C} (u : W ⟶ X) (v : Z ⟶ V) :
    (X ⟶ Z) →+ (W ⟶ V) :=
  (Preadditive.leftComp V u).comp (Preadditive.rightComp X v)

/-- A square of renamings, turned round. -/
theorem Smoothing.Iso.trans_symm_of_square {k : ℕ} {P Q R S : Smoothing k} {p : P.Iso Q}
    {q : Q.Iso S} {r : P.Iso R} {s : R.Iso S} (h : p.trans q = r.trans s) :
    s.trans q.symm = r.symm.trans p := by
  refine Smoothing.Iso.ext (Equiv.ext fun x => ?_)
  show q.loop.symm (s.loop x) = p.loop (r.loop.symm x)
  rw [Equiv.symm_apply_eq]
  have h' := congrArg (fun i : P.Iso S => i.loop (r.loop.symm x)) h
  exact ((h'.trans (congrArg s.loop (r.loop.apply_symm_apply x)))).symm

/-- The planar operation is additive in the hole `0`. -/
theorem ArcDiagram.exists_slot_hom {n k : ℕ} {ks : Fin (n + 1) → ℕ}
    (D : ArcDiagram (Fin (n + 1)) ks k) (hD : D.IsDrawable) {X X' : ∀ i, Cob3l (ks i)}
    (rest : ∀ j : Fin n, X j.succ ⟶ X' j.succ) :
    ∃ Ψ : (X 0 ⟶ X' 0) →+ (Cob3l.of (D.smoothing fun i => (X i).smoothing) ⟶
        Cob3l.of (D.smoothing fun i => (X' i).smoothing)),
      ∀ g, Ψ g = D.coblMap hD (Fin.cases (motive := fun i => X i ⟶ X' i) g rest) := by
  have hu : ∀ g : X 0 ⟶ X' 0,
      Function.update (Fin.cases (motive := fun i => X i ⟶ X' i) 0 rest) 0 g =
        Fin.cases (motive := fun i => X i ⟶ X' i) g rest := fun g => funext fun i => by
    cases i using Fin.cases with
    | zero => exact Function.update_self _ _ _
    | succ j => exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
  refine ⟨AddMonoidHom.mk' (fun g => D.coblMap hD
    (Fin.cases (motive := fun i => X i ⟶ X' i) g rest)) fun g g' => ?_, fun _ => rfl⟩
  have h := D.isSlotAdditive_coblOp hD X X' (Fin.cases (motive := fun i => X i ⟶ X' i) 0 rest) 0
    g g'
  exact ((congrArg (D.coblMap hD) (hu (g + g'))).symm.trans h).trans
    (congrArg₂ (· + ·) (congrArg (D.coblMap hD) (hu g)) (congrArg (D.coblMap hD) (hu g')))

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))

/-- An entry of an interaction, between the renamings of the curves. -/
theorem actEntry_eq_curveIso (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J')
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' =
      ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
          ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ))) •
        (Cob3l.homMk (Cobordism.ofIso (D.curveIso (withActive L T) J ν hJ a)) ≫
          D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
            (X := fun j => Cob3l.of
              ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
            (Y := fun j => Cob3l.of
              ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
            (Fin.cases
              (motive := fun j =>
                Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
                  Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
              (f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0))
              (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
                (pieceState (withActive L T) a j.succ)
                (pieceState (withActive L' T) a' j.succ))) ≫
          Cob3l.homMk (Cobordism.ofIso (D.curveIso (withActive L' T) J' ν' hJ' a').symm)) := by
  have h := Cobordism.ofRel_eq_ofIso (D.curveIso (withActive L T) J ν hJ a) fun l l' =>
    (D.curveIso_loop_eq_iff _ _ _ _ _ l l').symm
  have h' := Cobordism.ofRel_flip_eq_ofIso_symm (D.curveIso (withActive L' T) J' ν' hJ' a')
    fun l l' => (D.curveIso_loop_eq_iff _ _ _ _ _ l l').symm
  unfold actEntry
  refine congrArg (fun x => ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
    ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ))) • x) ?_
  exact congrArg₂ (fun x y => Cob3l.homMk x ≫ _ ≫ Cob3l.homMk y) h h'

variable {D} {T : ∀ j, OrientedTangleDiagram (ss j)} {Y : OrientedTangleDiagram []}
  {m m₂ m' m₂' : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {J₂ : D.addHole.PieceRegion (withActive L (withStill Y T)) → Fin m₂}
  {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {J₂' : D.addHole.PieceRegion (withActive L' (withStill Y T)) → Fin m₂'}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {ν₂ : Fin (Fintype.card (D.addHole.SeamLoop (withActive L (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L (withStill Y T))}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {ν₂' : Fin (Fintype.card (D.addHole.SeamLoop (withActive L' (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L' (withStill Y T))}
  (hJ : D.IsRegionGluing (withActive L T) J)
  (hJ₂ : D.addHole.IsRegionGluing (withActive L (withStill Y T)) J₂)
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (hJ₂' : D.addHole.IsRegionGluing (withActive L' (withStill Y T)) J₂')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- **Zero off the diagonal** of the still record. -/
theorem actEntry_addHole_of_ne {t t' : Y.State} (h : t ≠ t') :
    D.addHole.actEntry f (withStill Y T) J₂ ν₂ hJ₂ J₂' ν₂' hJ₂'
      ((addHoleUnion ν ν₂ hJ hJ₂).state a t) ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t') = 0 :=
  D.addHole.actEntry_eq_zero_of_ne f (withStill Y T) J₂ ν₂ hJ₂ J₂' ν₂' hJ₂' _ _ (j := 0)
    fun e => h ((pieceState_still hJ hJ₂ a t).symm.trans
      (e.trans (pieceState_still hJ' hJ₂' a' t')))

variable (t : Y.State)

theorem sum_cubeHeight_still :
    ∑ j : Fin (d + 1), cubeHeight (pieceState (withActive L (withStill Y T))
        ((addHoleUnion ν ν₂ hJ hJ₂).state a t) j.succ) =
      cubeHeight t + ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ) :=
  (Fin.sum_univ_succ _).trans (congrArg₂ (· + ·)
    (congrArg (cubeHeight (ι := Fin Y.numCrossings)) (pieceState_still hJ hJ₂ a t))
    (Finset.sum_congr rfl fun j _ =>
      congrArg (cubeHeight (ι := Fin (T j).numCrossings)) (pieceState_succ_succ hJ hJ₂ a t j)))

/-- The cobordisms in the old holes: one in the active hole, products in the others. -/
def oldFamily (hT : ∀ j : Fin d, (pieceState (withActive L T) a j.succ : (T j).State) =
      pieceState (withActive L' T) a' j.succ)
    (C : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
      (L'.smoothing (pieceState (withActive L' T) a' 0))) :
    ∀ i, Cobordism ((withActive L T i).smoothing (pieceState (withActive L T) a i))
      ((withActive L' T i).smoothing (pieceState (withActive L' T) a' i)) :=
  Fin.cases C fun j => Cobordism.ofIso ((T j).toTangleDiagram.stateIso (hT j))

/-- The cobordisms in all the holes. -/
def stillFamily (hT : ∀ j : Fin d, (pieceState (withActive L T) a j.succ : (T j).State) =
      pieceState (withActive L' T) a' j.succ)
    (C : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
      (L'.smoothing (pieceState (withActive L' T) a' 0))) :
    ∀ k, Cobordism ((withActive L (withStill Y T) k).smoothing (pieceState
        (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) k))
      ((withActive L' (withStill Y T) k).smoothing (pieceState
        (withActive L' (withStill Y T)) ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t) k)) :=
  Fin.cases
    (C.transport (L.toTangleDiagram.stateIso (pieceState_zero hJ hJ₂ a t).symm)
      (L'.toTangleDiagram.stateIso (pieceState_zero hJ' hJ₂' a' t).symm))
    (Fin.cases
      ((Cobordism.id (Y.smoothing t)).transport
        (Y.toTangleDiagram.stateIso (pieceState_still hJ hJ₂ a t).symm)
        (Y.toTangleDiagram.stateIso (pieceState_still hJ' hJ₂' a' t).symm))
      fun j => (Cobordism.ofIso ((T j).toTangleDiagram.stateIso (hT j))).transport
        ((T j).toTangleDiagram.stateIso (pieceState_succ_succ hJ hJ₂ a t j).symm)
        ((T j).toTangleDiagram.stateIso (pieceState_succ_succ hJ' hJ₂' a' t j).symm))

/-- The cobordism composed with the still hole is that without it beside a product. -/
theorem map_stillFamily (hT) (C) :
    (D.addHole.toPlanarArcCode.toArcDiagram.map
        (stillFamily (ν₂ := ν₂) (ν₂' := ν₂') hJ hJ₂ hJ' hJ₂' a a' t hT C)).transport
      (D.addHole.curveIso (withActive L (withStill Y T)) J₂ ν₂ hJ₂
        ((addHoleUnion ν ν₂ hJ hJ₂).state a t)).symm
      (D.addHole.curveIso (withActive L' (withStill Y T)) J₂' ν₂' hJ₂'
        ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t)).symm =
    (((D.toPlanarArcCode.toArcDiagram.map (oldFamily hJ hJ' a a' hT C)).transport
        (D.curveIso (withActive L T) J ν hJ a).symm
        (D.curveIso (withActive L' T) J' ν' hJ' a').symm).disjointUnion (Y.cubeCob t t)).transport
      ((addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t)
      ((addHoleUnion ν' ν₂' hJ' hJ₂').smoothingIso a' t) := by
  have hsplit := D.addHoleSplitting.map_eq_transport
    (O := fun k => (withActive L (withStill Y T) k).smoothing (pieceState
      (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) k))
    (O' := fun k => (withActive L' (withStill Y T) k).smoothing (pieceState
      (withActive L' (withStill Y T)) ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t) k))
    (C := stillFamily (ν₂ := ν₂) (ν₂' := ν₂') hJ hJ₂ hJ' hJ₂' a a' t hT C)
    (CA := oldFamily hJ hJ' a a' hT C) (CB := fun _ => Cobordism.id (Y.smoothing t))
    (oldReading hJ hJ₂ a t) (stillReading hJ hJ₂ a t) (oldReading hJ' hJ₂' a' t)
    (stillReading hJ' hJ₂' a' t)
    (fun i => by
      cases i using Fin.cases with
      | zero => exact TangleDiagram.isReading_stateIso L.toTangleDiagram _ _ C
      | succ j => exact TangleDiagram.isReading_stateIso (T j).toTangleDiagram _ _ _)
    fun b => TangleDiagram.isReading_stateIso Y.toTangleDiagram _ _ _
  rw [hsplit, Cobordism.transport_transport]
  have hrad : (radial 0).map (fun _ => Cobordism.id (Y.smoothing t)) =
      (Cobordism.id (Y.smoothing t)).transport (radialIso _).symm (radialIso _).symm := by
    have h := congrArg (Cobordism.transport (radialIso _).symm (radialIso _).symm)
      (radial_map_eq_transport (Cobordism.id (Y.smoothing t)))
    rw [Cobordism.transport_transport, Smoothing.Iso.trans_symm, Cobordism.transport_refl] at h
    exact h.symm
  rw [hrad, ← Cobordism.transport_refl (D.toPlanarArcCode.toArcDiagram.map _),
    ← Cobordism.transport_disjointUnion, Cobordism.transport_transport,
    Y.toTangleDiagram.cubeCob_self (fun s => Y.planar.smoothing_pair _) t]
  rw [Cobordism.transport_refl, ← Cobordism.transport_refl (Cobordism.id (Y.smoothing t)),
    ← Cobordism.transport_disjointUnion, Cobordism.transport_transport, Cobordism.transport_refl]
  exact congrArg₂ (fun i j => Cobordism.transport i j _)
    (Smoothing.Iso.trans_symm_of_square (smoothingIso_trans_curveIso hJ hJ₂ a t))
    (Smoothing.Iso.trans_symm_of_square (smoothingIso_trans_curveIso hJ' hJ₂' a' t))

/-- **An interaction beside a still record.** -/
theorem actEntry_addHole
    (Φ : (Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing a) ⟶
          Cob3l.of ((D.composite (withActive L' T) J' ν' hJ').smoothing a')) →+
      (Cob3l.of ((D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).smoothing
          ((addHoleUnion ν ν₂ hJ hJ₂).state a t)) ⟶
        Cob3l.of ((D.addHole.composite (withActive L' (withStill Y T)) J₂' ν₂' hJ₂').smoothing
          ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t))))
    (hΦ : ∀ C, Φ (Cob3l.homMk C) = Cob3l.homMk ((C.disjointUnion (Y.cubeCob t t)).transport
      ((addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t)
      ((addHoleUnion ν' ν₂' hJ' hJ₂').smoothingIso a' t))) :
    D.addHole.actEntry f (withStill Y T) J₂ ν₂ hJ₂ J₂' ν₂' hJ₂'
        ((addHoleUnion ν ν₂ hJ hJ₂).state a t) ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t) =
      (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) * cubeHeight t) •
        Φ (D.actEntry f T J ν hJ J' ν' hJ' a a') := by
  by_cases hT : ∀ j : Fin d, (pieceState (withActive L T) a j.succ : (T j).State) =
      pieceState (withActive L' T) a' j.succ
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hT
    rw [D.actEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' hj, map_zero, smul_zero]
    exact D.addHole.actEntry_eq_zero_of_ne f (withStill Y T) J₂ ν₂ hJ₂ J₂' ν₂' hJ₂' _ _
      (j := j.succ) fun e => hj ((pieceState_succ_succ hJ hJ₂ a t j).symm.trans
        (e.trans (pieceState_succ_succ hJ' hJ₂' a' t j)))
  let ρ := L.toTangleDiagram.stateIso (pieceState_zero (ν₂ := ν₂) hJ hJ₂ a t).symm
  let ρ' := L'.toTangleDiagram.stateIso (pieceState_zero (ν₂ := ν₂') hJ' hJ₂' a' t).symm
  obtain ⟨Ψ, hΨ⟩ := D.toPlanarArcCode.toArcDiagram.exists_slot_hom D.toPlanarArcCode.isRegions.1
    (X := fun i => Cob3l.of ((withActive L T i).smoothing (pieceState (withActive L T) a i)))
    (X' := fun i => Cob3l.of ((withActive L' T i).smoothing (pieceState (withActive L' T) a' i)))
    (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
      (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ))
  obtain ⟨Ψ₂, hΨ₂⟩ := D.addHole.toPlanarArcCode.toArcDiagram.exists_slot_hom
    D.addHole.toPlanarArcCode.isRegions.1
    (X := fun i => Cob3l.of ((withActive L (withStill Y T) i).smoothing (pieceState
      (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) i)))
    (X' := fun i => Cob3l.of ((withActive L' (withStill Y T) i).smoothing (pieceState
      (withActive L' (withStill Y T)) ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t) i)))
    (fun j => cubeDelta (fun u => Cob3l.of ((withStill Y T j).smoothing u))
      (pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) j.succ)
      (pieceState (withActive L' (withStill Y T))
        ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t) j.succ))
  -- both sides are additive in the entry in the active hole
  have key : ∀ g, Cob3l.homMk (Cobordism.ofIso
        (D.addHole.curveIso (withActive L (withStill Y T)) J₂ ν₂ hJ₂
          ((addHoleUnion ν ν₂ hJ hJ₂).state a t))) ≫
      Ψ₂ (Cob3l.homMk (Cobordism.ofIso ρ.symm) ≫ g ≫ Cob3l.homMk (Cobordism.ofIso ρ')) ≫
      Cob3l.homMk (Cobordism.ofIso
        (D.addHole.curveIso (withActive L' (withStill Y T)) J₂' ν₂' hJ₂'
          ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t)).symm) =
      Φ (Cob3l.homMk (Cobordism.ofIso (D.curveIso (withActive L T) J ν hJ a)) ≫ Ψ g ≫
        Cob3l.homMk (Cobordism.ofIso (D.curveIso (withActive L' T) J' ν' hJ' a').symm)) := by
    intro g
    let F : (Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
        Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0))) →+ _ :=
      (sandwichHom (Cob3l.homMk (Cobordism.ofIso
          (D.addHole.curveIso (withActive L (withStill Y T)) J₂ ν₂ hJ₂
            ((addHoleUnion ν ν₂ hJ hJ₂).state a t))))
        (Cob3l.homMk (Cobordism.ofIso
          (D.addHole.curveIso (withActive L' (withStill Y T)) J₂' ν₂' hJ₂'
            ((addHoleUnion ν' ν₂' hJ' hJ₂').state a' t)).symm))).comp
        (Ψ₂.comp (sandwichHom (Cob3l.homMk (Cobordism.ofIso ρ.symm))
          (Cob3l.homMk (Cobordism.ofIso ρ'))))
    let G : (Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
        Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0))) →+ _ :=
      Φ.comp ((sandwichHom (Cob3l.homMk (Cobordism.ofIso (D.curveIso (withActive L T) J ν hJ a)))
        (Cob3l.homMk (Cobordism.ofIso
          (D.curveIso (withActive L' T) J' ν' hJ' a').symm))).comp Ψ)
    show F g = G g
    induction g using Cob3l.hom_induction with
    | zero => exact (map_zero F).trans (map_zero G).symm
    | add g g' hg hg' =>
      exact (F.map_add g g').trans ((congrArg₂ (· + ·) hg hg').trans (G.map_add g g').symm)
    | neg g hg => exact (F.map_neg g).trans ((congrArg Neg.neg hg).trans (G.map_neg g).symm)
    | homMk C =>
      have h1 : Ψ (Cob3l.homMk C) = Cob3l.homMk
          (D.toPlanarArcCode.toArcDiagram.map (oldFamily hJ hJ' a a' hT C)) := by
        refine (hΨ _).trans ((congrArg _ (funext fun i => ?_)).trans
          (coblMap_homMk _ D.toPlanarArcCode.isRegions.1 (oldFamily hJ hJ' a a' hT C)))
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact (T j).toTangleDiagram.cubeDelta_eq_stateIso (hT j)
      have h2 : Ψ₂ (Cob3l.homMk (Cobordism.ofIso ρ.symm) ≫ Cob3l.homMk C ≫
          Cob3l.homMk (Cobordism.ofIso ρ')) = Cob3l.homMk
          (D.addHole.toPlanarArcCode.toArcDiagram.map
            (stillFamily (ν₂ := ν₂) (ν₂' := ν₂') hJ hJ₂ hJ' hJ₂' a a' t hT C)) := by
        refine (hΨ₂ _).trans ((congrArg _ (funext fun i => ?_)).trans
          (coblMap_homMk _ D.addHole.toPlanarArcCode.isRegions.1
            (stillFamily (ν₂ := ν₂) (ν₂' := ν₂') hJ hJ₂ hJ' hJ₂' a a' t hT C)))
        cases i using Fin.cases with
        | zero => exact (Cob3l.homMk_transport ρ ρ' C).symm
        | succ j =>
          cases j using Fin.cases with
          | zero =>
            refine (Y.toTangleDiagram.cubeDelta_eq_stateIso ((pieceState_still hJ hJ₂ a t).trans
              (pieceState_still hJ' hJ₂' a' t).symm)).trans (congrArg Cob3l.homMk ?_).symm
            show (Cobordism.id (Y.smoothing t)).transport _ _ = _
            rw [← Cobordism.ofIso_refl, ← Y.toTangleDiagram.stateIso_rfl t]
            exact Y.toTangleDiagram.transport_ofIso_stateIso _ _ _ _
          | succ j =>
            refine ((T j).toTangleDiagram.cubeDelta_eq_stateIso
              ((pieceState_succ_succ hJ hJ₂ a t j).trans ((hT j).trans
                (pieceState_succ_succ hJ' hJ₂' a' t j).symm))).trans (congrArg Cob3l.homMk ?_).symm
            exact (T j).toTangleDiagram.transport_ofIso_stateIso _ _ _ _
      refine (congrArg (sandwichHom (Cob3l.homMk (Cobordism.ofIso _))
        (Cob3l.homMk (Cobordism.ofIso _))) h2).trans ?_
      refine ((Cob3l.homMk_transport _ _ _).symm.trans
        (congrArg Cob3l.homMk (map_stillFamily hJ hJ₂ hJ' hJ₂' a a' t hT C))).trans ?_
      exact ((hΦ _).symm.trans (congrArg Φ (Cob3l.homMk_transport _ _ _))).trans
        (congrArg (fun x => Φ (sandwichHom (Cob3l.homMk (Cobordism.ofIso
          (D.curveIso (withActive L T) J ν hJ a))) (Cob3l.homMk (Cobordism.ofIso
          (D.curveIso (withActive L' T) J' ν' hJ' a').symm)) x)) h1.symm)
  rw [D.addHole.actEntry_eq_curveIso, D.actEntry_eq_curveIso, map_zsmul, ← mul_smul, ← pow_add,
    ← mul_add, sum_cubeHeight_still]
  refine congrArg _ ?_
  refine Eq.trans ?_ ((key _).trans (congrArg Φ (congrArg (fun x => _ ≫ x ≫ _) (hΨ _))))
  refine congrArg (fun x => _ ≫ x ≫ _) ((hΨ₂ _).trans (congrArg _ (funext fun i => ?_))).symm
  cases i using Fin.cases with
  | zero => exact (entry_congr_state f (pieceState_zero hJ hJ₂ a t).symm
      (pieceState_zero hJ' hJ₂' a' t).symm).symm
  | succ j => rfl

end OrientedPlanarArcCode

end BarNatan

end
