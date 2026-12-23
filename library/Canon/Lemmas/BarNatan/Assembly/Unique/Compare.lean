/-
Exchanges of tangle diagrams in a small disk with the same entries.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Entries

/-!
# Exchanges with the same entries

Exchanges that agree on the crossings have the same entries if they make the same morphism of every
entry between the smoothings of the tangle diagrams in the small disk.  This is the case if they
take place at the same curves.

## Main definitions and results

* `BarNatan.Exchange.hom`: the morphism that a morphism in the small disk gives.
* `BarNatan.Exchange.entries_eq_smul_hom`: the entries of an exchange.
* `BarNatan.Exchange.SameCrossings.entries_eq`: exchanges with the same entries.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode.Presentation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
  {X Y : OrientedTangleDiagram s} (P : D.Presentation V X) (P' : D.Presentation V' Y) {a : X.State}
  {a' : Y.State} {b : ∀ i, (V i).State} {b' : ∀ i, (V' i).State}
  (h : ∀ x, a (P.cross x) = b x.1 x.2) (h' : ∀ x, a' (P'.cross x) = b' x.1 x.2)

theorem entry_eq_zero (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i))) (i : ι) (hf : f i = 0) : P.entry P' h h' f = 0 := by
  unfold entry
  rw [smoothingHom_eq_zero D.toArcDiagram D.toPlanarArcCode.planar _ i hf, Limits.zero_comp,
    Limits.comp_zero]

theorem entry_zsmul (c : ι → ℤ) (f : ∀ i, Cob3l.of ((V i).smoothing (b i)) ⟶
      Cob3l.of ((V' i).smoothing (b' i))) :
    P.entry P' h h' (fun i => c i • f i) = (∏ i, c i) • P.entry P' h h' f := by
  unfold entry
  rw [smoothingHom_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

include h in
/-- The height of a state is the sum of the heights of the states of the records in the holes. -/
theorem cubeHeight_eq_sum : cubeHeight a = ∑ i, cubeHeight (b i) := by
  rw [← cubeHeight_cubeJoin, ← cubeHeight_cubeReindex P.cross]
  refine congrArg cubeHeight (funext fun c => ?_)
  obtain ⟨x, rfl⟩ := P.cross.surjective c
  exact (h x).trans (cubeReindex_apply P.cross (cubeJoin b) x).symm

end OrientedPlanarArcCode.Presentation

/-- The signed identity vanishes between different states. -/
theorem OrientedTangleDiagram.signedUnit_of_ne {s : List Bool} (X : OrientedTangleDiagram s) (n : ℕ)
    {a a' : X.State} (h : a ≠ a') : X.signedUnit n a a' = 0 :=
  (congrArg (_ • ·) (cubeDelta_of_ne _ h)).trans (smul_zero _)

namespace Exchange

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}
  (E : Exchange L L' X Y) {F : Exchange L L' X Y} {β : L.State} {β' : L'.State}
  {w : ∀ j, (E.context.piece j).State} {v : ∀ j, (F.context.piece j).State} {a : X.State}
  {a' : Y.State} (h : ∀ x, a (E.before.cross x) = activeState β w x.1 x.2)
  (h' : ∀ x, a' (E.after.cross x) = activeState β' w x.1 x.2)

/-- The morphism `f` in the small disk, and identities in the other holes. -/
noncomputable def activeHom (f : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β'))
    (w : ∀ j, (E.context.piece j).State) :
    ∀ i, Cob3l.of ((withActive L E.context.piece i).smoothing (activeState β w i)) ⟶
      Cob3l.of ((withActive L' E.context.piece i).smoothing (activeState β' w i)) :=
  Fin.cases f fun j => 𝟙 (Cob3l.of ((E.context.piece j).smoothing (w j)))

/-- The morphism between smoothings of the records before and after an exchange that a morphism
between smoothings of the tangle diagrams in the small disk gives. -/
noncomputable def hom (f : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β')) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a') :=
  E.before.entry E.after h h' (E.activeHom f w)

theorem hom_homMk (C : Cobordism (L.smoothing β) (L'.smoothing β')) :
    E.hom h h' (Cob3l.homMk C) = Cob3l.homMk (E.surface h h' C) := by
  refine Eq.trans (congrArg (E.before.entry E.after h h') (funext fun i => ?_))
    (E.before.entry_homMk E.after h h' (E.activeCobordism C w))
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem hom_add (f g : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β')) :
    E.hom h h' (f + g) = E.hom h h' f + E.hom h h' g := by
  have key : ∀ f : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β'), E.activeHom f w =
      Function.update (E.activeHom (0 : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β')) w)
        0 f := fun f =>
    (Fin.update_cons_zero (α := fun i =>
      Cob3l.of ((withActive L E.context.piece i).smoothing (activeState β w i)) ⟶
        Cob3l.of ((withActive L' E.context.piece i).smoothing (activeState β' w i))) 0
      (fun j => 𝟙 (Cob3l.of ((E.context.piece j).smoothing (w j)))) f).symm
  have H := E.context.arcs.toArcDiagram.isSlotAdditive_coblOp E.context.arcs.toPlanarArcCode.planar
    _ _ (E.activeHom (0 : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β')) w) 0 f g
  unfold hom OrientedPlanarArcCode.Presentation.entry
  rw [key f, key g, key (f + g), ← Preadditive.comp_add, ← Preadditive.add_comp]
  exact congrArg (fun f => _ ≫ f ≫ _) H

variable {E} in
/-- Exchanges that perform the same cobordisms make the same morphisms. -/
theorem hom_eq_hom {k : ∀ x, a (F.before.cross x) = activeState β v x.1 x.2}
    {k' : ∀ x, a' (F.after.cross x) = activeState β' v x.1 x.2}
    (hC : ∀ C, E.surface h h' C = F.surface k k' C)
    (f : Cob3l.of (L.smoothing β) ⟶ Cob3l.of (L'.smoothing β')) : E.hom h h' f = F.hom k k' f := by
  let φ := AddMonoidHom.mk' _ (E.hom_add h h')
  let ψ := AddMonoidHom.mk' _ (F.hom_add k k')
  induction f using Cob3l.hom_induction with
  | zero => exact φ.map_zero.trans ψ.map_zero.symm
  | homMk C => rw [hom_homMk, hom_homMk, hC]
  | add f g hf hg => rw [hom_add, hom_add, hf, hg]
  | neg f hf => exact (φ.map_neg f).trans ((congrArg Neg.neg hf).trans (ψ.map_neg f).symm)

/-- **The entries of an exchange** between states that agree outside the small disk. -/
theorem entries_eq_smul_hom (f : L.Entries L') : E.entries f a a' = E.sign a a' •
    (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) * ∑ j, cubeHeight (w j)) •
      E.hom h h' (f β β') := by
  have key : ∀ (b : ∀ i, (withActive L E.context.piece i).State)
      (b' : ∀ i, (withActive L' E.context.piece i).State)
      (hb : ∀ x, a (E.before.cross x) = b x.1 x.2) (hb' : ∀ x, a' (E.after.cross x) = b' x.1 x.2),
      b = activeState β w → b' = activeState β' w →
      E.before.entry E.after hb hb' (fun i => OrientedPlanarArcCode.activeEntries f E.context.piece
        (L.numNegative + L'.numNegative) i (b i) (b' i)) =
      (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) * ∑ j, cubeHeight (w j)) •
        E.hom h h' (f β β') := by
    rintro _ _ hb hb' rfl rfl
    let c : Fin (E.context.holes + 1) → ℤ := Fin.cases 1 fun j =>
      (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) * cubeHeight (w j))
    have hc : ∏ i, c i = (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
        ∑ j, cubeHeight (w j)) := by
      rw [Fin.prod_univ_succ, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      exact one_mul _
    rw [← hc]
    refine Eq.trans (congrArg (E.before.entry E.after h h') (funext fun i => ?_))
      (E.before.entry_zsmul E.after h h' c (E.activeHom (f β β') w))
    cases i using Fin.cases with
    | zero => exact (one_smul ℤ _).symm
    | succ j => exact congrArg (_ • ·) (cubeDelta_self _ _)
  exact congrArg (_ • ·) (key _ _ _ _ (funext fun i => funext fun c => h ⟨i, c⟩)
    (funext fun i => funext fun c => h' ⟨i, c⟩))

/-- Entries between states that differ outside the small disk are zero. -/
theorem entries_eq_zero (f : L.Entries L') {a : X.State} {a' : Y.State} (w : E.context.Crossing)
    (hw : a (E.before.cross ⟨w.1.succ, w.2⟩) ≠ a' (E.after.cross ⟨w.1.succ, w.2⟩)) :
    E.entries f a a' = 0 := by
  refine (congrArg (_ • ·) (E.before.entry_eq_zero E.after _ _ _ w.1.succ ?_)).trans (smul_zero _)
  exact (E.context.piece w.1).signedUnit_of_ne _ fun h => hw (congrFun h w.2)

variable {E}

/-- **Exchanges with the same entries.**  Exchanges that agree on the crossings have the same
entries if they make the same morphisms of the entries in the small disk. -/
theorem SameCrossings.entries_eq (hs : E.SameCrossings F) {f : L.Entries L'}
    (hf : ∀ {β : L.State} {β' : L'.State} {w : ∀ j, (E.context.piece j).State}
      {v : ∀ j, (F.context.piece j).State} {a : X.State} {a' : Y.State}
      (h : ∀ x, a (E.before.cross x) = activeState β w x.1 x.2)
      (h' : ∀ x, a' (E.after.cross x) = activeState β' w x.1 x.2)
      (k : ∀ x, a (F.before.cross x) = activeState β v x.1 x.2)
      (k' : ∀ x, a' (F.after.cross x) = activeState β' v x.1 x.2),
      E.hom h h' (f β β') = F.hom k k' (f β β')) : E.entries f = F.entries f := by
  funext a a'
  by_cases hw : ∃ w : E.context.Crossing,
    a (E.before.cross ⟨w.1.succ, w.2⟩) ≠ a' (E.after.cross ⟨w.1.succ, w.2⟩)
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨w', h1, h2⟩ := hs.rest w
    exact (E.entries_eq_zero f w hw).trans (F.entries_eq_zero f w' (h1 ▸ h2 ▸ hw)).symm
  · have hE : ∀ w : E.context.Crossing, a (E.before.cross ⟨w.1.succ, w.2⟩) =
        a' (E.after.cross ⟨w.1.succ, w.2⟩) := fun w => not_not.1 fun h => hw ⟨w, h⟩
    have hF : ∀ w : F.context.Crossing, a (F.before.cross ⟨w.1.succ, w.2⟩) =
        a' (F.after.cross ⟨w.1.succ, w.2⟩) := fun w => by
      obtain ⟨w', h1, h2⟩ := hs.symm.rest w
      rw [h1, h2]
      exact hE w'
    let w : ∀ j, (E.context.piece j).State := fun j c => a (E.before.cross ⟨j.succ, c⟩)
    let v : ∀ j, (F.context.piece j).State := fun j c => a (F.before.cross ⟨j.succ, c⟩)
    let β : L.State := fun c => a (E.before.cross ⟨0, c⟩)
    let β' : L'.State := fun c => a' (E.after.cross ⟨0, c⟩)
    have h : ∀ x, a (E.before.cross x) = activeState β w x.1 x.2 := fun ⟨i, c⟩ => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have h' : ∀ x, a' (E.after.cross x) = activeState β' w x.1 x.2 := fun ⟨i, c⟩ => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (hE ⟨j, c⟩).symm
    have k : ∀ x, a (F.before.cross x) = activeState β v x.1 x.2 := fun ⟨i, c⟩ => by
      cases i using Fin.cases with
      | zero => exact congrArg a (hs.before c).symm
      | succ j => rfl
    have k' : ∀ x, a' (F.after.cross x) = activeState β' v x.1 x.2 := fun ⟨i, c⟩ => by
      cases i using Fin.cases with
      | zero => exact congrArg a' (hs.after c).symm
      | succ j => exact (hF ⟨j, c⟩).symm
    have hh : ∑ j, cubeHeight (w j) = ∑ j, cubeHeight (v j) := by
      have h1 := (E.before.cubeHeight_eq_sum h).symm.trans (F.before.cubeHeight_eq_sum k)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
      exact Nat.add_left_cancel h1
    rw [E.entries_eq_smul_hom h h', F.entries_eq_smul_hom k k', hs.sign_eq hE, hh, hf h h' k k']

end Exchange

end BarNatan
