import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Diagram.Rational
import Canon.Knot.DoubleTwist
import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.MoveCircles

/-!
# Rational tangles and their closures in the two parts of the library

The diagram `Diagram.rationalTangle` of a continued fraction, read as an unoriented code, is
isomorphic to `Canon.UnorientedVirtualTangleDiagram.rationalTangle` of the same list, the crossings
coming in the same order. Closing up commutes with the translation, so the diagrams of two-bridge
links, and with them of double twist knots, are the same in the two parts of the library.

## Main results

* `Diagram.isIso_rationalTangle_toUnoriented`
* `Diagram.isIso_denominatorClosure_toUnoriented`, `Diagram.isIso_numeratorClosure_toUnoriented`
* `Diagram.isIso_denominatorClosure_rationalTangle`: closures of rational tangles.
* `Diagram.isIso_twoBridge_toUnoriented`: two-bridge diagrams.
* `Knot.isIso_doubleTwistDiagram_toUnoriented`: the diagrams `J(k, l)` for all `k` and `l`.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

/-- Renumbering by the identity gives the code itself. -/
theorem renumberEnds_equiv_refl {b : ℕ} (D : UnorientedVirtualTangleDiagram b) :
    D.renumberEnds (Equiv.refl _) = D := by
  obtain ⟨n, k, E, hE, hE'⟩ := D
  simp only [renumberEnds]
  congr 1
  ext1 x
  show Sum.map id id (E (Sum.map id id x)) = E x
  simp

/-- A horizontal band of `n` crossings of one kind. -/
def band (p : Bool) (n : ℕ) : UnorientedVirtualTangleDiagram 4 :=
  (fun T => T.sum (singleCrossing p))^[n] zeroTangle

/-- An integer tangle is a band. -/
theorem integerTangle_eq_band (a : ℤ) : integerTangle a = band (decide (0 < a)) a.natAbs := rfl

/-- A band with one crossing more. -/
theorem band_succ (p : Bool) (n : ℕ) : band p (n + 1) = (band p n).sum (singleCrossing p) :=
  Function.iterate_succ_apply' _ _ _

/-- The two left ends of a crossing are not joined to each other. -/
theorem edge_singleCrossing_zero_ne (p : Bool) : (singleCrossing p).edge (inr 0) ≠ inr 3 :=
  Sum.inl_ne_inr

/-- The two left ends of a band are not the ends of one arc. -/
theorem edge_band_zero_ne (p : Bool) : ∀ n, (band p n).edge (inr 0) ≠ inr 3
  | 0 => by
    show zeroTangle.edge (inr 0) ≠ inr 3
    decide
  | n + 1 => by
    rw [band_succ]
    intro h
    set S := band p n
    set C := singleCrossing p
    obtain ⟨L, M, hL, hM, h₁, h₂, hid⟩ := exists_isLabelling_sum S C
    have hL0 : L (inr 0) = inr 0 := hid (inr 0)
    have h3 : L (S.edge (inr 0)) = inr 3 := by rw [hL, hL0, h]
    have hslot : ∀ z, ∃ y, M (inl z) = inl y := fun z => by
      refine ⟨(Fin.natAdd _ z.1, z.2), ?_⟩
      exact (sumLabel_natAdd L M z.1 z.2).symm.trans (hid _)
    rcases hz : S.edge (inr 0) with y | i
    · rw [hz] at h3
      exact Sum.inl_ne_inr (((sumLabel_castAdd L M y.1 y.2).symm.trans (hid _)).symm.trans h3)
    · have hi : i = 1 ∨ i = 2 := by
        fin_cases i
        exacts [absurd hz (S.edge_ne _), Or.inl rfl, Or.inr rfl,
          absurd hz (edge_band_zero_ne p n)]
      rw [hz] at h3
      rcases hi with rfl | rfl
      · obtain ⟨y, hy⟩ := hslot ((0 : Fin 1), 0 - if p then 1 else 0)
        exact Sum.inl_ne_inr (hy.symm.trans ((hM (inr 0)).trans (h₁.2.symm.trans h3)))
      · obtain ⟨y, hy⟩ := hslot ((0 : Fin 1), 3 - if p then 1 else 0)
        exact Sum.inl_ne_inr (hy.symm.trans ((hM (inr 3)).trans (h₂.2.symm.trans h3)))

/-- A sequence of codes that grows by one crossing on the right at each step is made of sums with
bands. -/
theorem isIso_sum_band {W : ℕ → UnorientedVirtualTangleDiagram 4} {p : Bool}
    (hW : ∀ n, ((W n).sum (singleCrossing p)).IsIso (W (n + 1)))
    {U : UnorientedVirtualTangleDiagram 4} (hU : U.IsIso (W 0)) :
    ∀ n, (U.sum (band p n)).IsIso (W n)
  | 0 => (isIso_sum_zeroTangle U).trans hU
  | n + 1 => by
    rw [band_succ]
    exact (isIso_sum_sum (edge_band_zero_ne p n) (edge_singleCrossing_zero_ne p)
      (band_succ p n ▸ edge_band_zero_ne p (n + 1))).trans
        (((isIso_sum_band hW hU n).sum_left (edge_singleCrossing_zero_ne p)).trans (hW n))

end Canon.UnorientedVirtualTangleDiagram

namespace Diagram

open Sum Canon.UnorientedVirtualTangleDiagram
open TangleB.PD (boundaryEquiv)

/-- Adding a crossing to a code is the sum with a single crossing, in the numbering of the ends
in which the crossing is put on the right. -/
theorem isIso_sum_singleCrossing_addCrossing (T : TangleB.PD 2 2) (κ : ZMod 4 → ZMod 4)
    (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i) (b₁ b₂ : Fin 2 ⊕ Fin 2) (i₁ i₂ : ZMod 4)
    (pos : Bool) (hP) (p rb : Bool) (τ : Fin 4 ≃ Fin 4) (k : ZMod 4)
    (hτ₁ : boundaryEquiv 2 2 b₁ = τ 2) (hτ₂ : boundaryEquiv 2 2 b₂ = τ 1)
    (hi₁ : i₁ = 2 + k) (hi₂ : i₂ = 1 + k) (hκ₁ : κ i₁ = 3 + k) (hκ₂ : κ i₂ = k)
    (hp : ((if p then 1 else 0) + k : ZMod 4) =
      (if pos then 0 else 1) + if rb then 2 else 0) :
    ((T.toUnoriented.renumberEnds τ.symm).sum (singleCrossing p)).IsIso
      ((addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).toUnoriented.renumberEnds τ.symm) := by
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  have hb : b₁ ≠ b₂ := fun h => by
    rw [h, hτ₂] at hτ₁
    exact absurd (τ.injective hτ₁) (by decide)
  have hi : i₁ ≠ i₂ := fun h => absurd (add_right_cancel (hi₁.symm.trans (h.trans hi₂))) (by decide)
  have hκi : κ i₁ ≠ i₂ := fun h =>
    absurd (add_right_cancel (hκ₁.symm.trans (h.trans hi₂))) (by decide)
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  have hsymm : ∀ i, (boundaryEquiv 2 2).symm (τ i) = b₁ → i = 2 := fun i h =>
    τ.injective (((boundaryEquiv 2 2).symm_apply_eq.1 h).trans hτ₁)
  have hsymm' : ∀ i, (boundaryEquiv 2 2).symm (τ i) = b₂ → i = 1 := fun i h =>
    τ.injective (((boundaryEquiv 2 2).symm_apply_eq.1 h).trans hτ₂)
  have hb₁ : (boundaryEquiv 2 2).symm (τ 2) = b₁ := (boundaryEquiv 2 2).symm_apply_eq.2 hτ₁.symm
  have hb₂ : (boundaryEquiv 2 2).symm (τ 1) = b₂ := (boundaryEquiv 2 2).symm_apply_eq.2 hτ₂.symm
  have hmap : ∀ {n : ℕ} (z : (Fin n × Fin 4) ⊕ Fin 4),
      Sum.map id τ (Sum.map id τ.symm z) = z := by
    rintro n (y | i) <;> simp
  let δ : ZMod 4 := (if p then 1 else 0) + k
  let ψ : (D.toUnoriented.renumberEnds τ.symm).Place → D.Dart := fun z =>
    D.placeMap (Sum.map id τ z)
  let L : (T.toUnoriented.renumberEnds τ.symm).Place → D.Dart := fun z =>
    K (T.placeMap (Sum.map id τ z))
  let M : (singleCrossing p).Place → D.Dart :=
    Sum.elim (fun y => inl (Fin.last T.numCrossings, (id y.2 : ZMod 4) + δ))
      fun i => D.edge (inl (Fin.last T.numCrossings, (id i : ZMod 4) + k))
  have hψ : Function.Injective ψ :=
    D.placeMap.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, τ.injective⟩)
  have hψE : ∀ z, ψ ((D.toUnoriented.renumberEnds τ.symm).edge z) = D.edge (ψ z) := fun z => by
    show D.placeMap (Sum.map id τ (Sum.map id τ.symm (D.toUnoriented.edge (Sum.map id τ z)))) = _
    exact (congrArg D.placeMap (hmap _)).trans (D.placeMap_edge_toUnoriented _)
  have hL : (T.toUnoriented.renumberEnds τ.symm).IsLabelling D.edge L := fun z => by
    show K (T.placeMap (Sum.map id τ (Sum.map id τ.symm (T.toUnoriented.edge (Sum.map id τ z))))) = _
    exact ((congrArg (fun w => K (T.placeMap w)) (hmap _)).trans
      (congrArg K (T.placeMap_edge_toUnoriented _))).trans (hK _).symm
  have hM : (singleCrossing p).IsLabelling D.edge M := by
    rintro (⟨c, s⟩ | i)
    · show D.edge (inl (_, (id (s + if p then 1 else 0 : Fin 4) : ZMod 4) + k)) =
        D.edge (inl (_, (id s : ZMod 4) + δ))
      refine congrArg (fun t => D.edge (inl (_, t))) ?_
      have key : ∀ (q : Bool) (t : Fin 4) (j : ZMod 4),
          (id (t + if q then 1 else 0 : Fin 4) : ZMod 4) + j =
            (id t : ZMod 4) + ((if q then 1 else 0) + j) := by decide
      exact key p s k
    · show inl (_, (id (i - if p then 1 else 0 : Fin 4) : ZMod 4) + δ) =
        D.edge (D.edge (inl (_, (id i : ZMod 4) + k)))
      rw [D.edge_edge]
      refine congrArg (fun t => (inl (_, t) : D.Dart)) ?_
      have key : ∀ (q : Bool) (t : Fin 4) (j : ZMod 4),
          (id (t - if q then 1 else 0 : Fin 4) : ZMod 4) + ((if q then 1 else 0) + j) =
            (id t : ZMod 4) + j := by decide
      exact key p i k
  have hL₁ : L (inr 1) = inl (Fin.last T.numCrossings, k) := by
    show K (inr ((boundaryEquiv 2 2).symm (τ 1))) = _
    rw [hb₂, hKb₂, hκ₂]
  have hL₂ : L (inr 2) = inl (Fin.last T.numCrossings, 3 + k) := by
    show K (inr ((boundaryEquiv 2 2).symm (τ 2))) = _
    rw [hb₁, hKb₁, hκ₁]
  have hmeet₁ : LabelsMeet D.edge (L (inr 1)) (M (inr 0)) := by
    rw [hL₁]
    have h0 : (id (0 : Fin 4) : ZMod 4) + k = k := zero_add k
    show LabelsMeet D.edge _ (D.edge (inl (Fin.last T.numCrossings, (id (0 : Fin 4) : ZMod 4) + k)))
    rw [h0]
    exact ⟨rfl, (D.edge_edge _).symm⟩
  have hmeet₂ : LabelsMeet D.edge (L (inr 2)) (M (inr 3)) := by
    rw [hL₂]
    show LabelsMeet D.edge _ (D.edge (inl (Fin.last T.numCrossings, 3 + k)))
    exact ⟨rfl, (D.edge_edge _).symm⟩
  have hout : ∀ i, i ≠ 1 → i ≠ 2 → L (inr i) = inr ((boundaryEquiv 2 2).symm (τ i)) :=
    fun i h1 h2 => hKend _ (fun h => h2 (hsymm i h)) fun h => h1 (hsymm' i h)
  refine isIso_sum_of_isLabelling hψ hψE hL hM hmeet₁ hmeet₂
    (numFreeCircles_sum (edge_singleCrossing_zero_ne p)) (Equiv.refl _)
    (Fin.addCases (motive := fun _ => Bool) (fun _ => false) fun _ => rb) ?_
  rintro (⟨c, s⟩ | i)
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) c
    · refine ((sumLabel_castAdd L M a s).trans (hKslot a _)).trans ?_
      refine congrArg inl (Prod.ext rfl ?_)
      have hsh : D.slotShift (Fin.castSucc a) = T.slotShift a := by
        show (if (if h : (Fin.castSucc a).val < T.numCrossings then
          T.oddOver ⟨(Fin.castSucc a).val, h⟩ else pos) then (0 : ZMod 4) else 1) = _
        rw [dif_pos (show (Fin.castSucc a).val < T.numCrossings from a.isLt)]
        rfl
      show (id s : ZMod 4) + T.slotShift a = (id (s + if (Fin.addCases (motive := fun _ => Bool)
        (fun _ => false) (fun _ => rb) (Fin.castAdd 1 a)) then 2 else 0 : Fin 4) : ZMod 4) +
          D.slotShift (Fin.castSucc a)
      rw [Fin.addCases_left, hsh]
      have key : ∀ (t : Fin 4) (j : ZMod 4),
          (id t : ZMod 4) + j = (id (t + if false then 2 else 0 : Fin 4) : ZMod 4) + j := by decide
      exact key s _
    · obtain rfl : a = (⟨0, Nat.one_pos⟩ : Fin 1) := Fin.ext (Nat.lt_one_iff.1 a.isLt)
      refine (sumLabel_natAdd L M _ s).trans ?_
      refine congrArg inl (Prod.ext rfl ?_)
      have hsh : D.slotShift (Fin.last T.numCrossings) = if pos then 0 else 1 := by
        show (if (if h : (Fin.last T.numCrossings).val < T.numCrossings then
          T.oddOver ⟨(Fin.last T.numCrossings).val, h⟩ else pos) then (0 : ZMod 4) else 1) = _
        rw [dif_neg (fun h : (Fin.last T.numCrossings).val < T.numCrossings => lt_irrefl _ h)]
      show (id s : ZMod 4) + δ = (id (s + if (Fin.addCases (motive := fun _ => Bool)
        (fun _ => false) (fun _ => rb) (Fin.natAdd T.numCrossings (⟨0, Nat.one_pos⟩ : Fin 1))) then 2 else 0
          : Fin 4) : ZMod 4) + D.slotShift (Fin.last T.numCrossings)
      rw [Fin.addCases_right, hsh, show δ = _ from hp]
      have key : ∀ (q q' : Bool) (t : Fin 4), (id t : ZMod 4) +
          ((if q then 0 else 1) + if q' then 2 else 0) =
            (id (t + if q' then 2 else 0 : Fin 4) : ZMod 4) + if q then 0 else 1 := by decide
      exact key pos rb s
  · fin_cases i
    · exact hout 0 (by decide) (by decide)
    · show D.edge (inl (_, (1 : ZMod 4) + k)) = inr ((boundaryEquiv 2 2).symm (τ 1))
      rw [hb₂, ← hi₂]
      exact hD₂
    · show D.edge (inl (_, (2 : ZMod 4) + k)) = inr ((boundaryEquiv 2 2).symm (τ 2))
      rw [hb₁, ← hi₁]
      exact hD₁
    · exact hout 3 (by decide) (by decide)

/-- A crossing added on the right is the sum with a crossing of the same slope. -/
theorem isIso_sum_singleCrossing_hTwist (T : TangleB.PD 2 2) (pos : Bool) :
    ((T.toUnoriented.renumberEnds (Equiv.refl _)).sum (singleCrossing pos)).IsIso
      ((hTwist pos T).toUnoriented.renumberEnds (Equiv.refl _)) := by
  have h := isIso_sum_singleCrossing_addCrossing T (fun i => 3 - i) (by decide) (by decide)
    endNE endSE 3 2 pos (isPlanar_detach_detach_extendEdge_right T.edge_edge T.edge_ne T.planar)
    pos pos (Equiv.refl _) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by cases pos <;> decide)
  rw [Equiv.refl_symm] at h
  exact h

/-- A crossing added on top is, after a quarter turn back, the sum with a crossing of the opposite
slope. -/
theorem isIso_sum_singleCrossing_vTwist (T : TangleB.PD 2 2) (pos : Bool) :
    ((quarterTurnBack T.toUnoriented).sum (singleCrossing !pos)).IsIso
      (quarterTurnBack (vTwist pos T).toUnoriented) := by
  have e : (Equiv.addRight (-1 : Fin 4)) = (Equiv.addRight (1 : Fin 4)).symm :=
    Equiv.ext (by decide)
  have h := isIso_sum_singleCrossing_addCrossing T (fun i => 1 - i) (by decide) (by decide)
    endNW endNE 0 3 pos (isPlanar_detach_detach_extendEdge_top T.edge_edge T.edge_ne T.planar)
    (!pos) true (Equiv.addRight 1) 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by cases pos <;> decide)
  rw [← e] at h
  exact h

/-- The diagram of a rational tangle is that of the other part of the library, whether its first band is
horizontal or vertical. -/
theorem isIso_rationalTangleAux_toUnoriented : ∀ (h : Bool) (l : List ℤ),
    (rationalTangleAux h l).IsIso (rationalAux h l).toUnoriented
  | true, [] => ⟨rfl, Equiv.refl _, fun _ => false, by decide⟩
  | false, [] => ⟨rfl, Equiv.refl _, fun _ => false, by decide⟩
  | true, a :: l => by
    have key := isIso_sum_band
      (W := fun n => ((hTwist (decide (0 < a)))^[n] (rationalAux false l)).toUnoriented.renumberEnds
        (Equiv.refl _))
      (fun n => by
        show Canon.UnorientedVirtualTangleDiagram.IsIso _ _
        rw [Function.iterate_succ_apply']
        exact isIso_sum_singleCrossing_hTwist _ _)
      ((isIso_rationalTangleAux_toUnoriented false l).trans (isIso_renumberEnds_refl _).symm)
      a.natAbs
    rw [rationalAux, rationalTangleAux, integerTangle_eq_band]
    exact key.trans (isIso_renumberEnds_refl
      ((hTwist (decide (0 < a)))^[a.natAbs] (rationalAux false l)).toUnoriented)
  | false, a :: l => by
    have key := isIso_sum_band (p := !decide (0 < a))
      (W := fun n => quarterTurnBack
        ((vTwist (decide (0 < a)))^[n] (rationalAux true l)).toUnoriented)
      (fun n => by
        show Canon.UnorientedVirtualTangleDiagram.IsIso _ _
        rw [Function.iterate_succ_apply']
        exact isIso_sum_singleCrossing_vTwist _ _)
      (U := (rationalTangleAux true l).quarterTurnBack)
      ((isIso_rationalTangleAux_toUnoriented true l).renumberEnds _) a.natAbs
    have hband : integerTangle (-a) = band (!decide (0 < a)) a.natAbs := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp [integerTangle_eq_band, band]
      · rw [integerTangle_eq_band, Int.natAbs_neg,
          show decide (0 < -a) = !decide (0 < a) by
            rw [← decide_not]
            exact decide_eq_decide.2 (by omega)]
    rw [rationalAux, rationalTangleAux, hband]
    exact (key.renumberEnds (Equiv.addRight 1)).trans (isIso_quarterTurn_quarterTurnBack
      ((vTwist (decide (0 < a)))^[a.natAbs] (rationalAux true l)).toUnoriented)

/-- The diagram of a rational tangle is that of the other part of the library. -/
theorem isIso_rationalTangle_toUnoriented (l : List ℤ) :
    (Canon.UnorientedVirtualTangleDiagram.rationalTangle l).IsIso
      (rationalTangle l).toUnoriented :=
  isIso_rationalTangleAux_toUnoriented true l

/-- A renumbering of the crossings and half turns of the slots that carry the code of a tangle to
its translation do the same for the closures. The hypothesis says which ends the numbering `σ`
puts at the two joins, the one made first being named first. -/
theorem edge_joinLastEnds_closeUp {T : TangleB.PD 2 2}
    {U : Canon.UnorientedVirtualTangleDiagram 4} (e : Fin U.numCrossings ≃ Fin T.numCrossings)
    (r : Fin U.numCrossings → Bool) (hfree : U.numFreeCircles = T.loops)
    (hedge : ∀ x, placeEquiv e r (U.edge x) =
      T.toUnoriented.edge (placeEquiv (D' := T.toUnoriented) e r x))
    (e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2) (hnd : [e₁, e₁', e₂, e₂'].Nodup) (hadj)
    (σ : Fin 4 ≃ Fin 4)
    (hσ : let q := fun i => (boundaryEquiv 2 2).symm (σ.symm i)
      (q 2 = e₁' ∧ q 3 = e₁ ∧ q 0 = e₂ ∧ q 1 = e₂') ∨
      (q 2 = e₂' ∧ q 3 = e₂ ∧ q 0 = e₁' ∧ q 1 = e₁)) :
    let C := (((U.renumberEnds σ).joinLastEnds (b := 2)).joinLastEnds (b := 0)).toUnorientedDiagram
    let C' := (closeUp T e₁ e₁' e₂ e₂' hnd hadj).toUnoriented
    C.numFreeCircles = C'.numFreeCircles ∧
      ∀ x : Fin U.numCrossings × Fin 4,
        (fun x : Fin U.numCrossings × Fin 4 => (e x.1, x.2 + if r x.1 then 2 else 0)) (C.edge x) =
          C'.edge (e x.1, x.2 + if r x.1 then 2 else 0) := by
  have hne : e₁ ≠ e₁' ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₂' ∧ e₁' ≠ e₂ ∧ e₁' ≠ e₂' ∧ e₂ ≠ e₂' := by
    simp [List.nodup_cons] at hnd
    tauto
  obtain ⟨n₁₁, n₁₂, n₁₂', n₁'₂, n₁'₂', n₂₂⟩ := hne
  have hinr : ∀ {u v : Fin 2 ⊕ Fin 2}, u ≠ v → (inr u : T.Dart) ≠ inr v :=
    fun h hh => h (Sum.inr_injective hh)
  set P := U.renumberEnds σ
  set J := P.joinLastEnds (b := 2)
  set D := closeUp T e₁ e₁' e₂ e₂' hnd hadj
  set d₁ := detach T.edge (inr e₁) (inr e₁')
  set E := detach d₁ (inr e₂) (inr e₂')
  have hd₁ : ∀ x, d₁ (d₁ x) = x := detach_detach T.edge_edge _ _
  have hd₁' : ∀ x, d₁ x ≠ x := detach_ne T.edge_ne _ _
  have hE : ∀ x, E (E x) = x := detach_detach hd₁ _ _
  let K : T.Dart → T.Dart := fun x =>
    threadPair d₁ (inr e₂) (inr e₂') (threadPair T.edge (inr e₁) (inr e₁') x)
  have hK : ∀ x, E (K x) = K (T.edge x) := fun x =>
    (detach_threadPair hd₁ hd₁' (hinr n₂₂) _).trans
      (congrArg _ (detach_threadPair T.edge_edge T.edge_ne (hinr n₁₁) _))
  have hKinl : ∀ x, K (inl x) = inl x := fun x => by
    show threadPair _ _ _ (threadPair _ _ _ _) = _
    rw [threadPair_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
      threadPair_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
  have hK₁ : E (K (inr e₁)) = K (inr e₁') :=
    (detach_threadPair hd₁ hd₁' (hinr n₂₂) _).trans
      (congrArg _ (detach_threadPair_pair T.edge_edge T.edge_ne (hinr n₁₁)))
  have hK₂ : E (K (inr e₂)) = K (inr e₂') := by
    show E (threadPair _ _ _ (threadPair _ _ _ _)) = threadPair _ _ _ (threadPair _ _ _ _)
    rw [threadPair_of_ne (x := inr e₂) (hinr n₁₂.symm) (hinr n₁'₂.symm),
      threadPair_of_ne (x := inr e₂') (hinr n₁₂'.symm) (hinr n₁'₂'.symm)]
    exact detach_threadPair_pair hd₁ hd₁' (hinr n₂₂)
  have meet : ∀ {u v}, E u = v → LabelsMeet E v u := fun h => ⟨by rw [← h, hE], h.symm⟩
  let q : Fin 4 → Fin 2 ⊕ Fin 2 := fun i => (boundaryEquiv 2 2).symm (σ.symm i)
  let f : P.Place → T.Dart := fun z =>
    T.placeMap (placeEquiv (D' := T.toUnoriented) e r (Sum.map id σ.symm z))
  have hf : ∀ z, f (P.edge z) = T.edge (f z) := fun z => by
    show T.placeMap (placeEquiv (D' := T.toUnoriented) e r (Sum.map id σ.symm
      (Sum.map id σ (U.edge (Sum.map id σ.symm z))))) = _
    rw [show Sum.map id σ.symm (Sum.map id σ (U.edge (Sum.map id σ.symm z))) =
      U.edge (Sum.map id σ.symm z) by rcases U.edge (Sum.map id σ.symm z) with y | i <;> simp,
      hedge]
    exact T.placeMap_edge_toUnoriented _
  have hfinj : Function.Injective f :=
    T.placeMap.injective.comp ((placeEquiv (D' := T.toUnoriented) e r).injective.comp
      (Sum.map_injective.2 ⟨Function.injective_id, σ.symm.injective⟩))
  have hfend : ∀ i, f (inr i) = inr (q i) := fun i => rfl
  have hlab : P.IsLabelling E fun z => K (f z) := fun z => by
    show K (f (P.edge z)) = _
    rw [hf, hK]
  have hm : LabelsMeet E (K (f (inr 2))) (K (f (inr 3))) ∧
      LabelsMeet E (K (f (inr 0))) (K (f (inr 1))) := by
    rw [hfend, hfend, hfend, hfend]
    rcases hσ with ⟨h2, h3, h0, h1⟩ | ⟨h2, h3, h0, h1⟩ <;>
      change q 2 = _ at h2 <;> change q 3 = _ at h3 <;>
      change q 0 = _ at h0 <;> change q 1 = _ at h1 <;> rw [h2, h3, h0, h1]
    · exact ⟨meet hK₁, ⟨hK₂.symm, by rw [← hK₂, hE]⟩⟩
    · exact ⟨meet hK₂, meet hK₁⟩
  have hlab₁ := hlab.joinLastEnds (b := 2) hm.1
  have hlab₂ := hlab₁.joinLastEnds (b := 0) hm.2
  refine ⟨?_, fun x => ?_⟩
  · -- free circles
    have hJ : (J.edge (inr 0) = inr 1) ↔
        detach T.edge (inr (q 2)) (inr (q 3)) (inr (q 0)) = inr (q 1) := by
      have h := keepEnds_edge_joinLastEnds_eq_detach P (b := 2) (inr 0)
      have hc := detach_map (e := T.edge) hfinj (fun l => (hf l).symm) (inr 2) (inr 3) (inr 0)
      constructor
      · intro hh
        exact (hc.trans (congrArg f (h.symm.trans (congrArg (keepEnds _) hh))))
      · intro hh
        have h' : detach P.edge (inr 2) (inr 3) (inr 0) = inr 1 := hfinj (hc.symm.trans hh)
        exact (dropEnds_keepEnds (inr 1) (J.edge (inr 0))).symm.trans
          ((congrArg (dropEnds (inr 1)) (h.trans h')).trans rfl)
    have hP23 : (P.edge (inr 2) = inr 3) ↔ T.edge (inr (q 2)) = inr (q 3) :=
      ⟨fun hh => ((hf _).symm.trans (congrArg f hh)),
        fun hh => hfinj ((hf _).trans hh)⟩
    show U.numFreeCircles + (if P.edge (inr 2) = inr 3 then 1 else 0) +
        (if J.edge (inr 0) = inr 1 then 1 else 0) =
      T.loops + (if T.edge (inr e₁) = inr e₁' then 1 else 0) +
        (if d₁ (inr e₂) = inr e₂' then 1 else 0)
    rw [hfree, if_congr hP23 rfl rfl, if_congr hJ rfl rfl, Nat.add_assoc, Nat.add_assoc]
    refine congrArg (T.loops + ·) ?_
    have inv : ∀ {g : T.Dart → T.Dart}, (∀ x, g (g x) = x) → ∀ u v, g u = v ↔ g v = u :=
      fun hg u v => ⟨fun hh => by rw [← hh, hg], fun hh => by rw [← hh, hg]⟩
    rcases hσ with ⟨h2, h3, h0, h1⟩ | ⟨h2, h3, h0, h1⟩ <;>
      change q 2 = _ at h2 <;> change q 3 = _ at h3 <;>
      change q 0 = _ at h0 <;> change q 1 = _ at h1 <;> rw [h2, h3, h0, h1]
    · rw [← detach_comm T.edge_edge T.edge_ne (hinr n₁₁)]
      exact congrArg₂ (· + ·) (if_congr (inv T.edge_edge _ _) rfl rfl) rfl
    · rw [ite_add_ite_detach T.edge_edge T.edge_ne (hinr n₂₂.symm) (hinr n₁₁.symm)
        (hinr n₁'₂'.symm) (hinr n₁₂'.symm) (hinr n₁'₂.symm) (hinr n₁₂.symm),
        ← detach_comm T.edge_edge T.edge_ne (hinr n₁₁)]
      exact congrArg₂ (· + ·) (if_congr (inv T.edge_edge _ _) rfl rfl)
        (if_congr (inv hd₁ _ _) rfl rfl)
  · -- edges
    let C := J.joinLastEnds (b := 0)
    have hval : ∀ y : Fin C.numCrossings × Fin 4, K (f (keepEnds (b := 2) _
        (keepEnds (b := 0) _ (inl y)))) = inl (D.slotMap (e y.1,
          (id (y.2 + if r y.1 then 2 else 0 : Fin 4) : ZMod 4))) := by
      intro y
      show K (inl (e y.1, (id (y.2 + if r y.1 then 2 else 0 : Fin 4) : ZMod 4) +
        T.slotShift (e y.1))) = _
      rw [hKinl]
      refine congrArg inl (Prod.ext rfl
        (congrArg ((id (y.2 + if r y.1 then 2 else 0 : Fin 4) : ZMod 4) + ·) ?_))
      show (if T.oddOver (e y.1) then 0 else 1) =
        if PD.overOfOdd T.oddOver (e y.1, 1) then (0 : ZMod 4) else 1
      cases h : T.oddOver (e y.1) <;> simp [PD.overOfOdd, h]
    have hCx : C.edge (inl x) = inl (C.toUnorientedDiagram.edge x) := by
      rcases hy : C.edge (inl x) with y | i
      · show inl y = inl (Equiv.sumEmpty _ _ (C.edge (inl x)))
        rw [hy]
        rfl
      · exact i.elim0
    have h := ((hval _).symm.trans ((congrArg (fun w => K (f (keepEnds (b := 2) _
      (keepEnds (b := 0) _ w)))) hCx.symm).trans (hlab₂ (inl x)))).trans (congrArg E (hval x))
    refine D.slotMap.injective (Sum.inl_injective (h.trans ?_))
    refine ((detach_detach_inl T hnd _).trans (congrArg inl ?_))
    exact (D.slotMap_edge_toUnoriented _).symm


/-- Closing up commutes with the translation. The hypothesis says which ends the numbering `σ`
puts at the two joins, the one made first being named first. -/
theorem isIso_joinLastEnds_closeUp {T : TangleB.PD 2 2}
    {U : Canon.UnorientedVirtualTangleDiagram 4} (hU : U.IsIso T.toUnoriented)
    (e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2) (hnd : [e₁, e₁', e₂, e₂'].Nodup) (hadj)
    (σ : Fin 4 ≃ Fin 4)
    (hσ : let q := fun i => (boundaryEquiv 2 2).symm (σ.symm i)
      (q 2 = e₁' ∧ q 3 = e₁ ∧ q 0 = e₂ ∧ q 1 = e₂') ∨
      (q 2 = e₂' ∧ q 3 = e₂ ∧ q 0 = e₁' ∧ q 1 = e₁)) :
    (((U.renumberEnds σ).joinLastEnds (b := 2)).joinLastEnds (b := 0)).toUnorientedDiagram.IsIso
      (closeUp T e₁ e₁' e₂ e₂' hnd hadj).toUnoriented := by
  obtain ⟨hfree, e, r, hedge⟩ := Canon.UnorientedVirtualTangleDiagram.isIso_iff.1 hU
  obtain ⟨h, h'⟩ := edge_joinLastEnds_closeUp e r hfree hedge e₁ e₁' e₂ e₂' hnd hadj σ hσ
  exact ⟨h, e, r, h'⟩

/-- The denominator closure commutes with the translation. -/
theorem isIso_denominatorClosure_toUnoriented {T : TangleB.PD 2 2}
    {U : Canon.UnorientedVirtualTangleDiagram 4} (hU : U.IsIso T.toUnoriented) :
    (denominatorClosure U).IsIso (denominator T).toUnoriented :=
  isIso_joinLastEnds_closeUp hU endNW endSW endNE endSE (by decide) (by decide) _
    (Or.inr ⟨by decide, by decide, by decide, by decide⟩)

/-- The numerator closure commutes with the translation. -/
theorem isIso_numeratorClosure_toUnoriented {T : TangleB.PD 2 2}
    {U : Canon.UnorientedVirtualTangleDiagram 4} (hU : U.IsIso T.toUnoriented) :
    (numeratorClosure U).IsIso (numerator T).toUnoriented :=
  by
  have h := isIso_joinLastEnds_closeUp hU endNW endNE endSW endSE (by decide) (by decide)
    (Equiv.refl _) (Or.inl ⟨by decide, by decide, by decide, by decide⟩)
  rw [Canon.UnorientedVirtualTangleDiagram.renumberEnds_equiv_refl] at h
  exact h

/-- The denominator closure of a rational tangle is that of the other part of the library. -/
theorem isIso_denominatorClosure_rationalTangle (l : List ℤ) :
    (denominatorClosure (Canon.UnorientedVirtualTangleDiagram.rationalTangle l)).IsIso
      (denominator (rationalTangle l)).toUnoriented :=
  isIso_denominatorClosure_toUnoriented (isIso_rationalTangle_toUnoriented l)

/-- The diagram of a two-bridge link is the denominator closure of the other part of the library. -/
theorem isIso_twoBridge_toUnoriented (a : List ℤ) :
    (twoBridge a).toUnoriented.IsIso
      (denominatorClosure (Canon.UnorientedVirtualTangleDiagram.rationalTangle (0 :: a))) :=
  (isIso_denominatorClosure_rationalTangle (0 :: a)).symm

end Diagram

namespace Knot

/-- The diagram of the double twist link `J(k, l)` is that of the other part of the library. -/
theorem isIso_doubleTwistDiagram_toUnoriented (k l : ℤ) :
    (doubleTwistDiagram k l).toUnoriented.IsIso (Canon.doubleTwistDiagram k l) :=
  Diagram.isIso_twoBridge_toUnoriented [k, -l]

/-- The diagram of the twist knot `K_p` is the double twist diagram `J(2, 2p)` of the other
part of the library. -/
theorem isIso_twistKnotDiagram_toUnoriented (p : ℤ) :
    (twistKnotDiagram p).toUnoriented.IsIso (Canon.doubleTwistDiagram 2 (2 * p)) :=
  isIso_doubleTwistDiagram_toUnoriented 2 (2 * p)

end Knot
