import Canon.Bridge.Proofs.Diagram.FlypeTangle
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Code
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Tangle.PlanarDiagram
import Canon.Lemmas.Diagram.DetachThread

/-!
# Tangle codes in the two parts of the library, and sums of tangle codes up to isomorphism

A code `TangleB.PD a b` of a plane tangle diagram is read as a code
`Canon.UnorientedVirtualTangleDiagram (a + b)`: the over strands go to the odd slots and the end
points are numbered round the boundary of the strip.

For the operations of the other part of the library on codes with four ends the file proves that sums respect
isomorphism in the left summand, are associative and have the horizontal arcs as a right unit. The
proofs go through labellings: both summands map into the sum, and the two maps carry edges to
edges.

## Main results

* `TangleB.PD.toUnoriented`: the reading of a code.
* `Canon.UnorientedVirtualTangleDiagram.isIso_sum_of_isLabelling`: labellings of two summands that
  meet at the joins give an isomorphism from their sum.
* `Canon.UnorientedVirtualTangleDiagram.IsIso.sum_left`,
  `Canon.UnorientedVirtualTangleDiagram.isIso_sum_sum`,
  `Canon.UnorientedVirtualTangleDiagram.isIso_sum_zeroTangle`
-/

namespace TangleB.PD

variable {a b : ℕ}

/-- The turn of the labels at a crossing that puts the over strand on the odd slots. -/
def slotShift (T : PD a b) (c : T.Crossing) : ZMod 4 := if T.oddOver c then 0 else 1

/-- The darts of a tangle code, named by slots with the over strand on the odd ones and by the
places of the end points round the boundary. -/
def placeMap (T : PD a b) :
    (Fin T.numCrossings × Fin 4) ⊕ Fin (a + b) ≃ T.Dart :=
  Equiv.sumCongr
    ({ toFun := fun x => (x.1, x.2 + T.slotShift x.1)
       invFun := fun d => (d.1, d.2 - T.slotShift d.1)
       left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
       right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _) } :
      Fin T.numCrossings × ZMod 4 ≃ Fin T.numCrossings × ZMod 4)
    (boundaryEquiv a b).symm

/-- A code of a plane tangle diagram, with the over strands on the odd slots and the end points
numbered round the boundary of the strip. -/
def toUnoriented (T : PD a b) : Canon.UnorientedVirtualTangleDiagram (a + b) where
  numCrossings := T.numCrossings
  numFreeCircles := T.loops
  edge := T.placeMap.trans (T.edgePerm.trans T.placeMap.symm)
  edge_edge x := by
    show T.placeMap.symm (T.edge (T.placeMap (T.placeMap.symm (T.edge (T.placeMap x))))) = x
    exact (congrArg T.placeMap.symm ((congrArg T.edge (T.placeMap.apply_symm_apply _)).trans
      (T.edge_edge _))).trans (T.placeMap.symm_apply_apply x)
  edge_ne x h := T.edge_ne (T.placeMap x) ((Equiv.symm_apply_eq T.placeMap).1 h)

/-- The names of the darts carry the arcs to the edges. -/
theorem placeMap_edge_toUnoriented (T : PD a b)
    (x : (Fin T.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    T.placeMap (T.toUnoriented.edge x) = T.edge (T.placeMap x) :=
  T.placeMap.apply_symm_apply _

end TangleB.PD

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b b' b'' : ℕ} {α : Type*} {E : α → α}

/-! ### Renumbered ends -/

/-- Isomorphic codes stay isomorphic when their ends are renumbered. -/
theorem IsIso.renumberEnds {D D' : UnorientedVirtualTangleDiagram b} (h : D.IsIso D')
    (σ : Fin b ≃ Fin b') : (D.renumberEnds σ).IsIso (D'.renumberEnds σ) := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  refine isIso_iff.2 ⟨hfree, e, r, ?_⟩
  have hout : ∀ z, placeEquiv (D := D.renumberEnds σ) (D' := D'.renumberEnds σ) e r (Sum.map id σ z)
      = Sum.map id σ (placeEquiv (D' := D') e r z) := by
    rintro (y | i) <;> rfl
  intro x
  show placeEquiv (D := D.renumberEnds σ) (D' := D'.renumberEnds σ) e r
      (Sum.map id σ (D.edge (Sum.map id σ.symm x))) =
    Sum.map id σ (D'.edge (Sum.map id σ.symm (placeEquiv (D := D.renumberEnds σ) (D' := D'.renumberEnds σ) e r x)))
  refine (hout _).trans ((congrArg (Sum.map id σ) (hedge _)).trans ?_)
  rcases x with y | i <;> rfl

/-- Renumbering the ends twice is renumbering them once. -/
theorem isIso_renumberEnds_renumberEnds (D : UnorientedVirtualTangleDiagram b)
    (σ : Fin b ≃ Fin b') (τ : Fin b' ≃ Fin b'') :
    ((D.renumberEnds σ).renumberEnds τ).IsIso (D.renumberEnds (σ.trans τ)) := by
  refine isIso_iff.2 ⟨rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
  have hid : ∀ z, placeEquiv (D := (D.renumberEnds σ).renumberEnds τ)
      (D' := D.renumberEnds (σ.trans τ)) (Equiv.refl _) (fun _ => false) z = z := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg inl (Prod.ext rfl (add_zero s))
    · rfl
  rw [hid, hid]
  show Sum.map id τ (Sum.map id σ (D.edge (Sum.map id σ.symm (Sum.map id τ.symm x)))) =
    Sum.map id (σ.trans τ) (D.edge (Sum.map id (σ.trans τ).symm x))
  generalize hy : D.edge _ = y
  rw [show D.edge (Sum.map id (σ.trans τ).symm x) = y by rw [← hy]; rcases x with u | i <;> rfl]
  rcases y with u | i <;> rfl

/-- Renumbering by the identity changes nothing. -/
theorem isIso_renumberEnds_refl (D : UnorientedVirtualTangleDiagram b) :
    (D.renumberEnds (Equiv.refl _)).IsIso D := by
  refine isIso_iff.2 ⟨rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
  have hid : ∀ z, placeEquiv (D := D.renumberEnds (Equiv.refl _)) (D' := D) (Equiv.refl _)
      (fun _ => false) z = z := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg inl (Prod.ext rfl (add_zero s))
    · rfl
  rw [hid, hid]
  show Sum.map id id (D.edge (Sum.map id id x)) = D.edge x
  rw [Sum.map_id_id]
  rfl

/-- A quarter turn undoes a quarter turn back. -/
theorem isIso_quarterTurn_quarterTurnBack (T : UnorientedVirtualTangleDiagram 4) :
    T.quarterTurnBack.quarterTurn.IsIso T := by
  refine (isIso_renumberEnds_renumberEnds T _ _).trans ?_
  rw [show (Equiv.addRight (-1 : Fin 4)).trans (Equiv.addRight 1) = Equiv.refl _ from
    Equiv.ext fun i => by simp]
  exact isIso_renumberEnds_refl T

/-! ### Joins -/

/-- An edge of a joined code, seen before the join, is the edge of the pairing from which the
pair of joined ends is cut out. -/
theorem keepEnds_edge_joinLastEnds_eq_detach (J : UnorientedVirtualTangleDiagram (b + 2))
    (x : (Fin J.numCrossings × Fin 4) ⊕ Fin b) :
    keepEnds J.numCrossings (J.joinLastEnds.edge x) =
      _root_.Diagram.detach J.edge (inr ⟨b, by omega⟩) (inr ⟨b + 1, by omega⟩)
        (keepEnds J.numCrossings x) := by
  rw [keepEnds_edge_joinLastEnds]
  have hp := keepEnds_ne (n := J.numCrossings) x (⟨b, by omega⟩ : Fin (b + 2)) le_rfl
  have hq := keepEnds_ne (n := J.numCrossings) x (⟨b + 1, by omega⟩ : Fin (b + 2)) (by simp)
  have hpq : (inr ⟨b, by omega⟩ : (Fin J.numCrossings × Fin 4) ⊕ Fin (b + 2)) ≠
      inr ⟨b + 1, by omega⟩ := by simp [Fin.ext_iff]
  unfold throughJoin
  dsimp only
  set k := keepEnds J.numCrossings x
  set p : (Fin J.numCrossings × Fin 4) ⊕ Fin (b + 2) := inr ⟨b, by omega⟩
  set q : (Fin J.numCrossings × Fin 4) ⊕ Fin (b + 2) := inr ⟨b + 1, by omega⟩
  split_ifs with h₁ h₂
  · rw [show k = J.edge p by rw [← h₁, J.edge_edge],
      _root_.Diagram.detach_partner J.edge_edge J.edge_ne hpq]
  · rw [show k = J.edge q by rw [← h₂, J.edge_edge],
      ← _root_.Diagram.detach_partner J.edge_edge J.edge_ne hpq,
      _root_.Diagram.detach_detach J.edge_edge]
  · exact (_root_.Diagram.detach_of_pair J.edge_edge rfl hp h₁ hq h₂).symm

/-- The places of a code map into those of the code with the last two ends joined: the map
carries edges to edges, leaves the other places alone and takes the two joined ends to values that
meet. -/
theorem exists_isLabelling_joinLastEnds (J : UnorientedVirtualTangleDiagram (b + 2))
    (u : (Fin J.numCrossings × Fin 4) ⊕ Fin b) :
    ∃ K : J.Place → (Fin J.numCrossings × Fin 4) ⊕ Fin b,
      J.IsLabelling J.joinLastEnds.edge K ∧ (∀ y, K (keepEnds _ y) = y) ∧
      LabelsMeet J.joinLastEnds.edge (K (inr ⟨b, by omega⟩)) (K (inr ⟨b + 1, by omega⟩)) := by
  classical
  set p : J.Place := inr ⟨b, by omega⟩ with hp
  set q : J.Place := inr ⟨b + 1, by omega⟩ with hq
  let E' : Equiv.Perm ((Fin J.numCrossings × Fin 4) ⊕ Fin b) := J.joinLastEnds.edge
  have hinv : ∀ y, E' (E' y) = y := J.joinLastEnds.edge_edge
  have hpq : p ≠ q := by simp [hp, hq, Fin.ext_iff]
  have hk : ∀ y, keepEnds J.numCrossings y ≠ p ∧ keepEnds J.numCrossings y ≠ q := fun y =>
    ⟨keepEnds_ne y _ le_rfl, keepEnds_ne y _ (by simp)⟩
  let vp : (Fin J.numCrossings × Fin 4) ⊕ Fin b := if J.edge p = q then u else dropEnds u (J.edge q)
  let vq : (Fin J.numCrossings × Fin 4) ⊕ Fin b :=
    if J.edge p = q then E' u else dropEnds u (J.edge p)
  let K : J.Place → (Fin J.numCrossings × Fin 4) ⊕ Fin b :=
    fun z => if z = p then vp else if z = q then vq else dropEnds u z
  have hK : ∀ y, K (keepEnds _ y) = y := fun y => by
    simp [K, (hk y).1, (hk y).2, dropEnds_keepEnds]
  have hKp : K p = vp := if_pos rfl
  have hKq : K q = vq := by simp [K, Ne.symm hpq]
  have hne : ∀ z, z ≠ p → z ≠ q → keepEnds J.numCrossings (dropEnds u z) = z :=
    fun z hzp hzq => keepEnds_dropEnds u hzp hzq
  have meet : LabelsMeet E' vp vq := by
    by_cases h : J.edge p = q
    · simp only [vp, vq, if_pos h]
      exact ⟨rfl, (hinv u).symm⟩
    · simp only [vp, vq, if_neg h]
      have h' : J.edge q ≠ p := fun e => h (by rw [← e, J.edge_edge])
      have e₁ : E' (dropEnds u (J.edge p)) = dropEnds u (J.edge q) := by
        refine joinLastEnds_edge_fst J ?_ (hne _ h' (J.edge_ne q)).symm
        exact (congrArg J.edge (hne _ (J.edge_ne p) h)).trans (J.edge_edge p)
      exact ⟨(by rw [← e₁, hinv]), e₁.symm⟩
  refine ⟨K, fun z => ?_, hK, by rw [hKp, hKq]; exact meet⟩
  by_cases hzp : z = p
  · subst hzp
    by_cases h : J.edge p = q
    · rw [h, hKp, hKq]
      exact meet.1
    · rw [hKp, ← hne _ (J.edge_ne p) h, hK]
      have := meet.1
      simp only [vp, vq, if_neg h] at this ⊢
      exact this
  by_cases hzq : z = q
  · subst hzq
    by_cases h : J.edge q = p
    · rw [h, hKp, hKq]
      exact meet.2
    · rw [hKq, ← hne _ h (J.edge_ne q), hK]
      have h' : J.edge p ≠ q := fun e => h (by rw [← e, J.edge_edge])
      have := meet.2
      simp only [vp, vq, if_neg h'] at this ⊢
      exact this
  obtain ⟨x, rfl⟩ : ∃ x, z = keepEnds _ x := ⟨dropEnds u z, (hne z hzp hzq).symm⟩
  rw [hK]
  by_cases h₁ : J.edge (keepEnds _ x) = p
  · have hep : J.edge p = keepEnds _ x := by rw [← h₁, J.edge_edge]
    rw [h₁, hKp]
    simp only [vp, if_neg (show J.edge p ≠ q from hep ▸ (hk x).2)]
    refine (joinLastEnds_edge_fst J h₁ ?_).symm
    refine (hne _ (fun e => hpq ?_) (J.edge_ne q)).symm
    exact absurd (show J.edge p = q by rw [← e, J.edge_edge]) (hep ▸ (hk x).2)
  by_cases h₂ : J.edge (keepEnds _ x) = q
  · have heq : J.edge q = keepEnds _ x := by rw [← h₂, J.edge_edge]
    have h' : J.edge p ≠ q := fun e => (hk x).1 (by rw [← heq, ← e, J.edge_edge])
    rw [h₂, hKq]
    simp only [vq, if_neg h']
    exact (joinLastEnds_edge_snd J h₂ (hne _ (J.edge_ne p) h').symm).symm
  · rw [← hne _ h₁ h₂, hK]
    exact (joinLastEnds_edge J (hne _ h₁ h₂).symm).symm

/-- A labelling map keeps values that meet meeting. -/
theorem LabelsMeet.map {β : Type*} {E' : β → β} {K : α → β} (hK : ∀ a, K (E a) = E' (K a))
    {u v : α} (h : LabelsMeet E u v) : LabelsMeet E' (K u) (K v) :=
  ⟨by rw [← hK, ← h.1], by rw [← hK, ← h.2]⟩

/-- The value of a slot of the left summand. -/
theorem sumLabel_castAdd {T S : UnorientedVirtualTangleDiagram 4} (L : T.Place → α)
    (M : S.Place → α) (a : Fin T.numCrossings) (s : Fin 4) :
    sumLabel L M (inl (Fin.castAdd S.numCrossings a, s)) = L (inl (a, s)) :=
  by simp [sumLabel]

/-- The value of a slot of the right summand. -/
theorem sumLabel_natAdd {T S : UnorientedVirtualTangleDiagram 4} (L : T.Place → α)
    (M : S.Place → α) (a : Fin S.numCrossings) (s : Fin 4) :
    sumLabel L M (inl (Fin.natAdd T.numCrossings a, s)) = M (inl (a, s)) :=
  by simp [sumLabel]

/-- Both summands map into a sum, carrying edges to edges, meeting at the joins, and covering the
places of the sum by the map that names them. -/
theorem exists_isLabelling_sum (T S : UnorientedVirtualTangleDiagram 4) :
    ∃ (L : T.Place → (T.sum S).Place) (M : S.Place → (T.sum S).Place),
      T.IsLabelling (T.sum S).edge L ∧ S.IsLabelling (T.sum S).edge M ∧
      LabelsMeet (T.sum S).edge (L (inr 1)) (M (inr 0)) ∧
      LabelsMeet (T.sum S).edge (L (inr 2)) (M (inr 3)) ∧
      ∀ x, sumLabel L M x = x := by
  set P := (T.juxtapose S).renumberEnds sumOrder
  obtain ⟨K₆, hK₆, hK₆keep, hm₆⟩ := exists_isLabelling_joinLastEnds (b := 6) P (inr 0)
  obtain ⟨K₄, hK₄, hK₄keep, hm₄⟩ :=
    exists_isLabelling_joinLastEnds (b := 4) (P.joinLastEnds (b := 6)) (inr 0)
  let f : P.Place → (T.sum S).Place := fun z => K₄ (K₆ z)
  have hf : ∀ z, f (P.edge z) = (T.sum S).edge (f z) := fun z =>
    (congrArg K₄ (hK₆ z)).trans (hK₄ _)
  let pl : T.Place → P.Place := fun z =>
    Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (inl z))
  let pr : S.Place → P.Place := fun z =>
    Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (inr z))
  have hjux : ∀ z, P.edge (Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z)) =
      Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (Sum.map T.edge S.edge z)) := by
    intro z
    show Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (Sum.map T.edge S.edge
      ((juxtaposeEquiv _ _ 4 4).symm (Sum.map id sumOrder.symm
        (Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z)))))) = _
    rw [Sum.map_map]
    simp
  have hl : ∀ z, P.edge (pl z) = pl (T.edge z) := fun z => hjux (inl z)
  have hr : ∀ z, P.edge (pr z) = pr (S.edge z) := fun z => hjux (inr z)
  refine ⟨fun z => f (pl z), fun z => f (pr z), fun z => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · show f (pl (T.edge z)) = _
    rw [← hl, hf]
  · show f (pr (S.edge z)) = _
    rw [← hr, hf]
  · have e₁ : pl (inr 1) = keepEnds (b := 6) _ (inr 4) := rfl
    have e₂ : pr (inr 0) = keepEnds (b := 6) _ (inr 5) := rfl
    show LabelsMeet _ (K₄ (K₆ (pl (inr 1)))) (K₄ (K₆ (pr (inr 0))))
    rw [e₁, e₂, hK₆keep, hK₆keep]
    exact hm₄
  · have e₁ : pl (inr 2) = inr 6 := rfl
    have e₂ : pr (inr 3) = inr 7 := rfl
    show LabelsMeet _ (K₄ (K₆ (pl (inr 2)))) (K₄ (K₆ (pr (inr 3))))
    rw [e₁, e₂]
    exact hm₆.map hK₄
  · have hkeep : ∀ y, f (keepEnds (b := 6) _ (keepEnds (b := 4) _ y)) = y := fun y =>
      (congrArg K₄ (hK₆keep _)).trans (hK₄keep _)
    rintro (⟨c, s⟩ | i)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) c
      · exact (sumLabel_castAdd _ _ a s).trans (hkeep (inl (Fin.castAdd _ a, s)))
      · exact (sumLabel_natAdd _ _ a s).trans (hkeep (inl (Fin.natAdd _ a, s)))
    · fin_cases i
      exacts [hkeep (inr 0), hkeep (inr 1), hkeep (inr 2), hkeep (inr 3)]

/-- The free circles of a sum, when the right summand has no arc between its left ends. -/
theorem numFreeCircles_sum {T S : UnorientedVirtualTangleDiagram 4}
    (hS : S.edge (inr 0) ≠ inr 3) :
    (T.sum S).numFreeCircles = T.numFreeCircles + S.numFreeCircles := by
  set P := (T.juxtapose S).renumberEnds sumOrder
  set J := P.joinLastEnds (b := 6)
  have hP : ∀ z : T.Place ⊕ S.Place,
      P.edge (Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z)) =
        Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (Sum.map T.edge S.edge z)) := by
    intro z
    show Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (Sum.map T.edge S.edge
      ((juxtaposeEquiv _ _ 4 4).symm (Sum.map id sumOrder.symm
        (Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z)))))) = _
    rw [Sum.map_map]
    simp
  have h₁ : P.edge (inr 6) ≠ inr 7 := fun h =>
    Sum.inr_ne_inl ((juxtaposeEquiv _ _ 4 4).injective
      ((Sum.map_injective.2 ⟨injective_id, sumOrder.injective⟩)
        ((show Sum.map id sumOrder (juxtaposeEquiv T.numCrossings S.numCrossings 4 4
          (inr (inr 3))) = inr 7 from rfl).trans (h.symm.trans (hP (inl (inr 2)))))))
  have h₂ : J.edge (inr 4) ≠ inr 5 := fun h => by
    have h' : J.edge (inr 5) = inr 4 := (congrArg J.edge h).symm.trans (J.edge_edge _)
    rcases hz : S.edge (inr 0) with y | i
    · have h5 : J.edge (inr 5) = inl (Fin.natAdd _ y.1, y.2) :=
        joinLastEnds_edge (b := 6) P ((hP (inr (inr 0))).trans
          (congrArg (fun z => Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z))
            (congrArg inr hz)))
      exact Sum.inl_ne_inr (h5.symm.trans h')
    · rcases (show i = 1 ∨ i = 2 by
          fin_cases i
          exacts [absurd hz (S.edge_ne _), Or.inl rfl, Or.inr rfl, absurd hz hS]) with rfl | rfl
      · have h5 : J.edge (inr 5) = inr 1 :=
          joinLastEnds_edge (b := 6) P ((hP (inr (inr 0))).trans
            (congrArg (fun z => Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z))
              (congrArg inr hz)))
        exact absurd (Sum.inr_injective (h5.symm.trans h')) (by decide)
      · have h5 : J.edge (inr 5) = inr 2 :=
          joinLastEnds_edge (b := 6) P ((hP (inr (inr 0))).trans
            (congrArg (fun z => Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z))
              (congrArg inr hz)))
        exact absurd (Sum.inr_injective (h5.symm.trans h')) (by decide)
  show T.numFreeCircles + S.numFreeCircles + (if P.edge (inr 6) = inr 7 then 1 else 0) +
    (if J.edge (inr 4) = inr 5 then 1 else 0) = _
  rw [if_neg h₁, if_neg h₂]
  rfl

/-- Labellings of the summands that meet at the joins give an isomorphism from the sum. -/
theorem isIso_sum_of_isLabelling {T S U : UnorientedVirtualTangleDiagram 4}
    {ψ : U.Place → α} (hψ : Injective ψ) (hψE : ∀ x, ψ (U.edge x) = E (ψ x))
    {L : T.Place → α} {M : S.Place → α} (hL : T.IsLabelling E L) (hM : S.IsLabelling E M)
    (h₁ : LabelsMeet E (L (inr 1)) (M (inr 0))) (h₂ : LabelsMeet E (L (inr 2)) (M (inr 3)))
    (hfree : (T.sum S).numFreeCircles = U.numFreeCircles)
    (e : Fin (T.sum S).numCrossings ≃ Fin U.numCrossings)
    (r : Fin (T.sum S).numCrossings → Bool)
    (he : ∀ x, sumLabel L M x = ψ (placeEquiv (D' := U) e r x)) : (T.sum S).IsIso U := by
  refine isIso_iff.2 ⟨hfree, e, r, fun x => hψ ?_⟩
  rw [hψE, ← he, ← he]
  exact hL.sum hM h₁ h₂ x

/-- Sums respect isomorphism of the left summand. -/
theorem IsIso.sum_left {T T' S : UnorientedVirtualTangleDiagram 4} (h : T.IsIso T')
    (hS : S.edge (inr 0) ≠ inr 3) : (T.sum S).IsIso (T'.sum S) := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  obtain ⟨L, M, hL, hM, h₁, h₂, hid⟩ := exists_isLabelling_sum T' S
  refine isIso_sum_of_isLabelling (ψ := id) injective_id (fun _ => rfl)
    (L := fun z => L (placeEquiv (D' := T') e r z)) (M := M) (fun z => ?_) hM h₁ h₂ ?_
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv))
    (Fin.addCases r fun _ => false) ?_
  · show L (placeEquiv (D' := T') e r (T.edge z)) = _
    rw [hedge]
    exact hL _
  · rw [numFreeCircles_sum hS, numFreeCircles_sum hS, hfree]
  rintro (⟨c, s⟩ | i)
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) c
    · refine ((sumLabel_castAdd _ _ a s).trans ?_).trans (hid _)
      refine ((sumLabel_castAdd L M (e a) (s + if r a then 2 else 0)).symm).trans ?_
      refine congrArg (sumLabel L M) (congrArg inl (Prod.ext ?_ ?_))
      · exact ((congrArg finSumFinEquiv (congrArg (Sum.map e id)
          (finSumFinEquiv_symm_apply_castAdd a))).trans (finSumFinEquiv_apply_left _)).symm
      · exact (congrArg (fun t : Bool => s + if t then (2 : Fin 4) else 0)
          (Fin.addCases_left (motive := fun _ => Bool) (left := r) (right := fun _ => false) a)).symm
    · refine ((sumLabel_natAdd _ _ a s).trans ?_).trans (hid _)
      refine ((sumLabel_natAdd L M a s).symm).trans ?_
      refine congrArg (sumLabel L M) (congrArg inl (Prod.ext ?_ ?_))
      · exact ((congrArg finSumFinEquiv (congrArg (Sum.map e id)
          (finSumFinEquiv_symm_apply_natAdd a))).trans (finSumFinEquiv_apply_right _)).symm
      · exact (add_zero s).symm.trans (congrArg (fun t : Bool => s + if t then (2 : Fin 4) else 0)
          (Fin.addCases_right (motive := fun _ => Bool) (left := r) (right := fun _ => false)
            a)).symm
  · refine Eq.trans ?_ (hid (inr i))
    fin_cases i <;> rfl

/-- The horizontal arcs are a right unit for sums. -/
theorem isIso_sum_zeroTangle (T : UnorientedVirtualTangleDiagram 4) :
    (T.sum zeroTangle).IsIso T := by
  let M : zeroTangle.Place → T.Place :=
    Sum.elim (fun y => y.1.elim0) ![T.edge (inr 1), inr 1, inr 2, T.edge (inr 2)]
  refine isIso_sum_of_isLabelling (ψ := id) injective_id (fun _ => rfl) (L := id) (M := M)
    (fun _ => rfl) ?_ ⟨rfl, (T.edge_edge _).symm⟩ ⟨rfl, (T.edge_edge _).symm⟩ ?_
    (finCongr (Nat.add_zero _)) (fun _ => false) ?_
  · rintro (y | i)
    · exact y.1.elim0
    · fin_cases i
      exacts [(T.edge_edge _).symm, rfl, rfl, (T.edge_edge _).symm]
  · rw [numFreeCircles_sum (by decide)]
    rfl
  rintro (⟨c, s⟩ | i)
  · refine Fin.addCases (fun a => ?_) (fun a => a.elim0) c
    exact (sumLabel_castAdd _ _ a s).trans
      (Eq.trans (b := inl (a, s)) rfl
        (congrArg inl (Prod.ext (Fin.ext rfl) (add_zero s).symm)))
  · fin_cases i <;> rfl

/-- Sums are associative up to isomorphism. -/
theorem isIso_sum_sum {T S R : UnorientedVirtualTangleDiagram 4}
    (hS : S.edge (inr 0) ≠ inr 3) (hR : R.edge (inr 0) ≠ inr 3)
    (hSR : (S.sum R).edge (inr 0) ≠ inr 3) :
    (T.sum (S.sum R)).IsIso ((T.sum S).sum R) := by
  obtain ⟨L₁, M₁, hL₁, hM₁, m₁, m₂, hid₁⟩ := exists_isLabelling_sum T S
  obtain ⟨L₂, M₂, hL₂, hM₂, n₁, n₂, hid₂⟩ := exists_isLabelling_sum (T.sum S) R
  have e₁ : L₂ (inr 1) = L₂ (M₁ (inr 1)) := congrArg L₂ (hid₁ (inr 1)).symm
  have e₂ : L₂ (inr 2) = L₂ (M₁ (inr 2)) := congrArg L₂ (hid₁ (inr 2)).symm
  refine isIso_sum_of_isLabelling (ψ := id) injective_id (fun _ => rfl)
    (L := fun z => L₂ (L₁ z)) (M := sumLabel (fun z => L₂ (M₁ z)) M₂)
    (fun z => (congrArg L₂ (hL₁ z)).trans (hL₂ _))
    (IsLabelling.sum (fun z => (congrArg L₂ (hM₁ z)).trans (hL₂ _)) hM₂ ?_ ?_)
    (m₁.map hL₂) (m₂.map hL₂) ?_ (finCongr (Nat.add_assoc _ _ _).symm) (fun _ => false) ?_
  · show LabelsMeet _ (L₂ (M₁ (inr 1))) _
    rw [← e₁]
    exact n₁
  · show LabelsMeet _ (L₂ (M₁ (inr 2))) _
    rw [← e₂]
    exact n₂
  · rw [numFreeCircles_sum hSR, numFreeCircles_sum hR, numFreeCircles_sum hR,
      numFreeCircles_sum hS, Nat.add_assoc]
  rintro (⟨c, s⟩ | i)
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) c
    · refine (sumLabel_castAdd _ _ a s).trans
        (Eq.trans (b := inl (Fin.castAdd _ (Fin.castAdd _ a), s)) ?_
          (congrArg inl (Prod.ext (Fin.ext rfl) (add_zero s).symm)))
      refine Eq.trans ?_ (hid₂ _)
      refine Eq.trans ?_ (sumLabel_castAdd L₂ M₂ _ s).symm
      exact congrArg L₂ ((sumLabel_castAdd L₁ M₁ a s).symm.trans (hid₁ _))
    · refine (sumLabel_natAdd _ _ a s).trans ?_
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      · refine (sumLabel_castAdd _ _ b s).trans
          (Eq.trans (b := inl (Fin.castAdd _ (Fin.natAdd _ b), s)) ?_
            (congrArg inl (Prod.ext (Fin.ext rfl) (add_zero s).symm)))
        refine Eq.trans ?_ (hid₂ _)
        refine Eq.trans ?_ (sumLabel_castAdd L₂ M₂ _ s).symm
        exact congrArg L₂ ((sumLabel_natAdd L₁ M₁ b s).symm.trans (hid₁ _))
      · refine (sumLabel_natAdd _ _ b s).trans
          (Eq.trans (b := inl (Fin.natAdd _ b, s)) ?_
            (congrArg inl (Prod.ext (Fin.ext (Nat.add_assoc T.numCrossings S.numCrossings b))
              (add_zero s).symm)))
        exact (sumLabel_natAdd L₂ M₂ b s).symm.trans (hid₂ _)
  · refine Eq.trans ?_ (hid₂ (inr i))
    fin_cases i
    exacts [congrArg L₂ (hid₁ (inr 0)), rfl, rfl, congrArg L₂ (hid₁ (inr 3))]

end Canon.UnorientedVirtualTangleDiagram
