/-
The symmetries of the signs and loops of the product of a union.
-/
import Canon.Lemmas.BarNatan.MovieRelabelDegree
import Canon.Lemmas.BarNatan.Union.ProductSign
import Canon.Lemmas.BarNatan.Union.StepRelabel

/-!
# Signs of the product under changes of the union

The signs of the product of a union are carried to each other, up to a constant of the records,
when the parts are exchanged or regrouped and when a chain map acts beside a still part; beside an
empty part the loops are renamed.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.productSign_mul_stillSign`;
* `BarNatan.OrientedTangleDiagram.Union.swap_productSign`, `assoc_productSign`;
* `BarNatan.OrientedTangleDiagram.Union.loops_of_empty`.
-/

noncomputable section

namespace BarNatan.OrientedTangleDiagram

/-- The oriented state at a crossing. -/
theorem orientedState_toCode_apply (D : OrientedTangleDiagram []) (c : Fin D.numCrossings) :
    D.toCode.1.orientedState D.toCode.2 c =
      ((D.start (Sum.inr ⟨c, 0⟩) == D.start (Sum.inr ⟨c, 1⟩)) == D.oddOver c) := by
  refine (D.toCode.1.orientedState_apply D.toCode.2 c).trans (congrArg (fun o : Bool => (D.start (Sum.inr ⟨c, 0⟩) == D.start (Sum.inr ⟨c, 1⟩)) == o) ?_)
  change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == D.oddOver c) = D.oddOver c
  cases D.oddOver c <;> rfl

/-- The oriented state is one at the negative crossings. -/
theorem orientedState_eq_true_iff (D : OrientedTangleDiagram []) (c : Fin D.numCrossings) :
    D.toCode.1.orientedState D.toCode.2 c = true ↔ D.sign c = -1 := by
  rw [show D.toCode.1.orientedState D.toCode.2 c = _ from D.orientedState_toCode_apply c]
  unfold sign
  cases D.start (Sum.inr ⟨c, 0⟩) <;> cases D.start (Sum.inr ⟨c, 1⟩) <;> cases D.oddOver c <;>
    simp

/-- The oriented state has its ones at the negative crossings. -/
theorem cubeHeight_orientedState (D : OrientedTangleDiagram []) :
    cubeHeight (D.toCode.1.orientedState D.toCode.2) = D.numNegative := by
  unfold cubeHeight numNegative
  refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ e => e) fun c hc =>
    ⟨c, ?_, rfl⟩
  · exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (D.orientedState_eq_true_iff c).1 (Finset.mem_filter.1 hc).2⟩
  · exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (D.orientedState_eq_true_iff c).2 (Finset.mem_filter.1 hc).2⟩

namespace Union

variable {X Y Z X' Y' Z' : OrientedTangleDiagram []} (u : Union X Y Z)

/-- The oriented state of a union is that of the oriented states. -/
theorem state_orientedState :
    u.state (X.toCode.1.orientedState X.toCode.2) (Y.toCode.1.orientedState Y.toCode.2) =
      Z.toCode.1.orientedState Z.toCode.2 := by
  funext i
  refine Eq.trans ?_ (Z.orientedState_toCode_apply i).symm
  obtain ⟨a | b, rfl⟩ := u.crossing.surjective i
  · refine (u.state_left _ _ a).trans ((X.orientedState_toCode_apply a).trans ?_)
    exact congrArg₂ (· == ·)
      (congrArg₂ (· == ·) (u.start_left (Sum.inr ⟨a, 0⟩)).symm (u.start_left (Sum.inr ⟨a, 1⟩)).symm)
      (u.oddOver_left a).symm
  · refine (u.state_right _ _ b).trans ((Y.orientedState_toCode_apply b).trans ?_)
    exact congrArg₂ (· == ·)
      (congrArg₂ (· == ·) (u.start_right (Sum.inr ⟨b, 0⟩)).symm
        (u.start_right (Sum.inr ⟨b, 1⟩)).symm)
      (u.oddOver_right b).symm

/-- The sign of the product changes beside a still second part, along a map of the first part with
the sign of an interaction, by a constant of the records. -/
theorem productSign_mul_stillSign (v : Union X' Y Z') (s : X.State) (s' : X'.State)
    (t : Y.State) :
    u.productSign s t * ((-1) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) *
        u.stateSign s t * v.stateSign s' t) =
      ((-1) ^ ((X.numNegative + X'.numNegative) * Y.numNegative) * u.orientedSign *
        v.orientedSign) * v.productSign s' t := by
  simp only [productSign, mul_sub, Int.negOnePow_sub, Units.val_mul, ← Int.natCast_mul,
    Int.coe_negOnePow_natCast, add_mul, pow_add]
  have sq : ∀ n : ℕ, (-1 : ℤ) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have a := sq (X.numNegative * cubeHeight t)
  have b := sq (X'.numNegative * Y.numNegative)
  have c := u.stateSign_mul_self s t
  have d := v.orientedSign_mul_self
  generalize (-1 : ℤ) ^ (X.numNegative * cubeHeight t) = A at *
  generalize (-1 : ℤ) ^ (X.numNegative * Y.numNegative) = B at *
  generalize (-1 : ℤ) ^ (X'.numNegative * cubeHeight t) = A' at *
  generalize (-1 : ℤ) ^ (X'.numNegative * Y.numNegative) = B' at *
  linear_combination (B * u.orientedSign * A' * v.stateSign s' t * (A * A)) * c +
    (B * u.orientedSign * A' * v.stateSign s' t) * a -
    (B * u.orientedSign * A' * v.stateSign s' t * (v.orientedSign * v.orientedSign)) * b -
    (B * u.orientedSign * A' * v.stateSign s' t) * d

/-- The exchanged union has the sign of the product times `(-1) ^ (p q)`. -/
theorem swap_productSign (s : X.State) (t : Y.State) (p q : ℤ)
    (hp : (cubeHeight s : ℤ) = p + X.numNegative) (hq : (cubeHeight t : ℤ) = q + Y.numNegative) :
    u.productSign s t = ((p * q).negOnePow : ℤ) * u.swap.productSign t s := by
  have ho : u.swap.orientedSign = (-1) ^ (cubeHeight (X.toCode.1.orientedState X.toCode.2) *
      cubeHeight (Y.toCode.1.orientedState Y.toCode.2)) * u.orientedSign :=
    u.swap_stateSign _ _
  rw [cubeHeight_orientedState, cubeHeight_orientedState] at ho
  simp only [productSign, ho, u.swap_stateSign, ← Int.coe_negOnePow_natCast, Int.natCast_mul,
    hp, hq, add_sub_cancel_right]
  simp only [add_mul, mul_add, Int.negOnePow_add, Units.val_mul, mul_comm (Y.numNegative : ℤ) p]
  have sq : ∀ n : ℤ, (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := fun n => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have a := sq (p * q)
  have b := sq (p * (Y.numNegative : ℤ))
  have c := sq ((X.numNegative : ℤ) * Y.numNegative)
  generalize ((p * q).negOnePow : ℤ) = A at *
  generalize ((p * (Y.numNegative : ℤ)).negOnePow : ℤ) = B at *
  generalize (((X.numNegative : ℤ) * Y.numNegative).negOnePow : ℤ) = C at *
  generalize (((X.numNegative : ℤ) * q).negOnePow : ℤ) = Q at *
  linear_combination -(Q * u.stateSign s t * u.orientedSign * (B * B) * (C * C)) * a -
    (Q * u.stateSign s t * u.orientedSign * (C * C)) * b -
    (Q * u.stateSign s t * u.orientedSign) * c

/-- Regrouping keeps the signs of the product. -/
theorem assoc_productSign {U V W : OrientedTangleDiagram []} (v : Union U W Z) (u₀ : Union X Y U)
    (u' : Union Y W V) (s : X.State) (t : Y.State) (r : W.State) :
    u₀.productSign s t * v.productSign (u₀.state s t) r =
      u'.productSign t r * (assoc v u₀ u').productSign s (u'.state t r) := by
  have ho : u₀.orientedSign * v.orientedSign = u'.orientedSign * (assoc v u₀ u').orientedSign := by
    have h := assoc_stateSign v u₀ u' (X.toCode.1.orientedState X.toCode.2)
      (Y.toCode.1.orientedState Y.toCode.2) (W.toCode.1.orientedState W.toCode.2)
    rw [state_orientedState, state_orientedState] at h
    exact h
  have hs := assoc_stateSign v u₀ u' s t r
  simp only [productSign, u₀.numNegative_eq, u'.numNegative_eq, u'.cubeHeight_state, Nat.cast_add,
    add_mul, mul_add, mul_sub, Int.negOnePow_add, Int.negOnePow_sub, Units.val_mul]
  generalize (((X.numNegative : ℤ) * cubeHeight t).negOnePow : ℤ) = A at *
  generalize (((X.numNegative : ℤ) * Y.numNegative).negOnePow : ℤ) = B at *
  generalize (((X.numNegative : ℤ) * cubeHeight r).negOnePow : ℤ) = C at *
  generalize (((X.numNegative : ℤ) * W.numNegative).negOnePow : ℤ) = D at *
  generalize (((Y.numNegative : ℤ) * cubeHeight r).negOnePow : ℤ) = E at *
  generalize (((Y.numNegative : ℤ) * W.numNegative).negOnePow : ℤ) = F at *
  linear_combination (A * B * C * D * E * F * (u₀.orientedSign * v.orientedSign)) * hs +
    (A * B * C * D * E * F * (u'.stateSign t r * (assoc v u₀ u').stateSign s (u'.state t r))) * ho

/-! ### Renumbered crossings -/

/-- The sign of the reordering of the crossings with a one of a relabelling changes along an edge
by the signs of the edge. -/
theorem reorderSign_mul_cubeSign {n n' : ℕ} (g : Fin n ≃ Fin n') {s s' : Fin n → Bool}
    (h : IsCubeEdge s s') :
    cubeInvSign inferInstance (LinearOrder.lift' g g.injective) s * cubeSign Fin.instLinearOrder
        (cubeReindex g s) (cubeReindex g s') =
      cubeSign Fin.instLinearOrder s s' *
        cubeInvSign inferInstance (LinearOrder.lift' g g.injective) s' := by
  rw [cubeSign_cubeReindex g (LinearOrder.lift' g g.injective) Fin.instLinearOrder
    fun i j => Iff.rfl, cubeInvSign_mul_cubeSign _ _ h, mul_comm]

/-! ### An empty first part -/

section Empty

variable (hn : X.numCrossings = 0) (hl : X.arcs.loops = 0)

include hn in
/-- A record without crossings has only the state of zeros. -/
theorem eq_zero_of_empty (s : X.State) : s = fun _ => false :=
  funext fun c => (hn ▸ c : Fin 0).elim0

include hn in
/-- Beside a record without crossings a state of the other part is renamed. -/
theorem cubeReindex_crossingOfEmpty (s : X.State) (t : Y.State) :
    cubeReindex (u.crossingOfEmpty hn) t = u.state s t :=
  funext fun c => (u.state_of_empty hn s t c).symm

include hn in
/-- Beside a record without crossings the sign of a state is that of the renumbering. -/
theorem reorderSign_of_empty (s : X.State) (t : Y.State) :
    cubeInvSign inferInstance
        (LinearOrder.lift' (u.crossingOfEmpty hn) (u.crossingOfEmpty hn).injective) t =
      u.stateSign s t := by
  obtain rfl := eq_zero_of_empty hn s
  refine state_induction (P := fun t => cubeInvSign inferInstance
      (LinearOrder.lift' (u.crossingOfEmpty hn) (u.crossingOfEmpty hn).injective) t =
        u.stateSign (fun _ => false) t) ?_ (fun t c hc ih => ?_) t
  · rw [stateSign_zero, cubeInvSign, show cubeInv _ _ _ = 0 from ?_, pow_zero]
    unfold cubeInv
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hp, -⟩
    exact Bool.false_ne_true hp
  · have h1 := u.stateSign_update_right (fun _ => false) hc
    have h2 := reorderSign_mul_cubeSign (u.crossingOfEmpty hn) (isCubeEdge_update hc)
    rw [u.cubeReindex_crossingOfEmpty hn fun _ => false,
      u.cubeReindex_crossingOfEmpty hn fun _ => false] at h2
    have h0 : cubeHeight (fun _ : Fin X.numCrossings => false) = 0 := by simp [cubeHeight]
    have q := cubeSign_update_mul_self Fin.instLinearOrder hc
    rw [h0, pow_zero, one_mul] at h1
    grind

include hn hl in
/-- **Beside an empty record the loops are renamed.** -/
theorem loops_of_empty (s : X.State) {t : Y.State} (T : Finset (Y.smoothing t).Loop) :
    (⟨cubeReindex (u.crossingOfEmpty hn) t, T.map
        (TangleDiagram.relabelStateIso (u.loopOfEmpty hl) (u.crossingOfEmpty hn) (fun _ => 0)
          (u.isRelabelling_of_empty hn hl).1 (u.isRelabelling_of_empty hn hl).2.1
          t).loop.toEmbedding⟩ : Σ w : Z.State, Finset (Z.smoothing w).Loop) =
      ⟨u.state s t, u.loops (∅ : Finset (X.smoothing s).Loop) T⟩ := by
  have key : ∀ (w' : Z.State) (hw : cubeReindex (u.crossingOfEmpty hn) t = w')
      (y : (Y.smoothing t).Loop) (z' : (Z.smoothing w').Loop),
      RelabelCurve (u.crossingOfEmpty hn) (fun _ => 0) (u.loopOfEmpty hl) t w' y z' →
        (⟨_, (TangleDiagram.relabelStateIso (u.loopOfEmpty hl) (u.crossingOfEmpty hn) (fun _ => 0)
          (u.isRelabelling_of_empty hn hl).1 (u.isRelabelling_of_empty hn hl).2.1
          t).loop y⟩ : Σ w : Z.State, (Z.smoothing w).Loop) = ⟨w', z'⟩ := by
    rintro w' rfl y z' hz
    exact Sigma.ext rfl (heq_of_eq ((relabelCurve_iff _ _ _ _ _ _ y z').1 hz))
  have hy : ∀ y : (Y.smoothing t).Loop, _ := fun y =>
    key _ (u.cubeReindex_crossingOfEmpty hn s t) y (u.loopEquiv s t (Sum.inr y)) (by
      rcases y with l | ⟨_, i⟩ | γ
      · exact u.loopOfEmpty_apply hl l
      · exact i.elim0
      · obtain ⟨c, p, hz⟩ := ArcDiagram.exists_dart_mk_eq _ _ γ
        refine ⟨c, p, hz, ?_⟩
        rw [crossingOfEmpty_apply, add_zero]
        exact (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr (Sum.inl (Sum.inr ⟨c, p⟩)))
          (Sum.inr γ)).2 (.inr hz))
  refine sigma_loops_ext (u.cubeReindex_crossingOfEmpty hn s t) fun w => ?_
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 ha
    exact ⟨_, Finset.mem_map.2 ⟨_, Finset.mem_disjSum.2 (.inr ⟨y, hy', rfl⟩), rfl⟩, (hy y).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ha
    rcases Finset.mem_disjSum.1 hz with ⟨x, hx, rfl⟩ | ⟨y, hy', rfl⟩
    · exact absurd hx (Finset.notMem_empty x)
    · exact ⟨_, Finset.mem_map.2 ⟨y, hy', rfl⟩, hy y⟩

end Empty

end Union

end BarNatan.OrientedTangleDiagram
