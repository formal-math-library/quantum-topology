/-
The states, smoothings and edge signs of a union of two records.
-/
import Canon.Lemmas.BarNatan.CubeReorderIso
import Canon.Lemmas.BarNatan.RecordUnion
import Canon.Lemmas.BarNatan.Union.Entry

/-!
# The cube of a union of two records

A state of a union of two records is a state of either, its smoothing is the disjoint union of
theirs, and the cobordism between two such smoothings is the disjoint union of theirs.  With the
crossings of the first record before those of the second, an edge of the first keeps its sign and
an edge of the second gets the sign `(-1)^|s|`, where `s` is the state of the first.

## Main definitions

* `BarNatan.OrientedTangleDiagram.Union.state`: the state of two states.
* `BarNatan.OrientedTangleDiagram.Union.smoothingIso`: its smoothing.
* `BarNatan.OrientedTangleDiagram.Union.stateSign`: the sign that carries the product order of
  the crossings to the numbering of the union.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.cubeCob_state`;
* `BarNatan.OrientedTangleDiagram.Union.khovanovEntry_cubeCob_state`: entries multiply.
-/

noncomputable section

namespace BarNatan

/-- A smoothing of a crossing read as itself. -/
def crossingReading {o o' b b' : Bool} (ho : o' = o) (hb : b' = b) :
    Smoothing.Reading (Equiv.refl (Fin 4)) (crossingSmoothing o b) (crossingSmoothing o' b') where
  pair_map q := by subst ho hb; rfl
  loop := Equiv.refl (Fin 0)

theorem isReading_crossingCob {o o' b b' c c' : Bool} (ho : o' = o) (hb : b' = b) (hc : c' = c) :
    Cobordism.IsReading (crossingReading ho hb) (crossingReading ho hc) (crossingCob o b c)
      (crossingCob o' b' c') := by
  subst ho hb hc
  exact Cobordism.IsReading.refl _

namespace OrientedTangleDiagram.Union

variable {X Y Z : OrientedTangleDiagram []} (u : Union X Y Z)

/-- The states of the union are the pairs of states of the parts. -/
def stateEquiv : X.State × Y.State ≃ Z.State :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr u.crossing (Equiv.refl _))

/-- The state of two states. -/
def state (s : X.State) (t : Y.State) : Z.State :=
  u.stateEquiv (s, t)

@[simp] theorem state_left (s : X.State) (t : Y.State) (c : Fin X.numCrossings) :
    u.state s t (u.crossing (Sum.inl c)) = s c := by
  simp [state, stateEquiv]

@[simp] theorem state_right (s : X.State) (t : Y.State) (c : Fin Y.numCrossings) :
    u.state s t (u.crossing (Sum.inr c)) = t c := by
  simp [state, stateEquiv]

theorem state_inj {s s' : X.State} {t t' : Y.State} :
    u.state s t = u.state s' t' ↔ s = s' ∧ t = t' := by
  simp [state]

theorem exists_state (w : Z.State) : ∃ s t, u.state s t = w :=
  ⟨(u.stateEquiv.symm w).1, (u.stateEquiv.symm w).2, u.stateEquiv.apply_symm_apply w⟩

/-- The loops of a smoothing of the union are those of the smoothings of the parts. -/
def smoothingIso (s : X.State) (t : Y.State) :
    ((X.smoothing s).union (Y.smoothing t)).Iso (Z.smoothing (u.state s t)) :=
  u.splitting.smoothingIso (OA := fun a => crossingSmoothing (X.oddOver a) (s a))
    (OB := fun b => crossingSmoothing (Y.oddOver b) (t b))
    (O := fun c => crossingSmoothing (Z.oddOver c) (u.state s t c))
    (fun a => crossingReading (u.oddOver_left a) (u.state_left s t a))
    fun b => crossingReading (u.oddOver_right b) (u.state_right s t b)

/-- The renaming of the loops of a smoothing of the union. -/
def loopEquiv (s : X.State) (t : Y.State) :
    (X.smoothing s).Loop ⊕ (Y.smoothing t).Loop ≃ (Z.smoothing (u.state s t)).Loop :=
  (u.smoothingIso s t).loop

/-- **The cobordisms of the cube of a union** are disjoint unions. -/
theorem cubeCob_state (s s' : X.State) (t t' : Y.State) :
    Z.cubeCob (u.state s t) (u.state s' t') =
      ((X.cubeCob s s').disjointUnion (Y.cubeCob t t')).transport (u.smoothingIso s t)
        (u.smoothingIso s' t') :=
  u.splitting.map_eq_transport (CA := fun a => crossingCob (X.oddOver a) (s a) (s' a))
    (CB := fun b => crossingCob (Y.oddOver b) (t b) (t' b)) _ _ _ _
    (fun _ => isReading_crossingCob _ _ _) fun _ => isReading_crossingCob _ _ _

/-- The loops that carry `v₋` in a state of the union of two smoothings. -/
def loops {s : X.State} {t : Y.State} (S : Finset (X.smoothing s).Loop)
    (T : Finset (Y.smoothing t).Loop) : Finset (Z.smoothing (u.state s t)).Loop :=
  (S.disjSum T).map (u.loopEquiv s t).toEmbedding

/-- The degrees of the pure tensors add. -/
theorem card_loops {s : X.State} {t : Y.State} (S : Finset (X.smoothing s).Loop)
    (T : Finset (Y.smoothing t).Loop) : (u.loops S T).card = S.card + T.card := by
  rw [loops, Finset.card_map]
  exact Finset.card_disjSum S T

/-- The loops of a smoothing of the union are counted by the parts. -/
theorem card_loop (s : X.State) (t : Y.State) :
    Fintype.card (Z.smoothing (u.state s t)).Loop =
      Fintype.card (X.smoothing s).Loop + Fintype.card (Y.smoothing t).Loop := by
  rw [← Fintype.card_congr (u.smoothingIso s t).loop]
  exact Fintype.card_sum

theorem bijective_loops (s : X.State) (t : Y.State) :
    Function.Bijective fun p : Finset (X.smoothing s).Loop × Finset (Y.smoothing t).Loop =>
      u.loops p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun W => ?_⟩
  · have h' := Finset.map_injective _ h
    exact Prod.ext (by simpa using congrArg Finset.toLeft h')
      (by simpa using congrArg Finset.toRight h')
  · refine ⟨((W.map (u.loopEquiv s t).symm.toEmbedding).toLeft,
      (W.map (u.loopEquiv s t).symm.toEmbedding).toRight), ?_⟩
    simp only [loops, Finset.toLeft_disjSum_toRight]
    ext x
    simp

/-- **Entries of the cube of a union multiply.** -/
theorem khovanovEntry_cubeCob_state {s s' : X.State} {t t' : Y.State}
    (S : Finset (X.smoothing s).Loop) (T : Finset (Y.smoothing t).Loop)
    (S' : Finset (X.smoothing s').Loop) (T' : Finset (Y.smoothing t').Loop) :
    Cobordism.khovanovEntry (Z.cubeCob (u.state s t) (u.state s' t')) (u.loops S T)
        (u.loops S' T') =
      Cobordism.khovanovEntry (X.cubeCob s s') S S' *
        Cobordism.khovanovEntry (Y.cubeCob t t') T T' := by
  rw [u.cubeCob_state]
  exact (Cobordism.khovanovEntry_transport (u.smoothingIso s t) (u.smoothingIso s' t')
    ((X.cubeCob s s').disjointUnion (Y.cubeCob t t')) _ _).trans
      (Cobordism.khovanovEntry_disjointUnion _ _ S T S' T')

/-! ### Heights, edges and signs -/

/-- Heights add. -/
theorem cubeHeight_state (s : X.State) (t : Y.State) :
    cubeHeight (u.state s t) = cubeHeight s + cubeHeight t := by
  simp only [cubeHeight, Finset.card_filter]
  rw [← u.crossing.sum_comp, Fintype.sum_sum_type]
  simp only [state_left, state_right]

/-- An edge of the union is an edge of one part and a vertex of the other. -/
theorem isCubeEdge_state_iff {s s' : X.State} {t t' : Y.State} :
    IsCubeEdge (u.state s t) (u.state s' t') ↔
      IsCubeEdge s s' ∧ t = t' ∨ s = s' ∧ IsCubeEdge t t' := by
  unfold IsCubeEdge
  rw [u.cubeHeight_state, u.cubeHeight_state, u.crossing.surjective.forall, Sum.forall]
  simp only [state_left, state_right]
  constructor
  · rintro ⟨⟨hs, ht⟩, hh⟩
    by_cases h : cubeHeight s' ≤ cubeHeight s
    · obtain rfl := eq_of_le_of_cubeHeight_le hs h
      exact .inr ⟨rfl, ht, by omega⟩
    · have h₁ : cubeHeight t ≤ cubeHeight t' := by
        refine Finset.card_le_card fun i => ?_
        simpa using ht i
      obtain rfl := eq_of_le_of_cubeHeight_le ht (by omega)
      exact .inl ⟨⟨hs, by omega⟩, rfl⟩
  · rintro (⟨⟨hs, hh⟩, rfl⟩ | ⟨rfl, ht, hh⟩)
    · exact ⟨⟨hs, fun _ h => h⟩, by omega⟩
    · exact ⟨⟨fun _ h => h, ht⟩, by omega⟩

/-- The order of the crossings that puts those of the first record first. -/
@[implicit_reducible]
def crossingOrder : LinearOrder (Fin Z.numCrossings) :=
  LinearOrder.lift' (fun c => finSumFinEquiv (u.crossing.symm c))
    (finSumFinEquiv.injective.comp u.crossing.symm.injective)

theorem crossingOrder_lt (x y : Fin X.numCrossings ⊕ Fin Y.numCrossings) :
    u.crossingOrder.lt (u.crossing x) (u.crossing y) ↔ finSumFinEquiv x < finSumFinEquiv y := by
  show finSumFinEquiv (u.crossing.symm (u.crossing x)) <
    finSumFinEquiv (u.crossing.symm (u.crossing y)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem crossingOrder_lt_inl (x : Fin X.numCrossings ⊕ Fin Y.numCrossings)
    (c : Fin X.numCrossings) :
    u.crossingOrder.lt (u.crossing x) (u.crossing (Sum.inl c)) ↔
      Sum.elim (fun a => a < c) (fun _ => False) x := by
  rw [u.crossingOrder_lt]
  rcases x with a | b
  · exact Iff.rfl
  · exact iff_of_false (by
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, not_lt]
      exact Nat.le_trans c.isLt.le (Nat.le_add_right _ _)) id

theorem crossingOrder_lt_inr (x : Fin X.numCrossings ⊕ Fin Y.numCrossings)
    (c : Fin Y.numCrossings) :
    u.crossingOrder.lt (u.crossing x) (u.crossing (Sum.inr c)) ↔
      Sum.elim (fun _ => True) (fun b => b < c) x := by
  rw [u.crossingOrder_lt]
  rcases x with a | b
  · exact iff_of_true (by
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      exact Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)) trivial
  · simp only [finSumFinEquiv_apply_right, Sum.elim_inr]
    exact Nat.add_lt_add_iff_left

theorem update_state_left (s : X.State) (t : Y.State) (c : Fin X.numCrossings) :
    Function.update (u.state s t) (u.crossing (Sum.inl c)) true =
      u.state (Function.update s c true) t := by
  funext i
  obtain ⟨(a | b), rfl⟩ := u.crossing.surjective i
  · by_cases h : a = c
    · subst h; simp
    · simp [h]
  · simp

theorem update_state_right (s : X.State) (t : Y.State) (c : Fin Y.numCrossings) :
    Function.update (u.state s t) (u.crossing (Sum.inr c)) true =
      u.state s (Function.update t c true) := by
  funext i
  obtain ⟨(a | b), rfl⟩ := u.crossing.surjective i
  · simp
  · by_cases h : b = c
    · subst h; simp
    · simp [h]

/-- An edge of the first record keeps its sign in the product order. -/
theorem cubeSign_state_left {s s' : X.State} (t : Y.State) (h : IsCubeEdge s s') :
    cubeSign u.crossingOrder (u.state s t) (u.state s' t) =
      cubeSign Fin.instLinearOrder s s' := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  rw [← u.update_state_left, cubeSign_update _ (by simpa using hc), cubeSign_update _ hc]
  congr 1
  simp only [Finset.card_filter]
  rw [← u.crossing.sum_comp, Fintype.sum_sum_type]
  simp only [crossingOrder_lt_inl, Sum.elim_inl, Sum.elim_inr, state_left, state_right, and_false,
    if_false, Finset.sum_const_zero, add_zero]

/-- An edge of the second record changes its sign by `(-1)^|s|`. -/
theorem cubeSign_state_right (s : X.State) {t t' : Y.State} (h : IsCubeEdge t t') :
    cubeSign u.crossingOrder (u.state s t) (u.state s t') =
      (-1) ^ cubeHeight s * cubeSign Fin.instLinearOrder t t' := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  rw [← u.update_state_right, cubeSign_update _ (by simpa using hc), cubeSign_update _ hc,
    ← pow_add]
  congr 1
  simp only [cubeHeight, Finset.card_filter]
  rw [← u.crossing.sum_comp, Fintype.sum_sum_type]
  simp only [crossingOrder_lt_inr, Sum.elim_inl, Sum.elim_inr, state_left, state_right, and_true]

/-- The sign of a state that carries the product order of the crossings to the numbering of the
union. -/
def stateSign (s : X.State) (t : Y.State) : ℤ :=
  cubeInvSign u.crossingOrder Fin.instLinearOrder (u.state s t)

theorem stateSign_mul_self (s : X.State) (t : Y.State) :
    u.stateSign s t * u.stateSign s t = 1 :=
  cubeInvSign_mul_self _ _ _

theorem stateSign_mul_cubeSign_left {s s' : X.State} (t : Y.State) (h : IsCubeEdge s s') :
    u.stateSign s t * cubeSign Fin.instLinearOrder (u.state s t) (u.state s' t) =
      u.stateSign s' t * cubeSign Fin.instLinearOrder s s' := by
  rw [← u.cubeSign_state_left t h]
  exact cubeInvSign_mul_cubeSign _ _ ((u.isCubeEdge_state_iff).2 (.inl ⟨h, rfl⟩))

theorem stateSign_mul_cubeSign_right (s : X.State) {t t' : Y.State} (h : IsCubeEdge t t') :
    u.stateSign s t * cubeSign Fin.instLinearOrder (u.state s t) (u.state s t') =
      u.stateSign s t' * ((-1) ^ cubeHeight s * cubeSign Fin.instLinearOrder t t') := by
  rw [← u.cubeSign_state_right s h]
  exact cubeInvSign_mul_cubeSign _ _ ((u.isCubeEdge_state_iff).2 (.inr ⟨rfl, h⟩))

end OrientedTangleDiagram.Union

end BarNatan
