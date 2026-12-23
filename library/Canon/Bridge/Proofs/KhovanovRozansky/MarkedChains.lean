import Canon.Bridge.Proofs.KhovanovRozansky.CrossingCoordinates
import Canon.Bridge.Proofs.KhovanovRozansky.Markings
import Canon.KhovanovRozansky.CobordismMap

/-!
# The chains of a marked diagram and of its translation

A choice of a basis element in every tensor factor is a resolution, by its wide edges, with a set
of rows.  With the signs that exchange the order of the factors and the side from which the signs
are counted, this identifies the chains of a marked diagram with those of the marked cube of the
translated code.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.chainIndexEquiv`: the choices as resolutions with sets of rows.
* `Canon.Bridge.KhovanovRozansky.orderSign`: the sign of a choice.
* `Canon.Bridge.KhovanovRozansky.chainEquiv`: the chains of a marked diagram as those of the
  translated one.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (linkOrientation FactorGen LinkMarking)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight)

/-- Two lists that are equal up to order have their places matched. -/
theorem exists_equiv_get_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂.get (e i) = l₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l₁.length).trans e.optionCongr).trans (finSuccEquiv l₂.length).symm,
      fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp only [Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some]; exact he i
  | swap x y l =>
    refine ⟨Equiv.swap (⟨0, Nat.succ_pos _⟩ : Fin (x :: y :: l).length) ⟨1, by simp⟩, fun i => ?_⟩
    rcases i with ⟨_ | _ | k, hi⟩
    · simp
    · simp
    · rw [Equiv.swap_apply_of_ne_of_ne] <;> simp
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₂ _).trans (he₁ i)⟩

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The places of the arcs of the code among those of the translated code. -/
def arcEquiv : Fin m.linkArcs.length ≃ Fin (toLinkMarking X.2 m).arcs.length :=
  (finCongr (List.length_map (arcVariables X.2 m)).symm).trans
    (exists_equiv_get_of_perm (arcs_toLinkMarking_perm X.2 m).symm).choose

theorem get_arcEquiv (a : Fin m.linkArcs.length) :
    (toLinkMarking X.2 m).arcs.get (arcEquiv m a) = arcVariables X.2 m (m.linkArcs.get a) :=
  ((exists_equiv_get_of_perm (arcs_toLinkMarking_perm X.2 m).symm).choose_spec _).trans
    (by simp)

/-- The polynomials in the marks as those in the marks of the translated marking. -/
def ringEquiv : MvPolynomial m.MarkVar ℚ ≃ₐ[ℚ] (toLinkMarking X.2 m).Ring :=
  (MvPolynomial.renameEquiv ℚ (internalMarkEquiv X.2 m).symm).trans
    (MvPolynomial.mapAlgEquiv _ (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).symm)

theorem ringEquiv_X (x : m.MarkVar) :
    ringEquiv m (MvPolynomial.X x) = markVariable X.2 m x := by
  simp [ringEquiv, markVariable]

/-- The resolution at a crossing and the basis element of its factorization. -/
abbrev crossingState (γ : m.Index n) (c : X.1.Crossing) : Bool × (Fin 2 ⊕ Fin 2) :=
  γ (.inl c)

/-- The basis element on an arc. -/
abbrev arcState (γ : m.Index n) (a : Fin m.linkArcs.length) : Fin 2 :=
  γ (.inr (.inl a))

/-- Whether a row of the translated marking is in the set of rows of a choice. -/
def rowState (γ : m.Index n) : Fin (toLinkMarking X.2 m).numRows → Bool :=
  Fin.append
    (fun q => decide ((finProdFinEquiv.symm q).2 ∈
      crossingGen (crossingState m n γ (finProdFinEquiv.symm q).1).2))
    fun j => decide (arcState m n γ ((arcEquiv m).symm j) = 1)

/-- The row of a crossing. -/
abbrev markedRow (c : X.1.Crossing) (t : Fin 2) : Fin (toLinkMarking X.2 m).numRows :=
  Fin.castAdd _ (finProdFinEquiv (c, t))

/-- The row of an arc. -/
abbrev markedArcRow (a : Fin m.linkArcs.length) : Fin (toLinkMarking X.2 m).numRows :=
  Fin.natAdd _ (arcEquiv m a)

theorem rowState_markedRow (γ : m.Index n) (c : X.1.Crossing) (t : Fin 2) :
    rowState m n γ (markedRow m c t) = decide (t ∈ crossingGen (crossingState m n γ c).2) := by
  rw [rowState]
  refine (Fin.append_left _ _ _).trans ?_
  rw [Equiv.symm_apply_apply]

theorem rowState_markedArcRow (γ : m.Index n) (a : Fin m.linkArcs.length) :
    rowState m n γ (markedArcRow m a) = decide (arcState m n γ a = 1) := by
  rw [rowState]
  refine (Fin.append_right _ _ _).trans ?_
  rw [Equiv.symm_apply_apply]

/-- A row is that of a crossing or of an arc. -/
theorem markedRow_cases (r : Fin (toLinkMarking X.2 m).numRows) :
    (∃ c t, r = markedRow m c t) ∨ ∃ a, r = markedArcRow m a := by
  induction r using Fin.addCases with
  | left q => exact .inl ⟨_, _, (congrArg _ (finProdFinEquiv.apply_symm_apply q)).symm⟩
  | right j => exact .inr ⟨(arcEquiv m).symm j, by rw [markedArcRow, Equiv.apply_symm_apply]⟩

/-- The resolution and the set of rows of a choice. -/
def chainState (γ : m.Index n) :
    Finset (Fin X.1.numCrossings) × Finset (Fin (toLinkMarking X.2 m).numRows) :=
  (Finset.univ.filter fun c => (crossingState m n γ c).1 = true,
    Finset.univ.filter fun r => rowState m n γ r = true)

theorem mem_chainState_fst {γ : m.Index n} {c : X.1.Crossing} :
    c ∈ (chainState m n γ).1 ↔ (crossingState m n γ c).1 = true := by
  simp [chainState]

theorem markedRow_mem_chainState {γ : m.Index n} {c : X.1.Crossing} {t : Fin 2} :
    markedRow m c t ∈ (chainState m n γ).2 ↔ t ∈ crossingGen (crossingState m n γ c).2 := by
  simp [chainState, rowState_markedRow]

theorem markedArcRow_mem_chainState {γ : m.Index n} {a : Fin m.linkArcs.length} :
    markedArcRow m a ∈ (chainState m n γ).2 ↔ arcState m n γ a = 1 := by
  simp [chainState, rowState_markedArcRow]

/-- Every component without crossings has a mark. -/
abbrev AllLoopsMarked : Prop :=
  ∀ l, 0 < m.loopMarks l

variable {m}

theorem isEmpty_marklessLoops (h : AllLoopsMarked m) : IsEmpty (Fin m.marklessLoops.length) := by
  refine ⟨fun q => ?_⟩
  have hq := List.getElem_mem q.2
  simp only [_root_.KhovanovRozansky.Marking.marklessLoops, List.mem_filter,
    decide_eq_true_eq] at hq
  exact (h _).ne' hq.2

variable (m)

/-- The choices are the resolutions with sets of rows. -/
def chainIndexEquiv (h : AllLoopsMarked m) : m.Index n ≃
    Finset (Fin X.1.numCrossings) × Finset (Fin (toLinkMarking X.2 m).numRows) where
  toFun := chainState m n
  invFun x
    | .inl c => ((decide (c ∈ x.1),
        crossingGen.symm (Finset.univ.filter fun t => markedRow m c t ∈ x.2)) :
          Bool × (Fin 2 ⊕ Fin 2))
    | .inr (.inl a) => ((if markedArcRow m a ∈ x.2 then 1 else 0) : Fin 2)
    | .inr (.inr q) => ((isEmpty_marklessLoops h).false q).elim
  left_inv γ := by
    funext r
    rcases r with c | a | q
    · refine Prod.ext ?_ ?_
      · show decide (c ∈ (chainState m n γ).1) = (crossingState m n γ c).1
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact mem_chainState_fst m n
      · refine (Equiv.symm_apply_eq _).2 ?_
        ext t
        simpa using markedRow_mem_chainState m n (γ := γ) (c := c) (t := t)
    · show (if markedArcRow m a ∈ (chainState m n γ).2 then (1 : Fin 2) else 0) = arcState m n γ a
      rw [if_congr (markedArcRow_mem_chainState m n) rfl rfl]
      generalize arcState m n γ a = x
      revert x
      decide
    · exact ((isEmpty_marklessLoops h).false q).elim
  right_inv x := by
    refine Prod.ext ?_ ?_
    · ext c
      simp [mem_chainState_fst]
    · ext r
      rcases markedRow_cases m r with ⟨c, t, rfl⟩ | ⟨a, rfl⟩
      · simp [markedRow_mem_chainState]
      · rw [markedArcRow_mem_chainState]
        simp [arcState]

/-- The place of a factor in the translated code. -/
def translatedPlace : m.Position → ℕ
  | .inl c => c.val
  | .inr (.inl a) => X.1.numCrossings + (arcEquiv m a).val
  | .inr (.inr q) => X.1.numCrossings + (toLinkMarking X.2 m).arcs.length + q.val

/-- The sum of the products over the pairs of factors in the same order in both codes. -/
def pairSum (q : m.Position → ZMod 2) : ZMod 2 :=
  ∑ s, ∑ t, if m.positionEquiv s < m.positionEquiv t ∧ translatedPlace m s < translatedPlace m t
    then q s * q t else 0

/-- The parities of the choices. -/
abbrev parities (γ : m.Index n) (r : m.Position) : ZMod 2 :=
  genParity n (m.kind r) (γ r)

/-- The cohomological degrees of the choices, modulo two. -/
abbrev heights (γ : m.Index n) (r : m.Position) : ZMod 2 :=
  (genHeight n (m.kind r) (γ r) : ZMod 2)

/-- The sign of a choice: reordering the factors and counting signs from the other side. -/
def orderSign (γ : m.Index n) : ℤ :=
  MatrixFactorization.paritySign (pairSum m (parities m n γ) + pairSum m (heights m n γ))

theorem orderSign_mul_self (γ : m.Index n) : orderSign m n γ * orderSign m n γ = 1 :=
  MatrixFactorization.paritySign_mul_self _

/-- The chains of a marked diagram are those of the translated marking. -/
def chainEquiv (h : AllLoopsMarked m) : m.Chain n ≃ₗ[ℚ] (toLinkMarking X.2 m).Chain :=
  haveI : Finite (m.Index n) := Finite.of_equiv _ (chainIndexEquiv m n h).symm
  { toFun v s S := orderSign m n ((chainIndexEquiv m n h).symm (s, S)) •
      ringEquiv m (v ((chainIndexEquiv m n h).symm (s, S)))
    map_add' v w := by
      funext s S
      simp only [Finsupp.add_apply, map_add, smul_add]
      rfl
    map_smul' a v := by
      funext s S
      simp only [Finsupp.smul_apply, Pi.smul_apply, RingHom.id_apply, map_smul]
      exact smul_comm _ _ _
    invFun w := Finsupp.equivFunOnFinite.symm fun γ => orderSign m n γ •
      (ringEquiv m).symm (w (chainIndexEquiv m n h γ).1 (chainIndexEquiv m n h γ).2)
    left_inv v := by
      ext1 γ
      simp [← mul_assoc, ← Int.cast_mul, orderSign_mul_self]
    right_inv w := by
      funext s S
      simp [← mul_assoc, ← Int.cast_mul, orderSign_mul_self] }

theorem chainEquiv_apply (h : AllLoopsMarked m) (v : m.Chain n) (γ : m.Index n) :
    chainEquiv m n h v (chainState m n γ).1 (chainState m n γ).2 =
      orderSign m n γ • ringEquiv m (v γ) :=
  congrArg (fun γ => orderSign m n γ • ringEquiv m (v γ))
    ((chainIndexEquiv m n h).symm_apply_apply γ)

theorem chainEquiv_ext (h : AllLoopsMarked m) {v w : (toLinkMarking X.2 m).Chain}
    (e : ∀ γ, v (chainState m n γ).1 (chainState m n γ).2 =
      w (chainState m n γ).1 (chainState m n γ).2) : v = w := by
  funext s S
  have hs : chainState m n ((chainIndexEquiv m n h).symm (s, S)) = (s, S) :=
    (chainIndexEquiv m n h).apply_symm_apply (s, S)
  simpa [hs] using e ((chainIndexEquiv m n h).symm (s, S))

end Canon.Bridge.KhovanovRozansky
