import Canon.Bridge.Proofs.KhovanovRozansky.MarkedSigns
import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.KeptRows

/-!
# Erasing marks, seen from the translated code

Erasing the marks of a marked diagram is, up to one sign for each marking, a map of the chains of
the translated code with one mark on each arc and circle after the translated erasing that keeps
the closing arcs.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.projection`: the map of the chains of the translated code to
  those of the minimal marking.

## Main results

* `Canon.Bridge.KhovanovRozansky.projection_forgetAlong`: the comparison.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (LinkMarking minimalMarking minimalMarking_marks_pos linkOrientation)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight loopExponent markImage survivor)
open Canon.LinkHomology.KhovanovRozansky (CubeChain MarkRing Mark)
open MatrixFactorization (paritySign)

variable {X : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

variable (X) in
/-- The variable of a mark of the translated code when the marks are erased. -/
def plainImage : Mark (X.1.toLinkDiagram X.2) → Fin X.1.loops ⊕ (minimalMarking X).MarkVar :=
  Sum.elim (fun y => .inr ((minimalMarking X).arcMark (linkOrientation X.1 X.2)
    ⟨Sum.inl (X.1.slotDart X.2 y.1), (X.1.out_slotDart X.2 y.1).trans y.2⟩
    ⟨0, minimalMarking_marks_pos X
      ⟨Sum.inl (X.1.slotDart X.2 y.1), (X.1.out_slotDart X.2 y.1).trans y.2⟩⟩)) fun l => .inl l

variable (X) in
/-- The rows that survive over a basis element of the minimal marking. -/
def keptRows (μ : (minimalMarking X).Index n) :
    Finset (Fin (Canon.LinkHomology.KhovanovRozansky.numRows (X.1.toLinkDiagram X.2))) :=
  let f : Fin (Canon.LinkHomology.KhovanovRozansky.numRows (X.1.toLinkDiagram X.2)) → Bool :=
    Fin.append (fun q => decide ((finProdFinEquiv.symm q).2 ∈ crossingGen
      (show Bool × (Fin 2 ⊕ Fin 2) from μ (.inl (finProdFinEquiv.symm q).1)).2)) fun _ => true
  Finset.univ.filter fun r => f r = true

variable (X) in
/-- The wide edges of a basis element of the minimal marking. -/
def keptWide (μ : (minimalMarking X).Index n) : Finset (Fin X.1.numCrossings) :=
  Finset.univ.filter fun c => (show Bool × (Fin 2 ⊕ Fin 2) from μ (.inl c)).1 = true

/-- The sum of the products over the pairs of crossings. -/
def crossingPairs (q : X.1.Crossing → ZMod 2) : ZMod 2 :=
  ∑ c, ∑ c', if c < c' then q c * q c' else 0

variable (X) in
/-- The sign of a basis element of the minimal marking. -/
def minimalSign (μ : (minimalMarking X).Index n) : ℤ :=
  let p : X.1.Crossing → ZMod 2 := fun c =>
    genParity n ((minimalMarking X).kind (.inl c)) (μ (.inl c))
  paritySign (crossingPairs p + (∑ c, p c) * (X.1.loops : ZMod 2) +
    crossingPairs fun c => (genHeight n ((minimalMarking X).kind (.inl c)) (μ (.inl c)) : ZMod 2))

instance finite_minimalIndex : Finite ((minimalMarking X).Index n) := by
  have : ∀ r : (minimalMarking X).Position,
      Finite (_root_.KhovanovRozansky.FactorGen n ((minimalMarking X).kind r)) := by
    rintro (c | a | q) <;>
      dsimp only [_root_.KhovanovRozansky.LinkMarking.kind, _root_.KhovanovRozansky.FactorGen] <;>
      infer_instance
  infer_instance

variable (X) in
/-- The chains of the translated code to those of the minimal marking. -/
def projection : CubeChain (X.1.toLinkDiagram X.2) →ₗ[ℚ] (minimalMarking X).Chain n where
  toFun w := Finsupp.equivFunOnFinite.symm fun μ => minimalSign X n μ •
    (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.rename (plainImage X)
      (w (keptWide X n μ) (keptRows X n μ)))).coeff (loopExponent n μ)
  map_add' v w := Finsupp.ext fun μ => by
    show minimalSign X n μ • MvPolynomial.coeff _ (MvPolynomial.sumAlgEquiv ℚ _ _
      (MvPolynomial.rename (plainImage X)
        (v (keptWide X n μ) (keptRows X n μ) + w (keptWide X n μ) (keptRows X n μ)))) = _
    rw [map_add, map_add, MvPolynomial.coeff_add, smul_add]
    rfl
  map_smul' r w := Finsupp.ext fun μ => by
    show minimalSign X n μ • MvPolynomial.coeff _ (MvPolynomial.sumAlgEquiv ℚ _ _
      (MvPolynomial.rename (plainImage X) (r • w (keptWide X n μ) (keptRows X n μ)))) = _
    rw [map_smul, map_smul, MvPolynomial.coeff_smul, smul_comm]
    rfl

variable (X) in
theorem mem_keptRows_crossing (μ : (minimalMarking X).Index n) (c : X.1.Crossing) (t : Fin 2) :
    Fin.castAdd _ (finProdFinEquiv (c, t)) ∈ keptRows X n μ ↔
      t ∈ crossingGen (show Bool × (Fin 2 ⊕ Fin 2) from μ (.inl c)).2 := by
  refine (@Finset.mem_filter _ _ (_) _ _).trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
  refine (Iff.of_eq (congrArg (· = true) (Fin.append_left _ _ _))).trans
    (decide_eq_true_iff.trans (Iff.of_eq ?_))
  exact congrArg (fun p : X.1.Crossing × Fin 2 =>
    p.2 ∈ crossingGen (show Bool × (Fin 2 ⊕ Fin 2) from μ (.inl p.1)).2)
    (finProdFinEquiv.symm_apply_apply (c, t))

variable (X) in
theorem mem_keptRows_circle (μ : (minimalMarking X).Index n) (l : Fin X.1.loops) :
    Fin.natAdd _ l ∈ keptRows X n μ := by
  exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, Fin.append_right _ _ l⟩

theorem projection_apply (w : CubeChain (X.1.toLinkDiagram X.2))
    (μ : (minimalMarking X).Index n) :
    projection X n w μ = minimalSign X n μ •
      (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.rename (plainImage X)
        (w (keptWide X n μ) (keptRows X n μ)))).coeff (loopExponent n μ) :=
  rfl

variable (m : LinkMarking X)

/-- Erasing the marks of a code and of its translation agree. -/
theorem collapse_eq_plainImage (p : MvPolynomial m.MarkVar ℚ) :
    m.collapse p = MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.rename (plainImage X)
      (Canon.LinkHomology.KhovanovRozansky.LinkMarking.collapse (toLinkMarking X.2 m)
        (ringEquiv m p))) := by
  rw [_root_.KhovanovRozansky.LinkMarking.collapse_eq_rename]
  refine congrArg _ ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show ringEquiv m (MvPolynomial.C a) = _ from (ringEquiv m).commutes a]
    simp [Canon.LinkHomology.KhovanovRozansky.LinkMarking.collapse, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, ringEquiv_X, markVariable,
      Canon.LinkHomology.KhovanovRozansky.LinkMarking.collapse_X, MvPolynomial.rename_X,
      MvPolynomial.rename_X]
    obtain ⟨u, rfl⟩ := (internalMarkEquiv X.2 m).surjective x
    rw [Equiv.symm_apply_apply]
    rcases u with ⟨⟨y | i, hy⟩, k⟩ | ⟨l, k⟩
    · rfl
    · exact i.elim0
    · rfl

variable {m} (hm : AllLoopsMarked m)

include hm in
theorem exists_closingArc (l : Fin X.1.loops) :
    ∃ a, m.linkArcs.get a = (m.loopMark (linkOrientation X.1 X.2) l ⟨m.loopMarks l - 1,
        Nat.sub_lt (hm l) one_pos⟩, m.loopMark (linkOrientation X.1 X.2) l ⟨0, hm l⟩) := by
  refine List.get_of_mem (List.mem_append_right _ (List.mem_flatten.2
    ⟨_, List.mem_ofFn.2 ⟨l, rfl⟩, List.mem_ofFn.2 ⟨⟨m.loopMarks l - 1, Nat.sub_lt (hm l) one_pos⟩,
      Prod.ext rfl (congrArg (m.loopMark _ l) (Fin.ext ?_))⟩⟩))
  have key : ∀ (N : ℕ) (hN : N - 1 < N), ((finRotate N ⟨N - 1, hN⟩ : Fin N) : ℕ) = 0 := by
    rintro (_ | N) hN
    · exact absurd hN (by omega)
    · simp [finRotate_apply, Fin.val_add]
  exact key _ _

/-- The row of the arc that closes a component without crossings. -/
def closingChoice (l : Fin (X.1.toLinkDiagram X.2).numFreeCircles) :
    Fin (toLinkMarking X.2 m).arcs.length :=
  arcEquiv m (exists_closingArc hm l).choose

theorem arcs_closingChoice (l : Fin X.1.loops) :
    ((toLinkMarking X.2 m).arcs.get (closingChoice hm l)).2 =
      MvPolynomial.X (.inr ⟨l, ⟨m.loopMarks l - 1, Nat.sub_lt (hm l) one_pos⟩⟩) := by
  show ((toLinkMarking X.2 m).arcs.get (arcEquiv m _)).2 = _
  rw [get_arcEquiv, (exists_closingArc hm l).choose_spec]
  exact (congrArg (markVariable X.2 m)
    (internalMarkEquiv_inr X.2 m l _).symm).trans (markVariable_internalMarkEquiv X.2 m _)

theorem isCircleChoice_closingChoice :
    Canon.LinkHomology.KhovanovRozansky.LinkMarking.IsCircleChoice (μ := toLinkMarking X.2 m)
      (closingChoice hm) :=
  fun l => ⟨_, arcs_closingChoice hm l⟩

theorem isClosingArc_iff (a : Fin m.linkArcs.length) :
    m.IsClosingArc a ↔ ∃ l, closingChoice hm l = arcEquiv m a := by
  constructor
  · rintro ⟨l, first, last, -, hla, he⟩
    refine ⟨l, Canon.LinkHomology.KhovanovRozansky.LinkMarking.arc_ext _ ?_⟩
    obtain rfl : last = ⟨m.loopMarks l - 1, Nat.sub_lt (hm l) one_pos⟩ := Fin.ext (by simp; omega)
    refine (arcs_closingChoice hm l).trans ?_
    rw [get_arcEquiv, he]
    exact ((congrArg (markVariable X.2 m) (internalMarkEquiv_inr X.2 m l _).symm).trans
      (markVariable_internalMarkEquiv X.2 m _)).symm
  · rintro ⟨l, hl⟩
    obtain rfl := (arcEquiv m).injective hl
    exact ⟨l, _, _, rfl, Nat.sub_add_cancel (hm l), (exists_closingArc hm l).choose_spec⟩

/-- The rows of the surviving choice. -/
theorem image_keptRows (μ : (minimalMarking X).Index n) :
    (keptRows X n μ).image
        (Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong (toLinkMarking X.2 m)
          (closingChoice hm)) = (chainState m n (m.survivor n hm μ)).2 := by
  classical
  ext r
  rw [Finset.mem_image]
  rcases markedRow_cases m r with ⟨c, t, rfl⟩ | ⟨a, rfl⟩
  · rw [markedRow_mem_chainState]
    constructor
    · rintro ⟨u, hu, he⟩
      induction u using Fin.addCases with
      | left q =>
        rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_castAdd] at he
        obtain rfl := Fin.castAdd_injective _ _ he
        exact (mem_keptRows_crossing X n μ c t).1 hu
      | right l =>
        rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_natAdd] at he
        have h1 := (finProdFinEquiv (c, t)).isLt
        have h2 : (_ : ℕ) = _ := congrArg Fin.val he
        simp only [markedRow, Fin.val_natAdd, Fin.val_castAdd] at h2
        omega
    · intro h
      exact ⟨Fin.castAdd _ (finProdFinEquiv (c, t)), (mem_keptRows_crossing X n μ c t).2 h,
        Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_castAdd _⟩
  · rw [markedArcRow_mem_chainState]
    have hs : arcState m n (m.survivor n hm μ) a = 1 ↔ m.IsClosingArc a := by
      show (if m.IsClosingArc a then (1 : Fin 2) else 0) = 1 ↔ _
      split <;> simp [*]
    rw [hs, isClosingArc_iff hm]
    constructor
    · rintro ⟨u, -, he⟩
      induction u using Fin.addCases with
      | left q =>
        rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_castAdd] at he
        have h1 := q.isLt
        have h2 : (_ : ℕ) = _ := congrArg Fin.val he
        simp only [markedArcRow, Fin.val_natAdd, Fin.val_castAdd] at h2
        have hN : (X.1.toLinkDiagram X.2).numCrossings = X.1.numCrossings := rfl
        have hV : (VirtualTangleDiagram.ofLinkDiagram (X.1.toLinkDiagram X.2)).numCrossings =
          X.1.numCrossings := rfl
        omega
      | right l =>
        rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_natAdd] at he
        exact ⟨l, (Fin.natAdd_inj _).1 he⟩
    · rintro ⟨l, hl⟩
      refine ⟨Fin.natAdd _ l, ?_, ?_⟩
      · exact mem_keptRows_circle X n μ l
      · rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_natAdd, hl]

/-- The wide edges of the surviving choice. -/
theorem chainState_survivor_fst (μ : (minimalMarking X).Index n) :
    (chainState m n (m.survivor n hm μ)).1 = keptWide X n μ :=
  rfl

variable (m) in
open Classical in
/-- The sign of the closing arcs in the two orders. -/
def closingSign : ℤ :=
  paritySign (∑ a, ∑ b,
    if m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inr (.inl b)) ∧
        translatedPlace m (.inr (.inl a)) < translatedPlace m (.inr (.inl b)) then
      (if m.IsClosingArc a then 1 else 0) * (if m.IsClosingArc b then 1 else 0) else 0)

include hm in
/-- The pairs of factors in the same order, by kinds. -/
theorem pairSum_split (q : m.Position → ZMod 2) :
    pairSum m q = crossingPairs (fun c => q (.inl c)) +
      (∑ c : X.1.Crossing, q (.inl c)) * (∑ a, q (.inr (.inl a))) +
      ∑ a, ∑ b, if m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inr (.inl b)) ∧
        translatedPlace m (.inr (.inl a)) < translatedPlace m (.inr (.inl b)) then
          q (.inr (.inl a)) * q (.inr (.inl b)) else 0 := by
  unfold pairSum crossingPairs
  simp only [sum_positions m hm, Finset.sum_add_distrib]
  have hlt : ∀ (c : X.1.Crossing) (a : Fin m.linkArcs.length),
      (m.positionEquiv (.inl c) < m.positionEquiv (.inr (.inl a)) ∧
        translatedPlace m (.inl c) < translatedPlace m (.inr (.inl a))) ∧
      ¬m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inl c) := by
    intro c a
    rw [Fin.lt_def, Fin.lt_def]
    simp [_root_.KhovanovRozansky.LinkMarking.positionEquiv, translatedPlace]
    omega
  have hcc : ∀ c c' : X.1.Crossing, (m.positionEquiv (.inl c) < m.positionEquiv (.inl c') ∧
      translatedPlace m (.inl c) < translatedPlace m (.inl c')) ↔ c < c' := by
    intro c c'
    rw [Fin.lt_def, Fin.lt_def]
    simp [_root_.KhovanovRozansky.LinkMarking.positionEquiv, translatedPlace]
  have h1 : ∀ c a, (if m.positionEquiv (.inl c) < m.positionEquiv (.inr (.inl a)) ∧
      translatedPlace m (.inl c) < translatedPlace m (.inr (.inl a)) then
        q (.inl c) * q (.inr (.inl a)) else 0) = q (.inl c) * q (.inr (.inl a)) :=
    fun c a => if_pos (hlt c a).1
  have h2 : ∀ a c, (if m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inl c) ∧
      translatedPlace m (.inr (.inl a)) < translatedPlace m (.inl c) then
        q (.inr (.inl a)) * q (.inl c) else 0) = 0 :=
    fun a c => if_neg fun h => (hlt c a).2 h.1
  simp only [h1, h2, hcc, Finset.sum_mul_sum, Finset.sum_const_zero, zero_add, add_assoc]

/-- The sign of the surviving choice. -/
theorem orderSign_survivor (μ : (minimalMarking X).Index n) :
    orderSign m n (m.survivor n hm μ) = closingSign m * minimalSign X n μ := by
  classical
  have hp : ∀ a, parities m n (m.survivor n hm μ) (.inr (.inl a)) =
      if m.IsClosingArc a then 1 else 0 := fun a => by
    show ((((if m.IsClosingArc a then 1 else 0) : Fin 2) : ℕ) : ZMod 2) = _
    split <;> simp
  have hh : ∀ a, heights m n (m.survivor n hm μ) (.inr (.inl a)) = 0 := fun _ => Int.cast_zero
  have hcard : (∑ a, if m.IsClosingArc a then (1 : ZMod 2) else 0) = X.1.loops := by
    rw [Finset.sum_boole, _root_.KhovanovRozansky.LinkMarking.card_isClosingArc hm]
  rw [orderSign, closingSign, minimalSign, ← paritySign_mul, pairSum_split hm, pairSum_split hm]
  simp only [hp, hh, hcard, mul_zero, Finset.sum_const_zero, add_zero, ite_self]
  refine congrArg paritySign ?_
  simp only [parities, heights, survivor]
  ring

/-- Erasing the marks is the projection of the translated erasing along the closing arcs. -/
theorem projection_forgetAlong (v : m.Chain n) :
    projection X n (Canon.LinkHomology.KhovanovRozansky.LinkMarking.forgetAlong
        (toLinkMarking X.2 m) (closingChoice hm) (chainEquiv m n hm v)) =
      closingSign m • m.forget n v := by
  refine Finsupp.ext fun μ => ?_
  rw [projection_apply, Finsupp.smul_apply, _root_.KhovanovRozansky.LinkMarking.forget_apply hm,
    collapse_eq_plainImage m]
  show minimalSign X n μ • (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.rename (plainImage X)
    (Canon.LinkHomology.KhovanovRozansky.LinkMarking.collapse (toLinkMarking X.2 m)
      (chainEquiv m n hm v (keptWide X n μ) ((keptRows X n μ).image _))))).coeff _ = _
  rw [image_keptRows n hm μ, ← chainState_survivor_fst n hm μ, chainEquiv_apply,
    orderSign_survivor n hm μ]
  simp only [map_zsmul, MvPolynomial.coeff_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [mul_left_comm]
  unfold minimalSign
  rw [MatrixFactorization.paritySign_mul_self, mul_one]

theorem closingSign_mul_self : closingSign m * closingSign m = 1 := by
  classical
  exact MatrixFactorization.paritySign_mul_self _

end Canon.Bridge.KhovanovRozansky
