import Canon.Bridge.Proofs.KhovanovRozansky.MarkedReplace
import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.KeptRows

/-!
# The differentials of the factorizations in the translated cube

With the signs of the choices, the differential of the factorizations of a marked diagram is the
Koszul differential of each resolution of the translated marking.

## Main results

* `Canon.Bridge.KhovanovRozansky.chainEquiv_factorDifferential`: the two differentials agree.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking resolutionBlocks linkOrientation)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genFinset)
open Canon.LinkHomology.KhovanovRozansky (koszulSign koszulDifferential)
open MatrixFactorization (paritySign)

/-- A basis element of a resolution with one of its rows put in or taken out. -/
def flipRow (t : Fin 2) (z : Fin 2 ⊕ Fin 2) : Fin 2 ⊕ Fin 2 :=
  crossingGen.symm (symmDiff (crossingGen z) {t})

/-- The matrices of the two resolutions put in or take out one row. -/
theorem sum_resolutionBlocks {ι : Type} {n : ℕ} (i : Fin 4 → ι) (g : Bool × (Fin 2 ⊕ Fin 2))
    (F : Bool × (Fin 2 ⊕ Fin 2) → MvPolynomial ι ℚ) :
    (∑ h, (if g.1 = h.1 then resolutionBlocks n h.1 (i 0) (i 1) (i 2) (i 3) g.2 h.2 else 0) *
        F h) =
      ∑ t : Fin 2, paritySign (if t = 0 ∧ (1 : Fin 2) ∈ crossingGen g.2 then 1 else 0) •
        ((if t ∈ crossingGen g.2 then crossingFst n g.1 i t else crossingSnd g.1 i t) *
          F (g.1, flipRow t g.2)) := by
  obtain ⟨b, z⟩ := g
  rcases z with z | z <;> fin_cases z <;> cases b <;>
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two,
      resolutionBlocks, crossingFst, crossingSnd, crossingGen,
      _root_.KhovanovRozansky.resolutionZeroMatrices, _root_.KhovanovRozansky.resolutionOneMatrices,
      wideEdgeFirst_eq, wideEdgeSecond_eq, Canon.LinkHomology.KhovanovRozansky.arcPolynomial,
      _root_.KhovanovRozansky.arcPoly, paritySign, flipRow, symmDiff, Finset.sdiff_singleton_eq_erase,
      Canon.LinkHomology.KhovanovRozansky.localIndex] <;>
    ring

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The sign of the code before a factor becomes that of the translation after it. -/
theorem beforeParity_mul_orderSign (r : m.Position) (γ : m.Index n) (g : FactorGen n (m.kind r))
    (hp : genParity n (m.kind r) g + genParity n (m.kind r) (γ r) = 1)
    (hh : (genHeight n (m.kind r) (γ r) : ZMod 2) + (genHeight n (m.kind r) g : ZMod 2) = 0) :
    orderSign m n γ * paritySign (beforeSum m (parities m n γ) r) =
      paritySign (afterSum m (parities m n γ) r) *
        orderSign m n (open Classical in Function.update γ r g) := by
  classical
  have h := passSign_mul_orderSign m n r γ g
  rw [passSign_eq, Int.cast_sub, CharTwo.sub_eq_add, hp, hh, one_mul, one_mul, zero_mul,
    zero_mul, add_zero, add_zero] at h
  exact h

/-- The variables next to a crossing as variables of the translated marking. -/
theorem ringEquiv_crossingMark (c : X.1.Crossing) (k : Fin 4) :
    ringEquiv m (MvPolynomial.X (m.nearMark (linkOrientation X.1 X.2)
        (Sum.inl (c, _root_.KhovanovRozansky.outIndex (linkOrientation X.1 X.2) c +
          ![1, 0, 3, 2] k)))) =
      (toLinkMarking X.2 m).cornerVariable c k :=
  (ringEquiv_X m _).trans (cornerVariable_toLinkMarking X.2 m c k).symm

/-- The marks next to a crossing. -/
abbrev crossingIndex (c : X.1.Crossing) : Fin 4 → m.MarkVar := fun k =>
  m.nearMark (linkOrientation X.1 X.2)
    (Sum.inl (c, _root_.KhovanovRozansky.outIndex (linkOrientation X.1 X.2) c + ![1, 0, 3, 2] k))

theorem dEntry_crossing (c : X.1.Crossing) (g h : Bool × (Fin 2 ⊕ Fin 2)) :
    m.dEntry n (.inl c) g h =
      if g.1 = h.1 then resolutionBlocks n h.1 (crossingIndex m c 0) (crossingIndex m c 1)
        (crossingIndex m c 2) (crossingIndex m c 3) g.2 h.2 else 0 := by
  simp only [_root_.KhovanovRozansky.LinkMarking.dEntry,
    _root_.KhovanovRozansky.complex.crossingMarks, crossingIndex]
  simp

theorem first_markedRow (c : X.1.Crossing) (t : Fin 2) (γ : m.Index n) :
    (toLinkMarking X.2 m).first n (chainState m n γ).1 (markedRow m c t) =
      ringEquiv m (crossingFst n (crossingState m n γ c).1 (crossingIndex m c) t) := by
  refine Eq.trans ?_ (Canon.LinkHomology.KhovanovRozansky.Marking.map_crossingFirst
    (ringEquiv m).toRingEquiv.toRingHom n (P := (crossingState m n γ c).1 = true)
    (x := fun k => MvPolynomial.X (crossingIndex m c k))
    (x' := (toLinkMarking X.2 m).cornerVariable c) (ringEquiv_crossingMark m c) t).symm
  refine (Fin.append_left _ _ _).trans ?_
  erw [Equiv.symm_apply_apply]
  exact congrFun (if_congr (mem_chainState_fst m n) rfl rfl) t

theorem second_markedRow (c : X.1.Crossing) (t : Fin 2) (γ : m.Index n) :
    (toLinkMarking X.2 m).second (chainState m n γ).1 (markedRow m c t) =
      ringEquiv m (crossingSnd (crossingState m n γ c).1 (crossingIndex m c) t) := by
  refine Eq.trans ?_ (Canon.LinkHomology.KhovanovRozansky.Marking.map_crossingSecond
    (ringEquiv m).toRingEquiv.toRingHom (P := (crossingState m n γ c).1 = true)
    (x := fun k => MvPolynomial.X (crossingIndex m c k))
    (x' := (toLinkMarking X.2 m).cornerVariable c) (ringEquiv_crossingMark m c) t).symm
  refine (Fin.append_left _ _ _).trans ?_
  erw [Equiv.symm_apply_apply]
  exact congrFun (if_congr (mem_chainState_fst m n) rfl rfl) t

theorem first_markedArcRow (a : Fin m.linkArcs.length) (γ : m.Index n) :
    (toLinkMarking X.2 m).first n (chainState m n γ).1 (markedArcRow m a) =
      ringEquiv m (_root_.KhovanovRozansky.arcPoly n (MvPolynomial.X (m.linkArcs.get a).2)
        (MvPolynomial.X (m.linkArcs.get a).1)) := by
  refine (Fin.append_right _ _ _).trans ?_
  rw [get_arcEquiv m]
  simp [Canon.LinkHomology.KhovanovRozansky.arcPolynomial, _root_.KhovanovRozansky.arcPoly,
    arcVariables, ringEquiv_X]

theorem second_markedArcRow (a : Fin m.linkArcs.length) (γ : m.Index n) :
    (toLinkMarking X.2 m).second (chainState m n γ).1 (markedArcRow m a) =
      ringEquiv m (MvPolynomial.X (m.linkArcs.get a).2 - MvPolynomial.X (m.linkArcs.get a).1) := by
  refine (Fin.append_right _ _ _).trans ?_
  rw [get_arcEquiv m]
  simp [arcVariables, ringEquiv_X]

open Classical in
/-- The part of the differential of the factorizations at an arc. -/
theorem chainEquiv_dEntry_arc (hm : AllLoopsMarked m) (v : m.Chain n) (γ : m.Index n)
    (a : Fin m.linkArcs.length) :
    orderSign m n γ • ringEquiv m (paritySign (beforeSum m (parities m n γ) (.inr (.inl a))) •
        ∑ h ∈ genFinset n (m.kind (.inr (.inl a))),
          m.dEntry n (.inr (.inl a)) (γ (.inr (.inl a))) h *
            v (Function.update γ (.inr (.inl a)) h)) =
      koszulSign (chainState m n γ).2 (markedArcRow m a) *
        (if markedArcRow m a ∈ (chainState m n γ).2 then
          (toLinkMarking X.2 m).first n (chainState m n γ).1 (markedArcRow m a)
        else (toLinkMarking X.2 m).second (chainState m n γ).1 (markedArcRow m a)) *
        chainEquiv m n hm v (chainState m n γ).1
          (symmDiff (chainState m n γ).2 {markedArcRow m a}) := by
  let g := arcState m n γ a
  let g' : Fin 2 := if g = 1 then 0 else 1
  have hsum : ∀ F : Fin 2 → MvPolynomial m.MarkVar ℚ,
      (∑ h ∈ genFinset n (m.kind (.inr (.inl a))), m.dEntry n (.inr (.inl a)) (γ (.inr (.inl a))) h *
        F h) =
      (if g = 1 then _root_.KhovanovRozansky.arcPoly n (MvPolynomial.X (m.linkArcs.get a).2)
          (MvPolynomial.X (m.linkArcs.get a).1)
        else MvPolynomial.X (m.linkArcs.get a).2 - MvPolynomial.X (m.linkArcs.get a).1) * F g' := by
    intro F
    show ∑ h : Fin 2, (!![0, _; _, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial m.MarkVar ℚ)) g h *
      F h = _
    simp only [g']
    generalize g = g
    fin_cases g <;> simp [Fin.sum_univ_two]
  have hstate : chainState m n (Function.update γ (.inr (.inl a)) g') =
      ((chainState m n γ).1, symmDiff (chainState m n γ).2 {markedArcRow m a}) := by
    rw [chainState_update_arc]
    refine Prod.ext rfl (Finset.ext fun r => ?_)
    by_cases hr : r = markedArcRow m a
    · subst hr
      simp only [mem_setMem, Finset.mem_symmDiff, markedArcRow_mem_chainState, if_true,
        Finset.mem_singleton, g', g, decide_eq_true_eq]
      rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (arcState m n γ a) with e | e <;>
        simp [e]
    · simp [mem_setMem, Finset.mem_symmDiff, hr]
  have hT := chainEquiv_apply m n hm v (Function.update γ (.inr (.inl a)) g')
  rw [hstate] at hT
  have hdiff : genParity n (m.kind (.inr (.inl a))) g' +
      genParity n (m.kind (.inr (.inl a))) (γ (.inr (.inl a))) = 1 :=
    (show ∀ g : Fin 2,
      ((((if g = 1 then 0 else 1 : Fin 2)) : ℕ) : ZMod 2) + ((g : ℕ) : ZMod 2) = 1 by decide) g
  rw [hT, koszulSign_markedArcRow m n hm γ a, first_markedArcRow, second_markedArcRow,
    if_congr (markedArcRow_mem_chainState m n) rfl rfl, ← apply_ite (ringEquiv m)]
  rw [hsum fun h => v (Function.update γ (.inr (.inl a)) h), map_zsmul, map_mul, smul_smul]
  erw [beforeParity_mul_orderSign m n (.inr (.inl a)) γ g' hdiff (CharTwo.add_self_eq_zero _)]
  simp only [zsmul_eq_mul, Int.cast_mul]
  ring

open Classical in
/-- The differentials of the factorizations agree. -/
theorem chainEquiv_factorDifferential (hm : AllLoopsMarked m) (v : m.Chain n) :
    chainEquiv m n hm (m.factorDifferential n v) =
      (toLinkMarking X.2 m).totalDifferential n (chainEquiv m n hm v) := by
  refine chainEquiv_ext m n hm fun γ => ?_
  rw [chainEquiv_apply, m.factorDifferential_apply n v γ, sum_positions m hm]
  refine Eq.trans ?_ (Canon.LinkHomology.KhovanovRozansky.koszulDifferential_apply' _ _ _ _).symm
  rw [sum_markedRows, map_add, map_sum, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_)
    (Finset.sum_congr rfl fun a _ => ?_)
  · let z := (crossingState m n γ c).2
    let b := (crossingState m n γ c).1
    have hstate : ∀ t : Fin 2,
        chainState m n (Function.update γ (.inl c) ((b, flipRow t z) : Bool × (Fin 2 ⊕ Fin 2))) =
          ((chainState m n γ).1, symmDiff (chainState m n γ).2 {markedRow m c t}) := by
      intro t
      rw [chainState_update_crossing]
      refine Prod.ext (setMem_eq_self ?_) (Finset.ext fun r => ?_)
      · rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact mem_chainState_fst m n
      · have h01 : markedRow m c 0 ≠ markedRow m c 1 := fun e =>
          absurd (markedRow_injective m e).2 (by decide)
        by_cases h0 : r = markedRow m c 0
        · subst h0
          fin_cases t <;>
            simp [crossingRowsSet, mem_setMem, Finset.mem_symmDiff, markedRow_mem_chainState,
              flipRow, z, h01]
        by_cases h1 : r = markedRow m c 1
        · subst h1
          fin_cases t <;>
            simp [crossingRowsSet, mem_setMem, Finset.mem_symmDiff, markedRow_mem_chainState,
              flipRow, z, h01.symm]
        fin_cases t <;> simp [crossingRowsSet, mem_setMem, Finset.mem_symmDiff, h0, h1]
    have hdiff : ∀ t : Fin 2,
        genParity n (m.kind (.inl c)) ((b, flipRow t z) : Bool × (Fin 2 ⊕ Fin 2)) +
          genParity n (m.kind (.inl c)) (γ (.inl c)) = 1 :=
      fun t => (show ∀ (t : Fin 2) (z : Fin 2 ⊕ Fin 2),
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) (flipRow t z) +
          Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) z = 1 by decide) t z
    have hterm : ∀ t : Fin 2,
        orderSign m n γ • ringEquiv m (paritySign (beforeSum m (parities m n γ) (.inl c)) •
          paritySign (if t = 0 ∧ (1 : Fin 2) ∈ crossingGen z then 1 else 0) •
          ((if t ∈ crossingGen z then crossingFst n b (crossingIndex m c) t
              else crossingSnd b (crossingIndex m c) t) *
            v (Function.update γ (.inl c) ((b, flipRow t z) : Bool × (Fin 2 ⊕ Fin 2))))) =
          koszulSign (chainState m n γ).2 (markedRow m c t) *
            (if markedRow m c t ∈ (chainState m n γ).2 then
              (toLinkMarking X.2 m).first n (chainState m n γ).1 (markedRow m c t)
            else (toLinkMarking X.2 m).second (chainState m n γ).1 (markedRow m c t)) *
            chainEquiv m n hm v (chainState m n γ).1
              (symmDiff (chainState m n γ).2 {markedRow m c t}) := by
      intro t
      have hT := chainEquiv_apply m n hm v
        (Function.update γ (.inl c) ((b, flipRow t z) : Bool × (Fin 2 ⊕ Fin 2)))
      rw [hstate t] at hT
      rw [hT, koszulSign_markedRow m n hm γ c t, first_markedRow, second_markedRow,
        if_congr (markedRow_mem_chainState m n) rfl rfl, ← apply_ite (ringEquiv m), map_zsmul,
        map_zsmul, map_mul, smul_smul, smul_smul,
        beforeParity_mul_orderSign m n (.inl c) γ ((b, flipRow t z) : Bool × (Fin 2 ⊕ Fin 2))
          (hdiff t) (CharTwo.add_self_eq_zero _)]
      simp only [zsmul_eq_mul, Int.cast_mul, paritySign_mul, b, z]
      ring
    refine Eq.trans ?_ (Fin.sum_univ_two (f := fun t => koszulSign (chainState m n γ).2 (markedRow m c t) *
      (if markedRow m c t ∈ (chainState m n γ).2 then
        (toLinkMarking X.2 m).first n (chainState m n γ).1 (markedRow m c t)
      else (toLinkMarking X.2 m).second (chainState m n γ).1 (markedRow m c t)) *
      chainEquiv m n hm v (chainState m n γ).1
        (symmDiff (chainState m n γ).2 {markedRow m c t})))
    refine Eq.trans ?_ (Finset.sum_congr rfl fun t _ => hterm t)
    rw [← Finset.smul_sum, ← map_sum, ← Finset.smul_sum]
    refine congrArg (fun x => orderSign m n γ • ringEquiv m x) (congrArg _ ?_)
    refine Eq.trans ?_ (sum_resolutionBlocks (crossingIndex m c) (b, z)
      fun h => v (Function.update γ (.inl c) h))
    exact Finset.sum_congr rfl fun h _ => congrArg (· * _) (dEntry_crossing m n c _ _)
  · exact chainEquiv_dEntry_arc m n hm v γ a

end Canon.Bridge.KhovanovRozansky
