/-
Coherent orientations of normal forms are kept by full turns of the first coordinate.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CoherentSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameMaps
import Canon.Lemmas.FloerAnalysis.SquareStrip.PhaseTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLines

/-!
# Coherent orientations and full turns

A full turn of the first coordinate along the interval carries the normal forms on the strip to
normal forms whose ends are shifted.  Coherent orientations are invariant under these turns, so they
are coherent signs of operators which are kept by the turns.

## Main result

* `FloerAnalysis.Orientation.IsSignSystem.exists_isTurnedLine`: **coherent orientations** are signs
  which are kept by full turns.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer SingularInstanton
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

/-- Operators which read a border are carried to ones which read the changed border. -/
private theorem Realisation.Reads.changed {U T W E : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q Q' : Set (U → ℝ)}
    {R : Realisation U0 T0 Q0 W E} {L : W →L[ℝ] E} {b : Border U T}
    {S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)} (h : R.Reads L b S)
    (C : SectionChange U0 T0 Q U0 T0 Q') {V : W ≃L[ℝ] W} {N : E ≃L[ℝ] E}
    (hN : ∀ f : T0, N (R.tgt f) = R.tgt ⟨C.out f, C.bijOn_out.mapsTo f.2⟩)
    (hV : ∀ u : U0, V.symm (R.emb u) = R.emb ⟨C.back u, C.bijOn_back.mapsTo u.2⟩) :
    R.Reads (N.toContinuousLinearMap ∘L L ∘L V.symm.toContinuousLinearMap)
      (b.transport C.out C.back) (carried V N S) where
  mem j := C.bijOn_out.mapsTo (h.mem j)
  fst_eq x p := by
    refine (congrArg N (h.fst_eq (V.symm x) p)).trans ?_
    rw [map_add, map_sum]
    refine congrArg (N (L (V.symm x)) + ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact (map_smul N _ _).trans (congrArg (p j • ·) (hN _))
  isInvertible := isInvertible_carried h.isInvertible
  exists_lastMap := by
    obtain ⟨A, hA, hA'⟩ := h.exists_lastMap
    refine ⟨A, hA, fun u p y hy => ?_⟩
    have h1 : (N (S (V.symm (R.emb u), p)).1, (S (V.symm (R.emb u), p)).2) = (0, y) := hy
    rw [hV] at h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact hA' ⟨C.back u, C.bijOn_back.mapsTo u.2⟩ p y
      (Prod.ext ((map_eq_zero_iff N N.injective).1 h2) h3)

variable {d : ℕ} {φ φ' : ℝ →ᵇ ℝ}

/-- Full turns of the first coordinate, as multiplication at each time. -/
private theorem isFieldTerm_phaseTurn (k : ℤ) (hφ : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s) :
    IsFieldTerm (fun q => TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1)
      (.const ℝ (phaseTurn (shiftEnd k 0) φ).1) := by
  intro t f g hf
  filter_upwards [coeFn_fibreMul (phaseField (shiftEnd k 0) φ) f, hf,
    ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
  refine h1.trans ?_
  rw [h2, phaseField_apply, hφ s hs]
  refine congrArg (hermitian d) ?_
  rw [add_apply, add_sub_cancel_right]
  change _ = -(Complex.I • Complex.I • TR.endRotation _ s (g s))
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- Full turns of right-hand sides. -/
private theorem fibreMul_squareTarget_phaseTurn (hφ : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s)
    (f : targetSubmodule d) :
    fibreMul volume 2 (constTurn (phaseTurn (shiftEnd (-1) 0) φ)).1 (squareTarget d f) =
      squareTarget d ⟨(turnChange d 1).out f, (turnChange d 1).bijOn_out.mapsTo f.2⟩ :=
  (isFieldTerm_phaseTurn (-1) hφ).fibreMul_squareTarget (hasBoundedDeriv_endRotation _)
    (fun p _ => ContinuousLinearMap.ext fun v => TR.endRotation_smul_I _ p.1 v) f

/-- The potential turned once. -/
private theorem turnPotential_one (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    turnPotential 1 S q = TR.endRotation (shiftEnd (-1) 0) q.1 * S q *
      TR.endRotation (shiftEnd (-1) 0) (-q.1) - diagI (shiftEnd (-1) 0) := by
  have h1 : TR.endRotation (shiftEnd 1 (0 : Fin d → ℝ)) q.1 =
      TR.endRotation (shiftEnd (-1) 0) (-q.1) := by
    ext v k
    simp only [TR.endRotation_apply, shiftEnd]
    split <;> simp
  have h2 : diagI (shiftEnd 1 (0 : Fin d → ℝ)) = -diagI (shiftEnd (-1) 0) := by
    ext v k
    simp only [diagI, CR.diagTerm_apply, neg_apply, Pi.neg_apply, shiftEnd]
    split <;> simp
  rw [turnPotential, h1, h2, sub_eq_add_neg]
  rfl

/-- The terms of the potentials which are turned once. -/
private theorem isSliceTerm_turnedLimit (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ1 : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} {t : ℝ}
    (h : IsSliceTerm (fun s => S (s, t)) β) : IsSliceTerm (fun s => turnPotential 1 S (s, t))
      (turnedLimit (phaseTurn (shiftEnd (-1) 0) φ) (phaseTerm (shiftEnd (-1) 0) φ φ') β) := by
  intro f g hf
  filter_upwards [IsSliceTerm.turnedLimit h (shiftEnd (-1) 0) φ φ' hf,
    ae_restrict_mem measurableSet_Icc] with s h1 hs
  have h2 : φ' s = 1 := (uniqueDiffOn_Icc one_pos s hs).eq_deriv _ (hφ s).hasDerivWithinAt
    ((hasDerivWithinAt_id s _).congr hφ1 (hφ1 s hs))
  rw [h1, turnPotential_one, hφ1 s hs, h2, one_smul]

/-- Full turns of the unknowns. -/
private theorem unknowns_symm_squareEmb (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ1 : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s)
    (h : IsTurn (stripGreen d) (constTurn (phaseTurn (shiftEnd (-1) 0) φ)).1
      (.const ℝ (phaseTerm (shiftEnd (-1) 0) φ φ'))) (u : sectionSubmodule d) :
    h.unknowns.symm (squareEmb d u) =
      squareEmb d ⟨(turnChange d 1).back u, (turnChange d 1).bijOn_back.mapsTo u.2⟩ := by
  have hB : IsSliceTerm (fun s => squarePotential d (s, 0)) 0 := fun {f g} _ => by
    refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun s => ?_)
    show 0 = hermitian d (-(Complex.I • (squarePotential d (s, 0) (g s) - _)))
    rw [sub_self, smul_zero, neg_zero, map_zero]
  have hS := isPotential_diagI (d := d) fun _ => intervalMass 0 1
  have hD := (stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
    isGeneric_intervalMass hS
  set v := (turnChange d 1).back (u : ℝ × ℝ → Fin d → ℂ) with hv
  have hu : v ∈ sectionSubmodule d := (turnChange d 1).bijOn_back.mapsTo u.2
  have h1 : modelOperator (turnPotential 1 (squarePotential d)) u =
      (turnChange d 1).out (modelOperator (squarePotential d) v) := modelOperator_turn _ 1 u.2
  have h2 := greenOperator_squareEmb (S := turnPotential 1 (squarePotential d))
    (b := turnedTerm (constTurn (phaseTurn (shiftEnd (-1) 0) φ))
      (.const ℝ (phaseTerm (shiftEnd (-1) 0) φ φ')) 0) (u := u)
    (f := ⟨_, (turnChange d 1).bijOn_out.mapsTo (hD.mapsTo ⟨v, hu⟩)⟩)
    (fun t => isSliceTerm_turnedLimit (S := squarePotential d) (t := t) hφ hφ1 hB) h1
  refine (turnValues (constTurn (phaseTurn (shiftEnd (-1) 0) φ))).injective ?_
  rw [← h.greenOperator_turnedTerm] at h2
  have h3 (f : SquarePaths (IntervalFunctions d 0 1)) : greenOperator (stripGreen d) 0 f = f := by
    rw [greenOperator, map_zero, ContinuousLinearMap.zero_comp, add_zero]
    rfl
  refine ((congrArg (fibreMul volume 2 (constTurn (phaseTurn (shiftEnd (-1) 0) φ)).1)
    (h3 _)).symm.trans h2).trans ?_
  exact (fibreMul_squareTarget_phaseTurn hφ1 (hD.toLinearMap ⟨v, hu⟩)).symm

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
  StripBorder d → ℤ}

/-- **Coherent orientations** of the normal forms are signs which are kept by full turns. -/
theorem IsSignSystem.exists_isTurnedLine (h : IsSignSystem sgn) {𝓧 : Type*} {a : 𝓧 → Fin d → ℝ}
    (ha : ∀ x, IsGeneric (a x)) {β : 𝓧 × ℤ → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : ∀ s, IsSliceTerm (fun _ => diagI (shiftEnd s.2 (a s.1))) (β s))
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ1 : ∀ s ∈ Icc (0 : ℝ) 1, φ s = s) :
    ∃ τ, IsTurnedLine (one_mul (1 : ℝ)) (stripGreen d) β (phaseTurn (shiftEnd (-1) 0) φ)
        (phaseTerm (shiftEnd (-1) 0) φ φ') τ ∧
      ∀ s t, IsRealisedSign (shiftEnd s.2 (a s.1)) (shiftEnd t.2 (a t.1))
        (sgn (shiftEnd s.2 (a s.1)) (shiftEnd t.2 (a t.1))) (τ s t) := by
  have ha' (s : 𝓧 × ℤ) : IsGeneric (shiftEnd s.2 (a s.1)) := (ha s.1).shiftEnd s.2
  obtain ⟨τ, hτ, hs⟩ := h.exists_isRealisedSign ha' hβ
  set ω : Fin d → ℝ := shiftEnd (-1) 0 with hω
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hturn : IsTurn (stripGreen d) (constTurn (phaseTurn ω φ)).1 (.const ℝ (phaseTerm ω φ φ')) :=
    isTurn_phaseTurn one_pos subset_rfl hφ
      (ContinuousLinearMap.ext fun v => endRotation_shiftEnd_edge (-1) (.inl (hφ1 0 h0)) v)
      (ContinuousLinearMap.ext fun v => endRotation_shiftEnd_edge (-1) (.inr (hφ1 1 h1)) v)
  have hlim (x : 𝓧) (k : ℤ) : β (x, k + 1) =
      turnedLimit (phaseTurn ω φ) (phaseTerm ω φ φ') (β (x, k)) := by
    refine IsSliceTerm.eq (hβ (x, k + 1)) (isSliceTerm_turnedLimit
      (S := fun _ => diagI (shiftEnd k (a x))) (t := 0) hφ hφ1 (hβ (x, k))) fun s hs => ?_
    rw [turnPotential, diagI_shiftEnd, shiftEnd_add, add_comm 1 k]
  have hm {s t : 𝓧 × ℤ} {T : PathOperator (IntervalFunctions d 0 1)}
      (hT : T ∈ greenHull 1 (stripGreen d) (β s) (β t)) :
      (turnValues (constTurn (phaseTurn ω φ))).toContinuousLinearMap ∘L T ∘L
        hturn.unknowns.symm.toContinuousLinearMap ∈
          greenHull 1 (stripGreen d) (β (s.1, s.2 + 1)) (β (t.1, t.2 + 1)) := by
    rw [hlim, hlim]
    exact hturn.comp_comp_mem_of_const hT
  refine ⟨τ, ⟨hτ, hturn, hlim, ?_⟩, hs⟩
  refine KeepsLine.of_exists hτ.isSignedLine.orients
    (fun s t => (hτ.isSignedLine.isGlueing s s t).exists.choose_spec.whole) hm fun s t => ?_
  obtain ⟨S, B, f, T, hS, -, hB, hf, hT⟩ := exists_reads_static (ha' s) (ha' t)
  refine ⟨f.m, f.n, T, ?_, hT.isInvertible, ?_⟩
  · rw [hT.corner_eq]
    exact subset_hull _ (greenOperator_mem_greenOperators hS hB (@hβ s) (@hβ t))
  · have k1 := hs s t hS hB hf ⟨T, hT, rfl⟩
    have k2 := h.turn _ _ (ha' s) (ha' t) S f 1 hS hf
    have k3 := hT.changed (turnChange d 1) (V := hturn.unknowns)
      (N := turnValues (constTurn (phaseTurn ω φ))) (fibreMul_squareTarget_phaseTurn hφ1)
      (unknowns_symm_squareEmb hφ hφ1 hturn)
    have k4 : (turnValues (constTurn (phaseTurn ω φ))).toContinuousLinearMap ∘L
        greenOperator (stripGreen d) B ∘L hturn.unknowns.symm.toContinuousLinearMap =
          greenOperator (stripGreen d) (turnedTerm (constTurn (phaseTurn ω φ))
            (.const ℝ (phaseTerm ω φ φ')) B) := hturn.greenOperator_turnedTerm B
    rw [k4, (turnChange_maps (d := d) 1).1, (turnChange_maps (d := d) 1).2] at k3
    have k5 (s : 𝓧 × ℤ) : shiftEnd (s.2 + 1) (a s.1) = shiftEnd 1 (shiftEnd s.2 (a s.1)) := by
      rw [shiftEnd_add, add_comm]
    have k6 := hs (s.1, s.2 + 1) (t.1, t.2 + 1)
    simp only [k5] at k6
    have k7 (x : ℝ) : IsSliceTerm (fun r => turnPotential 1 S (r, x)) (turnedTerm
        (constTurn (phaseTurn ω φ)) (.const ℝ (phaseTerm ω φ φ')) B x) :=
      isSliceTerm_turnedLimit (S := S) (t := x) hφ hφ1 (hB x)
    exact (k6 (hS.turn 1) k7 (hf.turn (ha' s) (ha' t) hS 1) ⟨_, k3, rfl⟩).symm.trans (k2.trans k1)

end FloerAnalysis.Orientation
