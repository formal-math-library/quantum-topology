/-
The value of a system of loops with a Kirby colour on the first loop, three of them around it.
-/
import Canon.Lemmas.CGP.KeychainValue
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# A Kirby-coloured loop with three loops around it

Recolouring the first loop of a system of loops changes the colour of its points only.  So a
system of four loops whose colourings `(V_β, σ ^ t, V_0, V_0)` are presented by the closure of a
strand with positive circles coloured `σ ^ t`, `V_0` and a negative one coloured `V_0` has, with the
Kirby colour of degree `α` on the first loop, the value `r ^ 3 q ^ (2 r t α)` of `F'`.

## Main results

* `RibbonGraphB.Diagram.isRecolouring_ofLoops_cons`: recolouring the first loop.
* `CGP.Keychain.isRenormalizedValue_closure`: the value of the closure.
* `CGP.Keychain.isKirbyColouredValue_ofLoops`: the value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Changing the colour of the first loop of a system of loops is a recolouring. -/
theorem isRecolouring_ofLoops_cons {n : ℕ} {γ ν : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ}
    (h : IsLoopSystem γ ν) (U V : C) (W : Fin n → C) :
    (ofLoops h (Fin.cons U W)).IsRecolouring (fun _ : Fin 1 => (0 : Fin (n + 1))) (fun _ => V)
      (ofLoops h (Fin.cons V W)) := by
  refine ⟨?_, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rw [figure_ofLoops, figure_ofLoops]
  · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨Fin.cons (α := fun _ : Fin (n + 1) => C) U W ρ,
      ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    induction ρ using Fin.cases with
    | zero => exact Or.inr ⟨0, s, hs, rfl, rfl⟩
    | succ j =>
      exact Or.inl ⟨fun i s' hs' e => Fin.succ_ne_zero j (h.injective _ _ s hs s' hs' e).1, rfl⟩
  · rintro ⟨X, ⟨ρ, s, hs, a, ha, b, hb, c, e⟩, hX⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    refine ⟨ρ, s, hs, a, ha, b, hb, c, Prod.ext e1 (Prod.ext e2 (Prod.ext e3 ?_))⟩
    induction ρ using Fin.cases with
    | zero =>
      rcases hX with ⟨hno, -⟩ | ⟨i, s', -, -, hV⟩
      · exact absurd e1 (hno 0 s hs)
      · exact hV
    | succ j =>
      rcases hX with ⟨-, hzX⟩ | ⟨i, s', hs', hz, -⟩
      · exact hzX.trans e4
      · exact absurd (h.injective _ _ s hs s' hs' (e1.symm.trans hz)).1 (Fin.succ_ne_zero j)

end RibbonGraphB.Diagram

namespace CGP.Keychain

variable {r : ℕ} [NeZero r]

/-- The closure of a strand coloured `V_α` with positive circles coloured `σ ^ t`, `V_0` and a
negative one coloured `V_0`: the order of the circles does not change the value of `F'`. -/
theorem isRenormalizedValue_closure
    {s : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (hs : IsModifiedTrace r s) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (t : ℤ)
    {L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : RibbonDiagramB.IsotopicB
      (RibbonDiagramB.closure
        ((RibbonDiagramB.openHopf (typicalModule r α) (sigmaModule r t)).comp
          ((RibbonDiagramB.openHopf (typicalModule r α) (typicalModule r 0)).comp
            (RibbonDiagramB.openHopfInv (typicalModule r α) (typicalModule r 0))))) L) :
    RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r))
      s L (modifiedDim r α *
        ((∑ j : Fin r, qPow r (α * ((r : ℂ) - 1 - 2 * (j : ℕ)))) *
          qPow r (α * (((if Even r then t else 2 * t : ℤ) : ℂ) * r)) *
          ∑ j : Fin r, qPow r (α * ((r : ℂ) - 1 - 2 * (j : ℕ))))) := by
  refine ⟨hs.1, _, WeightModuleB.projective_typicalModule (Or.inl hα), _, hL, ?_⟩
  rw [RibbonDiagramB.eval_comp, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_openHopf,
    RibbonDiagramB.eval_openHopf, RibbonDiagramB.eval_openHopfInv,
    rightPartialTrace_monodromy_typicalModule_zero, rightPartialTrace_monodromy_sigmaModule,
    rightPartialTrace_monodromy_inv_typicalModule_zero]
  have h : ∀ a b c : ℂ, (a • 𝟙 (typicalModule r α)) ≫ (b • 𝟙 (typicalModule r α)) ≫
      (c • 𝟙 (typicalModule r α)) = (a * (b * c)) • 𝟙 (typicalModule r α) := fun a b c => by
    simp [smul_smul, mul_comm]
  refine (congrArg (s _) (h _ _ _)).trans ?_
  rw [map_smul, hs.2 α _ (Or.inl hα), smul_eq_mul]
  ring

/-- A system of four loops presented, for every typical colour of the first, by the closure of a
strand with circles coloured `σ ^ t`, `V_0` and, negatively linked, `V_0` has the value
`r ^ 3 q ^ (2 r t α)` when the first carries the Kirby colour of degree `α`. -/
theorem isKirbyColouredValue_ofLoops (hr2 : 2 ≤ r) (hr : Odd r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (t : ℤ) {γ ν : Fin 4 → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν) (U : WeightModuleB r)
    (hpres : ∀ β : ℂ, (∀ n : ℤ, β ≠ n) →
      ∃ L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
        RibbonDiagramB.IsotopicB
          (RibbonDiagramB.closure
            ((RibbonDiagramB.openHopf (typicalModule r β) (sigmaModule r t)).comp
              ((RibbonDiagramB.openHopf (typicalModule r β) (typicalModule r 0)).comp
                (RibbonDiagramB.openHopfInv (typicalModule r β) (typicalModule r 0))))) L ∧
        (Diagram.ofLoops h (Fin.cons (typicalModule r β)
          ![sigmaModule r t, typicalModule r 0, typicalModule r 0])).IsPresentedBy L) :
    IsKirbyColouredValue r
      (Diagram.ofLoops h (Fin.cons U ![sigmaModule r t, typicalModule r 0, typicalModule r 0]))
      (fun _ : Fin 1 => (0 : Fin 4)) (fun _ => α)
      ((r : ℂ) ^ 3 * qPow r (2 * r * t * α)) := by
  obtain ⟨τ, hτ⟩ := exists_isModifiedTrace r
  have hαk : ∀ k : ℤ, ∀ n : ℤ, α + k ≠ n := fun k n e =>
    hα (n - k) (by push_cast; linear_combination e)
  rw [← sum_weightSet_keychain hr hα t]
  refine isKirbyColouredValue_of_values hr2 (α := α) (Λ := Diagram.ofLoops h
      (Fin.cons U ![sigmaModule r t, typicalModule r 0, typicalModule r 0])) (0 : Fin 4)
    (fun k => Diagram.ofLoops h (Fin.cons (typicalModule r (α + k))
      ![sigmaModule r t, typicalModule r 0, typicalModule r 0]))
    (fun k _ => Diagram.isRecolouring_ofLoops_cons h U _ _) _ fun k _ => ?_
  obtain ⟨L, hiso, D, hD, hdef⟩ := hpres (α + k) (hαk k)
  refine (isRenormalizedValue_iff_deformable hr2 _).2 ⟨τ, hτ, L, D, hD, hdef, ?_⟩
  have hv := isRenormalizedValue_closure hτ (hαk k) t hiso
  rw [if_neg (Nat.not_even_iff_odd.2 hr)] at hv
  convert hv using 3
  push_cast
  ring_nf

end CGP.Keychain

end
