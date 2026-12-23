/-
A value of the invariant at r = 2 of the empty graph by the Conway potential of a numbered diagram.
-/
import Canon.Bridge.Proofs.Export.CGP.ReducedClosedFormula
import Canon.Bridge.Proofs.Export.Knot.ConwayPotential
import Canon.Lemmas.Diagram.NumberedChain

/-!
# The invariant at `r = 2` of the empty graph by the Conway potential

Every value comes from a surgery presentation by a link with a component; on a numbered diagram
of that link the potential at the exponentials of the variables is the older Alexander–Conway
function, so the value is the closed formula.

## Main results

* `Export.exists_conwayPotential_of_isReducedValue`
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Export

open CGP AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

/-- The variable of a lift that is no even integer differs from its inverse. -/
theorem exp_variable_ne {a : ℂ} (ha : ∀ j : ℤ, a ≠ 2 * j) :
    Complex.exp (π * Complex.I / 2 * (1 - (a + 1))) ≠
      Complex.exp (-(π * Complex.I / 2 * (1 - (a + 1)))) := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ha (-k) ?_
  have hne : (π : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine mul_left_cancel₀ hne ?_
  push_cast
  linear_combination -hk

/-- The class of a number is zero modulo two exactly for even integers. -/
theorem ne_two_mul_of_mk_ne_zero {a : ℂ}
    (ha : ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0) (m : ℤ) : a ≠ 2 * m := fun e =>
  ha ((QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [e, zsmul_eq_mul, mul_comm]⟩))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB 2) o}

/-- **A value at `r = 2` of the empty graph by the Conway potential**: it is the closed formula on
a presentation by a link with a component, at lifts of the colours of its components and on a
numbered diagram of the link. -/
theorem exists_conwayPotential_of_isReducedValue (hT : T.support = ∅)
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (hz : IsReducedValue T w z) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (a : Fin n → ℂ) (P : Diagram.PD) (oP : P.Orientation) (e : P.Component ≃ Fin n),
      n ≠ 0 ∧ IsPresentationColouring Tb φ Λ κ T w g ∧
      (∀ j, g (κ j) = (a j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (∀ j, ∀ m : ℤ, a j ≠ 2 * m) ∧
      P.IsNumberedDiagramOfSphere oP L e ∧
      z = 1 / 2 *
          Complex.I ^
            ((((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
                (Int.cast : ℤ → ℝ)).negInertia : ℤ) -
              ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
                (Int.cast : ℤ → ℝ)).posInertia) *
          (∏ j, CGP.modifiedDim 2 (a j + 1) / 2) *
          (-2 * Complex.I *
            LinkPoly.conwayPotential P oP
              (fun c => Units.mk0 (Complex.exp (π * Complex.I / 2 * (1 - (a (e c) + 1))))
                (Complex.exp_ne_zero _)) *
            Complex.exp (π * Complex.I / 2 * ∑ i, ∑ j, ((a i + 1) * (a j + 1) - 1) / 2 *
              (L.linkingMatrix (fun k => (Tb.corePair k).sphereLinkingNumber 0 1) i j : ℂ))) := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hcol, hcase, hα, hv, rfl⟩ := hz
  have h := hcol.1
  obtain ⟨hn, hg⟩ : n ≠ 0 ∧ ∀ j, g (κ j) ≠ 0 := by
    refine hcase.resolve_right fun ⟨hn, ρ, _⟩ => ?_
    subst hn
    refine eq_empty_iff_forall_notMem.1 (h.rest_support_eq_empty hT) (Λ.strand ρ 0) ?_
    rw [IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli]
    exact Or.inl (mem_iUnion₂.2 ⟨ρ, by simp, 0, left_mem_Icc.2 zero_le_one, rfl⟩)
  have hα' : ∀ j, ∀ m : ℤ, α j ≠ 2 * m := fun j =>
    ne_two_mul_of_mk_ne_zero ((hα j).trans_ne (hg j))
  obtain ⟨f, hf, hv'⟩ := exists_conwayFunction_of_isColouredValue h hT hn hα' hv
  obtain ⟨P, oP, e, K, D, comp, par, hK, hD, hm, he⟩ := Diagram.PD.exists_numbered_marking L
  have hP : P.IsNumberedDiagramOfSphere oP L e := ⟨K, D, comp, par, hK, hD, hm, he⟩
  refine ⟨n, L, Tb, φ, Λ, κ, g, α, P, oP, e, hn, hcol, fun j => (hα j).symm, hα', hP, ?_⟩
  let L₀ := Knot.Link.ofPeriodOne (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink
    (Equiv.refl (Fin n))
  have hL₀ : L.IsotopicB L₀.toSphere := by
    rw [show L₀.toSphere = L from h.link_eq.symm]
    exact Knot.Link.IsotopicB.refl _
  have hf₀ : L₀.toPeriodOne.IsAlexanderConwayFunction f := by
    have key : ∀ {M : Canon.Link}, M = (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink →
        ∀ e : M.numComponents = n,
          M.IsAlexanderConwayFunction fun u => f fun j => u (Fin.cast e.symm j) := by
      rintro M rfl e
      exact hf
    exact key (Knot.Link.toPeriodOne_ofPeriodOne _) rfl
  rw [conwayPotential_eq_of_isAlexanderConwayFunction hP hL₀ hf₀
    (v := fun j => π * Complex.I / 2 * (1 - (α j + 1))) (i := ⟨0, Nat.pos_of_ne_zero hn⟩)
    (exp_variable_ne (hα' _)), hv', IsReducedValue.normalization, Matrix.signature, neg_sub]
  ring

end Export

end
