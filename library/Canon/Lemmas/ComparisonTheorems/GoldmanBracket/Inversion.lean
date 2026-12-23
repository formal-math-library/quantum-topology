/-
The Hamiltonian cocycle of a trace function for representations of Mathlib's fundamental group.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceForm
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceHamiltonian

/-!
# The fundamental group and its opposite

The product of Mathlib's fundamental group runs through the second loop first.  Inversion is an
isomorphism to the group whose product runs through the first loop first, in which the fundamental
class of a closed surface is represented.  Cocycles and trace functions are carried along it.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_traceHamiltonian_inv`: the Hamiltonian cocycle.
* `ComparisonTheorems.GoldmanBracket.exists_traceHamiltonian_cocycle`: the same with values in `sl₂(ℂ)`.
-/

open Goldman LieAlgebra.SpecialLinear Matrix groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- A cocycle for a representation composed with inversion is a cocycle of the opposite group. -/
theorem cocycle_unop_inv {π : Type*} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    {v : π → Matrix (Fin 2) (Fin 2) ℂ} (hv : ∀ a b, v (a * b) = v a + (ρ a).1 * v b * (ρ a)⁻¹.1)
    (a b : πᵐᵒᵖ) :
    v (a * b).unop⁻¹ =
      v a.unop⁻¹ + (ρ a.unop⁻¹).1 * v b.unop⁻¹ * (ρ a.unop⁻¹)⁻¹.1 := by
  rw [MulOpposite.unop_mul, _root_.mul_inv_rev, hv]

/-- The entries of an inverse in `SL₂`. -/
theorem coe_inv_eq_adjugate (A : SpecialLinearGroup (Fin 2) ℂ) : A⁻¹.1 = A.1.adjugate :=
  Matrix.SpecialLinearGroup.coe_inv A

/-- The derivative of the trace of the value at `γ` is that of the trace of the value at the
inverse. -/
theorem trace_cocycle_inv {π : Type*} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    {v : π → Matrix (Fin 2) (Fin 2) ℂ} (hv : ∀ a b, v (a * b) = v a + (ρ a).1 * v b * (ρ a)⁻¹.1)
    (h0 : ∀ a, (v a).trace = 0) (γ : π) :
    (v γ⁻¹ * (ρ γ⁻¹).1).trace = (v γ * (ρ γ).1).trace := by
  have h1 : v 1 = 0 := by
    have := hv 1 1
    simpa using this
  have h2 : v γ⁻¹ = -((ρ γ)⁻¹.1 * v γ * (ρ γ).1) := eq_neg_of_add_eq_zero_left <| by
    have h := hv γ⁻¹ γ
    rw [inv_mul_cancel, h1, map_inv, inv_inv] at h
    exact h.symm
  have h3 : (ρ γ).1 * (ρ γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ γ))
  have h4 : (ρ γ).1 + (ρ γ)⁻¹.1 = (ρ γ).1.trace • 1 := by
    rw [coe_inv_eq_adjugate, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace_fin_two, add_comm]
  have h5 : (v γ * (ρ γ).1).trace + (v γ * (ρ γ)⁻¹.1).trace = 0 := by
    rw [← trace_add, ← mul_add, h4, mul_smul_comm, mul_one, trace_smul, h0, smul_zero]
  rw [map_inv, h2, neg_mul, mul_assoc, h3, mul_one, trace_neg, trace_mul_comm,
    ← eq_neg_of_add_eq_zero_left h5]

/-- **The Hamiltonian cocycle of a trace function.**  The statement of `exists_traceHamiltonian`
for a representation of Mathlib's fundamental group, carried along inversion. -/
theorem exists_traceHamiltonian_inv {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {x : S} {g : ℕ} [T2Space S]
    [PathConnectedSpace S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ) {c₀ : ℂ} (h₀ : c₀ ≠ 0)
    (γ : FundamentalGroup S x) :
    ∃ w : FundamentalGroup S x → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ a, (w a).trace = 0) ∧ (∀ a b, w (a * b) = w a + (ρ a).1 * w b * (ρ a)⁻¹.1) ∧
      (∀ c, IsFundamentalGroupCycle o x c →
        ∀ v : FundamentalGroup S x → Matrix (Fin 2) (Fin 2) ℂ, (∀ a, (v a).trace = 0) →
          (∀ a b, v (a * b) = v a + (ρ a).1 * v b * (ρ a)⁻¹.1) →
            Finsupp.linearCombination ℤ (fun ab : (FundamentalGroup S x)ᵐᵒᵖ × _ =>
                c₀ * (w ab.1.unop⁻¹ *
                  ((ρ ab.1.unop⁻¹).1 * v ab.2.unop⁻¹ * (ρ ab.1.unop⁻¹)⁻¹.1)).trace) c =
              (v γ * (ρ γ).1).trace) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, MeetsInGeneralPosition α β →
        ∀ γα : FundamentalGroup S x,
          FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γ ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x,
            (∀ st, FundamentalGroup.RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2)) →
            (w γα * (ρ γα).1).trace = c₀⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
              ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γ).1.trace)) := by
  let φ : (FundamentalGroup S x)ᵐᵒᵖ →* SpecialLinearGroup (Fin 2) ℂ :=
    ρ.comp (MulEquiv.inv' (FundamentalGroup S x)).symm.toMonoidHom
  obtain ⟨w, hw0, hw, hdual, hval⟩ := exists_traceHamiltonian o hS hg φ h₀ (.op γ)
  have hφ : ∀ a, φ a = ρ a.unop⁻¹ := fun a => rfl
  let w' : FundamentalGroup S x → Matrix (Fin 2) (Fin 2) ℂ := fun a => w (.op a⁻¹)
  have hw' : ∀ a b, w' (a * b) = w' a + (ρ a).1 * w' b * (ρ a)⁻¹.1 := fun a b => by
    have h := hw (.op a⁻¹) (.op b⁻¹)
    rw [hφ, MulOpposite.unop_op, inv_inv, ← MulOpposite.op_mul, ← _root_.mul_inv_rev] at h
    exact h
  have htr : ∀ a : FundamentalGroup S x, (ρ a⁻¹).1.trace = (ρ a).1.trace := fun a => by
    rw [map_inv, coe_inv_eq_adjugate, adjugate_fin_two, trace_fin_two, trace_fin_two]
    simp [add_comm]
  refine ⟨w', fun a => hw0 _, hw', fun c hc v hv0 hv => ?_, fun α β h γα hα hβ e he => ?_⟩
  · have h := hdual c hc (fun a => v a.unop⁻¹) (fun a => hv0 _) (cocycle_unop_inv hv)
    refine Eq.trans ?_ (h.trans (trace_cocycle_inv hv hv0 γ))
    refine congrArg (fun f => Finsupp.linearCombination ℤ f c) (funext fun ab => ?_)
    simp only [w', hφ, inv_inv, MulOpposite.op_unop]
  · have h1 := hval α β h (.op γα) hα hβ (fun st => .op (e st)) he
    simp only [hφ, MulOpposite.unop_op, htr] at h1
    rw [← h1, ← trace_cocycle_inv hw' (fun a => hw0 _)]
    simp only [w', inv_inv]

/-- A cocycle with values in `sl₂(ℂ)` twisted by `Ad ∘ ρ`, in terms of matrices. -/
theorem coe_cocycle_mul {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (u : cocycles₁ (Rep.of (adjoint.comp ρ))) (a b : π) :
    (u (a * b)).1 = (u a).1 + (ρ a).1 * (u b).1 * (ρ a)⁻¹.1 :=
  (congrArg Subtype.val ((mem_cocycles₁_iff _).1 u.2 a b)).trans (add_comm _ _)

/-- The cup product for the trace form, in terms of matrices. -/
theorem sum_smul_traceForm_eq {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ} (c : ℂ)
    (u v : cocycles₁ (Rep.of (adjoint.comp ρ))) (z : πᵐᵒᵖ × πᵐᵒᵖ →₀ ℤ) :
    (z.sum fun ab n => n • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) (u ab.1.unop⁻¹)
        (adjoint.comp ρ ab.1.unop⁻¹ (v ab.2.unop⁻¹))) =
      Finsupp.linearCombination ℤ (fun ab : πᵐᵒᵖ × πᵐᵒᵖ => c * ((u ab.1.unop⁻¹).1 *
        ((ρ ab.1.unop⁻¹).1 * (v ab.2.unop⁻¹).1 * (ρ ab.1.unop⁻¹)⁻¹.1)).trace) z := by
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun ab _ => congrArg (fun r : ℂ => z ab • r)
    (smul_traceForm_apply c (u ab.1.unop⁻¹) (adjoint (ρ ab.1.unop⁻¹) (v ab.2.unop⁻¹)))

/-- **The Hamiltonian cocycle with values in `sl₂(ℂ)`.**  The statement of
`exists_traceHamiltonian_inv` in terms of the first cohomology. -/
theorem exists_traceHamiltonian_cocycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {x : S} {g : ℕ} [T2Space S]
    [PathConnectedSpace S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ) {c : ℂ} (hc : c ≠ 0)
    (γ : FundamentalGroup S x) :
    ∃ w : cocycles₁ (Rep.of (adjoint.comp ρ)),
      (∀ z, IsFundamentalGroupCycle o x z → ∀ v : cocycles₁ (Rep.of (adjoint.comp ρ)),
        (z.sum fun ab n => n • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
          (w ab.1.unop⁻¹) (adjoint (ρ ab.1.unop⁻¹) (v ab.2.unop⁻¹))) =
            ((v γ).1 * (ρ γ).1).trace) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, MeetsInGeneralPosition α β →
        ∀ γα : FundamentalGroup S x,
          FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γ ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x,
            (∀ st, FundamentalGroup.RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2)) →
            ((w γα).1 * (ρ γα).1).trace = c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
              ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γ).1.trace)) := by
  obtain ⟨w, hw0, hw, hdual, hcross⟩ := exists_traceHamiltonian_inv o hS hg ρ hc γ
  let u : cocycles₁ (Rep.of (adjoint.comp ρ)) := ⟨fun γ => ⟨w γ, hw0 γ⟩,
    (mem_cocycles₁_iff _).2 fun a b => Subtype.ext ((hw a b).trans (add_comm _ _))⟩
  exact ⟨u, fun z hz v => (sum_smul_traceForm_eq c u v z).trans
    (hdual z hz (fun γ => (v γ).1) (fun γ => (v γ).2) (coe_cocycle_mul v)), hcross⟩

end ComparisonTheorems.GoldmanBracket

end
