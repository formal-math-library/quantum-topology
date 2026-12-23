/-
A closed four-form pulled back through null-homotopic equivariant maps has the periods of a
Chern–Weil form.
-/
import Canon.Lemmas.ChernSimons.Universal.FormDescent
import Canon.Lemmas.ChernSimons.Universal.HorizontalCorrection
import Canon.Lemmas.ChernSimons.Universal.InvariantPrimitives
import Canon.Lemmas.ChernSimons.Universal.PrimitiveFormBundle

/-!
# Transgression of a four-form to an invariant quadratic form

Let `P → B` be a smooth principal bundle of a compact group with a connection `Θ`, mapped
equivariantly through three manifolds with actions `W₁ → W₂ → W₃`, the last over a base `C`.  If
these maps kill closed forms in cohomology, the pull-back to `B` of a closed four-form of `C` has
the periods of the Chern–Weil form of `Θ` for some invariant quadratic form: the pull-back to
`P` has an invariant primitive, and taking away the Chern–Simons form and a correction leaves a
basic one.

## Main results

* `ChernSimons.Universal.exists_transgression`: the quadratic form and the equality of periods.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {hP : P.IsSmooth IB I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EP] [IP.Boundaryless] in
/-- The translates of `⟨X, θ⟩`. -/
theorem pullback_pairingForm_smul (hΘ : P.IsConnection I IP hP Θ)
    (pol : LieGroup.InvariantQuadraticForm I G) (g : G) (X : GroupLieAlgebra I G) :
    pullback IP IP (fun q : P.E => op g • q) (pairingForm pol X Θ) =
      pairingForm pol (LieGroup.adjoint I G g X) Θ := by
  funext p
  ext v
  show pol.trCLM X (Θ (op g • p) (mfderiv IP IP (fun q : P.E => op g • q) p (v 0))) =
    pol.trCLM (LieGroup.adjoint I G g X) (Θ p (v 0))
  refine (congrArg (pol.trCLM X) (hΘ.equivariant g p (v 0))).trans ?_
  show pol.1 ![X, LieGroup.adjoint I G g⁻¹ (Θ p (v 0))] =
    pol.1 ![LieGroup.adjoint I G g X, Θ p (v 0)]
  rw [← pol.2.2 g ![X, LieGroup.adjoint I G g⁻¹ (Θ p (v 0))]]
  congr 1
  funext i
  fin_cases i
  · rfl
  · have h := adjoint_inv_adjoint_apply (I := I) g⁻¹ (Θ p (v 0))
    rw [inv_inv] at h
    exact h

/-- **Transgression.** The periods of the pull-back to the base of a closed four-form are those
of the Chern–Weil form of one invariant quadratic form. -/
theorem exists_transgression [CompactSpace G] (hΘ : P.IsConnection I IP hP Θ)
    {E₁ H₁ E₂ H₂ E₃ H₃ EC HC : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {J₁ : ModelWithCorners ℝ E₁ H₁} [J₁.Boundaryless]
    {J₂ : ModelWithCorners ℝ E₂ H₂} [J₂.Boundaryless]
    {J₃ : ModelWithCorners ℝ E₃ H₃} {IC : ModelWithCorners ℝ EC HC}
    {W₁ W₂ W₃ C : Type} [TopologicalSpace W₁] [ChartedSpace H₁ W₁] [IsManifold J₁ ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H₂ W₂] [IsManifold J₂ ∞ W₂]
    [TopologicalSpace W₃] [ChartedSpace H₃ W₃] [IsManifold J₃ ∞ W₃]
    [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [MulAction Gᵐᵒᵖ W₁] [MulAction Gᵐᵒᵖ W₂] [MulAction Gᵐᵒᵖ W₃]
    (h₁ : ContMDiff (J₁.prod I) J₁ ∞ fun z : W₁ × G => op z.2 • z.1)
    (h₂ : ContMDiff (J₂.prod I) J₂ ∞ fun z : W₂ × G => op z.2 • z.1)
    {f₀ : P.E → W₁} (hf₀ : ContMDiff IP J₁ ∞ f₀)
    (hf₀g : ∀ (g : G) p, f₀ (op g • p) = op g • f₀ p)
    {f₁ : W₁ → W₂} (hf₁ : ContMDiff J₁ J₂ ∞ f₁)
    (hf₁g : ∀ (g : G) w, f₁ (op g • w) = op g • f₁ w)
    {f₂ : W₂ → W₃} (hf₂ : ContMDiff J₂ J₃ ∞ f₂)
    (hf₂g : ∀ (g : G) w, f₂ (op g • w) = op g • f₂ w)
    {π₃ : W₃ → C} (hπ₃ : ContMDiff J₃ IC ∞ π₃) (hπ₃g : ∀ (g : G) w, π₃ (op g • w) = π₃ w)
    {b : B → C} (hb : ContMDiff IB IC ∞ b) (hcomm : ∀ p, π₃ (f₂ (f₁ (f₀ p))) = b (P.proj p))
    (hex₂ : ∀ ψ : (w : W₃) → TangentSpace J₃ w [⋀^Fin 4]→L[ℝ] ℝ, IsSmoothForm J₃ ψ →
      extDeriv J₃ ψ = 0 → ∃ β : (w : W₂) → TangentSpace J₂ w [⋀^Fin 3]→L[ℝ] ℝ,
        IsSmoothForm J₂ β ∧ extDeriv J₂ β = pullback J₂ J₃ f₂ ψ)
    (hex₁ : ∀ ψ : (w : W₂) → TangentSpace J₂ w [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm J₂ ψ →
      extDeriv J₂ ψ = 0 → ∃ μ : (w : W₁) → TangentSpace J₁ w [⋀^Fin 1]→L[ℝ] ℝ,
        IsSmoothForm J₁ μ ∧ extDeriv J₁ μ = pullback J₁ J₂ f₁ ψ)
    (hconst : ∀ φ : W₁ → ℝ, ContMDiff J₁ 𝓘(ℝ, ℝ) ∞ φ →
      (∀ w, mfderiv J₁ 𝓘(ℝ, ℝ) φ w = 0) → ∀ p q, φ (f₀ p) = φ (f₀ q))
    {η : (c : C) → TangentSpace IC c [⋀^Fin 4]→L[ℝ] ℝ} (hη : IsSmoothForm IC η)
    (hηd : extDeriv IC η = 0) :
    ∃ pol : LieGroup.InvariantQuadraticForm I G,
      ∀ Ω : (x : B) → TangentSpace IB x [⋀^Fin 4]→L[ℝ] ℝ, IsSmoothForm IB Ω →
        pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ →
        ∀ z : SmoothSimplex IB B 4 →₀ ℤ, chainBoundary 3 z = 0 →
          chainIntegral IB Ω z = chainIntegral IB (pullback IB IC b η) z := by
  have hact : ContMDiff (IP.prod I) IP ∞ fun x : P.E × G => op x.2 • x.1 := hP.contMDiff_smul
  -- the four-form on `W₂`
  set ψ := pullback J₂ J₃ f₂ (pullback J₃ IC π₃ η) with hψdef
  have hψ : IsSmoothForm J₂ ψ := (hη.pullback hπ₃).pullback hf₂
  obtain ⟨β₂, hβ₂, hdβ₂⟩ := hex₂ _ (hη.pullback hπ₃)
    (by rw [extDeriv_pullback hη hπ₃, hηd, pullback_zero])
  have hπ₂ : MDifferentiable J₂ IC (π₃ ∘ f₂) := (hπ₃.comp hf₂).mdifferentiable (by simp)
  have hψeq : ψ = pullback J₂ IC (π₃ ∘ f₂) η :=
    (pullback_comp (hπ₃.mdifferentiable (by simp)) (hf₂.mdifferentiable (by simp)) η).symm
  have hπ₂g : ∀ (g : G) w, (π₃ ∘ f₂) (op g • w) = (π₃ ∘ f₂) w := fun g w => by
    simp [hf₂g, hπ₃g]
  obtain ⟨pol, β, ν, hβ, hβinv, hdβ, hν, hνeq, hdν, hval⟩ :=
    exists_invariantForm_primitives (I := I) hact h₁ h₂ hf₀ hf₀g hf₁ hf₁g hex₁ hconst hψ
      (hψeq ▸ isInvariantForm_pullback_of_forall_smul h₂ hπ₂ hπ₂g η)
      (fun X => hψeq ▸ interiorProduct_pullback_of_forall_smul h₂ hπ₂ hπ₂g η X) hβ₂ hdβ₂
  refine ⟨pol, fun Ω hΩ hΩΘ z hz => ?_⟩
  -- take away the Chern–Simons form
  have hs := LieGroup.isSmoothForm_oneForm hΘ.contMDiff
  let ν' : GroupLieAlgebra I G →ₗ[ℝ] ((p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ) :=
    { toFun := fun X => ν X - pairingForm pol X Θ
      map_add' := fun X Y => by
        have h : pairingForm pol (@id E (X + Y)) Θ =
            pairingForm pol (@id E X) Θ + pairingForm pol (@id E Y) Θ := by
          funext p
          ext v
          exact congrArg (fun T : E →L[ℝ] ℝ => T (LieGroup.oneForm Θ p v))
            (map_add pol.trCLM (@id E X) (@id E Y))
        show ν (X + Y) - pairingForm pol (@id E (X + Y)) Θ =
          (ν X - pairingForm pol (@id E X) Θ) + (ν Y - pairingForm pol (@id E Y) Θ)
        rw [map_add, h, add_sub_add_comm]
      map_smul' := fun r X => by
        have h : pairingForm pol (@id E (r • X)) Θ = r • pairingForm pol (@id E X) Θ := by
          funext p
          ext v
          exact congrArg (fun T : E →L[ℝ] ℝ => T (LieGroup.oneForm Θ p v))
            (map_smul pol.trCLM r (@id E X))
        show ν (r • X) - pairingForm pol (@id E (r • X)) Θ =
          r • (ν X - pairingForm pol (@id E X) Θ)
        rw [map_smul, h, smul_sub] }
  have hν' : ∀ X, IsSmoothForm IP (ν' X) := fun X =>
    (hν X).sub (isSmoothForm_pairingForm pol X hs)
  set κ := primitiveForm IP pol Θ with hκdef
  have hκ : IsSmoothForm IP κ := isSmoothForm_primitiveForm pol hs
  have hdν' : ∀ X, extDeriv IP (ν' X) = interiorProduct I IP X (β - κ) := fun X => by
    have hsub : extDeriv IP (ν' X) = extDeriv IP (ν X) - extDeriv IP (pairingForm pol X Θ) :=
      map_sub (extDerivLinear IP P.E 1) ⟨ν X, hν X⟩ ⟨_, isSmoothForm_pairingForm pol X hs⟩
    rw [hsub, hdν, interiorProduct_sub]
    refine congrArg (fun t => interiorProduct I IP X β - t) ?_
    funext p
    refine ContinuousAlternatingMap.ext fun (w : Fin 2 → EP) => ?_
    have hw : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
    refine Eq.trans (congrArg (extDeriv IP (pairingForm pol X Θ) p) hw) ?_
    refine (primitiveForm_vertical hΘ pol p X (w 0) (w 1)).symm.trans
      (Eq.trans ?_ (interiorProduct_apply X κ p w).symm)
    exact congrArg (κ p) (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨ρ, hρ, hτinv, hτhor⟩ := exists_basic_add_extDeriv hΘ ν' hν'
    (fun g X => by
      show pullback IP IP (fun q : P.E => op g • q) (ν X - pairingForm pol X Θ) =
        ν _ - pairingForm pol _ Θ
      rw [← hνeq, ← pullback_pairingForm_smul hΘ]
      rfl)
    (fun X Y p => by
      have e : ∀ X Y : GroupLieAlgebra I G,
          interiorProduct I IP Y (pairingForm pol X Θ) p Fin.elim0 = pol.tr X Y := fun X Y =>
        congrArg (fun Z => pol.trCLM (@id E X) (@id E Z)) (hΘ.vertical p Y)
      show interiorProduct I IP Y (ν X - pairingForm pol X Θ) p Fin.elim0 +
        interiorProduct I IP X (ν Y - pairingForm pol Y Θ) p Fin.elim0 = 0
      rw [interiorProduct_sub, interiorProduct_sub]
      show (_ - interiorProduct I IP Y (pairingForm pol X Θ) p Fin.elim0) +
        (_ - interiorProduct I IP X (pairingForm pol Y Θ) p Fin.elim0) = 0
      rw [e, e, show pol.tr Y X = pol.tr X Y from trCLM_comm pol Y X]
      exact (sub_add_sub_comm _ _ _ _).trans (sub_eq_zero.2 ((hval X Y p).trans (two_mul _))))
    (β := β - κ) (fun g => by
      have h : pullback IP IP (fun q : P.E => op g • q) (β - κ) =
          pullback IP IP (fun q : P.E => op g • q) β - pullback IP IP (fun q : P.E => op g • q) κ :=
        rfl
      rw [h, hβinv g, pullback_primitiveForm_smul hΘ pol g])
    hdν'
  refine chainIntegral_eq_of_basic_primitive hP (k := 2) ((hβ.sub hκ).add hρ.extDeriv) hτinv hτhor
    hΩ ?_ hz
  have hd : extDeriv IP (β - κ + extDeriv IP ρ) = extDeriv IP β - extDeriv IP κ := by
    rw [extDeriv_add (hβ.sub hκ) hρ.extDeriv]
    have h0 : extDeriv IP (extDeriv IP ρ) = 0 := extDeriv_extDeriv hρ
    rw [h0, add_zero]
    exact map_sub (extDerivLinear IP P.E 3) ⟨β, hβ⟩ ⟨κ, hκ⟩
  rw [hd, hdβ, extDeriv_primitiveForm pol hs, hΩΘ]
  refine congrArg (· - _) ?_
  rw [hψeq, ← pullback_comp hπ₂ ((hf₁.comp hf₀).mdifferentiable (by simp)),
    ← pullback_comp (hb.mdifferentiable (by simp)) (hP.contMDiff_proj.mdifferentiable (by simp))]
  exact congrArg (fun φ => pullback IP IC φ η) (funext hcomm)

end ChernSimons.Universal
