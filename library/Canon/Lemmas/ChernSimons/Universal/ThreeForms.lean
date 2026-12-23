/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.ChernSimons.Universal.FormDescent
import Canon.Lemmas.ChernSimons.Universal.GroupAverage
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm

/-!
# Three-forms on universal bases have no periods

Let `P → B` be a smooth principal bundle of a compact group with a connection `Θ`, mapped
equivariantly through two manifolds with actions `W₂ → W₃`, the last over a base `C`.  If these maps
kill closed forms in cohomology, a closed three-form of `C` pulled back to `B` has the integral zero
over every cycle: on `P` it has an invariant primitive `β`, the forms `ι_X β` are the differentials
of functions `ν_X`, and `β` plus the differential of `v ↦ ν_{Θ v}` is basic.

## Main results

* `ChernSimons.Universal.exists_horizontalCorrection_zero`: the one-form `v ↦ ν_{Θ v}`.
* `ChernSimons.Universal.chainIntegral_threeForm_eq_zero`: the periods vanish.
-/

open MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {hP : P.IsSmooth IB I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- An equivariant family of functions `ν_X` gives the invariant one-form `v ↦ ν_{Θ v}`, whose
values on the velocities of the orbits are the functions. -/
theorem exists_horizontalCorrection_zero (hΘ : P.IsConnection I IP hP Θ)
    (ν : GroupLieAlgebra I G →ₗ[ℝ] ((p : P.E) → TangentSpace IP p [⋀^Fin 0]→L[ℝ] ℝ))
    (hν : ∀ X, IsSmoothForm IP (ν X))
    (heq : ∀ (g : G) (X : GroupLieAlgebra I G),
      pullback IP IP (fun p : P.E => op g • p) (ν X) = ν (LieGroup.adjoint I G g X)) :
    ∃ ρ : (p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm IP ρ ∧
      IsInvariantForm G IP ρ ∧ ∀ X, interiorProduct I IP X ρ = ν X := by
  let b := Module.finBasis ℝ E
  let b' : Fin (Module.finrank ℝ E) → GroupLieAlgebra I G := fun i => b i
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  let θ : Fin (Module.finrank ℝ E) → (p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ := fun i p =>
    (c i).compContinuousAlternatingMap (LieGroup.oneForm Θ p)
  have hθ : ∀ i, IsSmoothForm IP (θ i) := fun i x =>
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ EP E ℝ (Fin 1)
      (c i)).contDiff.comp_contDiffOn (LieGroup.isSmoothForm_oneForm hΘ.contMDiff x)).congr
      fun z _ => by ext v; rfl
  let f : Fin (Module.finrank ℝ E) → P.E → ℝ := fun i p => ν (b' i) p Fin.elim0
  have hf : ∀ i, ContMDiff IP 𝓘(ℝ, ℝ) ∞ (f i) := fun i => by
    refine (isSmoothForm_constOfIsEmpty_iff _).1 ?_
    convert hν (b' i) using 1
    funext p
    ext v
    exact congrArg (ν (b' i) p) (Subsingleton.elim Fin.elim0 v)
  let ρ : (p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ := ∑ i, fun p => f i p • θ i p
  have hρ : IsSmoothForm IP ρ :=
    Submodule.sum_mem (smoothForms IP P.E 1) fun i _ => IsSmoothForm.fun_smul (hf i) (hθ i)
  have hval : ∀ (p : P.E) (w : Fin 1 → EP), ρ p w = ν (Θ p (w 0)) p Fin.elim0 := fun p w => by
    let L : E →ₗ[ℝ] ℝ :=
      { toFun := fun e => ν e p Fin.elim0
        map_add' := fun e e' => congrArg (fun η : (p : P.E) → TangentSpace IP p [⋀^Fin 0]→L[ℝ] ℝ =>
          η p Fin.elim0) (ν.map_add e e')
        map_smul' := fun r e => congrArg (fun η : (p : P.E) → TangentSpace IP p [⋀^Fin 0]→L[ℝ] ℝ =>
          η p Fin.elim0) (ν.map_smul r e) }
    have h := congrArg L (b.sum_repr (Θ p (w 0)))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    refine (sum_form_apply Finset.univ _ p w).trans (Eq.trans ?_ h)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨ρ, hρ, fun g => ?_, fun X => ?_⟩
  · funext p
    refine ContinuousAlternatingMap.ext fun (w : Fin 1 → EP) => ?_
    refine (hval _ _).trans (Eq.trans ?_ (hval p w).symm)
    have h := congrArg (fun α => α p Fin.elim0) (heq g (LieGroup.adjoint I G g⁻¹ (Θ p (w 0))))
    have h2 := adjoint_inv_adjoint_apply (I := I) g⁻¹ (Θ p (w 0))
    rw [inv_inv] at h2
    rw [h2] at h
    refine (congrArg (fun Z => ν Z (op g • p) Fin.elim0) (hΘ.equivariant g p (w 0))).trans
      (Eq.trans ?_ h)
    exact congrArg (ν _ (op g • p)) (Subsingleton.elim _ _)
  · funext p
    refine ContinuousAlternatingMap.ext fun (w : Fin 0 → EP) => ?_
    refine (interiorProduct_apply X ρ p w).trans ((hval _ _).trans ?_)
    refine (congrArg (fun Z => ν Z p Fin.elim0) (hΘ.vertical p X)).trans ?_
    exact congrArg (ν X p) (Subsingleton.elim _ _)

/-- **Closed three-forms have no periods.** A closed three-form of `C`, pulled back to the base of a
bundle that maps equivariantly through two manifolds by maps killing closed forms in cohomology, has
the integral zero over every cycle. -/
theorem chainIntegral_threeForm_eq_zero [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EP]
    [IP.Boundaryless] [CompactSpace G] (hΘ : P.IsConnection I IP hP Θ)
    {E₂ H₂ E₃ H₃ EC HC : Type}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {J₂ : ModelWithCorners ℝ E₂ H₂} [J₂.Boundaryless]
    {J₃ : ModelWithCorners ℝ E₃ H₃} {IC : ModelWithCorners ℝ EC HC}
    {W₂ W₃ C : Type} [TopologicalSpace W₂] [ChartedSpace H₂ W₂] [IsManifold J₂ ∞ W₂]
    [TopologicalSpace W₃] [ChartedSpace H₃ W₃] [IsManifold J₃ ∞ W₃]
    [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [MulAction Gᵐᵒᵖ W₂] [MulAction Gᵐᵒᵖ W₃]
    (h₂ : ContMDiff (J₂.prod I) J₂ ∞ fun z : W₂ × G => op z.2 • z.1)
    {f₁ : P.E → W₂} (hf₁ : ContMDiff IP J₂ ∞ f₁)
    (hf₁g : ∀ (g : G) p, f₁ (op g • p) = op g • f₁ p)
    {f₂ : W₂ → W₃} (hf₂ : ContMDiff J₂ J₃ ∞ f₂)
    (hf₂g : ∀ (g : G) w, f₂ (op g • w) = op g • f₂ w)
    {π₃ : W₃ → C} (hπ₃ : ContMDiff J₃ IC ∞ π₃) (hπ₃g : ∀ (g : G) w, π₃ (op g • w) = π₃ w)
    {b : B → C} (hb : ContMDiff IB IC ∞ b) (hcomm : ∀ p, π₃ (f₂ (f₁ p)) = b (P.proj p))
    (hex₂ : ∀ ψ : (w : W₃) → TangentSpace J₃ w [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm J₃ ψ →
      extDeriv J₃ ψ = 0 → ∃ β : (w : W₂) → TangentSpace J₂ w [⋀^Fin 2]→L[ℝ] ℝ,
        IsSmoothForm J₂ β ∧ extDeriv J₂ β = pullback J₂ J₃ f₂ ψ)
    (hex₁ : ∀ ψ : (w : W₂) → TangentSpace J₂ w [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm J₂ ψ →
      extDeriv J₂ ψ = 0 → ∃ μ : (p : P.E) → TangentSpace IP p [⋀^Fin 0]→L[ℝ] ℝ,
        IsSmoothForm IP μ ∧ extDeriv IP μ = pullback IP J₂ f₁ ψ)
    {η : (c : C) → TangentSpace IC c [⋀^Fin 3]→L[ℝ] ℝ} (hη : IsSmoothForm IC η)
    (hηd : extDeriv IC η = 0) {z : SmoothSimplex IB B 3 →₀ ℤ} (hz : chainBoundary 2 z = 0) :
    chainIntegral IB (pullback IB IC b η) z = 0 := by
  have hact : ContMDiff (IP.prod I) IP ∞ fun x : P.E × G => op x.2 • x.1 := hP.contMDiff_smul
  -- an invariant primitive on `W₂`; its contractions are closed
  set ψ := pullback J₂ J₃ f₂ (pullback J₃ IC π₃ η) with hψdef
  have hψ : IsSmoothForm J₂ ψ := (hη.pullback hπ₃).pullback hf₂
  obtain ⟨β₂, hβ₂, hdβ₂⟩ := hex₂ _ (hη.pullback hπ₃)
    (by rw [extDeriv_pullback hη hπ₃, hηd, pullback_zero])
  have hπ₂ : MDifferentiable J₂ IC (π₃ ∘ f₂) := (hπ₃.comp hf₂).mdifferentiable (by simp)
  have hψeq : ψ = pullback J₂ IC (π₃ ∘ f₂) η :=
    (pullback_comp (hπ₃.mdifferentiable (by simp)) (hf₂.mdifferentiable (by simp)) η).symm
  have hπ₂g : ∀ (g : G) w, (π₃ ∘ f₂) (op g • w) = (π₃ ∘ f₂) w := fun g w => by
    simp [hf₂g, hπ₃g]
  obtain ⟨β₂', hβ₂', hβinv, hdβ₂'⟩ := exists_invariant_primitive h₂ hψ
    (hψeq ▸ isInvariantForm_pullback_of_forall_smul h₂ hπ₂ hπ₂g η) hβ₂ hdβ₂
  have hclosed : ∀ X : GroupLieAlgebra I G, extDeriv J₂ (interiorProduct I J₂ X β₂') = 0 :=
    fun X => by
      rw [extDeriv_interiorProduct h₂ hβ₂' hβinv, hdβ₂', hψeq,
        interiorProduct_pullback_of_forall_smul h₂ hπ₂ hπ₂g η X, neg_zero]
  -- the functions on the total space
  set β := pullback IP J₂ f₁ β₂' with hβdef
  have hβ : IsSmoothForm IP β := hβ₂'.pullback hf₁
  have hβinv' : IsInvariantForm G IP β := hβinv.pullback h₂ hf₁ hf₁g hact
  let α : GroupLieAlgebra I G →ₗ[ℝ] ((p : P.E) → TangentSpace IP p [⋀^Fin 1]→L[ℝ] ℝ) :=
    { toFun := fun X => interiorProduct I IP X β
      map_add' := fun X Y => interiorProduct_add_left X Y β
      map_smul' := fun r X => interiorProduct_smul_left r X β }
  obtain ⟨ν, hν, hνeq, hdν⟩ := exists_equivariant_primitive hact α
    (fun X => isSmoothForm_interiorProduct hact hβ X)
    (fun g X => pullback_interiorProduct hact hβinv' g X) fun X => by
      obtain ⟨ζ, hζ, hd⟩ := hex₁ _ (isSmoothForm_interiorProduct h₂ hβ₂' X) (hclosed X)
      exact ⟨ζ, hζ, hd.trans (interiorProduct_pullback hf₁ hf₁g hact X β₂').symm⟩
  -- the basic primitive
  obtain ⟨ρ, hρ, hρinv, hιρ⟩ := exists_horizontalCorrection_zero hΘ ν hν hνeq
  have h0 : IsSmoothForm IB (0 : (x : B) → TangentSpace IB x [⋀^Fin 3]→L[ℝ] ℝ) :=
    Submodule.zero_mem (smoothForms IB B 3)
  have key := chainIntegral_eq_of_basic_primitive hP (k := 1) (β := β + extDeriv IP ρ)
    (hβ.add hρ.extDeriv) (fun g => ?_) (fun X => ?_) h0 (η := pullback IB IC b η) ?_ hz
  · exact key.symm.trans (by rw [chainIntegral_zero])
  · rw [pullback_add, hβinv' g, (IsInvariantForm.extDeriv hact hρinv hρ) g]
  · have h := extDeriv_interiorProduct hact hρ hρinv X
    rw [hιρ, hdν] at h
    funext p
    ext v
    have h2 := congrArg (fun α => α p v) h
    show β p (Matrix.vecCons _ v) + extDeriv IP ρ p (Matrix.vecCons _ v) = 0
    exact eq_neg_iff_add_eq_zero.1 h2
  · rw [extDeriv_add hβ hρ.extDeriv, extDeriv_extDeriv hρ, add_zero, pullback_zero, sub_zero,
      extDeriv_pullback hβ₂' hf₁, hdβ₂', hψeq,
      ← pullback_comp hπ₂ (hf₁.mdifferentiable (by simp)),
      ← pullback_comp (hb.mdifferentiable (by simp)) (hP.contMDiff_proj.mdifferentiable (by simp))]
    exact congrArg (fun φ => pullback IP IC φ η) (funext hcomm)

end ChernSimons.Universal
