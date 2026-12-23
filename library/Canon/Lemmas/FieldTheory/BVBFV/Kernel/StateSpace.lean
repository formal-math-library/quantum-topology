/-
The space of states of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.BoundaryForm

/-!
# The space of states of abelian BF theory

The states of abelian BF theory are the sums over `m₁` and `m₂` of the functionals
`∫ R_{m₁m₂} π₁₁*𝔸 ⋯ π₁ₘ*𝔸 π₂₁*𝔹 ⋯ π₂ₘ*𝔹` of the boundary superfields, where `R_{m₁m₂}` is a
distributional form on `(∂₁M)^m₁ × (∂₂M)^m₂` with values in the half-densities on the residual
fields.

## Main definitions

* `BVBFV.formalHalfDensities V`: the half-densities on `V`.

## Main results

* `BVBFV.isState_iff_exists_distributionalForm`: the theorem.
-/

open scoped Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {m₁ m₂ : ℕ} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- A linear functional of functions whose values are formal functions of `r`. -/
theorem map_mem_formalFunctions {W : GradedSpace} {Y : Type*} {S : Submodule ℝ (Y → ℂ)}
    {b : List W.Point → S} (h : ∀ y, (fun r => (b r).1 y) ∈ formalFunctions W ℂ)
    (φ : S →ₗ[ℝ] ℂ) : (fun r => φ (b r)) ∈ formalFunctions W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x x' => ?_⟩
  · rw [← map_add]
    exact congrArg φ (Subtype.ext (funext fun y => (h y).1 pre post i v v'))
  · rw [← map_smul]
    exact congrArg φ (Subtype.ext (funext fun y => (h y).2.1 pre post i c v))
  · rw [koszulSign, ← zsmul_eq_mul, ← map_zsmul]
    refine congrArg φ (Subtype.ext (funext fun y => ((h y).2.2 pre post x x').trans ?_))
    exact (zsmul_eq_mul _ _).symm

/-- A formal function is one of its residual arguments. -/
theorem residual_mem_formalFunctions
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    (fun r => f (residualList r ++ l)) ∈ formalFunctions (GradedSpace.ofDegrees V) ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x x' => ?_⟩ <;>
    simp only [residualList, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  · exact hf.1 _ _ (Sum.inl i) v v'
  · exact hf.2.1 _ _ (Sum.inl i) c v
  · exact hf.2.2 _ _ ⟨Sum.inl x.1, x.2⟩ ⟨Sum.inl x'.1, x'.2⟩

/-- A linear map has a linear section on its range. -/
theorem exists_section {D M : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup M] [Module ℝ M]
    (K : D →ₗ[ℝ] M) : ∃ σ : LinearMap.range K →ₗ[ℝ] D, ∀ s, K (σ s) = s := by
  obtain ⟨σ, hσ⟩ := K.rangeRestrict.exists_rightInverse_of_surjective K.range_rangeRestrict
  exact ⟨σ, fun s => congrArg Subtype.val (LinearMap.congr_fun hσ s)⟩

variable (V) in
/-- The **half-densities** on `V` whose values are formal functions on `V`.

See more: cmr-perturbative-quantum-gauge p.42 -/
def formalHalfDensities :
    Submodule ℝ (GradedBasis V → List (GradedSpace.ofDegrees V).Point → ℂ) where
  carrier := {μ | IsHalfDensity μ ∧ ∀ e, μ e ∈ formalFunctions (GradedSpace.ofDegrees V) ℂ}
  add_mem' h h' := ⟨fun e e' => by simp only [Pi.add_apply, h.1 e e', h'.1 e e', smul_add],
    fun e => add_mem (h.2 e) (h'.2 e)⟩
  zero_mem' := ⟨fun _ _ => (smul_zero _).symm, fun _ => zero_mem _⟩
  smul_mem' c μ h := ⟨fun e e' => by simp only [Pi.smul_apply, h.1 e e', smul_comm c],
    fun e => by
      rw [Pi.smul_apply, ← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (h.2 e)⟩

/-- Functionals of a space `D` that depend on residual arguments as a half-density does may be
chosen to do so linearly. -/
theorem exists_halfDensity_valued {A Y : Type*} [AddCommGroup A] [Module ℝ A]
    (D : Submodule ℝ (A →ₗ[ℝ] ℂ)) (p : Y → A)
    {b : GradedBasis V → List (GradedSpace.ofDegrees V).Point → Y → ℂ}
    (hb : ∀ e r, ∃ γ ∈ D, ∀ y, γ (p y) = b e r y)
    (hd : ∀ y, IsHalfDensity fun e r => b e r y)
    (hf : ∀ e y, (fun r => b e r y) ∈ formalFunctions (GradedSpace.ofDegrees V) ℂ) :
    ∃ R : A →ₗ[ℝ] formalHalfDensities V, (∀ e r, ∃ γ ∈ D, ∀ η, (R η).1 e r = γ η) ∧
      ∀ e r y, (R (p y)).1 e r = b e r y := by
  let K : D →ₗ[ℝ] (Y → ℂ) :=
    { toFun := fun γ y => γ.1 (p y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨σ, hσ⟩ := exists_section K
  have hK : ∀ e r, b e r ∈ LinearMap.range K := fun e r => by
    obtain ⟨γ, hγ, h⟩ := hb e r
    exact ⟨⟨γ, hγ⟩, funext h⟩
  let B : GradedBasis V → List (GradedSpace.ofDegrees V).Point → LinearMap.range K := fun e r =>
    ⟨b e r, hK e r⟩
  have hB : ∀ e e' r, B e' r = |berezinian e e'| ^ (1 / 2 : ℝ) • B e r := fun e e' r =>
    Subtype.ext (funext fun y => congrFun (hd y e e') r)
  refine ⟨{
      toFun := fun η => ⟨fun e r => (σ (B e r)).1 η, fun e e' => funext fun r => ?_,
        fun e => map_mem_formalFunctions (b := B e) (hf e)
          ((LinearMap.applyₗ η).comp (D.subtype.comp σ))⟩
      map_add' := fun η θ => Subtype.ext (funext fun e => funext fun r => map_add _ η θ)
      map_smul' := fun t η => Subtype.ext (funext fun e => funext fun r => map_smul _ t η) },
    fun e r => ⟨_, (σ (B e r)).2, fun η => rfl⟩, fun e r y => congrFun (hσ (B e r)) y⟩
  show (σ (B e' r)).1 η = _
  rw [hB e e' r, map_smul]
  rfl

variable {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The values of a state on boundary fields in the order of the factors of `(∂₁M)^m₁ × (∂₂M)^m₂`
are the integrals of their product against a distributional form with values in half-densities. -/
theorem IsState.exists_distributionalForm (hΨ : IsState Ψ)
    (c : (Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Index) → ℂ) :
    ∃ R : distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂)
        (formalHalfDensities V),
      ∀ e r y, (∀ a, (y a).1.isLeft = a.isLeft) → (R.1 (boundaryProduct y)).1 e r =
        c (fun a => (y a).1) * Ψ e (residualList r ++ (boundaryFactors m₁ m₂).map fun a =>
          boundaryPoint V (y a).2) := by
  have h0 : ∀ e r, ∃ γ ∈ distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) ℂ,
      ∀ y : {y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point // ∀ a, (y a).1.isLeft = a.isLeft},
        γ (boundaryProduct y.1) = c (fun a => (y.1 a).1) * Ψ e (residualList r ++
          (boundaryFactors m₁ m₂).map fun a => boundaryPoint V (y.1 a).2) := fun e r => by
    obtain ⟨γ, hγ, h⟩ := (hΨ.2 e).exists_distributionalForm (residualList r) c
    exact ⟨γ, hγ, fun y => h y.1 y.2⟩
  obtain ⟨R, hR, h⟩ := exists_halfDensity_valued _ _ h0
    (fun y e e' => funext fun r => (congrArg (_ * ·) (congrFun (hΨ.1 e e') _)).trans
      (mul_smul_comm (|berezinian e e'| ^ (1 / 2 : ℝ)) (c _) (Ψ e _)))
    fun e y => Submodule.smul_mem _ _ (residual_mem_formalFunctions (hΨ.2 e).1 _)
  refine ⟨⟨R, fun q => ?_⟩, fun e r y hy => h e r ⟨y, hy⟩⟩
  refine (continuous_pi fun e => continuous_pi fun r => ?_).subtype_mk _
  obtain ⟨γ, hγ, h'⟩ := hR e r
  exact (hγ q).congr fun η => (h' _).symm

/-- A formal function that vanishes on residual arguments followed by boundary fields is zero. -/
theorem eq_zero_of_apply_eq_zero
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (h : ∀ r (x : List (boundaryFields P).Point),
      f (residualList r ++ x.map fun z => boundaryPoint V z.2) = 0) : f = 0 := by
  funext l
  obtain ⟨r, b, hl⟩ := exists_perm_residual_boundary l
  obtain ⟨s, hs⟩ := exists_const_perm_tail hf hl
  exact (hs []).trans ((congrArg (s * ·) (h r b)).trans (mul_zero s))

section

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F]

/-- The integral of superfields against a distributional form is continuous in the first field. -/
theorem tendsto_superfieldIntegral
    (γ : distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) F)
    (i : (boundaryFields P).Index) {a : ℕ → (boundaryFields P).space i}
    (ha : TendsToZeroSmoothly fun j => stateFieldForm i (a j)) (b : List (boundaryFields P).Point) :
    Tendsto (fun j => superfieldIntegral γ.1 (⟨i, a j⟩ :: b)) atTop (𝓝 0) := by
  let s : (Fin m₁ ⊕ Fin m₂ ≃ Fin (b.length + 1)) → ℤ := fun π =>
    (superfieldSign (fun k => (List.get (⟨i, 0⟩ :: b) k).1) π : ℤ)
  have h : ∀ j, ∑ π, s π • γ.1 (boundaryProduct (Function.update
      (fun c => List.get (⟨i, 0⟩ :: b) (π c)) (π.symm 0) ⟨i, a j⟩)) =
        superfieldIntegral γ.1 (⟨i, a j⟩ :: b) := fun j => Finset.sum_congr rfl fun π _ => by
    rw [← get_comp_eq_update i (a j)]
    exact congrArg (fun i => (superfieldSign i π : ℤ) • _) (funext (fst_get_cons i 0 (a j) b))
  refine ((tendsto_finsetSum _ fun π _ => (tendsto_boundaryProduct γ.2 _ (π.symm 0) i a
    ha).const_smul (s π)).congr h).trans ?_
  simp

end

/-- **The space of states** of abelian BF theory.  A function `Ψ` of the graded bases of the
residual fields, with formal functions of residual and boundary fields as values, is a state exactly
when it is a sum over `m₁` and `m₂` of functionals
`τ ∫ R_{m₁m₂}(a, b) π₁₁*𝔸 ⋯ π₁ₘ₁*𝔸 π₂₁*𝔹 ⋯ π₂ₘ₂*𝔹` of the boundary superfields `𝔸` and `𝔹`, where
`R_{m₁m₂}` is a distributional form on `(∂₁M)^m₁ × (∂₂M)^m₂` with values in the half-densities on
the residual fields.  On `m` boundary fields only the functionals with `m₁ + m₂ = m` count.  The
number `τ ≠ 0` is a constant factor, like the powers of the torsion of the boundary with which the
functionals become half-densities on the boundary fields; it does not change the space. -/
theorem isState_iff_exists_distributionalForm {τ : ℂ} (hτ : τ ≠ 0) : IsState Ψ ↔
    (∀ e, Ψ e ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) ∧
      ∃ R : ∀ m₁ m₂, distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂)
          (formalHalfDensities V),
        ∀ e r (x : List (boundaryFields P).Point),
          Ψ e (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++ x.map fun x => ⟨Sum.inr x.1, x.2⟩) =
            τ * ∑ m ∈ Finset.antidiagonal x.length, (superfieldIntegral (R m.1 m.2).1 x).1 e r := by
  let ev : GradedBasis V → List (GradedSpace.ofDegrees V).Point → formalHalfDensities V →ₗ[ℝ] ℂ :=
    fun e r => (LinearMap.proj r).comp ((LinearMap.proj e).comp (formalHalfDensities V).subtype)
  constructor
  · intro hΨ
    choose R hR using fun m₁ m₂ => hΨ.exists_distributionalForm (m₁ := m₁) (m₂ := m₂)
      fun i => (placementCount m₁ m₂ : ℂ)⁻¹ * (frontSign i : ℤ) * τ⁻¹
    refine ⟨fun e => (hΨ.2 e).1, R, fun e r x => ?_⟩
    have h := sum_superfieldIntegral (Submodule.smul_mem _ τ⁻¹ (hΨ.2 e).1) (residualList r)
      (γ := fun m₁ m₂ => ev e r ∘ₗ (R m₁ m₂).1)
      (fun m₁ m₂ y hy => (hR m₁ m₂ e r y hy).trans (mul_assoc _ _ _)) x
    exact (inv_mul_eq_iff_eq_mul₀ hτ).1 (h.symm.trans
      (Finset.sum_congr rfl fun m _ => (map_superfieldIntegral (ev e r) _ x).symm))
  · rintro ⟨hf, R, h⟩
    refine ⟨fun e e' => sub_eq_zero.1 (eq_zero_of_apply_eq_zero (sub_mem (hf e') ?_) fun r x => ?_),
      fun e => (isDistributional_iff _).2 ⟨hf e, fun i a ha l => ?_⟩⟩
    · rw [← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (hf e)
    · refine (congrArg₂ (fun a b => a - |berezinian e e'| ^ (1 / 2 : ℝ) • b) (h e' r x)
        (h e r x)).trans (sub_eq_zero.2 ?_)
      rw [← mul_smul_comm, Finset.smul_sum]
      exact congrArg (τ * ·) (Finset.sum_congr rfl fun m _ =>
        congrFun ((superfieldIntegral (R m.1 m.2).1 x).2.1 e e') r)
    · obtain ⟨r, b, c, hc⟩ := exists_const_cons (hf e) i l
      have hev : Continuous (ev e r) :=
        (continuous_apply r).comp ((continuous_apply e).comp continuous_subtype_val)
      have h1 := (tendsto_finsetSum (Finset.antidiagonal (b.length + 1)) fun m _ =>
        (hev.tendsto 0).comp (tendsto_superfieldIntegral (R m.1 m.2) i ha b)).const_mul τ
      refine ((h1.const_mul c).congr fun j =>
        ((hc (a j)).trans (congrArg (c * ·) (h e r _))).symm).trans ?_
      simp

end BVBFV

end
