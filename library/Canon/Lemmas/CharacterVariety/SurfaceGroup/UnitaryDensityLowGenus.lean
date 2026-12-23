/-
Density of the unitary representations of the surface groups of the sphere and of the torus.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.LowGenus
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Sphere and torus: unitary representations are dense

A trace function on the representations in `SL₂(ℂ)` of the surface group of genus `g ≤ 1`
which vanishes at the representations with values in `SU(2)` is zero.

For `g = 0` the group is trivial.  For `g = 1` the two generators commute, so their images
under a representation `ρ` have a common eigenvector `v`.  Every element of the group then acts
on `v` by a scalar `χ`, a character of the group, and the trace of a matrix of determinant one
with the eigenvalue `c` is `c + c⁻¹`: the traces of `ρ` are those of the diagonal
representation with the same two eigenvalues.  A trace function only sees traces, so it is
enough to show that it vanishes at the pairs of diagonal matrices.  Along the two families
`z ↦ diag(exp(iz), exp(-iz))` it is a differentiable function of each parameter, the pairs with
real parameters are unitary, and a differentiable function on the complex line which vanishes
at the real numbers is zero.

## Main results

* `CharacterVariety.exists_mulVec_eq_smul_of_mul_comm`: two commuting complex matrices of size
  two have a common eigenvector.
* `CharacterVariety.trace_lift_eq_of_mulVec_eq_smul`: the traces of a representation of a free
  group whose generators have a common eigenvector.
* `CharacterVariety.injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_le_one`: density
  of the unitary representations of the surface group of genus at most one.
-/

open Matrix

namespace CharacterVariety

open Surface (surfaceRelator)

open Complex

section General

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- Restriction to the unitary representations is injective on the trace functions as soon as
a trace function which vanishes at the unitary representations is zero. -/
theorem injOn_unitaryRestriction_traceAlgebra_of_forall_eq_zero
    (h : ∀ f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ,
      (∀ u : Γ →* specialUnitaryGroup (Fin 2) ℂ,
        f (specialUnitaryGroup.toSpecialLinearGroup.comp u) = 0) → f = 0) :
    Set.InjOn (unitaryRestriction Γ)
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ) := by
  intro f hf g hg hfg
  refine sub_eq_zero.1 (h (f - g) (sub_mem hf hg) fun u => ?_)
  have h1 := congrFun hfg u
  rw [unitaryRestriction_apply, unitaryRestriction_apply] at h1
  rw [Pi.sub_apply, h1, sub_self]

/-- A trace function on the representations of a quotient of a group is the restriction of a
trace function on the representations of the group. -/
theorem exists_mem_traceAlgebra_forall_comp (π : Γ' →* Γ) (hπ : Function.Surjective π)
    {f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ) :
    ∃ f' ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ',
      ∀ ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ, f ρ = f' (ρ.comp π) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨γ, rfl⟩ := hf
    obtain ⟨γ', rfl⟩ := hπ γ
    exact ⟨traceFun _ γ', traceFun_mem_traceAlgebra _ γ', fun ρ => rfl⟩
  | algebraMap c => exact ⟨algebraMap ℂ _ c, Subalgebra.algebraMap_mem _ c, fun ρ => rfl⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨g₁, hg₁, e₁⟩ := h₁
    obtain ⟨g₂, hg₂, e₂⟩ := h₂
    exact ⟨g₁ + g₂, add_mem hg₁ hg₂, fun ρ => by rw [Pi.add_apply, Pi.add_apply, e₁, e₂]⟩
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨g₁, hg₁, e₁⟩ := h₁
    obtain ⟨g₂, hg₂, e₂⟩ := h₂
    exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun ρ => by rw [Pi.mul_apply, Pi.mul_apply, e₁, e₂]⟩

/-- A trace function takes the same value at two representations with the same traces. -/
theorem traceAlgebra_apply_eq_of_forall_trace_eq
    {f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ)
    {ρ ρ' : Γ →* SpecialLinearGroup (Fin 2) ℂ} (h : ∀ γ, (ρ γ).1.trace = (ρ' γ).1.trace) :
    f ρ = f ρ' := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨γ, rfl⟩ := hf
    exact h γ
  | algebraMap c => rfl
  | add f₁ f₂ _ _ h₁ h₂ => rw [Pi.add_apply, Pi.add_apply, h₁, h₂]
  | mul f₁ f₂ _ _ h₁ h₂ => rw [Pi.mul_apply, Pi.mul_apply, h₁, h₂]

end General

section Eigenvector

/-- Two commuting complex matrices of size two have a common eigenvector. -/
theorem exists_mulVec_eq_smul_of_mul_comm (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A * B = B * A) :
    ∃ (v : Fin 2 → ℂ) (s t : ℂ), v ≠ 0 ∧ A *ᵥ v = s • v ∧ B *ᵥ v = t • v := by
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have hW : ∀ x ∈ Module.End.eigenspace (Matrix.toLin' A) s,
      Matrix.toLin' B x ∈ Module.End.eigenspace (Matrix.toLin' A) s := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [Matrix.toLin'_apply] at hx
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  have : Nontrivial (Module.End.eigenspace (Matrix.toLin' A) s) :=
    Submodule.nontrivial_iff_ne_bot.2 hs
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' B).restrict hW)
  obtain ⟨w, hw⟩ := ht.exists_hasEigenvector
  refine ⟨w.1, s, t, fun h0 => hw.2 (Subtype.ext h0), ?_, ?_⟩
  · have h1 := Module.End.mem_eigenspace_iff.1 w.2
    rwa [Matrix.toLin'_apply] at h1
  · have h1 := congrArg Subtype.val hw.apply_eq_smul
    rwa [LinearMap.coe_restrict_apply, Matrix.toLin'_apply] at h1

/-- An eigenvalue `c` of a matrix of `SL₂(ℂ)` is not zero, and the trace of the matrix is
`c + c⁻¹`. -/
theorem trace_eq_add_inv_of_mulVec_eq_smul (M : SpecialLinearGroup (Fin 2) ℂ)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) {c : ℂ} (h : M.1 *ᵥ v = c • v) :
    c ≠ 0 ∧ M.1.trace = c + c⁻¹ := by
  have hdet : (M.1 - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, by
      rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
  have h1 : M.1.det = 1 := M.2
  rw [Matrix.det_fin_two] at hdet h1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
    mul_zero, sub_zero] at hdet
  have hc : c ≠ 0 := by
    rintro rfl
    rw [sub_zero, sub_zero, h1] at hdet
    exact one_ne_zero hdet
  refine ⟨hc, ?_⟩
  rw [Matrix.trace_fin_two]
  field_simp
  linear_combination h1 - hdet

/-- If every generator of a free group acts on the vector `v` by a scalar, so does every
element, by the value of the character with these scalars. -/
theorem lift_mulVec_eq_smul {ι : Type*} (X : ι → SpecialLinearGroup (Fin 2) ℂ) (c : ι → ℂˣ)
    (v : Fin 2 → ℂ) (h : ∀ i, (X i).1 *ᵥ v = (c i : ℂ) • v) (w : FreeGroup ι) :
    (FreeGroup.lift X w).1 *ᵥ v = ((FreeGroup.lift c w : ℂˣ) : ℂ) • v := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one, SpecialLinearGroup.coe_one, Matrix.one_mulVec, Units.val_one,
      one_smul]
  | of i => rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]; exact h i
  | inv_of i ih =>
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at ih
    rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    have h1 : (X i)⁻¹.1 *ᵥ ((X i).1 *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [ih, Matrix.mulVec_smul] at h1
    rw [Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ (Units.ne_zero _)]
    exact h1
  | mul x y hx hy =>
    rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hy,
      Matrix.mulVec_smul, hx, smul_smul, Units.val_mul, mul_comm]

/-- The traces of a representation of a free group whose generators have a common
eigenvector: the trace of the image of `w` is `χ w + (χ w)⁻¹` for the character `χ` of the
eigenvalues. -/
theorem trace_lift_eq_of_mulVec_eq_smul {ι : Type*} (X : ι → SpecialLinearGroup (Fin 2) ℂ)
    (c : ι → ℂˣ) {v : Fin 2 → ℂ} (hv : v ≠ 0) (h : ∀ i, (X i).1 *ᵥ v = (c i : ℂ) • v)
    (w : FreeGroup ι) :
    (FreeGroup.lift X w).1.trace =
      ((FreeGroup.lift c w : ℂˣ) : ℂ) + ((FreeGroup.lift c w : ℂˣ) : ℂ)⁻¹ :=
  (trace_eq_add_inv_of_mulVec_eq_smul _ hv (lift_mulVec_eq_smul X c v h w)).2

end Eigenvector

section Torus

/-- The diagonal matrix `diag(exp(iz), exp(-iz))` of `SL₂(ℂ)`. -/
noncomputable def sl2ExpDiag (z : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  sl2Diag (Complex.exp (I * z)) (Complex.exp (-(I * z)))
    (by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero])

/-- The matrix underlying `sl2ExpDiag`. -/
theorem coe_sl2ExpDiag (z : ℂ) :
    (sl2ExpDiag z).1 = !![Complex.exp (I * z), 0; 0, Complex.exp (-(I * z))] :=
  rfl

/-- Every diagonal matrix of `SL₂(ℂ)` is `diag(exp(iz), exp(-iz))` for some `z`. -/
theorem exists_sl2ExpDiag_eq_sl2Diag (c : ℂˣ) :
    ∃ z : ℂ, sl2ExpDiag z = sl2Diag (c : ℂ) ((c : ℂ)⁻¹) (mul_inv_cancel₀ c.ne_zero) := by
  refine ⟨-I * Complex.log c, Subtype.ext ?_⟩
  have h : Complex.exp (I * (-I * Complex.log c)) = c := by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, Complex.exp_log c.ne_zero]
  rw [coe_sl2ExpDiag, coe_sl2Diag, Complex.exp_neg, h]

/-- For a real parameter the matrix `diag(exp(ix), exp(-ix))` is unitary. -/
theorem exists_toSpecialLinearGroup_eq_sl2ExpDiag (x : ℝ) :
    ∃ u : specialUnitaryGroup (Fin 2) ℂ,
      specialUnitaryGroup.toSpecialLinearGroup u = sl2ExpDiag x := by
  have hu : Complex.exp (I * x) * starRingEnd ℂ (Complex.exp (I * x)) +
      (0 : ℂ) * starRingEnd ℂ 0 = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  refine ⟨unitaryOfPair (Complex.exp (I * x)) 0 hu, Subtype.ext ?_⟩
  rw [specialUnitaryGroup.coe_toSpecialLinearGroup, coe_unitaryOfPair, coe_sl2ExpDiag,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp

/-- The diagonal matrices `diag(exp(iz), exp(-iz))` commute. -/
theorem sl2ExpDiag_mul_comm (z w : ℂ) : sl2ExpDiag z * sl2ExpDiag w = sl2ExpDiag w * sl2ExpDiag z :=
  (sl2Diag_commute _ _ _ _ _ _).eq

/-- The family `z ↦ (diag(exp(iz), exp(-iz)), B)` of pairs of matrices is holomorphic. -/
theorem isHolomorphicFamily_sl2ExpDiag_left (B : SpecialLinearGroup (Fin 2) ℂ) :
    IsHolomorphicFamily fun (z : ℂ) (i : Fin 1 ⊕ Fin 1) =>
      Sum.elim (fun _ => sl2ExpDiag z) (fun _ => B) i := by
  intro i a b
  rcases i with i | i
  · fin_cases a <;> fin_cases b <;> simp only [Sum.elim_inl, coe_sl2ExpDiag] <;> simp <;> fun_prop
  · simp only [Sum.elim_inr]
    exact differentiable_const _

/-- The family `z ↦ (A, diag(exp(iz), exp(-iz)))` of pairs of matrices is holomorphic. -/
theorem isHolomorphicFamily_sl2ExpDiag_right (A : SpecialLinearGroup (Fin 2) ℂ) :
    IsHolomorphicFamily fun (z : ℂ) (i : Fin 1 ⊕ Fin 1) =>
      Sum.elim (fun _ => A) (fun _ => sl2ExpDiag z) i := by
  intro i a b
  rcases i with i | i
  · simp only [Sum.elim_inl]
    exact differentiable_const _
  · fin_cases a <;> fin_cases b <;> simp only [Sum.elim_inr, coe_sl2ExpDiag] <;> simp <;> fun_prop

/-- A regular function on the representations of the free group on two generators which
vanishes at the pairs `(diag(exp(ix), exp(-ix)), diag(exp(iy), exp(-iy)))` with `x`, `y` real
vanishes at these pairs for all complex `x`, `y`. -/
theorem eq_zero_of_forall_real_sl2ExpDiag
    {f : (FreeGroup (Fin 1 ⊕ Fin 1) →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ coordinateRing (FreeGroup (Fin 1 ⊕ Fin 1)))
    (h : ∀ x y : ℝ, f (FreeGroup.lift fun i : Fin 1 ⊕ Fin 1 =>
      Sum.elim (fun _ => sl2ExpDiag x) (fun _ => sl2ExpDiag y) i) = 0) (z w : ℂ) :
    f (FreeGroup.lift fun i : Fin 1 ⊕ Fin 1 =>
      Sum.elim (fun _ => sl2ExpDiag z) (fun _ => sl2ExpDiag w) i) = 0 := by
  have h1 : ∀ (y : ℝ) (z : ℂ), f (FreeGroup.lift fun i : Fin 1 ⊕ Fin 1 =>
      Sum.elim (fun _ => sl2ExpDiag z) (fun _ => sl2ExpDiag y) i) = 0 := fun y z =>
    eq_zero_of_differentiable_of_forall_real
      ((isHolomorphicFamily_sl2ExpDiag_left (sl2ExpDiag y)).differentiable_of_mem_coordinateRing hf)
      (fun x => h x y) z
  exact eq_zero_of_differentiable_of_forall_real
    ((isHolomorphicFamily_sl2ExpDiag_right (sl2ExpDiag z)).differentiable_of_mem_coordinateRing hf)
    (fun y => h1 y z) w

/-- A pair of commuting unitary matrices is a unitary representation of the surface group of
genus one. -/
theorem exists_unitaryRep_surfaceRelator_one (u₁ u₂ : specialUnitaryGroup (Fin 2) ℂ)
    (h : u₁ * u₂ = u₂ * u₁) :
    ∃ ρ : PresentedGroup {surfaceRelator 1} →* specialUnitaryGroup (Fin 2) ℂ,
      ∀ i : Fin 1 ⊕ Fin 1, ρ (PresentedGroup.of i) = Sum.elim (fun _ => u₁) (fun _ => u₂) i := by
  refine ⟨PresentedGroup.toGroup (f := fun i : Fin 1 ⊕ Fin 1 =>
    Sum.elim (fun _ => u₁) (fun _ => u₂) i) ?_, fun i => PresentedGroup.toGroup.of _⟩
  intro r hr
  rw [Set.mem_singleton_iff.1 hr, Surface.surfaceRelator_succ, List.ofFn_zero, List.prod_nil,
    mul_one, map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr, h, mul_inv_cancel_right,
    mul_inv_cancel]

/-- A trace function on the representations of the surface group of genus one which vanishes
at the unitary representations is zero. -/
theorem eq_zero_of_forall_unitary_eq_zero_surfaceRelator_one
    {f : (PresentedGroup {surfaceRelator 1} →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
      (PresentedGroup {surfaceRelator 1}))
    (h : ∀ u : PresentedGroup {surfaceRelator 1} →* specialUnitaryGroup (Fin 2) ℂ,
      f (specialUnitaryGroup.toSpecialLinearGroup.comp u) = 0) : f = 0 := by
  obtain ⟨f', hf', hff'⟩ := exists_mem_traceAlgebra_forall_comp
    (PresentedGroup.mk {surfaceRelator 1}) (PresentedGroup.mk_surjective _) hf
  -- the lifted function vanishes at the pairs of diagonal matrices
  have hdiag : ∀ z w : ℂ, f' (FreeGroup.lift fun i : Fin 1 ⊕ Fin 1 =>
      Sum.elim (fun _ => sl2ExpDiag z) (fun _ => sl2ExpDiag w) i) = 0 := by
    refine eq_zero_of_forall_real_sl2ExpDiag (traceAlgebra_le_invariantRing hf').1 fun x y => ?_
    obtain ⟨u₁, hu₁⟩ := exists_toSpecialLinearGroup_eq_sl2ExpDiag x
    obtain ⟨u₂, hu₂⟩ := exists_toSpecialLinearGroup_eq_sl2ExpDiag y
    have hc : u₁ * u₂ = u₂ * u₁ := by
      have h1 : specialUnitaryGroup.toSpecialLinearGroup (u₁ * u₂) =
          specialUnitaryGroup.toSpecialLinearGroup (u₂ * u₁) := by
        rw [map_mul, map_mul, hu₁, hu₂, sl2ExpDiag_mul_comm]
      have h2 : (specialUnitaryGroup.toSpecialLinearGroup (u₁ * u₂)).1 =
          (specialUnitaryGroup.toSpecialLinearGroup (u₂ * u₁)).1 := congrArg Subtype.val h1
      exact Subtype.ext h2
    obtain ⟨ρ, hρ⟩ := exists_unitaryRep_surfaceRelator_one u₁ u₂ hc
    have h2 : (FreeGroup.lift fun i : Fin 1 ⊕ Fin 1 =>
        Sum.elim (fun _ => sl2ExpDiag x) (fun _ => sl2ExpDiag y) i) =
        (specialUnitaryGroup.toSpecialLinearGroup.comp ρ).comp
          (PresentedGroup.mk {surfaceRelator 1}) := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rw [FreeGroup.lift_apply_of]
      have h3 : ρ (PresentedGroup.mk {surfaceRelator 1} (FreeGroup.of i)) =
          Sum.elim (fun _ => u₁) (fun _ => u₂) i := hρ i
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h3]
      rcases i with i | i
      · exact hu₁.symm
      · exact hu₂.symm
    rw [h2, ← hff']
    exact h ρ
  funext ρ
  -- a common eigenvector of the images of the two generators
  have hcomm : (ρ (PresentedGroup.of (Sum.inl 0))).1 * (ρ (PresentedGroup.of (Sum.inr 0))).1 =
      (ρ (PresentedGroup.of (Sum.inr 0))).1 * (ρ (PresentedGroup.of (Sum.inl 0))).1 := by
    rw [← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, ← map_mul, ← map_mul,
      commute_of_surfaceRelator_one.eq]
  obtain ⟨v, s, t, hv, hs, ht⟩ := exists_mulVec_eq_smul_of_mul_comm _ _ hcomm
  have hs0 := (trace_eq_add_inv_of_mulVec_eq_smul _ hv hs).1
  have ht0 := (trace_eq_add_inv_of_mulVec_eq_smul _ hv ht).1
  set c : Fin 1 ⊕ Fin 1 → ℂˣ := fun i =>
    Sum.elim (fun _ => Units.mk0 s hs0) (fun _ => Units.mk0 t ht0) i with hc
  have hX : ∀ i : Fin 1 ⊕ Fin 1, (ρ (PresentedGroup.of i)).1 *ᵥ v = (c i : ℂ) • v := by
    rintro (i | i)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hs
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ht
  have hY : ∀ i : Fin 1 ⊕ Fin 1,
      (sl2Diag (c i : ℂ) ((c i : ℂ)⁻¹) (mul_inv_cancel₀ (c i).ne_zero)).1 *ᵥ ![1, 0] =
        (c i : ℂ) • ![1, 0] := by
    intro i
    rw [coe_sl2Diag]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
  have hρ : ρ.comp (PresentedGroup.mk {surfaceRelator 1}) =
      FreeGroup.lift fun i => ρ (PresentedGroup.of i) :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]
      rfl
  obtain ⟨z, hz⟩ := exists_sl2ExpDiag_eq_sl2Diag (Units.mk0 s hs0)
  obtain ⟨w, hw⟩ := exists_sl2ExpDiag_eq_sl2Diag (Units.mk0 t ht0)
  have hD : (fun i : Fin 1 ⊕ Fin 1 => Sum.elim (fun _ => sl2ExpDiag z) (fun _ => sl2ExpDiag w) i) =
      fun i => sl2Diag (c i : ℂ) ((c i : ℂ)⁻¹) (mul_inv_cancel₀ (c i).ne_zero) := by
    funext i
    rcases i with i | i
    · exact hz
    · exact hw
  rw [hff' ρ, hρ, Pi.zero_apply, ← hdiag z w, hD]
  refine traceAlgebra_apply_eq_of_forall_trace_eq hf' fun γ => ?_
  rw [trace_lift_eq_of_mulVec_eq_smul _ c hv hX, trace_lift_eq_of_mulVec_eq_smul _ c he hY]

end Torus

/-- Unitary representations of the surface group of genus `g ≤ 1` are dense. -/
theorem injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_le_one (g : ℕ) (hg : g ≤ 1) :
    Set.InjOn (unitaryRestriction (PresentedGroup {surfaceRelator g}))
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (PresentedGroup {surfaceRelator g})) := by
  refine injOn_unitaryRestriction_traceAlgebra_of_forall_eq_zero fun f hf h => ?_
  interval_cases g
  · funext ρ
    have hρ : ρ = specialUnitaryGroup.toSpecialLinearGroup.comp
        (1 : PresentedGroup {surfaceRelator 0} →* specialUnitaryGroup (Fin 2) ℂ) :=
      MonoidHom.ext fun γ => by
        rw [eq_one_of_surfaceRelator_zero γ, map_one, map_one]
    rw [hρ, h 1, Pi.zero_apply]
  · exact eq_zero_of_forall_unitary_eq_zero_surfaceRelator_one hf h

end CharacterVariety
