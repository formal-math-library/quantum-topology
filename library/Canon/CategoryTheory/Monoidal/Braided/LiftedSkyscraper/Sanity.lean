/-
Tests for the braiding on the lifted twisted skyscraper category.
-/
import Canon.CategoryTheory.Monoidal.Braided.LiftedSkyscraper
import Canon.CategoryTheory.Monoidal.Braided.TwistedSkyscraper
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for `TwistedSkyscraper.liftedSkyBraiding`

* The section `σ(ξ, ξ') = exp(-πi B(ξ, ξ'))` of a real bilinear form: its values have absolute
  value one and are multiplicative in each variable.
* The braiding of two skyscrapers `δ_ξ`, `δ_ξ'` is `σ(ξ, ξ')` times the exchange, relative to
  the trivialization `δ_ξ ⊗ δ_ξ' ≅ δ_{ξ + ξ'}`, which is compatible with the associator; the
  double braiding.
* For a torus with lattice `P` and a twisting with form `⟨·,·⟩`: the braiding of the skyscrapers
  at `a ⊗ π` and `b ⊗ π'` is `exp(-πi a b ⟨π, π'⟩)`; the braidings are multiplicative in each
  skyscraper; the double braiding is `exp(-2πi⟨ξ, ξ'⟩)`, the coboundary of the ribbon twist
  `θ(ξ) = exp(-πi⟨ξ, ξ⟩)`; on lattice points the braiding is the sign
  `(-1) ^ ⟨π, π'⟩`, the self-braiding is trivial there since the form is even, and no skyscraper
  at a nonzero lattice point braids trivially with all others since the form is non-degenerate.
* Values: the circle with its form `2xy` of level one, and the form of the root lattice `A₂`.
* The category with this braiding is a `TwistedSkyscraper.BraidedSkyscraperCategory` whose
  self-braiding scalars are the `exp(-πi⟨ξ, ξ⟩)`.
-/

namespace TwistedSkyscraper.LiftedSkyBraidingSanity

open CategoryTheory MonoidalCategory Limits groupCohomology TensorCat

open scoped TensorProduct

universe w

section Form

variable {V : Type w} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-! ### The section `σ` of a real bilinear form -/

/-- The value of the section `σ` at `(ξ, ξ')` is `exp(-πi B(ξ, ξ'))`. -/
theorem liftedSection_apply (ξ ξ' : V) :
    liftedSection B (ξ, ξ') = Complex.exp (-(Real.pi * Complex.I * (B ξ ξ' : ℂ))) :=
  rfl

/-- The scalar `σ(ξ, ξ')` is `exp(-πi B(ξ, ξ'))`. -/
theorem coe_liftedSigma (ξ ξ' : V) :
    (liftedSigma B ξ ξ' : ℂ) = Complex.exp (-(Real.pi * Complex.I * (B ξ ξ' : ℂ))) :=
  rfl

/-- The scalars `σ(ξ, ξ')` lie on the unit circle. -/
theorem norm_liftedSigma (ξ ξ' : V) : ‖(liftedSigma B ξ ξ' : ℂ)‖ = 1 := by
  rw [coe_liftedSigma]
  have h : -(Real.pi * Complex.I * (B ξ ξ' : ℂ)) = ((-(Real.pi * B ξ ξ') : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem liftedSigma_zero_left (ξ' : V) : liftedSigma B 0 ξ' = 1 := by
  apply Units.ext
  simp [coe_liftedSigma]

theorem liftedSigma_zero_right (ξ : V) : liftedSigma B ξ 0 = 1 := by
  apply Units.ext
  simp [coe_liftedSigma]

/-- `σ` at the negative of a vector is the inverse. -/
theorem liftedSigma_neg_left (ξ ξ' : V) : liftedSigma B (-ξ) ξ' = (liftedSigma B ξ ξ')⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← liftedSigma_add_left, neg_add_cancel, liftedSigma_zero_left]

/-- The product `σ(ξ, ξ') σ(ξ', ξ)` is the coboundary of the function
`θ(ξ) = exp(-πi B(ξ, ξ))`: it is `θ(ξ + ξ') θ(ξ)⁻¹ θ(ξ')⁻¹`. -/
theorem coe_liftedSigma_mul_swap (ξ ξ' : V) :
    (liftedSigma B ξ ξ' : ℂ) * (liftedSigma B ξ' ξ : ℂ) =
      Complex.exp (-(Real.pi * Complex.I * (B (ξ + ξ') (ξ + ξ') : ℂ))) *
        (Complex.exp (-(Real.pi * Complex.I * (B ξ ξ : ℂ))))⁻¹ *
        (Complex.exp (-(Real.pi * Complex.I * (B ξ' ξ' : ℂ))))⁻¹ := by
  rw [coe_liftedSigma, coe_liftedSigma, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_add, LinearMap.add_apply, Complex.ofReal_add]
  ring

/-- The abelian 3-cocycle `(1, σ)`: its 3-cocycle is trivial. -/
theorem liftedCocycle_fst (ξ₁ ξ₂ ξ₃ : Multiplicative V) :
    (liftedCocycle B).1.1 ξ₁ ξ₂ ξ₃ = 1 :=
  rfl

/-- The abelian 3-cocycle `(1, σ)`: its braiding scalars are `σ`. -/
theorem liftedCocycle_snd (ξ ξ' : V) :
    (liftedCocycle B).1.2 (Multiplicative.ofAdd ξ) (Multiplicative.ofAdd ξ') =
      liftedSigma B ξ ξ' :=
  rfl

/-! ### The braiding of skyscrapers -/

/-- The skyscraper `ℂ_ξ`: the line of degree `ξ`. -/
noncomputable abbrev sky (ξ : V) : VecG ℂ (mulAbelianCocycles₃.toCocycle (liftedCocycle B)) :=
  VecG.single ℂ _ (Multiplicative.ofAdd ξ)

theorem degPreserving_sky {ξ ξ' ζ : V} (h : ξ + ξ' = ζ) :
    VecG.Obj.DegPreserving (sky B ξ ⊗ sky B ξ') (sky B ζ) (Equiv.prodPUnit PUnit) := fun _ => by
  show Multiplicative.ofAdd ζ = Multiplicative.ofAdd ξ * Multiplicative.ofAdd ξ'
  rw [← ofAdd_add, h]

/-- The trivialization `ℂ_ξ ⊗ ℂ_ξ' ≅ ℂ_ζ` for `ξ + ξ' = ζ`: the basis vector of the tensor
product goes to the basis vector of the line. -/
noncomputable def skyTensorIso {ξ ξ' ζ : V} (h : ξ + ξ' = ζ) : sky B ξ ⊗ sky B ξ' ≅ sky B ζ :=
  VecG.monoIso (Equiv.prodPUnit PUnit) (degPreserving_sky B h) (fun _ => 1)

theorem mat_skyTensorIso_hom {ξ ξ' ζ : V} (h : ξ + ξ' = ζ) (p : PUnit × PUnit) (u : PUnit) :
    VecG.mat (skyTensorIso B h).hom p u = 1 := by
  rw [skyTensorIso, VecG.monoIso_hom, VecG.mat_mono_apply]
  simp

/-- **The entries of the braiding**: the basis vector `(i, j)` of `X ⊗ Y` goes to
`exp(-πi B(deg i, deg j))` times the basis vector `(j, i)` of `Y ⊗ X`. -/
theorem mat_braiding_hom (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle (liftedCocycle B)))
    (p : X.ι × Y.ι) (q : Y.ι × X.ι) :
    VecG.mat ((liftedFormBraiding B).braiding X Y).hom p q =
      if (p.2, p.1) = q then
        Complex.exp (-(Real.pi * Complex.I * (B (X.deg p.1).toAdd (Y.deg p.2).toAdd : ℂ)))
      else 0 :=
  rfl

/-- The braiding of two skyscrapers `ℂ_ξ`, `ℂ_ξ'` has the entry `exp(-πi B(ξ, ξ'))`. -/
theorem mat_braiding_hom_single (ξ ξ' : V) :
    VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
      (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      Complex.exp (-(Real.pi * Complex.I * (B ξ ξ' : ℂ))) :=
  rfl

/-- **The braiding `β_{ξ,ξ'} : ℂ_ξ ⊗ ℂ_ξ' ⟶ ℂ_ξ' ⊗ ℂ_ξ` is multiplication by `σ(ξ, ξ')`**
relative to the trivializations of the two tensor products. -/
theorem braiding_hom_comp_skyTensorIso (ξ ξ' : V) :
    ((liftedFormBraiding B).braiding (sky B ξ) (sky B ξ')).hom ≫
        (skyTensorIso B (add_comm ξ' ξ)).hom =
      (liftedSigma B ξ ξ' : ℂ) • (skyTensorIso B (rfl : ξ + ξ' = ξ + ξ')).hom := by
  apply VecG.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  rw [VecG.mat_smul_apply, mat_skyTensorIso_hom, VecG.mat_comp_apply]
  simp [mat_braiding_hom, mat_skyTensorIso_hom, coe_liftedSigma]
  rfl

/-- The trivialization is compatible with the associator: the tensor structure on the
skyscrapers is trivial. -/
theorem associator_hom_comp_skyTensorIso (ξ₁ ξ₂ ξ₃ : V) :
    (α_ (sky B ξ₁) (sky B ξ₂) (sky B ξ₃)).hom ≫
        sky B ξ₁ ◁ (skyTensorIso B (rfl : ξ₂ + ξ₃ = ξ₂ + ξ₃)).hom ≫
          (skyTensorIso B (rfl : ξ₁ + (ξ₂ + ξ₃) = ξ₁ + (ξ₂ + ξ₃))).hom =
      (skyTensorIso B (rfl : ξ₁ + ξ₂ = ξ₁ + ξ₂)).hom ▷ sky B ξ₃ ≫
        (skyTensorIso B (add_assoc ξ₁ ξ₂ ξ₃)).hom := by
  simp only [skyTensorIso, VecG.monoIso_hom]
  rw [VecG.associator_hom_eq, VecG.whiskerLeft_mono, VecG.mono_whiskerRight,
    VecG.mono_comp_mono, VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  simp
  rfl

/-- The braidings are multiplicative in the first skyscraper: the entry for `ξ₁ + ξ₂` and `ξ'`
is the product of the entries for `ξ₁`, `ξ'` and for `ξ₂`, `ξ'`. -/
theorem mat_braiding_hom_add_left (ξ₁ ξ₂ ξ' : V) :
    VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd (ξ₁ + ξ₂)))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd ξ₁))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd ξ₂))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) := by
  rw [mat_braiding_hom_single, mat_braiding_hom_single, mat_braiding_hom_single,
    ← coe_liftedSigma, ← coe_liftedSigma, ← coe_liftedSigma, liftedSigma_add_left,
    Units.val_mul]

/-- The braidings are multiplicative in the second skyscraper. -/
theorem mat_braiding_hom_add_right (ξ ξ₁' ξ₂' : V) :
    VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd (ξ₁' + ξ₂')))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ₁'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedFormBraiding B).braiding (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ₂'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) := by
  rw [mat_braiding_hom_single, mat_braiding_hom_single, mat_braiding_hom_single,
    ← coe_liftedSigma, ← coe_liftedSigma, ← coe_liftedSigma, liftedSigma_add_right,
    Units.val_mul]

/-- **The self-braiding** of the skyscraper `ℂ_ξ` is the scalar `exp(-πi B(ξ, ξ))`. -/
theorem braiding_hom_self (ξ : V) :
    ((liftedFormBraiding B).braiding (sky B ξ) (sky B ξ)).hom =
      Complex.exp (-(Real.pi * Complex.I * (B ξ ξ : ℂ))) • 𝟙 (sky B ξ ⊗ sky B ξ) := by
  apply VecG.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [VecG.mat_smul_apply, VecG.mat_id_apply_self, mul_one]
  rfl

/-! ### The double braiding -/

/-- **The double braiding** of two skyscrapers is the scalar
`exp(-πi (B(ξ, ξ') + B(ξ', ξ)))`, which is `exp(-2πi B(ξ, ξ'))` for a symmetric form. -/
theorem braiding_hom_comp_braiding_hom (ξ ξ' : V) :
    ((liftedFormBraiding B).braiding (sky B ξ) (sky B ξ')).hom ≫
        ((liftedFormBraiding B).braiding (sky B ξ') (sky B ξ)).hom =
      Complex.exp (-(Real.pi * Complex.I * ((B ξ ξ' + B ξ' ξ : ℝ) : ℂ))) •
        𝟙 (sky B ξ ⊗ sky B ξ') := by
  apply VecG.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [VecG.mat_smul_apply, VecG.mat_id_apply_self, mul_one]
  change VecG.mat ((β_ (sky B ξ) (sky B ξ')).hom ≫ (β_ (sky B ξ') (sky B ξ)).hom) _ _ = _
  rw [VecG.double_braiding_eq]
  change ((liftedSigma B ξ ξ' * liftedSigma B ξ' ξ : ℂˣ) : ℂ) = _
  rw [Units.val_mul, coe_liftedSigma, coe_liftedSigma, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- On a pair with `B(ξ, ξ') + B(ξ', ξ)` an even integer the double braiding is the identity:
for the form of a twisting this holds for the vectors of the integral lattice. -/
theorem braiding_hom_comp_braiding_hom_of_even (ξ ξ' : V) (n : ℤ)
    (h : B ξ ξ' + B ξ' ξ = 2 * n) :
    ((liftedFormBraiding B).braiding (sky B ξ) (sky B ξ')).hom ≫
        ((liftedFormBraiding B).braiding (sky B ξ') (sky B ξ)).hom = 𝟙 (sky B ξ ⊗ sky B ξ') := by
  rw [braiding_hom_comp_braiding_hom, h]
  have h1 : -(Real.pi * Complex.I * ((2 * n : ℝ) : ℂ)) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_int_mul_two_pi_mul_I, one_smul]

end Form

/-! ### The torus: the braiding on `Sky_τ[t]` -/

section Torus

variable {P : Type w} [AddCommGroup P] [Module.Free ℤ P] [Module.Finite ℤ P]
  (form : LinearMap.BilinForm ℤ P) (hsymm : form.IsSymm) (heven : ∀ π : P, Even (form π π))
  (hnondeg : form.Nondegenerate)

/-- **The braiding of the skyscrapers at `a ⊗ π` and `b ⊗ π'`** of `t = ℝ ⊗ P` is the exchange
multiplied by `exp(-πi a b ⟨π, π'⟩)`. -/
theorem mat_braiding_hom_tmul (a b : ℝ) (π π' : P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd (a ⊗ₜ[ℤ] π)))
      (VecG.single ℂ _ (Multiplicative.ofAdd (b ⊗ₜ[ℤ] π')))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      Complex.exp (-(Real.pi * Complex.I * ((a * b * (form π π' : ℝ) : ℝ) : ℂ))) := by
  have h : form.baseChange ℝ (a ⊗ₜ[ℤ] π) (b ⊗ₜ[ℤ] π') = a * b * (form π π' : ℝ) := by
    rw [LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul, mul_comm]
  rw [← h]
  exact mat_braiding_hom_single (form.baseChange ℝ) _ _

/-- **The braiding `β_{ξ,ξ'} : ℂ_ξ ⊗ ℂ_ξ' ⟶ ℂ_ξ' ⊗ ℂ_ξ` on `Sky_τ[t]` is multiplication by
`σ(ξ, ξ')`** relative to the trivializations of the two tensor products, for all `ξ`, `ξ'` in
`t`. -/
theorem braiding_hom_comp_skyTensorIso_torus (ξ ξ' : ℝ ⊗[ℤ] P) :
    ((liftedSkyBraiding form hsymm heven hnondeg).braiding (sky (form.baseChange ℝ) ξ)
        (sky (form.baseChange ℝ) ξ')).hom ≫
        (skyTensorIso (form.baseChange ℝ) (add_comm ξ' ξ)).hom =
      (liftedSigma (form.baseChange ℝ) ξ ξ' : ℂ) •
        (skyTensorIso (form.baseChange ℝ) (rfl : ξ + ξ' = ξ + ξ')).hom :=
  braiding_hom_comp_skyTensorIso (form.baseChange ℝ) ξ ξ'

/-- **The double braiding and the ribbon twist**: with `θ(ξ) = exp(-πi⟨ξ, ξ⟩)`, the product of
the braidings of `ℂ_ξ`, `ℂ_ξ'` and of `ℂ_ξ'`, `ℂ_ξ` is `θ(ξ + ξ') θ(ξ)⁻¹ θ(ξ')⁻¹`. -/
theorem mat_braiding_hom_mul_swap (ξ ξ' : ℝ ⊗[ℤ] P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      Complex.exp (-(Real.pi * Complex.I * (form.baseChange ℝ (ξ + ξ') (ξ + ξ') : ℂ))) *
        (Complex.exp (-(Real.pi * Complex.I * (form.baseChange ℝ ξ ξ : ℂ))))⁻¹ *
        (Complex.exp (-(Real.pi * Complex.I * (form.baseChange ℝ ξ' ξ' : ℂ))))⁻¹ :=
  coe_liftedSigma_mul_swap (form.baseChange ℝ) ξ ξ'

/-- **The double braiding on `Sky_τ[t]`**: the form being symmetric, the product of the
braidings of `ℂ_ξ`, `ℂ_ξ'` and of `ℂ_ξ'`, `ℂ_ξ` is `exp(-2πi⟨ξ, ξ'⟩)`. -/
theorem mat_braiding_hom_mul_swap_eq_exp (ξ ξ' : ℝ ⊗[ℤ] P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      Complex.exp (-(2 * Real.pi * Complex.I * (form.baseChange ℝ ξ ξ' : ℂ))) := by
  have h := (LinearMap.BilinForm.IsSymm.baseChange ℝ
    (LinearMap.BilinForm.isSymm_iff.1 hsymm)).eq ξ' ξ
  rw [RingHom.id_apply] at h
  change Complex.exp (-(Real.pi * Complex.I * (form.baseChange ℝ ξ ξ' : ℂ))) *
    Complex.exp (-(Real.pi * Complex.I * (form.baseChange ℝ ξ' ξ : ℂ))) = _
  rw [h, ← Complex.exp_add]
  congr 1
  ring

/-- **The braidings on `Sky_τ[t]` are multiplicative in the first skyscraper**: the scalar for
`ξ₁ + ξ₂` and `ξ'` is the product of the scalars for `ξ₁`, `ξ'` and for `ξ₂`, `ξ'`. -/
theorem mat_braiding_hom_torus_add_left (ξ₁ ξ₂ ξ' : ℝ ⊗[ℤ] P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd (ξ₁ + ξ₂)))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ₁))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ₂))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) :=
  mat_braiding_hom_add_left (form.baseChange ℝ) ξ₁ ξ₂ ξ'

/-- **The braidings on `Sky_τ[t]` are multiplicative in the second skyscraper**. -/
theorem mat_braiding_hom_torus_add_right (ξ ξ₁' ξ₂' : ℝ ⊗[ℤ] P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd (ξ₁' + ξ₂')))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ₁'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ))
        (VecG.single ℂ _ (Multiplicative.ofAdd ξ₂'))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) :=
  mat_braiding_hom_add_right (form.baseChange ℝ) ξ ξ₁' ξ₂'

omit [Module.Free ℤ P] [Module.Finite ℤ P] in
/-- The section `σ` of a twisting is symmetric, since the form is: the braidings of `ℂ_ξ`,
`ℂ_ξ'` and of `ℂ_ξ'`, `ℂ_ξ` are given by the same scalar. -/
theorem liftedSigma_comm (hsymm : form.IsSymm) (ξ ξ' : ℝ ⊗[ℤ] P) :
    liftedSigma (form.baseChange ℝ) ξ ξ' = liftedSigma (form.baseChange ℝ) ξ' ξ := by
  apply Units.ext
  have h := (LinearMap.BilinForm.IsSymm.baseChange ℝ
    (LinearMap.BilinForm.isSymm_iff.1 hsymm)).eq ξ ξ'
  rw [RingHom.id_apply] at h
  rw [coe_liftedSigma, coe_liftedSigma, h]

/-- **On the lattice the braiding is a sign**: the braiding of the skyscrapers at the lattice
points `π` and `π'` is the exchange multiplied by `(-1) ^ ⟨π, π'⟩`. -/
theorem mat_braiding_hom_lattice (π π' : P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] π)))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] π')))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      (-1 : ℂ) ^ form π π' := by
  rw [mat_braiding_hom_tmul]
  have h : -(Real.pi * Complex.I * ((1 * 1 * (form π π' : ℝ) : ℝ) : ℂ)) =
      (form π π' : ℂ) * -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]

/-- **At a lattice point the self-braiding is trivial**, since `⟨π, π⟩` is even. -/
theorem mat_braiding_hom_lattice_self (π : P) :
    VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] π)))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] π)))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = 1 := by
  rw [mat_braiding_hom_lattice]
  exact (heven π).neg_one_zpow

/-- **No skyscraper at a nonzero lattice point is transparent**, since the form is
non-degenerate: if the double braiding of `ℂ_π` with every skyscraper `ℂ_{a ⊗ π'}` is trivial,
then `π = 0`. -/
theorem eq_zero_of_forall_double_braiding_eq_one (π : P)
    (h : ∀ (a : ℝ) (π' : P),
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] π)))
        (VecG.single ℂ _ (Multiplicative.ofAdd (a ⊗ₜ[ℤ] π')))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
      VecG.mat ((liftedSkyBraiding form hsymm heven hnondeg).braiding
        (VecG.single ℂ _ (Multiplicative.ofAdd (a ⊗ₜ[ℤ] π')))
        (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] π)))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = 1) :
    π = 0 := by
  refine hnondeg.1 π fun π' => ?_
  by_contra hne
  have h1 := h (1 / (2 * (form π π' : ℝ))) π'
  rw [mat_braiding_hom_tmul, mat_braiding_hom_tmul, ← Complex.exp_add, hsymm.eq π' π] at h1
  have hne' : ((form π π' : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hne
  have h2 : -(Real.pi * Complex.I * ((1 * (1 / (2 * (form π π' : ℝ))) * (form π π' : ℝ) : ℝ) : ℂ)) +
      -(Real.pi * Complex.I * ((1 / (2 * (form π π' : ℝ)) * 1 * (form π π' : ℝ) : ℝ) : ℂ)) =
      -(Real.pi * Complex.I) := by
    have h3 : (1 * (1 / (2 * (form π π' : ℝ))) * (form π π' : ℝ) : ℝ) = 1 / 2 := by
      field_simp
    have h4 : (1 / (2 * (form π π' : ℝ)) * 1 * (form π π' : ℝ) : ℝ) = 1 / 2 := by
      field_simp
    rw [h3, h4]
    push_cast
    ring
  rw [h2, Complex.exp_neg_pi_mul_I] at h1
  norm_num at h1

end Torus

/-! ### Values: the circle and the root lattice `A₂` -/

/-- The form `⟨x, y⟩ = 2xy` on `ℤ`: the class of level one in `H⁴(BT; ℤ)` of the circle
`T = ℝ / ℤ`, with quadratic function `q(π) = π²`. -/
def circleForm : LinearMap.BilinForm ℤ ℤ := (2 : ℤ) • LinearMap.mul ℤ ℤ

theorem circleForm_apply (x y : ℤ) : circleForm x y = 2 * (x * y) := by
  simp [circleForm]

theorem circleForm_isSymm : circleForm.IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun x y => by
    rw [circleForm_apply, circleForm_apply, mul_comm x y]

theorem circleForm_even (x : ℤ) : Even (circleForm x x) :=
  ⟨x * x, by rw [circleForm_apply]; ring⟩

theorem circleForm_nondegenerate : circleForm.Nondegenerate :=
  ⟨fun x h => by have h1 := h 1; rw [circleForm_apply] at h1; omega,
    fun y h => by have h1 := h 1; rw [circleForm_apply] at h1; omega⟩

/-- **The circle at level one**: the braiding of the skyscrapers at the points `a` and `b` of
`t = ℝ` is the exchange multiplied by `exp(-2πi a b)`. -/
theorem mat_braiding_hom_circle (a b : ℝ) :
    VecG.mat ((liftedSkyBraiding circleForm circleForm_isSymm circleForm_even
        circleForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd (a ⊗ₜ[ℤ] (1 : ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd (b ⊗ₜ[ℤ] (1 : ℤ))))).hom (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a * b : ℝ) : ℂ))) := by
  rw [mat_braiding_hom_tmul, circleForm_apply]
  congr 1
  push_cast
  ring

/-- The circle at level one: the braiding of `ℂ_{1/2}` with itself is `-i`. -/
theorem mat_braiding_hom_circle_half_half :
    VecG.mat ((liftedSkyBraiding circleForm circleForm_isSymm circleForm_even
        circleForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = -Complex.I := by
  rw [mat_braiding_hom_circle]
  have h : -(2 * Real.pi * Complex.I * (((1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ)) =
      -(Real.pi / 2 * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The circle at level one: the braiding of `ℂ_{1/2}` and `ℂ_1` is `-1`. -/
theorem mat_braiding_hom_circle_half_one :
    VecG.mat ((liftedSkyBraiding circleForm circleForm_isSymm circleForm_even
        circleForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = -1 := by
  rw [mat_braiding_hom_circle]
  have h : -(2 * Real.pi * Complex.I * (((1 / 2 : ℝ) * (1 : ℝ) : ℝ) : ℂ)) =
      -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg_pi_mul_I]

/-- The circle at level one: the braiding of `ℂ_1` with itself, at a lattice point, is the
plain exchange. -/
theorem mat_braiding_hom_circle_one_one :
    VecG.mat ((liftedSkyBraiding circleForm circleForm_isSymm circleForm_even
        circleForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = 1 :=
  mat_braiding_hom_lattice_self circleForm circleForm_isSymm circleForm_even
    circleForm_nondegenerate 1

/-- **The braiding is not a symmetry**: for the circle at level one the double braiding of
`ℂ_{1/2}` with itself is `-1`. -/
theorem mat_braiding_hom_circle_half_half_mul_self :
    VecG.mat ((liftedSkyBraiding circleForm circleForm_isSymm circleForm_even
        circleForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) *
    VecG.mat ((liftedSkyBraiding circleForm circleForm_isSymm circleForm_even
        circleForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 2 : ℝ) ⊗ₜ[ℤ] (1 : ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = -1 := by
  rw [mat_braiding_hom_circle_half_half]
  simp

/-- The form of the root lattice `A₂` on `ℤ²`, with matrix `(2, -1; -1, 2)`. -/
def aTwoForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toBilin' !![(2 : ℤ), -1; -1, 2]

theorem aTwoForm_apply (x y : Fin 2 → ℤ) :
    aTwoForm x y = 2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1 := by
  simp [aTwoForm, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem aTwoForm_isSymm : aTwoForm.IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun x y => by
    rw [aTwoForm_apply, aTwoForm_apply]
    ring

theorem aTwoForm_even (x : Fin 2 → ℤ) : Even (aTwoForm x x) :=
  ⟨x 0 * x 0 - x 0 * x 1 + x 1 * x 1, by rw [aTwoForm_apply]; ring⟩

theorem aTwoForm_nondegenerate : aTwoForm.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by
    rw [Matrix.det_fin_two_of]
    norm_num)

/-- **The root lattice `A₂`**: the braiding of the skyscrapers at the two simple roots is
`-1`. -/
theorem mat_braiding_hom_aTwo_zero_one :
    VecG.mat ((liftedSkyBraiding aTwoForm aTwoForm_isSymm aTwoForm_even
        aTwoForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single 0 1 : Fin 2 → ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = -1 := by
  rw [mat_braiding_hom_lattice, aTwoForm_apply]
  simp

/-- The root lattice `A₂`: the braiding of the skyscrapers at the first simple root and at one
third of the second is `exp(πi/3)`. -/
theorem mat_braiding_hom_aTwo_zero_third :
    VecG.mat ((liftedSkyBraiding aTwoForm aTwoForm_isSymm aTwoForm_even
        aTwoForm_nondegenerate).braiding
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single 0 1 : Fin 2 → ℤ))))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1 / 3 : ℝ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ))))).hom
        (⟨⟩, ⟨⟩) (⟨⟩, ⟨⟩) = Complex.exp (Real.pi / 3 * Complex.I) := by
  rw [mat_braiding_hom_tmul, aTwoForm_apply]
  congr 1
  simp
  ring

/-! ### The braided skyscraper categories of the library -/

section Twisting

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

/-- **The graded vector spaces with the braiding `σ` form a braided skyscraper category** in
the sense of `TwistedSkyscraper.BraidedSkyscraperCategory`, on the space `V` with the scalars
`TwistedSkyscraper.liftedBraiding τ ξ ξ` for the form of a twisting: the
skyscrapers are the lines `δ_ξ`, their endomorphisms are the scalars, there are no non-zero
maps between distinct ones, every object is a finite direct sum of them,
`δ_ξ ⊗ δ_ξ' ≅ δ_{ξ + ξ'}`, and the self-braiding of `δ_ξ` is `exp(-πi⟨ξ, ξ⟩)`. -/
noncomputable def toLiftedSkyscraperCategory (τ : Twisting L) :
    BraidedSkyscraperCategory V fun ξ => liftedBraiding τ ξ ξ where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (liftedCocycle τ.form))
  braided := liftedFormBraiding τ.form
  sky ξ := VecG.single ℂ _ (Multiplicative.ofAdd ξ)
  finrank_endo ξ := by
    rw [(VecG.singleEndEquiv (Multiplicative.ofAdd ξ)).finrank_eq, Module.finrank_self]
  hom_eq_zero ξ η h f :=
    VecG.single_hom_eq_zero (fun h' => h (Multiplicative.ofAdd.injective h')) f
  generates X := by
    obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩⟩ := VecG.exists_bicone_single X
    exact ⟨n, fun a => (c a).toAdd, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
  tensor ξ η := ⟨skyTensorIso τ.form rfl⟩
  unit := ⟨Iso.refl _⟩
  selfBraiding ξ := braiding_hom_self τ.form ξ

/-- The braiding of the braided skyscraper category built from the graded vector spaces is the
braiding `σ`. -/
theorem toLiftedSkyscraperCategory_braided (τ : Twisting L) :
    (toLiftedSkyscraperCategory τ).braided = liftedFormBraiding τ.form :=
  rfl

end Twisting

end TwistedSkyscraper.LiftedSkyBraidingSanity
