/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.FrameTensor
import Canon.Lemmas.FurtherProofs.BundleProducts.AffineSpaces

/-!
# Ratios of generators

A line bundle on two objects over affine spaces has generators there, which are unique up to a
constant.  Their inverse images on a common source differ by a function, the ratio, which is
multiplicative in the line bundle.

## Main definitions

* `AlgebraicGeometry.StackModule.HasRatio`: the ratio of generators.

## Main results

* `AlgebraicGeometry.StackModule.HasRatio.exists_eq_mul`: ratios agree up to a constant.
* `AlgebraicGeometry.StackModule.HasRatio.tensor`
* `AlgebraicGeometry.StackModule.HasRatio.tensorPow`
-/

universe u v w

open CategoryTheory StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

noncomputable section

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {M M' : StackModule p}
  {d z₀ z₁ : Y} {a : d ⟶ z₀} {b : d ⟶ z₁} {r r' : Γ((p.obj d).left, ⊤)}

variable (M a b r) in
/-- The function `r` is the **ratio** of the inverse images of generators along two maps. -/
def HasRatio : Prop :=
  ∃ s₀ s₁, IsGenerator (M.obj z₀) s₀ ∧ IsGenerator (M.obj z₁) s₁ ∧
    restrictSection M a s₀ = r • restrictSection M b s₁

namespace HasRatio

/-- Isomorphic modules have the same ratios. -/
theorem of_iso (h : HasRatio M a b r) (φ : M ≅ M') : HasRatio M' a b r := by
  obtain ⟨s₀, s₁, h₀, h₁, h⟩ := h
  have hφ (y) : IsIso (φ.hom.app y) :=
    ⟨φ.inv.app y, congr(($φ.hom_inv_id).app y), congr(($φ.inv_hom_id).app y)⟩
  refine ⟨(φ.hom.app z₀).app ⊤ s₀, (φ.hom.app z₁).app ⊤ s₁, isGenerator_app _ h₀,
    isGenerator_app _ h₁, ?_⟩
  rw [restrictSection_naturality, restrictSection_naturality, h]
  exact Hom.app_smul _ _ _

/-- The ratio for a tensor product. -/
theorem tensor (h : HasRatio M a b r) (h' : HasRatio M' a b r') :
    HasRatio (M.tensor M') a b (r * r') := by
  obtain ⟨s₀, s₁, h₀, h₁, h⟩ := h
  obtain ⟨s₀', s₁', h₀', h₁', h'⟩ := h'
  refine ⟨tmul s₀ s₀', tmul s₁ s₁', h₀.tmul h₀', h₁.tmul h₁', ?_⟩
  refine (restrictSection_tmul _ _ _).trans ?_
  rw [h, h', smul_tmul_left, tmul_smul_right, smul_smul]
  exact congrArg (_ • ·) (restrictSection_tmul _ _ _).symm

/-- The ratio for a tensor power. -/
theorem tensorPow (h : HasRatio M a b r) (m : ℕ) : HasRatio (M.tensorPow m) a b (r ^ m) := by
  obtain ⟨s₀, s₁, h₀, h₁, h⟩ := h
  refine ⟨M.powSection s₀ m, M.powSection s₁ m, isGenerator_powSection h₀ m,
    isGenerator_powSection h₁ m, ?_⟩
  rw [restrictSection_powSection, restrictSection_powSection, h, powSection_smul]

end HasRatio

end AlgebraicGeometry.StackModule

namespace AlgebraicGeometry.StackModule

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {p : Y ⥤ Over (Spec (CommRingCat.of k))} {M : StackModule p} {d z₀ z₁ : Y}
  {a : d ⟶ z₀} {b : d ⟶ z₁} {r r' : Γ((p.obj d).left, ⊤)}
  {σ σ' : Type} (e₀ : p.obj z₀ ≅ (Spec (.of (MvPolynomial σ k))).asOver (Spec (.of k)))
  (e₁ : p.obj z₁ ≅ (Spec (.of (MvPolynomial σ' k))).asOver (Spec (.of k)))

include e₀ e₁

/-- Line bundles have ratios. -/
theorem exists_hasRatio (hM : M.IsLineBundle) (a : d ⟶ z₀) (b : d ⟶ z₁) :
    ∃ r, IsUnit r ∧ HasRatio M a b r := by
  obtain ⟨s₀, h₀⟩ := exists_isGenerator_of_affineSpace e₀
    (isInvertible_of_rank_one (hM.isLocallyFree z₀))
  obtain ⟨s₁, h₁⟩ := exists_isGenerator_of_affineSpace e₁
    (isInvertible_of_rank_one (hM.isLocallyFree z₁))
  obtain ⟨r, hr⟩ := (isGenerator_restrictSection hM b h₁).exists_units_smul
    (isGenerator_restrictSection hM a h₀)
  exact ⟨r, r.isUnit, s₀, s₁, h₀, h₁, hr⟩

/-- **Ratios agree up to a constant.** -/
theorem HasRatio.exists_eq_mul (hM : M.IsLineBundle) (h : HasRatio M a b r)
    (h' : HasRatio M a b r') : ∃ c, r' = (p.obj d).hom.appTop c * r := by
  obtain ⟨s₀, s₁, h₀, h₁, h⟩ := h
  obtain ⟨s₀', s₁', h₀', h₁', h'⟩ := h'
  obtain ⟨u₀, hu₀, rfl⟩ := h₀.exists_isUnit_smul h₀'
  obtain ⟨u₁, hu₁, rfl⟩ := h₁'.exists_isUnit_smul h₁
  obtain ⟨c₀, rfl⟩ := exists_appTop_eq_of_isUnit e₀ hu₀
  obtain ⟨c₁, rfl⟩ := exists_appTop_eq_of_isUnit e₁ hu₁
  refine ⟨c₀ * c₁, (isGenerator_restrictSection hM b h₁').smul_injective ?_⟩
  rw [restrictSection_smul, appTop_hom_apply] at h h'
  rw [← h', h, smul_smul, smul_smul, map_mul]
  congr 1
  ring

end AlgebraicGeometry.StackModule
