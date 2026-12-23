/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GeneratorRatio
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.FurtherProofs.BundlePicard.Exponents

/-!
# The degree of a line bundle over a projective line

Two maps from a torus to affine lines form a projective line.  The ratio of the generators of a line
bundle on the affine lines is a power of the coordinate of the torus, up to a constant, and the
exponent is the degree of the line bundle.

## Main definitions

* `AlgebraicGeometry.StackModule.HasLineDegree`: the degree.

## Main results

* `AlgebraicGeometry.StackModule.exists_hasLineDegree`: every line bundle has a degree.
* `AlgebraicGeometry.StackModule.HasLineDegree.eq`: the degree is unique.
* `AlgebraicGeometry.StackModule.HasLineDegree.tensor`
* `AlgebraicGeometry.StackModule.HasLineDegree.tensorPow`
-/

noncomputable section

open CategoryTheory StatementNotions
open HopfAlgebra.CellDatum (eq_of_forall_zpow_eq)

universe v w

namespace AlgebraicGeometry

/-- The functions on an affine scheme over the complex numbers. -/
def functionEquiv {S : Over (Spec (CommRingCat.of ℂ))} {R : Type} [CommRing R] [Algebra ℂ R]
    (e : S ≅ (Spec (.of R)).asOver (Spec (.of ℂ))) : R ≃+* Γ(S.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).symm ≪≫
    Scheme.Γ.mapIso ((Over.forget _).mapIso e).op).commRingCatIsoToRingEquiv

/-- The constant functions. -/
theorem functionEquiv_algebraMap {S : Over (Spec (CommRingCat.of ℂ))} {R : Type} [CommRing R]
    [Algebra ℂ R] (e : S ≅ (Spec (.of R)).asOver (Spec (.of ℂ))) (c : ℂ) :
    functionEquiv e (algebraMap ℂ R c) = S.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
  have h1 : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ S.hom.appTop =
      CommRingCat.ofHom (algebraMap ℂ R) ≫ ((Scheme.ΓSpecIso (.of R)).symm ≪≫
        Scheme.Γ.mapIso ((Over.forget _).mapIso e).op).hom := by
    rw [← Over.w e.hom, Scheme.Hom.comp_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality_assoc _ _).symm
  exact (ConcreteCategory.congr_hom h1 c).symm

end AlgebraicGeometry

namespace AlgebraicGeometry.StackModule

variable {Y : Type w} [Category.{v} Y] {q : Y ⥤ Over (Spec (CommRingCat.of ℂ))}
  {M N : StackModule q} {d z₀ z₁ : Y} {a : d ⟶ z₀} {b : d ⟶ z₁} {σ σ' : Type}
  (e₀ : q.obj z₀ ≅ (Spec (.of (MvPolynomial σ ℂ))).asOver (Spec (.of ℂ)))
  (e₁ : q.obj z₁ ≅ (Spec (.of (MvPolynomial σ' ℂ))).asOver (Spec (.of ℂ)))
  {e : q.obj d ≅ (Spec (.of (TorusFunctions Unit))).asOver (Spec (.of ℂ))} {i j : ℤ}

variable (a b e) in
/-- The module has the **degree** `j` on the projective line formed by the maps `a` and `b`. -/
def HasLineDegree (M : StackModule q) (j : ℤ) : Prop :=
  HasRatio M a b (functionEquiv e
    ((TorusFunctions.coord () ^ j : (TorusFunctions Unit)ˣ) : TorusFunctions Unit))

/-- The values of the powers of the coordinate. -/
theorem evalAt_coord_zpow (y : Unit → ℂˣ) (j : ℤ) : TorusFunctions.evalAt y
    ((TorusFunctions.coord () ^ j : (TorusFunctions Unit)ˣ) : TorusFunctions Unit) =
      (y () ^ j : ℂˣ) := by
  have h : Units.map (TorusFunctions.evalAt y : TorusFunctions Unit →* ℂ)
    (TorusFunctions.coord ()) = y () := Units.ext (TorusFunctions.evalAt_coord _ ())
  conv_rhs => rw [← h, ← map_zpow]
  rfl

/-- The degree of an inverse image. -/
theorem hasLineDegree_pullback_iff {Y' : Type*} [Category* Y']
    {F : Y' ⥤ Y} {d' z₀' z₁' : Y'} {a' : d' ⟶ z₀'} {b' : d' ⟶ z₁'}
    {e : q.obj (F.obj d') ≅ (Spec (.of (TorusFunctions Unit))).asOver (Spec (.of ℂ))} :
    HasLineDegree (q := F ⋙ q) a' b' e (M.pullback F) j ↔
      HasLineDegree (F.map a') (F.map b') e M j :=
  Iff.rfl

namespace HasLineDegree

/-- Isomorphic modules have the same degrees. -/
theorem of_iso (h : HasLineDegree a b e M j) (φ : M ≅ N) : HasLineDegree a b e N j :=
  HasRatio.of_iso h φ

/-- The degree of a tensor product. -/
theorem tensor (h : HasLineDegree a b e M i) (h' : HasLineDegree a b e N j) :
    HasLineDegree a b e (M.tensor N) (i + j) := by
  have h1 := HasRatio.tensor h h'
  rwa [← map_mul, ← Units.val_mul, ← zpow_add] at h1

/-- The degree of a tensor power. -/
theorem tensorPow (h : HasLineDegree a b e M j) (m : ℕ) :
    HasLineDegree a b e (M.tensorPow m) (j * m) := by
  have h1 := HasRatio.tensorPow h m
  rwa [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul] at h1

include e₀ e₁ in
/-- **The degree is unique.** -/
theorem eq (hM : M.IsLineBundle) (h : HasLineDegree a b e M i) (h' : HasLineDegree a b e M j) :
    i = j := by
  obtain ⟨c, hc⟩ := HasRatio.exists_eq_mul e₀ e₁ hM h h'
  obtain ⟨c, rfl⟩ := (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective c
  have h1 := (functionEquiv e).injective (hc.trans ((congrArg (· * functionEquiv e _)
    (functionEquiv_algebraMap e c).symm).trans (map_mul _ _ _).symm))
  have h2 (y : ℂˣ) : ((y ^ j : ℂˣ) : ℂ) = c * (y ^ i : ℂˣ) := by
    have h3 := congrArg (TorusFunctions.evalAt fun _ => y) h1
    rw [map_mul, AlgHom.commutes, evalAt_coord_zpow, evalAt_coord_zpow] at h3
    exact h3
  have h3 := h2 1
  rw [one_zpow, one_zpow, Units.val_one, mul_one] at h3
  exact eq_of_forall_zpow_eq fun y => Units.ext (by rw [h2 y, ← h3, one_mul])

end HasLineDegree

include e₀ e₁ in
/-- **Every line bundle has a degree.** -/
theorem exists_hasLineDegree (hM : M.IsLineBundle) : ∃ j, HasLineDegree a b e M j := by
  obtain ⟨r, hr, s₀, s₁, h₀, h₁, h⟩ := exists_hasRatio e₀ e₁ hM a b
  obtain ⟨s, rfl⟩ := (functionEquiv e).surjective r
  obtain ⟨s, rfl⟩ := (MulEquiv.isUnit_map (functionEquiv e)).1 hr
  obtain ⟨k, j, hkj⟩ := TorusFunctions.exists_monomial s
  have h2 : (s : TorusFunctions Unit) = algebraMap ℂ _ k *
      ((TorusFunctions.coord () ^ j () : (TorusFunctions Unit)ˣ) : TorusFunctions Unit) := by
    refine sub_eq_zero.1 (TorusFunctions.eq_zero_of_forall fun y => ?_)
    rw [map_sub, map_mul, AlgHom.commutes, evalAt_coord_zpow, sub_eq_zero]
    exact (congrArg Units.val (hkj y)).trans (by simp)
  let c := (Scheme.ΓSpecIso (.of ℂ)).inv (k⁻¹ : ℂˣ).val
  have hc : IsUnit c := (k⁻¹ : ℂˣ).isUnit.map (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  refine ⟨j (), (q.obj z₀).hom.appTop c • s₀, s₁, h₀.smul (hc.map (q.obj z₀).hom.appTop.hom), h₁,
    ?_⟩
  rw [restrictSection_smul, appTop_hom_apply, h, smul_smul, ← functionEquiv_algebraMap e, ← map_mul,
    h2, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end AlgebraicGeometry.StackModule
