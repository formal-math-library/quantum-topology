import Canon.AlgebraicGeometry.DModule.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

open CategoryTheory MulOpposite

universe u v w

namespace WeylAlgebra

variable {R : Type u} [CommRing R] {ι : Type v}

/-- The Weyl relation `∂_i x_i = x_i ∂_i + 1` in `D(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose. -/
theorem D_mul_X_self (i : ι) : (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
  simpa only [map_mul, map_add, map_one, X, D] using
    RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.DXSelf (R := R) i)

/-- The transpose of `x_i` is `x_i` (auxiliary). -/
theorem transposeHom_X (i : ι) : transposeHom R ι (X i) = op (X i : WeylAlgebra R ι) := by
  simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]

/-- The transpose of `∂_i` is `-∂_i` (auxiliary). -/
theorem transposeHom_D (i : ι) : transposeHom R ι (D i) = op (-D i) := by
  simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr]

/-- In every left `D(n)`-module, `∂_i x_i m - x_i ∂_i m = m`.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem leftModuleCat_commutator (M : LeftModuleCat.{u, v, w} R ι) (i : ι) (m : M) :
    (D i : WeylAlgebra R ι) • (X i : WeylAlgebra R ι) • m -
      (X i : WeylAlgebra R ι) • (D i : WeylAlgebra R ι) • m = m := by
  rw [← mul_smul, ← mul_smul, ← sub_smul, D_mul_X_self, add_sub_cancel_left, one_smul]

/-- In every right `D(n)`-module, `(m x_i) ∂_i - (m ∂_i) x_i = -m` (the opposite sign).
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem rightModuleCat_commutator (M : RightModuleCat.{u, v, w} R ι) (i : ι) (m : M) :
    op (D i : WeylAlgebra R ι) • op (X i : WeylAlgebra R ι) • m -
      op (X i : WeylAlgebra R ι) • op (D i : WeylAlgebra R ι) • m = -m := by
  rw [← mul_smul, ← mul_smul, ← sub_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    ← MulOpposite.op_sub, D_mul_X_self, sub_add_cancel_left, MulOpposite.op_neg,
    MulOpposite.op_one, neg_smul, one_smul]

/-- In the transpose `M^t` of a right module, `x_i · m = m · x_i`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeRightToLeft_smul_X (M : ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ) (i : ι) (m : M) :
    (X i : WeylAlgebra R ι) • (show (transposeRightToLeft R ι).obj M from m) =
      op (X i : WeylAlgebra R ι) • m := by
  change transposeHom R ι (X i) • m = _
  rw [transposeHom_X]

/-- In the transpose `M^t` of a right module, `∂_i · m = -(m · ∂_i)`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeRightToLeft_smul_D (M : ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ) (i : ι) (m : M) :
    (D i : WeylAlgebra R ι) • (show (transposeRightToLeft R ι).obj M from m) =
      -(op (D i : WeylAlgebra R ι) • m) := by
  change transposeHom R ι (D i) • m = _
  rw [transposeHom_D, MulOpposite.op_neg, neg_smul]

/-- In the transpose `F^t` of a left module, `m · x_i = x_i m`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeLeftToRight_smul_X (F : ModuleCat.{w} (WeylAlgebra R ι)) (i : ι) (m : F) :
    op (X i : WeylAlgebra R ι) • (show (transposeLeftToRight R ι).obj F from m) =
      (X i : WeylAlgebra R ι) • m := by
  change principalAntiautomorphism R ι (op (X i : WeylAlgebra R ι)) • m = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op, transposeHom_X,
    MulOpposite.unop_op]

/-- In the transpose `F^t` of a left module, `m · ∂_i = -(∂_i m)`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeLeftToRight_smul_D (F : ModuleCat.{w} (WeylAlgebra R ι)) (i : ι) (m : F) :
    op (D i : WeylAlgebra R ι) • (show (transposeLeftToRight R ι).obj F from m) =
      -((D i : WeylAlgebra R ι) • m) := by
  change principalAntiautomorphism R ι (op (D i : WeylAlgebra R ι)) • m = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op, transposeHom_D, MulOpposite.unop_op,
    neg_smul]

/-- Bernstein's formula on `ρ(F)` for `ξ = ∂_i`, `ω = vol` (`Lie_{∂_i} vol = 0`):
`(vol ⊗ u)·∂_i = -vol ⊗ ∂_i u`.
Catalogue: rt-con-twist-d-module-canonical-sheaf. -/
theorem sideChange_smul_D (F : ModuleCat.{w} (WeylAlgebra R ι)) (i : ι) (u : F) :
    op (D i : WeylAlgebra R ι) • (show (sideChange R ι).obj F from u) =
      -((D i : WeylAlgebra R ι) • u) := by
  change principalAntiautomorphism R ι (op (D i : WeylAlgebra R ι)) • u = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op, transposeHom_D, MulOpposite.unop_op,
    neg_smul]

/-- Bernstein's formula on `ρ(F)` for a function `f = x_i`: `(vol ⊗ u)·x_i = vol ⊗ x_i u`.
Catalogue: rt-con-twist-d-module-canonical-sheaf. -/
theorem sideChange_smul_X (F : ModuleCat.{w} (WeylAlgebra R ι)) (i : ι) (u : F) :
    op (X i : WeylAlgebra R ι) • (show (sideChange R ι).obj F from u) =
      (X i : WeylAlgebra R ι) • u := by
  change principalAntiautomorphism R ι (op (X i : WeylAlgebra R ι)) • u = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op, transposeHom_X,
    MulOpposite.unop_op]

/-- `ρ⁻¹ ∘ ρ` is the identity on actions: every `T ∈ D(n)` acts on `ρ⁻¹(ρ(F))` as on `F`.
Catalogue: rt-con-inverse-functor-1-r. -/
theorem sideChangeInv_sideChange_smul (F : ModuleCat.{w} (WeylAlgebra R ι))
    (T : WeylAlgebra R ι) (u : F) :
    T • (show (sideChangeInv R ι).obj ((sideChange R ι).obj F) from u) = T • u := by
  change principalAntiautomorphism R ι (transposeHom R ι T) • u = _
  rw [← principalAntiautomorphism_symm_apply, AlgEquiv.apply_symm_apply]

/-- On `ρ⁻¹(M)`, `∂_i · ψ = -(ψ · ∂_i)`.
Catalogue: rt-con-inverse-functor-1-r. -/
theorem sideChangeInv_smul_D (M : ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ) (i : ι) (m : M) :
    (D i : WeylAlgebra R ι) • (show (sideChangeInv R ι).obj M from m) =
      -(op (D i : WeylAlgebra R ι) • m) := by
  change transposeHom R ι (D i) • m = _
  rw [transposeHom_D, MulOpposite.op_neg, neg_smul]

/-- The first right structure of `D_X^∨` (that of `ρ(D_X)`): `1 · ∂_i = -∂_i`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimodule_one_smul_D (i : ι) :
    (show WeylAlgebra R ι from
      op (D i : WeylAlgebra R ι) • (show canonicalBimodule R ι from (1 : WeylAlgebra R ι))) =
      -(D i : WeylAlgebra R ι) := by
  change principalAntiautomorphism R ι (op (D i : WeylAlgebra R ι)) * 1 = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op, transposeHom_D, MulOpposite.unop_op,
    mul_one]

/-- The second right structure of `D_X^∨` (right multiplication): `1 · ∂_i = ∂_i`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimoduleMul_one_D (i : ι) :
    (show WeylAlgebra R ι from
      (canonicalBimoduleMul R ι (D i : WeylAlgebra R ι)).hom
        (show canonicalBimodule R ι from (1 : WeylAlgebra R ι))) = (D i : WeylAlgebra R ι) := by
  change (1 : WeylAlgebra R ι) • (D i : WeylAlgebra R ι) = D i
  exact one_smul _ _

/-- On `ρ⁻¹(M)`, `x_i · ψ = ψ · x_i`.
Catalogue: rt-con-inverse-functor-1-r. -/
theorem sideChangeInv_smul_X (M : ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ) (i : ι) (m : M) :
    (X i : WeylAlgebra R ι) • (show (sideChangeInv R ι).obj M from m) =
      op (X i : WeylAlgebra R ι) • m := by
  change transposeHom R ι (X i) • m = _
  simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]

variable (R ι) in
/-- `ρ⁻¹ ∘ ρ ≅ 𝟭`: the composite of the side-changing functor and its inverse is the identity.
Catalogue: rt-con-inverse-functor-1-r. -/
theorem sideChange_comp_sideChangeInv :
    Nonempty (sideChange.{u, v, w} R ι ⋙ sideChangeInv R ι ≅ 𝟭 _) :=
  ⟨(ModuleCat.restrictScalarsComp' (transposeHom R ι).toRingHom
      (principalAntiautomorphism R ι).toAlgHom.toRingHom _ rfl).symm ≪≫
    ModuleCat.restrictScalarsId' _
      (RingHom.ext fun x => (principalAntiautomorphism R ι).apply_symm_apply x)⟩

variable (R ι) in
/-- `ρ ∘ ρ⁻¹ ≅ 𝟭`: the composite of the inverse and the side-changing functor is the identity.
Catalogue: rt-con-inverse-functor-1-r. -/
theorem sideChangeInv_comp_sideChange :
    Nonempty (sideChangeInv.{u, v, w} R ι ⋙ sideChange R ι ≅ 𝟭 _) :=
  ⟨(ModuleCat.restrictScalarsComp' (principalAntiautomorphism R ι).toAlgHom.toRingHom
      (transposeHom R ι).toRingHom _ rfl).symm ≪≫
    ModuleCat.restrictScalarsId' _
      (RingHom.ext fun x => (principalAntiautomorphism R ι).symm_apply_apply x)⟩

variable (R ι) in
/-- Following Bernstein, on `X = 𝔸ⁿ`: there is an equivalence `M(D_X) ≌ M_R(D_X)` between left
and right modules over the Weyl algebra. Its functor is `sideChange` and its inverse is
`sideChangeInv`.
Catalogue: rt-con-twist-d-module-canonical-sheaf. -/
theorem sideChange_equivalence :
    ∃ e : ModuleCat.{w} (WeylAlgebra R ι) ≌ ModuleCat.{w} (WeylAlgebra R ι)ᵐᵒᵖ,
      e.functor = sideChange R ι ∧ e.inverse = sideChangeInv R ι := by
  obtain ⟨η⟩ := sideChange_comp_sideChangeInv.{u, v, w} R ι
  obtain ⟨ε⟩ := sideChangeInv_comp_sideChange.{u, v, w} R ι
  exact ⟨CategoryTheory.Equivalence.mk (sideChange R ι) (sideChangeInv R ι) η.symm ε, rfl, rfl⟩

/-- Bernstein's formulas determine `ρ(F)`: a right action of `D(n)` on the group of `F` with
`(vol ⊗ u)·r = vol ⊗ r u` for `r ∈ R`, `(vol ⊗ u)·x_i = vol ⊗ x_i u` and
`(vol ⊗ u)·∂_i = -vol ⊗ ∂_i u` (`Lie_{∂_i} vol = 0`) is the action of `sideChange F`.
Catalogue: rt-con-twist-d-module-canonical-sheaf. -/
theorem sideChange_smul_unique (F : ModuleCat.{w} (WeylAlgebra R ι))
    (ψ : (WeylAlgebra R ι)ᵐᵒᵖ →+* AddMonoid.End F)
    (hR : ∀ (r : R) (u : F), ψ (op (algebraMap R (WeylAlgebra R ι) r)) u =
      algebraMap R (WeylAlgebra R ι) r • u)
    (hX : ∀ (i : ι) (u : F), ψ (op (X i)) u = (X i : WeylAlgebra R ι) • u)
    (hD : ∀ (i : ι) (u : F), ψ (op (D i)) u = -((D i : WeylAlgebra R ι) • u))
    (T : WeylAlgebra R ι) (u : F) :
    ψ (op T) u = (show F from op T • (show (sideChange R ι).obj F from u)) := by
  have key : ∀ (T : WeylAlgebra R ι) (u : F), ψ (op T) u = unop (transposeHom R ι T) • u := by
    intro T
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R ι) T
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro u
      rw [AlgHom.commutes, hR, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    | grade1 x =>
      intro u
      rcases x with i | i
      · have h : transposeHom R ι (X i) = op (X i) := by
          simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply,
            FreeAlgebra.lift_ι_apply, Sum.elim_inl]
        change ψ (op (X i)) u = unop (transposeHom R ι (X i)) • u
        rw [h, MulOpposite.unop_op, hX]
      · have h : transposeHom R ι (D i) = op (-D i) := by
          simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply,
            FreeAlgebra.lift_ι_apply, Sum.elim_inr]
        change ψ (op (D i)) u = unop (transposeHom R ι (D i)) • u
        rw [h, MulOpposite.unop_op, hD, neg_smul]
    | mul a b ha hb =>
      intro u
      rw [map_mul, MulOpposite.op_mul, map_mul, AddMonoid.End.coe_mul, Function.comp_apply, ha,
        hb, map_mul, MulOpposite.unop_mul, mul_smul]
    | add a b ha hb =>
      intro u
      rw [map_add, MulOpposite.op_add, map_add]
      change ψ (op (RingQuot.mkAlgHom R (Rel R ι) a)) u +
        ψ (op (RingQuot.mkAlgHom R (Rel R ι) b)) u = _
      rw [ha, hb, map_add, MulOpposite.unop_add, add_smul]
  exact key T u

/-- The edge `n = 0` of the printed domain (`X = 𝔸⁰` a point, `Ω_X = O_X`): `ρ` changes no action,
every `T ∈ D(0)` acts on `ρ(F)` as on `F`.
Catalogue: rt-con-twist-d-module-canonical-sheaf. -/
theorem sideChange_fin_zero_smul (F : ModuleCat.{w} (WeylAlgebra R (Fin 0)))
    (T : WeylAlgebra R (Fin 0)) (u : F) :
    (show F from op T • (show (sideChange R (Fin 0)).obj F from u)) = T • u := by
  change unop (transposeHom R (Fin 0) T) • u = T • u
  congr 1
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R (Fin 0)) T
  have h : ∃ r : R, RingQuot.mkAlgHom R (Rel R (Fin 0)) a = algebraMap R _ r := by
    induction a using FreeAlgebra.induction with
    | grade0 r => exact ⟨r, AlgHom.commutes _ r⟩
    | grade1 x => rcases x with i | i <;> exact i.elim0
    | mul a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r * s, by rw [map_mul, hr, hs, map_mul]⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩
  obtain ⟨r, hr⟩ := h
  rw [hr, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

/-- `Q ↦ (P ↦ P Q)` at `Q = 1`: `canonicalBimoduleMul 1 = 𝟙`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimoduleMul_one : canonicalBimoduleMul R ι 1 = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (P : WeylAlgebra R ι) => ?_)
  change P • (1 : WeylAlgebra R ι) = P
  rw [smul_eq_mul, mul_one]

/-- The second structure is a right action: `canonicalBimoduleMul (Q₁ Q₂)` is
`canonicalBimoduleMul Q₁` followed by `canonicalBimoduleMul Q₂`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimoduleMul_mul (Q₁ Q₂ : WeylAlgebra R ι) :
    canonicalBimoduleMul R ι (Q₁ * Q₂) =
      canonicalBimoduleMul R ι Q₁ ≫ canonicalBimoduleMul R ι Q₂ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (P : WeylAlgebra R ι) => ?_)
  change P • (Q₁ * Q₂) = (P • Q₁) • Q₂
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The second structure is additive in `Q`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimoduleMul_add (Q₁ Q₂ : WeylAlgebra R ι) :
    canonicalBimoduleMul R ι (Q₁ + Q₂) =
      canonicalBimoduleMul R ι Q₁ + canonicalBimoduleMul R ι Q₂ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (P : WeylAlgebra R ι) => ?_)
  change P • (Q₁ + Q₂) = P • Q₁ + P • Q₂
  rw [smul_add]

variable (R ι) in
/-- The second structure is a ring homomorphism `D(n)ᵐᵒᵖ → End(D_X^∨)`, i.e. Bernstein's second
structure of a right `D_X`-module on `D_X^∨`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimoduleMul_ringHom :
    ∃ f : (WeylAlgebra R ι)ᵐᵒᵖ →+* End (canonicalBimodule R ι),
      ∀ Q : WeylAlgebra R ι, f (op Q) = canonicalBimoduleMul R ι Q :=
  ⟨{ toFun := fun Q => canonicalBimoduleMul R ι (unop Q)
     map_one' := canonicalBimoduleMul_one
     map_mul' := fun Q₁ Q₂ => canonicalBimoduleMul_mul (unop Q₂) (unop Q₁)
     map_zero' := ModuleCat.hom_ext (LinearMap.ext fun (P : WeylAlgebra R ι) =>
       (smul_zero P : P • (0 : WeylAlgebra R ι) = 0))
     map_add' := fun Q₁ Q₂ => canonicalBimoduleMul_add (unop Q₁) (unop Q₂) }, fun _ => rfl⟩

/-- A value of the two right structures composed: `(1 ·₁ ∂_i) ·₂ ∂_j = -∂_i ∂_j`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimoduleMul_D_one_smul_D (i j : ι) :
    (show WeylAlgebra R ι from (canonicalBimoduleMul R ι (D j)).hom
      (op (D i : WeylAlgebra R ι) • (show canonicalBimodule R ι from (1 : WeylAlgebra R ι)))) =
      -((D i : WeylAlgebra R ι) * D j) := by
  change (principalAntiautomorphism R ι (op (D i : WeylAlgebra R ι)) * 1) • D j = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op]
  simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr, MulOpposite.unop_op, mul_one, smul_eq_mul]
  exact neg_mul (D i : WeylAlgebra R ι) (D j)

/-- Bernstein's involution `v` of `D_X^∨` on `X = 𝔸ⁿ`: there is exactly one `v` with all the
listed properties, the sign at `∂_i` among them; uniqueness needs only `v 1 = 1` and the second
exchange. The listed properties: `v(vol ⊗ 1) = vol ⊗ 1`, `v` exchanges the two right structures
(both ways), `v` is an involution, `v ∂_i = -∂_i` and `v x_i = x_i`.
Catalogue: rt-con-canonical-transfer-bimodule-d-x. -/
theorem canonicalBimodule_involution (i : ι) :
    ∃! v : WeylAlgebra R ι → WeylAlgebra R ι, v 1 = 1 ∧
      (∀ P Q : WeylAlgebra R ι,
        v (show WeylAlgebra R ι from op Q • (show canonicalBimodule R ι from P)) =
          (show WeylAlgebra R ι from
            (canonicalBimoduleMul R ι Q).hom (show canonicalBimodule R ι from v P))) ∧
      (∀ P Q : WeylAlgebra R ι,
        v (show WeylAlgebra R ι from
            (canonicalBimoduleMul R ι Q).hom (show canonicalBimodule R ι from P)) =
          (show WeylAlgebra R ι from op Q • (show canonicalBimodule R ι from v P))) ∧
      (∀ P, v (v P) = P) ∧ v (D i) = -D i ∧ v (X i) = X i := by
  refine ⟨fun P => unop (transposeHom R ι P),
    ⟨?_, fun P Q => ?_, fun P Q => ?_, fun P => ?_, ?_, ?_⟩,
    fun v hv => funext fun P => ?_⟩
  · simp only [map_one, MulOpposite.unop_one]
  · change unop (transposeHom R ι (principalAntiautomorphism R ι (op Q) * P)) =
      unop (transposeHom R ι P) * Q
    rw [map_mul, MulOpposite.unop_mul, principalAntiautomorphism_apply, MulOpposite.unop_op]
    exact congrArg _ ((principalAntiautomorphism R ι).apply_symm_apply Q)
  · change unop (transposeHom R ι (P * Q)) =
      principalAntiautomorphism R ι (op Q) * unop (transposeHom R ι P)
    rw [map_mul, MulOpposite.unop_mul, principalAntiautomorphism_apply, MulOpposite.unop_op]
  · change principalAntiautomorphism R ι ((principalAntiautomorphism R ι).symm P) = P
    exact AlgEquiv.apply_symm_apply _ _
  · simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr, MulOpposite.unop_op]
  · simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, MulOpposite.unop_op]
  · have := hv.2.2.1 1 P
    change v (1 * P) = principalAntiautomorphism R ι (op P) * v 1 at this
    rw [one_mul, hv.1, mul_one, principalAntiautomorphism_apply, MulOpposite.unop_op] at this
    exact this

/-- The coordinates kill the δ-function: `x_i δ = 0`.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem X_smul_delta (i : ι) : (X i : WeylAlgebra R ι) • delta R ι = 0 := by
  rw [delta, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- `δ` generates the δ-module: every element is `T δ` for some `T ∈ D(n)`.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem delta_generates (x : DeltaModule R ι) : ∃ T : WeylAlgebra R ι, T • delta R ι = x := by
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨T, by rw [delta, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩

/-- The case `α = 0`: the Euler operator acts on `δ` by `-n`, `I δ = -n δ`.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem eulerOperator_smul_delta [Fintype ι] :
    eulerOperator R ι • delta R ι = -(Fintype.card ι • delta R ι) := by
  have h (i : ι) : ((X i : WeylAlgebra R ι) * D i) • delta R ι = -delta R ι := by
    rw [show (X i : WeylAlgebra R ι) * D i = D i * X i - 1 by rw [D_mul_X_self]; abel, sub_smul,
      one_smul, mul_smul, X_smul_delta, smul_zero, zero_sub]
  rw [eulerOperator, Finset.sum_smul, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
    Finset.card_univ, smul_neg]

/-- Partial derivatives on `R[ξ]` commute (auxiliary). -/
theorem pderiv_pderiv_comm (i j : ι) (p : MvPolynomial ι R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add,
      Pi.single_apply, hp]
    split_ifs <;> simp only [map_zero, MvPolynomial.pderiv_one, mul_zero, mul_one,
      zero_mul, add_zero, zero_add] <;> ring_nf

variable (R ι) in
/-- The Fourier-dual polynomial representation of `D(n)` on `R[ξ_i]`: `x_i ↦ ∂/∂ξ_i`,
`∂_i ↦ -ξ_i` (auxiliary; it kills `1` under every `x_i`). -/
def fourierRep : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim
      (fun i => (MvPolynomial.pderiv i).toLinearMap)
      fun i => -LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial ι R)), by
    classical
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr] <;> refine LinearMap.ext fun p => ?_ <;>
      simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_neg]
    · exact pderiv_pderiv_comm i j p
    · ring
    · rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne h, smul_zero, add_zero, smul_eq_mul]
    · rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      abel⟩

/-- `x_i` acts on `R[ξ]` as `∂/∂ξ_i` (auxiliary). -/
theorem fourierRep_X (i : ι) :
    fourierRep R ι (X i) = (MvPolynomial.pderiv i).toLinearMap := by
  simp only [fourierRep, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]

/-- The δ-module is nonzero, `δ ≠ 0`, for every index type: `δ ↦ 1` in the polynomial
representation, where every `x_i` kills `1`.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem delta_ne_zero [Nontrivial R] : delta R ι ≠ 0 := by
  intro h
  rw [delta, Submodule.Quotient.mk_eq_zero] at h
  have key (T : WeylAlgebra R ι)
      (hT : T ∈ Submodule.span (WeylAlgebra R ι) (Set.range (X : ι → WeylAlgebra R ι))) :
      fourierRep R ι T 1 = 0 := by
    induction hT using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [fourierRep_X, Derivation.coeFn_coe, MvPolynomial.pderiv_one]
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  have h1 := key 1 h
  simp only [map_one, Module.End.one_apply, one_ne_zero] at h1

/-- `I ∂_j = ∂_j I - ∂_j` in `D(n)` (auxiliary). -/
theorem eulerOperator_mul_D [Fintype ι] (j : ι) :
    eulerOperator R ι * D j = D j * eulerOperator R ι - D j := by
  classical
  have hDD (i : ι) : (D i * D j : WeylAlgebra R ι) = D j * D i := by
    simpa only [map_mul, X, D] using RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.DD (R := R) i j)
  have hi (i : ι) : (X i * D i * D j : WeylAlgebra R ι) =
      D j * (X i * D i) - if i = j then D j else 0 := by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, ← mul_assoc, D_mul_X_self]
      noncomm_ring
    · have hDX : (D j * X i : WeylAlgebra R ι) = X i * D j := by
        simpa only [map_mul, X, D] using
          RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.DX (R := R) j i (Ne.symm h))
      rw [if_neg h, sub_zero, mul_assoc, hDD, ← mul_assoc, ← mul_assoc, hDX]
  rw [eulerOperator, Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun i _ => hi i,
    Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- At `α = e_j`: `I (∂_j δ) = -(n + 1) ∂_j δ`.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem eulerOperator_smul_D_smul_delta [Fintype ι] (j : ι) :
    eulerOperator R ι • (D j : WeylAlgebra R ι) • delta R ι =
      -((Fintype.card ι + 1) • (D j : WeylAlgebra R ι) • delta R ι) := by
  rw [← mul_smul, eulerOperator_mul_D, sub_smul, mul_smul, eulerOperator_smul_delta, smul_neg,
    smul_comm, add_smul, one_smul, neg_add]
  abel

end WeylAlgebra

namespace Algebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- In every right `D_X`-module, `(m · P) · Q = m · (P Q)`.
Catalogue: rt-def-right-d-module. -/
theorem rightDModuleCat_smul_smul (M : RightDModuleCat k A) (m : M) (P Q : diffOp k A) :
    op Q • op P • m = op (P * Q) • m := by
  rw [← mul_smul, ← MulOpposite.op_mul]

/-- In the right regular module `D_X ∈ R(D_X)`, `P · Q = P Q` (the composite `P ∘ Q`).
Catalogue: rt-def-right-d-module. -/
theorem rightDModuleCat_regular_smul (P Q : diffOp k A) :
    (show diffOp k A from op Q •
      (show (ModuleCat.of ((diffOp k A)ᵐᵒᵖ) (diffOp k A) : RightDModuleCat k A) from P)) =
      P * Q := rfl

variable (k A) in
/-- `P ↦ P^*` on `A^* = Hom_k(A, k)`, `P^* λ = λ ∘ P`: an anti-homomorphism of `D_X`, so a ring
homomorphism from `D_Xᵐᵒᵖ` (auxiliary). -/
def dualRingHom : (diffOp k A)ᵐᵒᵖ →+* Module.End k (Module.Dual k A) where
  toFun P := ((unop P : diffOp k A) : Module.End k A).dualMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

variable (k A) in
/-- Bernstein's motivating example: the distributions `A^* = Hom_k(A, k)` form a right
`D_X`-module, `λ · P = λ ∘ P`. -/
def distributions : RightDModuleCat k A :=
  letI := Module.compHom (Module.Dual k A) (dualRingHom k A)
  ModuleCat.of (diffOp k A)ᵐᵒᵖ (Module.Dual k A)

/-- On distributions, `(λ · P)(f) = λ(P f)`.
Catalogue: rt-def-right-d-module. -/
theorem distributions_smul_apply (l : Module.Dual k A) (P : diffOp k A) (f : A) :
    (show Module.Dual k A from op P • (show distributions k A from l)) f =
      l ((P : Module.End k A) f) := rfl

variable (k) in
/-- The derivative `d/dx` on `k[x]` is a Grothendieck differential operator (of order `≤ 1`).
Catalogue: rt-def-right-d-module. -/
theorem derivative_mem_diffOp :
    (Polynomial.derivative : Module.End k (Polynomial k)) ∈ diffOp k (Polynomial k) := by
  refine Submodule.mem_iSup_of_mem 2 fun b => (mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_
  rw [diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext fun f => ?_
  simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, Polynomial.derivative_mul,
    LinearMap.zero_apply]
  ring

/-- The δ-distribution at `0` acted on by `∂ = d/dx`: `(ev₀ · ∂)(f) = f'(0)` on `k[x]`.
Catalogue: rt-def-right-d-module. -/
theorem evalZero_smul_derivative (f : Polynomial k) :
    (show Module.Dual k (Polynomial k) from
      op (⟨Polynomial.derivative, derivative_mem_diffOp k⟩ : diffOp k (Polynomial k)) •
        (show distributions k (Polynomial k) from Polynomial.leval 0)) f =
      (Polynomial.derivative f).eval 0 := rfl

end Algebra

namespace LieAlgebra.IsKilling

open LieModule Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- Every `z ∈ J_θ` maps to `0` in `U_θ`.
Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem centralQuotient_mk_eq_zero (l : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : z ∈ infinitesimalCharacterKernel H b l) :
    (RingQuot.mkAlgHom K _ : UniversalEnvelopingAlgebra K L →ₐ[K] CentralQuotient H b l) z = 0 :=
  (RingQuot.mkAlgHom_rel K ⟨z, hz, rfl, rfl⟩).trans (map_zero _)

/-- `J_θ` annihilates every `U_θ`-module.
Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem centralQuotient_annihilates (l : Dual K H) (M : Type*) [AddCommGroup M]
    [Module (CentralQuotient H b l) M] (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hz : z ∈ infinitesimalCharacterKernel H b l) (m : M) :
    (RingQuot.mkAlgHom K _ : UniversalEnvelopingAlgebra K L →ₐ[K] CentralQuotient H b l) z • m =
      0 := by
  rw [centralQuotient_mk_eq_zero H b l z hz, zero_smul]

/-- Every central `z` acts on `U_θ` by its infinitesimal character: `z ↦ χ_λ(z)` in `U_θ`.
Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem centralQuotient_mk_eq_algebraMap (l : Dual K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    (RingQuot.mkAlgHom K _ : UniversalEnvelopingAlgebra K L →ₐ[K] CentralQuotient H b l) z =
      algebraMap K (CentralQuotient H b l) (infinitesimalCharacter H b l z) := by
  set c := infinitesimalCharacter H b l z with hc
  clear_value c
  have hz : z - algebraMap K _ c ∈ infinitesimalCharacterKernel H b l := by
    simp only [infinitesimalCharacterKernel, Set.mem_preimage, SetLike.mem_coe, RingHom.mem_ker]
    simp only [infinitesimalCharacter, harishChandraHom,
      LieSubalgebra.harishChandraProjection] at hc ⊢
    split_ifs at hc ⊢ with h h'
    · have e : h.exists.choose = h'.exists.choose - algebraMap K _ c :=
        h.unique h.exists.choose_spec (by
          simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, map_sub, AlgHom.commutes,
            sub_sub_sub_cancel_right] using h'.exists.choose_spec)
      rw [e, map_sub, AlgHom.commutes, ← hc, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · rw [map_zero] at hc
      subst hc
      simp only [map_zero, sub_zero] at h
      exact absurd h h'
    · rename_i h'
      refine absurd ⟨h'.exists.choose - algebraMap K _ c, ?_, fun v hv => ?_⟩ h
      · simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, map_sub, AlgHom.commutes,
          sub_sub_sub_cancel_right] using h'.exists.choose_spec
      · rw [eq_sub_iff_add_eq]
        refine h'.unique ?_ h'.exists.choose_spec
        simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, map_add, AlgHom.commutes,
          sub_add_eq_sub_sub_swap, sub_sub_sub_cancel_right, sub_right_comm] using hv
    · exact map_zero _
  have := centralQuotient_mk_eq_zero H b l _ hz
  rwa [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, map_sub, AlgHom.commutes,
    sub_eq_zero] at this

open Limits ZeroObject in
/-- The zero object lies in `D^b_fg(U_θ)`.
Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem derivedBoundedFG_zero (l : Dual K H)
    [HasDerivedCategory (ModuleCat.{w} (CentralQuotient H b l))] :
    CentralQuotient.derivedBoundedFG H b l 0 := by
  have hz (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{w} (CentralQuotient H b l)) i).obj 0) :=
    Functor.map_isZero _ (isZero_zero _)
  refine ⟨⟨⟨0, (DerivedCategory.isGE_iff _ _).2 fun i _ => hz i⟩,
    ⟨0, (DerivedCategory.isLE_iff _ _).2 fun i _ => hz i⟩⟩, fun i => ?_⟩
  have := (ModuleCat.isZero_iff_subsingleton).1 (hz i)
  exact ⟨by rw [Subsingleton.elim ⊤ ⊥]; exact Submodule.fg_bot⟩

/-- A finitely generated `U_θ`-module placed in any degree `n` lies in `D^b_fg(U_θ)`.
Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem derivedBoundedFG_singleFunctor (l : Dual K H)
    [HasDerivedCategory (ModuleCat.{w} (CentralQuotient H b l))]
    (M : ModuleCat.{w} (CentralQuotient H b l)) [Module.Finite (CentralQuotient H b l) M]
    (n : ℤ) :
    CentralQuotient.derivedBoundedFG H b l
      ((DerivedCategory.singleFunctor (ModuleCat.{w} (CentralQuotient H b l)) n).obj M) := by
  refine ⟨⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩, fun i => ?_⟩
  by_cases hi : i = n
  · subst hi
    have e := ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{w} (CentralQuotient H b l)) i).app M).toLinearEquiv
    exact Module.Finite.equiv (M := M) e.symm
  · have hz : Limits.IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{w} (CentralQuotient H b l)) i).obj
        ((DerivedCategory.singleFunctor _ n).obj M)) := by
      obtain h | h := lt_or_gt_of_ne hi
      · exact DerivedCategory.isZero_of_isGE _ n i h
      · exact DerivedCategory.isZero_of_isLE _ n i h
    have := (ModuleCat.isZero_iff_subsingleton).1 hz
    exact ⟨by rw [Subsingleton.elim ⊤ ⊥]; exact Submodule.fg_bot⟩

/-- A `U_θ`-module that is not finitely generated, placed in any degree `n`, does not lie in
`D^b_fg(U_θ)`.
Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem not_derivedBoundedFG_singleFunctor (l : Dual K H)
    [HasDerivedCategory (ModuleCat.{w} (CentralQuotient H b l))]
    (M : ModuleCat.{w} (CentralQuotient H b l)) (hM : ¬ Module.Finite (CentralQuotient H b l) M)
    (n : ℤ) :
    ¬ CentralQuotient.derivedBoundedFG H b l
      ((DerivedCategory.singleFunctor (ModuleCat.{w} (CentralQuotient H b l)) n).obj M) := by
  rintro ⟨-, h⟩
  have e := ((DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{w} (CentralQuotient H b l)) n).app M).toLinearEquiv
  have : Module.Finite (CentralQuotient H b l)
      ((DerivedCategory.singleFunctor (ModuleCat.{w} (CentralQuotient H b l)) n ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{w} (CentralQuotient H b l)) n).obj M) := h n
  exact hM (Module.Finite.equiv e)

/-- Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem derivedBoundedFG_bounded (l : Dual K H)
    [HasDerivedCategory (ModuleCat.{w} (CentralQuotient H b l))]
    (X : DerivedCategory (ModuleCat.{w} (CentralQuotient H b l)))
    (hX : CentralQuotient.derivedBoundedFG H b l X) : DerivedCategory.TStructure.t.bounded X :=
  hX.1

/-- Catalogue: rt-con-finite-homological-dimension-u-regular-opposite-ring-isomorp. -/
theorem derivedBoundedFG_finite (l : Dual K H)
    [HasDerivedCategory (ModuleCat.{w} (CentralQuotient H b l))]
    (X : DerivedCategory (ModuleCat.{w} (CentralQuotient H b l)))
    (hX : CentralQuotient.derivedBoundedFG H b l X) (i : ℤ) :
    Module.Finite (CentralQuotient H b l)
      ((DerivedCategory.homologyFunctor (ModuleCat.{w} (CentralQuotient H b l)) i).obj X) :=
  hX.2 i

end LieAlgebra.IsKilling
