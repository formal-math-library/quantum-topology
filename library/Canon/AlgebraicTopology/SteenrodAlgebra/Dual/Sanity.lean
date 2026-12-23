import Canon.AlgebraicTopology.SteenrodAlgebra.Dual
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

namespace ComplementaryLemmas.MilnorGenerators

open CategoryTheory MonoidalCategory DirectSum TensorProduct SSet.SymmetricSpectrum
  SSet.SymmetricSpectrum.OrdinarySetting ComplementaryLemmas.MultiplicativeTheory

/-- Moving `b` past `H` and then `a` past `H` is moving `a ⊗ b` past `H`. -/
theorem whiskerLeft_braiding_comp {T : Type*} [Category T] [MonoidalCategory T]
    [SymmetricCategory T] {a b c H X Y : T} (x : c ⟶ H ⊗ X) (f : b ⊗ X ⟶ H) (θ : a ⊗ H ⟶ Y) :
    (a ◁ ((b ◁ x) ≫ (α_ _ _ _).inv ≫ ((β_ b H).hom ▷ X) ≫ (α_ _ _ _).hom ≫ (H ◁ f))) ≫
        (α_ _ _ _).inv ≫ ((β_ a H).hom ▷ H) ≫ (α_ _ _ _).hom ≫ (H ◁ θ) =
      (α_ _ _ _).inv ≫ ((a ⊗ b) ◁ x) ≫ (α_ _ _ _).inv ≫ ((β_ (a ⊗ b) H).hom ▷ X) ≫
        (α_ _ _ _).hom ≫ (H ◁ ((α_ _ _ _).hom ≫ (a ◁ f) ≫ θ)) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, BraidedCategory.braiding_tensor_left_hom]
  monoidal

variable {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T] [MonoidalPreadditive T]
  [SymmetricCategory T] {p : ℕ} (S : OrdinarySetting T (ZMod p))

/-- The two ways to split a sphere into three. -/
theorem sphereAdd_inv_assoc {i j m s t u : ℤ} (hs : s = i + j) (ht : t = j + m) (h₀ : u = s + m)
    (h₁ : u = i + t) :
    eqToHom (congrArg S.sphere h₀) ≫ (S.sphereAdd s m).inv ≫
        ((eqToHom (congrArg S.sphere hs) ≫ (S.sphereAdd i j).inv) ▷ S.sphere m) =
      eqToHom (congrArg S.sphere h₁) ≫ (S.sphereAdd i t).inv ≫
        (S.sphere i ◁ (eqToHom (congrArg S.sphere ht) ≫ (S.sphereAdd j m).inv)) ≫
          (α_ _ _ _).inv := by
  subst hs ht h₀
  have h := S.sphereAdd_assoc i j m
  rw [← cancel_mono (α_ _ _ _).hom, ← cancel_mono (S.sphere i ◁ (S.sphereAdd j m).hom),
    ← cancel_mono ((S.sphereAdd i (j + m)).hom ≫
      eqToHom (congrArg S.sphere (add_assoc i j m).symm))]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← h, ← comp_whiskerRight_assoc, id_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_id, eqToHom_trans]

/-- The value `θ(f)` of an operation `θ` of degree `k` on a cohomology class `f` of degree `n`. -/
noncomputable def applyOperation {X : T} {k n : ℤ} (θ : S.cohomology S.coeffSpectrum k)
    (f : S.cohomology X n) : S.cohomology X (k + n) :=
  ((eqToHom (congrArg S.sphere (by omega : -(k + n) = -k + -n)) ≫ (S.sphereAdd (-k) (-n)).inv) ▷
    X) ≫ (α_ _ _ _).hom ≫ (S.sphere (-k) ◁ f) ≫ θ

/-- The image of `x` under `f` pairs with an operation `θ` as `x` pairs with `θ(f)`. -/
theorem kroneckerPairing_homologyImage {X : T} {k n : ℤ} (θ : S.cohomology S.coeffSpectrum k)
    (f : S.cohomology X n) (x : S.homology X (k + n)) :
    S.kroneckerPairing S.coeffSpectrum k (θ ⊗ₜ (eqToHom (congrArg S.sphere
        (add_sub_cancel_right k n).symm) ≫ homologyImage S f (k + n) x)) =
      S.kroneckerPairing X (k + n) (applyOperation S θ f ⊗ₜ x) := by
  simp only [kroneckerPairing, liftAddHom_tmul, AddMonoidHom.mk'_apply, homologyImage,
    applyOperation]
  congr 1
  have h := sphereAdd_inv_assoc S (i := -k) (j := -n) (m := k + n) (s := -(k + n)) (t := k)
    (u := 0) (by omega) (by omega) (by omega) (by omega)
  have h' := whiskerLeft_braiding_comp (a := S.sphere (-k)) x f θ
  rw [eqToHom_trans_assoc, ← Category.assoc (eqToHom _) (S.sphereAdd (-n) (k + n)).inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h', ← reassoc_of% h,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

end ComplementaryLemmas.MilnorGenerators

namespace SteenrodAlgebra.DualSanity

open CategoryTheory MonoidalCategory DirectSum TensorProduct SSet.SymmetricSpectrum
  SSet.SymmetricSpectrum.OrdinarySetting ComplementaryLemmas.MultiplicativeTheory

/-- The constant family `ℤ`, a toy graded algebra and graded module. -/
abbrev Z : ℤ → Type := fun _ => ℤ

/-- The toy diagonal `Δ f = 1 ⊗ f + f ⊗ 1` (every element primitive). -/
noncomputable def primDiag (k : ℤ) :
    Z k →ₗ[ℤ] ⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = k}, Z ij.1.1 ⊗[ℤ] Z ij.1.2 :=
  lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = k} (fun ij => Z ij.1.1 ⊗[ℤ] Z ij.1.2) ⟨(0, k), zero_add k⟩ ∘ₗ
      TensorProduct.mk ℤ ℤ ℤ 1 +
    lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = k} (fun ij => Z ij.1.1 ⊗[ℤ] Z ij.1.2) ⟨(k, 0), add_zero k⟩ ∘ₗ
      (TensorProduct.mk ℤ ℤ ℤ).flip 1

/-- Characterisation: if `Δ f = f' ⊗ f''` with `|f'| = i`, `|f''| = j`, then
`f ∘ (x ⊗ y) = (−1)^{j·|x|} (f' ∘ x) ⊗ (f'' ∘ y)` in `M^{i+m} ⊗ N^{j+n}` (the formula (10.15)).
Catalogue: ht-con-steenrod-algebra-acts-on-a-tensor-product-of-modules-via-com. -/
theorem tensorAction_of_diagonal {A M N : ℤ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    (Δ : ∀ k, A k →ₗ[ℤ] ⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = k}, A ij.1.1 ⊗[ℤ] A ij.1.2)
    (actM : ∀ i m, A i →ₗ[ℤ] M m →ₗ[ℤ] M (i + m)) (actN : ∀ i n, A i →ₗ[ℤ] N n →ₗ[ℤ] N (i + n))
    {i j k : ℤ} (h : i + j = k) (m n : ℤ) (f : A k) (a : A i) (b : A j) (x : M m) (y : N n)
    (hf : Δ k f = lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = k} (fun ij => A ij.1.1 ⊗[ℤ] A ij.1.2)
      ⟨(i, j), h⟩ (a ⊗ₜ b)) :
    tensorAction Δ actM actN k m n f (x ⊗ₜ y) = (((j * m).negOnePow : ℤˣ) : ℤ) •
      lof ℤ (ℤ × ℤ) (fun j => M j.1 ⊗[ℤ] N j.2) (i + m, j + n) (actM i m a x ⊗ₜ actN j n b y) := by
  simp only [tensorAction, LinearMap.comp_apply, hf]
  erw [toModule_lof]
  rfl

/-- Test (Koszul sign): for a primitive `f` of degree `1` and `|x| = 1`,
`f ∘ (x ⊗ y) = −x ⊗ fy + fx ⊗ y`; the sign is carried by `f''` passing `x`.
Catalogue: ht-con-steenrod-algebra-acts-on-a-tensor-product-of-modules-via-com. -/
theorem tensorAction_primitive (n f x y : ℤ) :
    tensorAction (A := Z) (M := Z) (N := Z) primDiag (fun _ _ => LinearMap.mul ℤ ℤ)
        (fun _ _ => LinearMap.mul ℤ ℤ) 1 1 n f (x ⊗ₜ y) =
      -lof ℤ (ℤ × ℤ) (fun j => Z j.1 ⊗[ℤ] Z j.2) (0 + 1, 1 + n) (x ⊗ₜ (f * y)) +
        lof ℤ (ℤ × ℤ) (fun j => Z j.1 ⊗[ℤ] Z j.2) (1 + 1, 0 + n) ((f * x) ⊗ₜ y) := by
  simp only [tensorAction, primDiag, LinearMap.comp_apply, LinearMap.add_apply, map_add]
  erw [LinearMap.comp_apply, LinearMap.comp_apply, toModule_lof, toModule_lof]
  change ((((1 * 1 : ℤ).negOnePow : ℤˣ) : ℤ) •
      lof ℤ (ℤ × ℤ) (fun j => Z j.1 ⊗[ℤ] Z j.2) (0 + 1, 1 + n)
      ((1 * x) ⊗ₜ (f * y))) + (((0 * 1 : ℤ).negOnePow : ℤˣ) : ℤ) •
      lof ℤ (ℤ × ℤ) (fun j => Z j.1 ⊗[ℤ] Z j.2) (1 + 1, 0 + n) ((f * x) ⊗ₜ (1 * y)) = _
  rw [mul_one, zero_mul, Int.negOnePow_one, Int.negOnePow_zero, one_mul, one_mul, Units.val_neg,
    Units.val_one, neg_smul, one_smul, one_smul]

section Diagonal

variable {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T] [MonoidalPreadditive T]
  [SymmetricCategory T] {p : ℕ} (S : OrdinarySetting T (ZMod p))
  (hK : ∀ k, Function.Bijective (S.kunnethCross k))

/-- Characterisation: `× (Δ f) = μ^* f = f ∘ (S⁻ᵏ ∧ μ)`.
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
theorem kunnethCross_steenrodDiagonal (k : ℤ) (f : S.cohomology S.coeffSpectrum k) :
    S.kunnethCross k (S.steenrodDiagonal hK k f) = (S.sphere (-k) ◁ S.μ) ≫ f :=
  AddEquiv.ofBijective_apply_symm_apply (S.kunnethCross k) (hK k)

/-- Characterisation: `Δ f` is the unique class with `× (Δ f) = μ^* f`.
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
theorem steenrodDiagonal_eq_of_kunnethCross (k : ℤ) (f : S.cohomology S.coeffSpectrum k)
    (t : S.steenrodTensor k) (h : S.kunnethCross k t = (S.sphere (-k) ◁ S.μ) ≫ f) :
    S.steenrodDiagonal hK k f = t :=
  (hK k).1 ((kunnethCross_steenrodDiagonal S hK k f).trans h.symm)

/-- Agreement: on the summand `Aⁱ ⊗ Aʲ` the Künneth map is the exterior product of
`Canon.AlgebraicTopology.Spectrum.Symmetric.Kronecker`.
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
theorem kunnethCross_lof (i j : ℤ) (f : S.cohomology S.coeffSpectrum i)
    (g : S.cohomology S.coeffSpectrum j) :
    S.kunnethCross (i + j) (lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = i + j}
      (fun ij => S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
      ⟨(i, j), rfl⟩ (f ⊗ₜ g)) = S.cohomologyCross f g := by
  simp [kunnethCross, lof_eq_of, Preadditive.leftComp]

/-- Characterisation: the product of `A_*` on a split `Δ f = a ⊗ b` of bidegree `(i, j)`:
`(φ · ψ)(f) = φ(a) ψ(b)`, with no sign.
Catalogue: ht-def-dual-steenrod-algebra-3. -/
theorem dualMul_of_diagonal {i j : ℤ} (φ : S.DualSteenrod i) (ψ : S.DualSteenrod j)
    (f : S.cohomology S.coeffSpectrum (i + j)) (a : S.cohomology S.coeffSpectrum i)
    (b : S.cohomology S.coeffSpectrum j)
    (hf : S.steenrodDiagonal hK (i + j) f = lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = i + j}
      (fun ij => S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
      ⟨(i, j), rfl⟩ (a ⊗ₜ b)) :
    S.dualMul hK φ ψ f = φ a * ψ b := by
  rw [dualMul, AddMonoidHom.comp_apply, hf]
  erw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.comp_apply, component.lof_self]
  rfl

/-- Characterisation: `φ · ψ` of bidegree `(i, j)` vanishes on `f` whose diagonal has no
`(i, j)` part.
Catalogue: ht-def-dual-steenrod-algebra-3. -/
theorem dualMul_of_diagonal_ne {i j : ℤ} (φ : S.DualSteenrod i) (ψ : S.DualSteenrod j)
    (f : S.cohomology S.coeffSpectrum (i + j)) (ij : {ij : ℤ × ℤ // ij.1 + ij.2 = i + j})
    (hij : ij ≠ ⟨(i, j), rfl⟩)
    (t : S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
    (hf : S.steenrodDiagonal hK (i + j) f = lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = i + j}
      (fun ij => S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
      ij t) :
    S.dualMul hK φ ψ f = 0 := by
  rw [dualMul, AddMonoidHom.comp_apply, hf]
  erw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.comp_apply, lof_eq_of,
    component.of, dif_neg hij, map_zero]

/-- The unit `1 ∈ A⁰ = [S⁻⁰ ∧ HF_p, HF_p]`, `S⁰ ∧ HF_p ≅ 𝕊 ∧ HF_p ≅ HF_p`. -/
noncomputable def unitCohomologyClass : S.cohomology S.coeffSpectrum 0 :=
  (S.sphereZero.hom ▷ S.coeffSpectrum) ≫ (λ_ _).hom

/-- The augmentation takes the unit `1 ∈ A⁰` to `1 ∈ F_p`, `ε(1) = ⟨1, 1⟩ = 1`, in every
setting.
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
theorem steenrodAugmentation_unit : S.steenrodAugmentation (unitCohomologyClass S) = 1 := by
  have e : ∀ h : S.sphere 0 = S.sphere (-0), eqToHom h = 𝟙 (S.sphere 0) := fun _ => rfl
  rw [← S.coeff_one]
  simp only [steenrodAugmentation, unitCohomologyClass, AddMonoidHom.coe_comp,
    Function.comp_apply, Preadditive.leftComp, AddMonoidHom.mk'_apply,
    AddEquiv.coe_toAddMonoidHom]
  congr 1
  rw [e]
  simp only [Category.assoc]
  change 𝟙 _ ≫ (ρ_ (S.sphere 0)).inv ≫ (S.sphere 0 ◁ S.ι) ≫ (S.sphereZero.hom ▷ _) ≫
    (λ_ _).hom = _
  rw [Category.id_comp, whisker_exchange_assoc, leftUnitor_naturality,
    ← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- The exterior square of the unit, `1 × 1 = μ^*(1)` in `H⁰(HF_p ∧ HF_p)`. -/
theorem kunnethCross_unit :
    S.kunnethCross (0 + 0) (lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = 0 + 0}
      (fun ij => S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
      ⟨(0, 0), rfl⟩ (unitCohomologyClass S ⊗ₜ unitCohomologyClass S)) =
      (S.sphere (-0) ◁ S.μ) ≫ unitCohomologyClass S := by
  simp only [kunnethCross, lof_eq_of, toAddMonoid_of, AddMonoidHom.coe_comp,
    Function.comp_apply, liftAddHom_tmul, Preadditive.leftComp, cohomologyCross,
    AddMonoidHom.mk'_apply, unitCohomologyClass]
  change 𝟙 _ ≫ ((eqToHom (congrArg S.sphere (zero_add (0 : ℤ)).symm) ≫
    (S.sphereAdd 0 0).inv) ▷ _) ≫ tensorμ (S.sphere 0) (S.sphere 0) _ _ ≫
      (((S.sphereZero.hom ▷ S.coeffSpectrum) ≫ (λ_ _).hom) ⊗ₘ
        ((S.sphereZero.hom ▷ S.coeffSpectrum) ≫ (λ_ _).hom)) ≫ S.μ =
    (S.sphere 0 ◁ S.μ) ≫ (S.sphereZero.hom ▷ S.coeffSpectrum) ≫ (λ_ _).hom
  rw [S.sphereAdd_zero_left_inv 0]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp, ← tensorHom_comp_tensorHom]
  have h1 : (λ_ (S.sphere 0)).inv ≫ (S.sphereZero.inv ▷ S.sphere 0) ≫
      (S.sphereZero.hom ⊗ₘ S.sphereZero.hom) = S.sphereZero.hom ≫ (λ_ (𝟙_ T)).inv := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, leftUnitor_inv_naturality]
  rw [← tensorμ_natural_left_assoc, ← comp_whiskerRight_assoc, Category.assoc, h1,
    comp_whiskerRight_assoc, ← tensor_left_unitality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality]

/-- The diagonal of the unit is `Δ(1) = 1 ⊗ 1` in the `(0, 0)` summand, in every setting
satisfying Künneth.
Catalogue: ht-con-comultiplication-on-the-steenrod-algebra. -/
theorem steenrodDiagonal_one :
    S.steenrodDiagonal hK 0 (unitCohomologyClass S) = lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = 0}
      (fun ij => S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
      ⟨(0, 0), rfl⟩ (unitCohomologyClass S ⊗ₜ unitCohomologyClass S) := by
  apply (hK 0).1
  refine (AddEquiv.ofBijective_apply_symm_apply (S.kunnethCross 0) (hK 0)).trans ?_
  exact (kunnethCross_unit S).symm

/-- The unit case of the product of `A_*`, `(ε · ε)(1) = ε(1) ε(1) = 1`, with
`ε = steenrodAugmentation ∈ (A_*)₀`, in every setting satisfying Künneth.
Catalogue: ht-def-dual-steenrod-algebra-3. -/
theorem dualMul_augmentation_unit :
    S.dualMul hK S.steenrodAugmentation S.steenrodAugmentation (unitCohomologyClass S) = 1 := by
  simp only [dualMul, AddMonoidHom.coe_comp, Function.comp_apply]
  erw [steenrodDiagonal_one S hK]
  erw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.comp_apply,
    component.lof_self]
  change S.steenrodAugmentation (unitCohomologyClass S) *
    S.steenrodAugmentation (unitCohomologyClass S) = 1
  rw [steenrodAugmentation_unit S, mul_one]

/-- Characterisation: the unit `1 ∈ A⁰` is a left unit for the composition product,
`1 · g = g` up to `0 + l = l`.
Catalogue: ht-def-dual-steenrod-algebra-3. -/
theorem steenrodComp_unit_left {l : ℤ} (g : S.cohomology S.coeffSpectrum l) :
    S.steenrodComp (unitCohomologyClass S) g =
      (eqToHom (congrArg S.sphere (by rw [zero_add])) ▷ S.coeffSpectrum) ≫ g := by
  simp only [steenrodComp, unitCohomologyClass, AddMonoidHom.mk'_apply]
  change ((eqToHom (congrArg S.sphere (by omega : -(0 + l) = 0 + -l)) ≫
    (S.sphereAdd 0 (-l)).inv) ▷ S.coeffSpectrum) ≫ (α_ _ _ _).hom ≫ (S.sphere 0 ◁ g) ≫
      (S.sphereZero.hom ▷ S.coeffSpectrum) ≫ (λ_ _).hom = _
  rw [S.sphereAdd_zero_left_inv (-l), whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc, eqToHom_trans_assoc, comp_whiskerRight,
    associator_naturality_left_assoc]
  rw [← comp_whiskerRight_assoc S.sphereZero.inv S.sphereZero.hom, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]
  have : ((λ_ (S.sphere (-l))).inv ▷ S.coeffSpectrum) ≫ (α_ _ _ _).hom ≫ (λ_ _).hom = 𝟙 _ := by
    monoidal
  rw [reassoc_of% this]

/-- The counit case of the coproduct of `A_*`, `(Δ_* ε)(1 ⊗ 1) = ε(1 · 1) = 1`, in every
setting.
Catalogue: ht-def-dual-steenrod-algebra-3. -/
theorem dualComul_augmentation_unit :
    S.dualComul S.steenrodAugmentation (lof ℤ {ij : ℤ × ℤ // ij.1 + ij.2 = 0}
      (fun ij => S.cohomology S.coeffSpectrum ij.1.1 ⊗[ℤ] S.cohomology S.coeffSpectrum ij.1.2)
      ⟨(0, 0), rfl⟩ (unitCohomologyClass S ⊗ₜ unitCohomologyClass S)) = 1 := by
  simp only [dualComul, compositionProduct, lof_eq_of, toAddMonoid_of, AddMonoidHom.coe_comp,
    Function.comp_apply, liftAddHom_tmul, Preadditive.leftComp, AddMonoidHom.mk'_apply]
  rw [steenrodComp_unit_left, eqToHom_whiskerRight, eqToHom_trans_assoc]
  have e : ∀ h : S.sphere (-0) ⊗ S.coeffSpectrum = S.sphere (-0) ⊗ S.coeffSpectrum,
      eqToHom h = 𝟙 _ := fun _ => rfl
  rw [e, Category.id_comp, steenrodAugmentation_unit]

/-- Pairing with the unit `1 ∈ H⁰(HF_p)` is `π₀` of the multiplication,
`⟨1, y⟩ = μ_*(y)`. -/
theorem kroneckerPairing_unit_left (y : S.homology S.coeffSpectrum 0) :
    S.kroneckerPairing S.coeffSpectrum 0 (unitCohomologyClass S ⊗ₜ y) = S.coeff (y ≫ S.μ) := by
  simp only [kroneckerPairing, unitCohomologyClass, liftAddHom_tmul, AddMonoidHom.mk'_apply]
  congr 1
  change eqToHom (congrArg S.sphere (zero_add (0 : ℤ)).symm) ≫ (S.sphereAdd 0 0).inv ≫
    (S.sphere 0 ◁ y) ≫ (α_ _ _ _).inv ≫ ((β_ (S.sphere 0) _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (S.coeffSpectrum ◁ ((S.sphereZero.hom ▷ S.coeffSpectrum) ≫ (λ_ _).hom)) ≫ S.μ = _
  rw [S.sphereAdd_zero_left_inv 0]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc (f := y),
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight]
  simp only [Category.id_comp, braiding_tensorUnit_left]
  congr 1
  have : (λ_ (S.coeffSpectrum ⊗ S.coeffSpectrum)).inv ≫ (α_ _ _ _).inv ≫
      (((λ_ S.coeffSpectrum).hom ≫ (ρ_ S.coeffSpectrum).inv) ▷ S.coeffSpectrum) ≫
        (α_ _ _ _).hom ≫ (S.coeffSpectrum ◁ (λ_ S.coeffSpectrum).hom) = 𝟙 _ := by
    monoidal
  rw [reassoc_of% this]

end Diagonal

section Milnor

variable {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T] [MonoidalPreadditive T]
  [SymmetricCategory T] {p : ℕ} (S : OrdinarySetting T (ZMod p))

/-- `⟨1, f_*(x)⟩ = ⟨f, x⟩` for a cohomology class `f` and a homology class `x` of the same
degree. -/
theorem kroneckerPairing_unit_homologyImage {X : T} {n : ℤ} (f : S.cohomology X n)
    (x : S.homology X n) (h : S.sphere 0 = S.sphere (n - n)) :
    S.kroneckerPairing S.coeffSpectrum 0
        (unitCohomologyClass S ⊗ₜ (eqToHom h ≫ ComplementaryLemmas.homologyImage S f n x)) =
      S.kroneckerPairing X n (f ⊗ₜ x) := by
  rw [kroneckerPairing_unit_left]
  simp only [kroneckerPairing, liftAddHom_tmul, AddMonoidHom.mk'_apply, ComplementaryLemmas.homologyImage]
  congr 1
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- For odd `p`, `ξᵢ` is the image of `x_{2pⁱ}` under the map of `b`. -/
theorem xi_of_ne_two (hp : p ≠ 2) (M : S.MilnorInput) (i : ℕ) :
    M.xi i = eqToHom (congrArg S.sphere (by rw [if_neg hp])) ≫
      ComplementaryLemmas.homologyImage S M.bockstein _ (M.x (MilnorInput.xiIndex p i)) :=
  dif_neg hp

/-- `ξ₀ = 1` read through the Kronecker pairing, `⟨1, ξ₀⟩ = 1`, for every `MilnorInput`
(it is the law `⟨i₁, x₁⟩ = 1` for `p = 2` and `⟨b, x₂⟩ = 1` for odd `p`).
Catalogue: ht-def-milnor-generators. -/
theorem xi_zero_pairing (M : S.MilnorInput) :
    S.kroneckerPairing S.coeffSpectrum 0 (unitCohomologyClass S ⊗ₜ
      (eqToHom (congrArg S.sphere (by by_cases h : p = 2 <;> simp [MilnorInput.xiIndex, h])) ≫
        M.xi 0)) = 1 := by
  have h₁ (n : ℕ) (hn : n = 1) (e : S.sphere 0 = S.sphere ((n : ℤ) - 1)) :
      S.kroneckerPairing S.coeffSpectrum 0
        (unitCohomologyClass S ⊗ₜ (eqToHom e ≫ M.tautologicalImage n (M.x n))) = 1 := by
    subst hn
    exact (kroneckerPairing_unit_homologyImage S M.taut (M.x 1) e).trans M.taut_pairing
  have h₂ (n : ℕ) (hn : n = 2) (e : S.sphere 0 = S.sphere ((n : ℤ) - 2)) :
      S.kroneckerPairing S.coeffSpectrum 0 (unitCohomologyClass S ⊗ₜ
        (eqToHom e ≫ ComplementaryLemmas.homologyImage S M.bockstein n (M.x n))) = 1 := by
    subst hn
    exact (kroneckerPairing_unit_homologyImage S M.bockstein (M.x 2) e).trans M.bockstein_pairing
  by_cases h : p = 2
  · have hx : M.xi 0 = eqToHom (congrArg S.sphere (by rw [if_pos h])) ≫
        M.tautologicalImage _ (M.x (MilnorInput.xiIndex p 0)) := dif_pos h
    rw [hx, eqToHom_trans_assoc]
    exact h₁ _ (by simp [MilnorInput.xiIndex, h]) _
  · rw [xi_of_ne_two S h, eqToHom_trans_assoc]
    exact h₂ _ (by simp [MilnorInput.xiIndex, h]) _

/-- Characterisation (odd `p`): an operation `θ` of degree `2pⁱ − 2` pairs with `ξᵢ` as its value
`θ(b)` pairs with `x_{2pⁱ}`. So `ξᵢ` is nonzero as soon as some operation takes `b` to a class that
does not vanish on `x_{2pⁱ}`, as the product of the powers `P¹, Pᵖ, …` does.
Catalogue: ht-def-milnor-generators. -/
theorem xi_pairing_of_ne_two (hp : p ≠ 2) (M : S.MilnorInput) (i : ℕ) {k : ℤ}
    (hk : k + 2 = (2 * p ^ i : ℕ)) (θ : S.cohomology S.coeffSpectrum k) :
    S.kroneckerPairing S.coeffSpectrum k (θ ⊗ₜ (eqToHom (congrArg S.sphere
        (by rw [MilnorInput.xiIndex, if_neg hp, if_neg hp, ← hk, add_sub_cancel_right])) ≫
          M.xi i)) =
      S.kroneckerPairing S.firstSpace (k + 2)
        (ComplementaryLemmas.MilnorGenerators.applyOperation S θ M.bockstein ⊗ₜ
          (eqToHom (congrArg S.sphere hk) ≫ M.x (2 * p ^ i))) := by
  have h (n : ℕ) (hn : n = 2 * p ^ i) (e : S.sphere k = S.sphere ((n : ℤ) - 2)) :
      eqToHom e ≫ ComplementaryLemmas.homologyImage S M.bockstein n (M.x n) =
        eqToHom (congrArg S.sphere (add_sub_cancel_right k 2).symm) ≫
          ComplementaryLemmas.homologyImage S M.bockstein (k + 2)
            (eqToHom (congrArg S.sphere hk) ≫ M.x (2 * p ^ i)) := by
    subst hn
    have key (j j' : ℤ) (hj : j = j') (y : S.homology S.firstSpace j') :
        ComplementaryLemmas.homologyImage S M.bockstein j (eqToHom (congrArg S.sphere hj) ≫ y) =
          eqToHom (congrArg (fun l ↦ S.sphere (l - 2)) hj) ≫
            ComplementaryLemmas.homologyImage S M.bockstein j' y := by
      subst hj
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    rw [key _ _ hk, eqToHom_trans_assoc]
  rw [← ComplementaryLemmas.MilnorGenerators.kroneckerPairing_homologyImage, xi_of_ne_two S hp,
    eqToHom_trans_assoc, h _ (by rw [MilnorInput.xiIndex, if_neg hp])]

/-- Characterisation: the zero tautological map is excluded, `i₁ ≠ 0`, whenever `F_p ≠ 0`.
Catalogue: ht-def-milnor-generators. -/
theorem taut_ne_zero [Nontrivial (ZMod p)] (M : S.MilnorInput) : M.taut ≠ 0 := by
  intro h
  have := M.taut_pairing
  rw [h, TensorProduct.zero_tmul, map_zero] at this
  exact zero_ne_one this

end Milnor

/-- Characterisation: at `p = 2`, `ξᵢ` is the image of `x_{2ⁱ}` under (10.24).
Catalogue: ht-def-milnor-generators. -/
theorem xi_two {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {S : OrdinarySetting T (ZMod 2)}
    (M : S.MilnorInput) (i : ℕ) : M.xi i = M.tautologicalImage (2 ^ i : ℕ) (M.x (2 ^ i)) :=
  (dif_pos rfl).trans (Category.id_comp _)

/-- Characterisation: for odd `p` the class `x_{2pⁱ}` that gives `ξᵢ` has even degree.
Catalogue: ht-def-milnor-generators. -/
theorem even_xiIndex {p : ℕ} (hp : p ≠ 2) (i : ℕ) :
    Even (OrdinarySetting.MilnorInput.xiIndex p i) := by
  rw [MilnorInput.xiIndex, if_neg hp]
  exact even_two_mul _

/-- The monomial `c ξ^R` lies in `(A_*)_{|R|}`. -/
theorem monomial_mem_homogeneous (R : ℕ →₀ ℕ) (c : ZMod 2) :
    MvPolynomial.monomial R c ∈ DualTwo.homogeneous (Finsupp.weight DualTwo.degree R) :=
  MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

/-- `|(i, 0, 0, …)| = i` (`ξ₁` has degree `1`). -/
theorem weight_single_zero (i : ℕ) : Finsupp.weight DualTwo.degree (Finsupp.single 0 i) = i := by
  simp [Finsupp.weight_single, DualTwo.degree]

/-- `ξ₁ⁱ` lies in `(A_*)ᵢ`. -/
theorem xi_one_pow_mem (i : ℕ) : DualTwo.xi 1 ^ i ∈ DualTwo.homogeneous i := by
  have h : DualTwo.xi 1 ^ i = MvPolynomial.monomial (Finsupp.single 0 i) 1 := by
    simp [DualTwo.xi, SteenrodAlgebra.milnorXi, MvPolynomial.X_pow_eq_monomial]
  rw [h]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (weight_single_zero i)

/-- The degree-`n` component of `Sq^R` is the coefficient of `ξ^R` if `n = |R|`, else `0`.
-/
theorem milnorBasis_apply (R : ℕ →₀ ℕ) (n : ℕ) (x : DualTwo.homogeneous n) :
    milnorBasis R n x =
      if n = Finsupp.weight DualTwo.degree R then MvPolynomial.coeff R (x : DualTwo) else 0 := by
  split_ifs with hd
  · subst hd
    simp [milnorBasis]
  · simp [milnorBasis, DirectSum.of_eq_of_ne _ _ _ hd]

/-- Characterisation: `Sq^R` pairs to `1` with its own monomial `ξ^R`, in degree `|R|`.
Catalogue: ht-def-milnor-basis-of-the-steenrod-algebra. -/
theorem milnorBasis_self (R : ℕ →₀ ℕ) :
    milnorBasis R (Finsupp.weight DualTwo.degree R)
      ⟨MvPolynomial.monomial R 1, monomial_mem_homogeneous R 1⟩ = 1 := by
  simp [milnorBasis]

/-- Characterisation: `Sq^R` pairs to `0` with every other monomial `ξ^{R'}`, in every degree.
Catalogue: ht-def-milnor-basis-of-the-steenrod-algebra. -/
theorem milnorBasis_ne {R R' : ℕ →₀ ℕ} (h : R ≠ R') (n : ℕ)
    (hn : MvPolynomial.monomial R' 1 ∈ DualTwo.homogeneous n) :
    milnorBasis R n ⟨MvPolynomial.monomial R' 1, hn⟩ = 0 := by
  rw [milnorBasis_apply]
  split_ifs
  · simp [MvPolynomial.coeff_monomial, Ne.symm h]
  · rfl

/-- `Sq^{(i)}` is dual to `ξ₁ⁱ` in degree `i` (the source's `Sq^{i,0,…,0} = Sq^i`).
Catalogue: ht-def-milnor-basis-of-the-steenrod-algebra. -/
theorem milnorBasis_single (i : ℕ) :
    milnorBasis (Finsupp.single 0 i) i ⟨DualTwo.xi 1 ^ i, xi_one_pow_mem i⟩ = 1 := by
  rw [milnorBasis_apply, if_pos (weight_single_zero i).symm]
  simp [DualTwo.xi, SteenrodAlgebra.milnorXi, MvPolynomial.coeff_X_pow]

/-- Characterisation: `Sq^{(i)} = Sq^{i,0,…,0}` lives in degree `i` of `A₂ = ⊕ₙ Hom((A_*)ₙ, F₂)`:
its degree-`n` component is nonzero exactly when `n = i`.
Catalogue: ht-def-milnor-basis-of-the-steenrod-algebra. -/
theorem milnorBasis_single_degree (i n : ℕ) : milnorBasis (Finsupp.single 0 i) n ≠ 0 ↔ n = i := by
  constructor
  · intro h
    by_contra hn
    exact h (LinearMap.ext fun x => by
      rw [milnorBasis_apply, if_neg (by rw [weight_single_zero]; exact hn)]; rfl)
  · rintro rfl h
    have h1 := milnorBasis_single n
    rw [h] at h1
    exact zero_ne_one h1

/-- Operations of degrees `i = j` agree in `A(A)` when their components agree up to the
cast `H̃ⁱ⁺ᵐ = H̃ʲ⁺ᵐ`. -/
theorem generalized_mk_eq {A : Type} [AddCommGroup A] {i j : ℕ} (h : i = j)
    (s : GeneralizedSteenrodAlgebra A i) (t : GeneralizedSteenrodAlgebra A j)
    (hτ : ∀ m, s.τ m ≫ eqToHom (congrArg (fun k => PointedSSet.reducedCohomology A (k + m)) h) =
      t.τ m) :
    (⟨i, s⟩ : GradedMonoid (GeneralizedSteenrodAlgebra A)) = ⟨j, t⟩ := by
  subst h
  obtain ⟨τs, _⟩ := s
  obtain ⟨τt, _⟩ := t
  have : τs = τt := funext fun m => by simpa using hτ m
  subst this
  rfl

/-- Characterisation: the unit of `A(A)` is a left unit, `1 · θ = θ` (degree `0 + n = n`).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
theorem generalized_one_mul (A : Type) [AddCommGroup A] (n : ℕ)
    (θ : GeneralizedSteenrodAlgebra A n) :
    (1 : GradedMonoid (GeneralizedSteenrodAlgebra A)) * GradedMonoid.mk n θ =
      GradedMonoid.mk n θ := by
  refine generalized_mk_eq (zero_add n) _ θ fun m => ?_
  change ((PointedSSet.StableCohomologyOperation.id A).comp θ).τ m ≫ eqToHom _ = θ.τ m
  simp [PointedSSet.StableCohomologyOperation.comp, PointedSSet.StableCohomologyOperation.id]

/-- Characterisation: the unit of `A(A)` is a right unit, `θ · 1 = θ` (degree `n + 0 = n`).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
theorem generalized_mul_one (A : Type) [AddCommGroup A] (n : ℕ)
    (θ : GeneralizedSteenrodAlgebra A n) :
    GradedMonoid.mk n θ * (1 : GradedMonoid (GeneralizedSteenrodAlgebra A)) =
      GradedMonoid.mk n θ := by
  refine generalized_mk_eq (add_zero n) _ θ fun m => ?_
  have key : ∀ k (hk : m = k), eqToHom (congrArg (PointedSSet.reducedCohomology A) hk) ≫
      θ.τ k = θ.τ m ≫ eqToHom (congrArg (fun k => PointedSSet.reducedCohomology A (n + k)) hk) := by
    rintro k rfl
    simp
  change (θ.comp (PointedSSet.StableCohomologyOperation.id A)).τ m ≫ eqToHom _ = θ.τ m
  simp only [PointedSSet.StableCohomologyOperation.comp, PointedSSet.StableCohomologyOperation.id,
    Category.assoc]
  rw [reassoc_of% key _ (Nat.zero_add m).symm]
  simp

/-- Agreement: `A(F_p)` has the unit of `A_p` (the identity operation).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
theorem generalized_one_eq (p : ℕ) [Fact p.Prime] :
    (GeneralizedSteenrodAlgebra.gOne (ZMod p)).one = (StableSteenrodAlgebra.gOne p).one :=
  rfl

/-- Agreement: `A(F_p)` has the product of `A_p` (composition).
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
theorem generalized_mul_eq (p : ℕ) [Fact p.Prime] {i j : ℕ} (θ : StableSteenrodAlgebra p i)
    (φ : StableSteenrodAlgebra p j) :
    (GeneralizedSteenrodAlgebra.gMul (ZMod p)).mul θ φ = (StableSteenrodAlgebra.gMul p).mul θ φ :=
  rfl

/-- Characterisation: the unit of `A(A)` fixes every class, `1ₙ(x) = x`.
Catalogue: ht-def-steenrod-algebra-with-general-coefficients. -/
theorem generalized_one_apply (A : Type) [AddCommGroup A] (n : ℕ) (X : PointedSSet.{0}ᵒᵖ)
    (x : (PointedSSet.reducedCohomology A n).obj X) :
    ((GeneralizedSteenrodAlgebra.gOne A).one.τ n).app X x =
      (eqToHom (congrArg (PointedSSet.reducedCohomology A) (Nat.zero_add n).symm)).app X x :=
  rfl

/-- `Hom(ℤ, ℤ) ≃+ ℤ`, `f ↦ f(1)`. -/
noncomputable def evalOneInt : (𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ) ≃+ ℤ where
  toFun f := f 1
  invFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ a)
  left_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℤ (f 1 : ℤ)))
  right_inv a := one_smul ℤ a
  map_add' _ _ := rfl

/-- `Hom(ℤ, ℤ) ≃+ ℤ ⊗ ℤ`, `f ↦ 1 ⊗ f(1)`. -/
noncomputable def evalOneZ : (𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ) ≃+ ℤ ⊗[ℤ] ℤ :=
  evalOneInt.trans (TensorProduct.lid ℤ ℤ).symm.toAddEquiv

/-- The model of `EvaluationSetting` on `ℤ`-modules, `HA = HB = H(A ⊗ B) = ℤ`. -/
noncomputable abbrev toyEval : EvaluationSetting (ModuleCat.{0} ℤ) ℤ ℤ where
  γ := (Functor.const _).obj (ModuleCat.of ℤ ℤ)
  sphere _ := 𝟙_ _
  sphereZero := Iso.refl _
  sphereAdd _ _ := λ_ _
  sphereAdd_zero_left _ := by
    simp only [Iso.refl_hom, id_whiskerRight, eqToHom_refl, Category.id_comp, Category.comp_id]
  sphereAdd_zero_right _ := by
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, eqToHom_refl, Category.id_comp,
      Category.comp_id, unitors_equal]
  φ := ModuleCat.ofHom (LinearMap.mul' ℤ ℤ)
  coeffA := evalOneInt
  coeffB := evalOneInt
  coeff := evalOneZ
  coeff_φ a b := by
    change (1 : ℤ) ⊗ₜ[ℤ] ((show ℤ from a.hom 1) * (show ℤ from b.hom 1)) =
      (show ℤ from a.hom 1) ⊗ₜ[ℤ] (show ℤ from b.hom 1)
    rw [← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- On `X = S⁰`, the fundamental classes pair to `1 ⊗ 1`, with no sign, in every degree.
Catalogue: ht-con-kronecker-pairing-2. -/
theorem evaluationPairing_unit (n : ℤ) :
    toyEval.evaluationPairing (𝟙_ _) n (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
      (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).inv = (1 : ℤ) ⊗ₜ (1 : ℤ) :=
  rfl

/-- Characterisation: the pairing is additive in the cohomology class.
Catalogue: ht-con-kronecker-pairing-2. -/
theorem evaluationPairing_add {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (E : EvaluationSetting T A B) (X : T) (n : ℤ) (f f' : E.sphere (-n) ⊗ X ⟶ E.γ.obj
      (eilenbergMacLane A)) (x : E.sphere n ⟶ E.γ.obj (eilenbergMacLane B) ⊗ X) :
    E.evaluationPairing X n (f + f') x =
      E.evaluationPairing X n f x + E.evaluationPairing X n f' x := by
  simp only [EvaluationSetting.evaluationPairing, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add, map_add]

/-- The `EvaluationSetting` of an `OrdinarySetting` over a commutative ring `A` at
`A = B`: the same `γ`, spheres and `π₀ HA ≅ A`, with a product `φ : HA ∧ HA → H(A ⊗ A)` and
`π₀ H(A ⊗ A) ≅ A ⊗ A` satisfying the normalisation law. -/
noncomputable def evalOfOrdinary {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {A : Type} [CommRing A]
    (S : OrdinarySetting T A) (φ : S.γ.obj (eilenbergMacLane A) ⊗ S.γ.obj (eilenbergMacLane A) ⟶
      S.γ.obj (eilenbergMacLane (A ⊗[ℤ] A)))
    (c : (S.sphere 0 ⟶ S.γ.obj (eilenbergMacLane (A ⊗[ℤ] A))) ≃+ A ⊗[ℤ] A)
    (hc : ∀ a b, c (eqToHom (congrArg S.sphere (add_zero (0 : ℤ)).symm) ≫
      (S.sphereAdd 0 0).inv ≫ (a ⊗ₘ b) ≫ φ) =
        S.coeff (a ≫ S.coeffIso.hom) ⊗ₜ S.coeff (b ≫ S.coeffIso.hom)) :
    EvaluationSetting T A A where
  γ := S.γ
  sphere := S.sphere
  sphereZero := S.sphereZero
  sphereAdd := S.sphereAdd
  sphereAdd_zero_left := S.sphereAdd_zero_left
  sphereAdd_zero_right := S.sphereAdd_zero_right
  φ := φ
  coeffA := ((preadditiveCoyoneda.obj (Opposite.op (S.sphere 0))).mapIso
    S.coeffIso).addCommGroupIsoToAddEquiv.trans S.coeff
  coeffB := ((preadditiveCoyoneda.obj (Opposite.op (S.sphere 0))).mapIso
    S.coeffIso).addCommGroupIsoToAddEquiv.trans S.coeff
  coeff := c
  coeff_φ := hc

/-- Agreement (`A = B` a commutative ring): `μ ∘ ⟨f, x⟩_May = ⟨f, x⟩`, the evaluation pairing
followed by `μ : A ⊗ A → A` is the Kronecker pairing of `Canon.AlgebraicTopology.Spectrum.Symmetric.
Kronecker`, when `μ_HA` is `φ` followed by `H(μ) : H(A ⊗ A) → HA` (on `π₀`, `μ`) and `μ_HA` is
homotopy commutative, as in `SHC`.
Catalogue: ht-con-kronecker-pairing-2. -/
theorem evaluationPairing_kroneckerPairing {T : Type*} [Category T] [Preadditive T]
    [MonoidalCategory T] [MonoidalPreadditive T] [SymmetricCategory T] {A : Type} [CommRing A]
    (S : OrdinarySetting T A) (φ : S.γ.obj (eilenbergMacLane A) ⊗ S.γ.obj (eilenbergMacLane A) ⟶
      S.γ.obj (eilenbergMacLane (A ⊗[ℤ] A)))
    (c : (S.sphere 0 ⟶ S.γ.obj (eilenbergMacLane (A ⊗[ℤ] A))) ≃+ A ⊗[ℤ] A)
    (hc : ∀ a b, c (eqToHom (congrArg S.sphere (add_zero (0 : ℤ)).symm) ≫
      (S.sphereAdd 0 0).inv ≫ (a ⊗ₘ b) ≫ φ) =
        S.coeff (a ≫ S.coeffIso.hom) ⊗ₜ S.coeff (b ≫ S.coeffIso.hom))
    (m : S.γ.obj (eilenbergMacLane (A ⊗[ℤ] A)) ⟶ S.coeffSpectrum)
    (hm : ∀ z, S.coeff (z ≫ m) = LinearMap.mul' ℤ A (c z))
    (hφ : φ ≫ m = (S.coeffIso.hom ⊗ₘ S.coeffIso.hom) ≫ S.μ)
    (hcomm : (β_ S.coeffSpectrum S.coeffSpectrum).hom ≫ S.μ = S.μ)
    (X : T) (n : ℤ) (f : S.sphere (-n) ⊗ X ⟶ S.γ.obj (eilenbergMacLane A))
    (x : S.sphere n ⟶ S.γ.obj (eilenbergMacLane A) ⊗ X) :
    LinearMap.mul' ℤ A ((evalOfOrdinary S φ c hc).evaluationPairing X n f x) =
      S.kroneckerPairing X n ((f ≫ S.coeffIso.hom) ⊗ₜ (x ≫ S.coeffIso.hom ▷ X)) := by
  simp only [EvaluationSetting.evaluationPairing, evalOfOrdinary, kroneckerPairing,
    liftAddHom_tmul, AddMonoidHom.mk'_apply]
  refine (hm _).symm.trans ?_
  congr 1
  simp only [Category.assoc, hφ]
  rw [← BraidedCategory.braiding_naturality_assoc, hcomm]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, tensorHom_def']

end SteenrodAlgebra.DualSanity
