/-
Tests of the nonsymmetric modules of rank one and of their localisations.
-/
import Canon.DAHA.RankOne.CrossedProduct.Sanity
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.InducedModule.Basic
import Canon.Lemmas.Checks.DAHA.InducedTensor
import Canon.Lemmas.DAHA.NonsymmetricLift.Induced
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.Embedding
import Canon.Lemmas.DAHA.RankOne.Retraction
import Canon.Lemmas.DAHA.RankOne.TensorProduct
import Canon.Lemmas.DAHA.RankOne.TrivialCharacter
import Canon.Lemmas.DAHA.RankOneDeformation.CrossedProduct
import Canon.Lemmas.FurtherNotions.NonsymmetricModule.FreeUnique
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Canon.Lemmas.DAHA.RankOne.SignCharacter
import Canon.Lemmas.DAHA.RankOne.Unipotent

/-!
# Tests of the nonsymmetric module

The nonsymmetric module is the tensor product with the quantum torus over its symmetric part; that
of the regular module is the quantum torus. Over a `ℚ`-algebra `m ↦ 1 ⊗ m` identifies every module
over the symmetric part with the `e`-part of its nonsymmetric module. Where `q ^ 4 - 1` is
invertible the nonsymmetric modules are exactly the isomorphic copies of `A_q ⊗ M`. For every `q`
they receive `A_q ⊗ M` with kernel and cokernel killed by `q ^ 4 - 1`, and where `q ^ 4 - 1` is no
zero divisor at most one of them is free over the Laurent polynomials in `X`. The source's module of
the unknot is the sign representation, free of rank one over the Laurent polynomials in `X`; it is
`A_q ⊗ M` only where `q ^ 4 - 1` is invertible. The crossed product is free over the Laurent
polynomials in `X`, its trivial character is not; a change of coefficients of the crossed product is
one of its regular module. At `q = 1` over the field with three elements the nonsymmetric module of
the trivial character has three dimensions, those of the first-order neighbourhood of that point,
and its localisation vanishes.
-/

noncomputable section

namespace DAHA.RankOne

open Skein LaurentPolynomial
open scoped TensorProduct

namespace InducedModuleTests

section Relations

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

theorem toInducedModule_apply (m : M) :
    toInducedModule ρ m = (inducedRelations ρ).mkQ ((1 : CrossedProduct R q) ⊗ₜ[R] m) := rfl

theorem smul_toInducedModule (b : CrossedProduct R q) (m : M) :
    b • toInducedModule ρ m = (inducedRelations ρ).mkQ (b ⊗ₜ[R] m) := by
  rw [toInducedModule_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The values are fixed by the involution. -/
theorem s_smul_toInducedModule (m : M) : s q • toInducedModule ρ m = toInducedModule ρ m := by
  rw [smul_toInducedModule, toInducedModule_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inr ⟨1, m, by rw [one_mul]⟩)

/-- A symmetric element acts on the values as it does on the module. -/
theorem ofTorus_smul_toInducedModule (w : QuantumTorus.symmetricSubalgebra q detForm) (m : M) :
    ofTorus q (w : QuantumTorus R q detForm) • toInducedModule ρ m =
      toInducedModule ρ (ρ w m) := by
  rw [smul_toInducedModule, toInducedModule_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inl ⟨1, w, m, by rw [one_mul]⟩)

/-- The values generate the nonsymmetric module. -/
theorem span_range_toInducedModule :
    Submodule.span (CrossedProduct R q) (Set.range (toInducedModule ρ)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    rw [← smul_toInducedModule]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ (ha trivial) (hb trivial)

/-- **The nonsymmetric module is `A_q ⊗ M` over the symmetric part of `A_q`**: its elements are the
sums of `a ⊗ m`, and the relations are spanned by `a w ⊗ m = a ⊗ w m` for symmetric `w`. -/
theorem exists_tensorProduct :
    ∃ g : QuantumTorus R q detForm ⊗[R] M →ₗ[R] InducedModule ρ,
      (∀ a m, g (a ⊗ₜ m) = ofTorus q a • toInducedModule ρ m) ∧ Function.Surjective g ∧
        LinearMap.ker g = Submodule.span R
          {x | ∃ (a : QuantumTorus R q detForm) (w : QuantumTorus.symmetricSubalgebra q detForm)
            (m : M), x = (a * w) ⊗ₜ[R] m - a ⊗ₜ[R] ρ w m} :=
  FurtherNotions.NonsymmetricModule.exists_tensorProduct ρ

/-- **The nonsymmetric module is universal**: a map whose values are fixed by `s`, and which is
equivariant for the symmetric elements, extends to it in exactly one way. -/
theorem existsUnique_hom {N : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
    [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N} (hs : ∀ m, s q • η m = η m)
    (hw : ∀ w m, η (ρ w m) = ofTorus q w • η m) :
    ∃! f : InducedModule ρ →ₗ[CrossedProduct R q] N, ∀ m, f (toInducedModule ρ m) = η m :=
  let ⟨φ, hφ⟩ := FurtherNotions.NonsymmetricModule.exists_hom hs hw
  ⟨φ, hφ, fun _ hf => LinearMap.ext_on_range (span_range_toInducedModule ρ) fun m =>
    (hf m).trans (hφ m).symm⟩

variable (q) in
/-- **The regular module of the symmetric part has the nonsymmetric module `A_q`**, on which the
torus multiplies and the involution inverts the variables. -/
theorem exists_equiv_quantumTorus :
    ∃ f : InducedModule (Algebra.lmul R (QuantumTorus.symmetricSubalgebra q detForm)) ≃ₗ[R]
        QuantumTorus R q detForm,
      (∀ w, f (toInducedModule _ w) = w) ∧ (∀ a x, f (ofTorus q a • x) = a * f x) ∧
        ∀ x, f (s q • x) = QuantumTorus.sigma q detForm (f x) := by
  let A := QuantumTorus.symmetricSubalgebra q detForm
  obtain ⟨g, hg, hsurj, hker⟩ := exists_tensorProduct (Algebra.lmul R A)
  let μ : QuantumTorus R q detForm ⊗[R] A →ₗ[R] QuantumTorus R q detForm :=
    TensorProduct.lift ((LinearMap.mul R _).compl₂ A.val.toLinearMap)
  have hμ : ∀ a w, μ (a ⊗ₜ w) = a * w := fun _ _ => rfl
  have hle : LinearMap.ker g ≤ LinearMap.ker μ := by
    rw [hker, Submodule.span_le]
    rintro _ ⟨a, w, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hμ, hμ, sub_eq_zero, mul_assoc]
    rfl
  have h1 : ∀ y, g y = ofTorus q (μ y) • toInducedModule (Algebra.lmul R A) 1 := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, add_smul, ha, hb]
    | tmul a w =>
      rw [hg, hμ, map_mul, mul_smul, ofTorus_smul_toInducedModule]
      exact congrArg _ (congrArg _ (mul_one w).symm)
  let f := ((LinearMap.ker g).liftQ μ hle).comp (g.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hf : ∀ a, f (ofTorus q a • toInducedModule (Algebra.lmul R A) 1) = a := fun a => by
    rw [← hg]
    show (LinearMap.ker g).liftQ μ hle ((g.quotKerEquivOfSurjective hsurj).symm (g (a ⊗ₜ 1))) = a
    rw [show (g.quotKerEquivOfSurjective hsurj).symm (g (a ⊗ₜ 1)) =
      (LinearMap.ker g).mkQ (a ⊗ₜ 1) from (LinearEquiv.symm_apply_eq _).2 rfl]
    exact mul_one a
  have h2 : ∀ x, x = ofTorus q (f x) • toInducedModule (Algebra.lmul R A) 1 := fun x => by
    obtain ⟨y, rfl⟩ := hsurj x
    rw [h1, hf]
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y h => by rw [h2 x, h, ← h2], fun a => ⟨_, hf a⟩⟩,
    fun w => ?_, fun a x => ?_, fun x => ?_⟩
  · show f _ = _
    rw [← hf w, ofTorus_smul_toInducedModule]
    exact congrArg (fun w => f (toInducedModule _ w)) (mul_one w).symm
  · show f _ = a * f x
    rw [← hf (a * f x), map_mul, mul_smul, ← h2]
  · show f _ = QuantumTorus.sigma q detForm (f x)
    rw [← hf (QuantumTorus.sigma q detForm (f x))]
    conv_lhs => rw [h2 x]
    rw [← mul_smul, CrossedProductSanity.s_mul_ofTorus, mul_smul, s_smul_toInducedModule]

theorem symmetrizer_smul_of_s_smul [Algebra ℚ R] {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] {x : N} (hx : s q • x = x) : symmetrizer q • x = x := by
  have h : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_add, ← map_one (algebraMap ℚ R)]
    norm_num
  rw [symmetrizer, Algebra.smul_def, mul_smul, add_smul, one_smul, hx, smul_add, ← add_smul,
    ← map_add, h, map_one, one_smul]

variable [IsDomain R]

/-- Fractions act on the localisation as in the crossed product. -/
theorem toDifferenceAlgebra_smul_localizationMap {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]
    (a : CrossedProduct R q) (x : N) :
    toDifferenceAlgebra q a • localizationMap q N x = localizationMap q N (a • x) :=
  OreLocalization.smul_div_one

/-- The crossed product is mapped into its localisation as it is embedded in `D_q`. -/
theorem localizationMap_crossedProduct (a : CrossedProduct R q) :
    localizationMap q (CrossedProduct R q) a = toDifferenceAlgebra q a := rfl

/-- The localised module is the extension of scalars of the nonsymmetric module to `D_q`. -/
theorem existsUnique_localizedInducedModule {P : Type*} [AddCommGroup P]
    [Module (DifferenceAlgebra R q) P] (g : InducedModule ρ →+ P)
    (hg : ∀ (a : CrossedProduct R q) (x : InducedModule ρ),
      g (a • x) = toDifferenceAlgebra q a • g x) :
    ∃! h : LocalizedInducedModule ρ →ₗ[DifferenceAlgebra R q] P,
      ∀ x, h (localizationMap q (InducedModule ρ) x) = g x :=
  Checks.existsUnique_localizedInducedModule ρ g hg

/-- A class vanishes in the localisation exactly if a nonzero polynomial in `X` kills it. -/
theorem localizationMap_eq_zero_iff {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]
    (x : N) : localizationMap q N x = 0 ↔ ∃ f : R[T;T⁻¹], f ≠ 0 ∧ evalX q f • x = 0 := by
  show x /ₒ (1 : polynomialsInX q) = 0 ↔ _
  constructor
  · intro h
    rw [← OreLocalization.zero_oreDiv (1 : polynomialsInX q), OreLocalization.oreDiv_eq_iff] at h
    obtain ⟨u, v, h1, h2⟩ := h
    obtain ⟨f, hf, hu⟩ := (mem_polynomialsInX_iff q).1 u.2
    rw [smul_zero] at h1
    rw [OneMemClass.coe_one, mul_one, mul_one] at h2
    exact ⟨f, hf, by rw [hu, h2, ← h1]⟩
  · rintro ⟨f, hf, h⟩
    rw [← OreLocalization.zero_oreDiv (1 : polynomialsInX q), OreLocalization.oreDiv_eq_iff]
    exact ⟨⟨evalX q f, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩, evalX q f,
      by rw [smul_zero, h], rfl⟩

/-- A nonzero polynomial in `X` is inverted in the localisation. -/
theorem overPolynomial_smul_localizationMap {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]
    {f : R[T;T⁻¹]} (hf : f ≠ 0) (x : N) :
    overPolynomial q f hf • localizationMap q N (evalX q f • x) = localizationMap q N x := by
  rw [← toDifferenceAlgebra_smul_localizationMap, ← mul_smul,
    (toDifferenceAlgebra_evalX_mul_overPolynomial q f hf).1, one_smul]

/-- A module free over the polynomials in `X` embeds in its localisation. -/
theorem injective_localizationMap_of_isFreeOverX {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]
    (hN : IsFreeOverX q N) : Function.Injective (localizationMap q N) := by
  letI : Module (LaurentPolynomial R) N := Module.compHom N (evalX q).toRingHom
  haveI : Module.Free (LaurentPolynomial R) N := hN
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨f, hf, h⟩ := (localizationMap_eq_zero_iff x).1 hx
  exact (smul_eq_zero.1 (show f • x = 0 from h)).resolve_left hf

/-- The map into the localised module is compatible with the symmetric elements and lands in the
fixed part of `e`. -/
theorem localizationMap_toInducedModule_laws [Algebra ℚ R]
    (w : QuantumTorus.symmetricSubalgebra q detForm) (m : M) :
    toDifferenceAlgebra q (symmetrizer q) •
          localizationMap q (InducedModule ρ) (toInducedModule ρ m) =
        localizationMap q (InducedModule ρ) (toInducedModule ρ m) ∧
      toDifferenceAlgebra q (ofTorus q (w : QuantumTorus R q detForm)) •
          localizationMap q (InducedModule ρ) (toInducedModule ρ m) =
        localizationMap q (InducedModule ρ) (toInducedModule ρ (ρ w m)) := by
  constructor <;> simp only [toDifferenceAlgebra_smul_localizationMap]
  · rw [symmetrizer_smul_of_s_smul (s_smul_toInducedModule ρ m)]
  · rw [ofTorus_smul_toInducedModule]

end Relations

section Uniqueness

variable {R : Type*} [CommRing R] [Algebra ℚ R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)
  {N : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N}

theorem half_add_half : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by
  rw [← map_add, ← map_one (algebraMap ℚ R)]
  norm_num

/-- Whatever the coefficient ring, `A_q ⊗ M` maps to a nonsymmetric module of `M` with kernel and
cokernel killed by `q ^ 4 - 1`. -/
theorem exists_comparison_of_isNonsymmetricModule (hη : IsNonsymmetricModule ρ η) :
    ∃ φ : InducedModule ρ →ₗ[CrossedProduct R q] N, (∀ m, φ (toInducedModule ρ m) = η m) ∧
      (∀ z, φ z = 0 → ((q : R) ^ 4 - 1) • z = 0) ∧
        ∀ y, ((q : R) ^ 4 - 1) • y ∈ LinearMap.range φ :=
  exists_inducedModule_comparison ρ hη

/-- It does so in exactly one way. -/
theorem existsUnique_hom_of_isNonsymmetricModule (hη : IsNonsymmetricModule ρ η) :
    ∃! f : InducedModule ρ →ₗ[CrossedProduct R q] N, ∀ m, f (toInducedModule ρ m) = η m :=
  let ⟨φ, hφ, _⟩ := exists_comparison_of_isNonsymmetricModule ρ hη
  ⟨φ, hφ, fun _ hf => LinearMap.ext_on_range (span_range_toInducedModule ρ) fun m =>
    (hf m).trans (hφ m).symm⟩

/-- Wherever `q ^ 4 - 1` is invertible, over any coefficient ring over the rationals, a nonsymmetric
module receives `m ↦ 1 ⊗ m` by exactly one isomorphism of modules over the crossed product. -/
theorem existsUnique_equiv_of_isNonsymmetricModule (hq : IsUnit ((q : R) ^ 4 - 1))
    (hη : IsNonsymmetricModule ρ η) :
    ∃! f : InducedModule ρ ≃ₗ[CrossedProduct R q] N, ∀ m, f (toInducedModule ρ m) = η m := by
  obtain ⟨φ, hφ, hk, hc⟩ := exists_comparison_of_isNonsymmetricModule ρ hη
  refine ⟨LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun z hz =>
    hq.smul_eq_zero.1 (hk z hz), fun y => ?_⟩, hφ, fun g hg => LinearEquiv.toLinearMap_injective
      ((existsUnique_hom_of_isNonsymmetricModule ρ hη).unique hg hφ)⟩
  obtain ⟨u, hu⟩ := hq
  obtain ⟨z, hz⟩ := hc ((↑u⁻¹ : R) • y)
  exact ⟨z, by rw [hz, ← hu, smul_smul, Units.mul_inv, one_smul]⟩

/-- The symmetrizer carries a nonsymmetric module into the image of the module, whatever the
coefficient ring. -/
theorem symmetrizer_smul_mem_range_of_isNonsymmetricModule (hη : IsNonsymmetricModule ρ η)
    (x : N) : symmetrizer q • x ∈ LinearMap.range η :=
  (hη.2.1 _).2 ((symmetrizer_smul_eq_self_iff _).2 (by
    rw [← mul_smul, symmetrizer, mul_smul_comm, mul_add, mul_one,
      CrossedProductSanity.s_mul_s, add_comm]))

/-- An isomorphic copy of `A_q ⊗ M` is a nonsymmetric module of `M`, whatever `q`. -/
theorem isNonsymmetricModule_of_equiv (f : InducedModule ρ ≃ₗ[CrossedProduct R q] N)
    (hf : ∀ m, f (toInducedModule ρ m) = η m) : IsNonsymmetricModule ρ η := by
  obtain ⟨h1, h2, h3⟩ := isNonsymmetricModule_inducedModule ρ
  refine ⟨fun a b h => h1 (f.injective ((hf a).trans (h.trans (hf b).symm))), fun x => ⟨?_, ?_⟩,
    fun w m => by rw [← hf, ← hf, h3, map_smul]⟩
  · rintro ⟨m, rfl⟩
    rw [← hf, ← map_smul, (h2 _).1 ⟨m, rfl⟩]
  · intro hx
    obtain ⟨m, hm⟩ := (h2 (f.symm x)).2 (by rw [← map_smul, hx])
    exact ⟨m, by rw [← hf, hm, f.apply_symm_apply]⟩

/-- Where `q ^ 4 - 1` is invertible the nonsymmetric modules are exactly the isomorphic copies
of `A_q ⊗ M`. -/
theorem isNonsymmetricModule_iff_of_isUnit (hq : IsUnit ((q : R) ^ 4 - 1)) (η : M →ₗ[R] N) :
    IsNonsymmetricModule ρ η ↔ ∃ f : InducedModule ρ ≃ₗ[CrossedProduct R q] N,
      ∀ m, f (toInducedModule ρ m) = η m :=
  ⟨fun h => (existsUnique_equiv_of_isNonsymmetricModule ρ hq h).exists,
    fun ⟨f, hf⟩ => isNonsymmetricModule_of_equiv ρ f hf⟩

/-- Where `q ^ 4 - 1` is no zero divisor, two nonsymmetric modules of `M` that are free over the
Laurent polynomials in `X` are isomorphic by exactly one isomorphism compatible with `M`. -/
theorem existsUnique_equiv_of_isFreeOverX (hq : (q : R) ^ 4 - 1 ∈ nonZeroDivisors R)
    (hη : IsNonsymmetricModule ρ η) (hN : IsFreeOverX q N) {N' : Type*} [AddCommGroup N']
    [Module (CrossedProduct R q) N'] [Module R N'] [IsScalarTower R (CrossedProduct R q) N']
    {η' : M →ₗ[R] N'} (hη' : IsNonsymmetricModule ρ η') (hN' : IsFreeOverX q N') :
    ∃! e : N ≃ₗ[CrossedProduct R q] N', ∀ m, e (η m) = η' m :=
  FurtherNotions.NonsymmetricModule.existsUnique_linearEquiv_of_isFreeOverX hq hη hN hη' hN'

/-- A map determines the action of the symmetric part of which it is a nonsymmetric module. -/
theorem action_eq_of_isNonsymmetricModule
    {ρ' : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M}
    (h : IsNonsymmetricModule ρ η) (h' : IsNonsymmetricModule ρ' η) : ρ = ρ' :=
  AlgHom.ext fun w => LinearMap.ext fun m => h.1 (by rw [h.2.2, h'.2.2])

variable (q N) in
/-- Every module over the crossed product is a nonsymmetric module of its symmetric part, with the
symmetric elements acting by restriction. -/
theorem exists_isNonsymmetricModule_symmetricPart :
    ∃ (P : Submodule R N) (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R P),
      (∀ x, x ∈ P ↔ symmetrizer q • x = x) ∧ IsNonsymmetricModule ρ P.subtype := by
  have : SMulCommClass R (CrossedProduct R q) N := IsScalarTower.to_smulCommClass
  let P : Submodule R N :=
    { carrier := {x | symmetrizer q • x = x}
      add_mem' := fun {a b} (ha : symmetrizer q • a = a) (hb : symmetrizer q • b = b) => by
        show symmetrizer q • (a + b) = a + b
        rw [smul_add, ha, hb]
      zero_mem' := smul_zero _
      smul_mem' := fun r x (hx : symmetrizer q • x = x) => by
        show symmetrizer q • r • x = r • x
        rw [← smul_comm, hx] }
  have hP : ∀ (w : QuantumTorus.symmetricSubalgebra q detForm) (x : N), x ∈ P →
      ofTorus q (w : QuantumTorus R q detForm) • x ∈ P := fun w x hx => by
    have hs : s q • x = x := (symmetrizer_smul_eq_self_iff x).1 hx
    refine (symmetrizer_smul_eq_self_iff _).2 ?_
    have hw : QuantumTorus.sigma q detForm (w : QuantumTorus R q detForm) = w := w.2
    rw [← mul_smul, CrossedProductSanity.s_mul_ofTorus, hw, mul_smul, hs]
  let act : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R P :=
    { toFun := fun w =>
        { toFun := fun x => ⟨ofTorus q (w : QuantumTorus R q detForm) • x.1, hP w _ x.2⟩
          map_add' := fun a b => Subtype.ext (smul_add _ _ _)
          map_smul' := fun r a => Subtype.ext (smul_comm _ _ _) }
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp [mul_smul])
      map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp [add_smul])
      commutes' := fun r => LinearMap.ext fun x => Subtype.ext (by
        show ofTorus q (algebraMap R (QuantumTorus R q detForm) r) • x.1 = r • x.1
        rw [AlgHom.commutes, algebraMap_smul]) }
  refine ⟨P, act, fun x => Iff.rfl, Subtype.val_injective,
    fun x => ⟨?_, fun h => ⟨⟨x, h⟩, rfl⟩⟩, fun w m => rfl⟩
  rintro ⟨y, rfl⟩
  exact y.2

end Uniqueness

section Complex

variable {A : ℂˣ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ M)

theorem spherePart_one : spherePart A 1 = 1 := by
  refine Subtype.ext ?_
  show (((1 / 2 : ℂ) • QuantumTorus.symmetrization A detForm _ :
    QuantumTorus.symmetricSubalgebra A detForm) : QuantumTorus ℂ A detForm) = _
  rw [Subalgebra.coe_smul, QuantumTorus.coe_symmetrization, SkewMonoidAlgebra.one_def]
  simp only [SkewMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide), add_zero,
    map_one, OneMemClass.coe_one]
  module

theorem spherePart_mul_s (b : CrossedProduct ℂ A) : spherePart A (b * s A) = spherePart A b := by
  have h : b * s A * symmetrizer A = b * symmetrizer A := by rw [mul_assoc, s_mul_half]
  have e : ∀ c, ofTorus A (spherePart A c : QuantumTorus ℂ A detForm) * symmetrizer A =
      symmetrizer A * (c * symmetrizer A) := fun c => by rw [← mul_assoc, half_mul_mul_half]
  rw [← spherePart_ofTorus_mul_half A (spherePart A (b * s A)), e, h, ← e,
    spherePart_ofTorus_mul_half]

theorem spherePart_mul_ofTorus (b : CrossedProduct ℂ A)
    (w : QuantumTorus.symmetricSubalgebra A detForm) :
    spherePart A (b * ofTorus A w) = spherePart A b * w := by
  have h : ofTorus A (spherePart A (b * ofTorus A w) : QuantumTorus ℂ A detForm) * symmetrizer A =
      ofTorus A ((spherePart A b * w : QuantumTorus.symmetricSubalgebra A detForm) :
        QuantumTorus ℂ A detForm) * symmetrizer A :=
    calc ofTorus A (spherePart A (b * ofTorus A w) : QuantumTorus ℂ A detForm) * symmetrizer A
        = symmetrizer A * (b * ofTorus A w) * symmetrizer A := (half_mul_mul_half A _).symm
      _ = symmetrizer A * b * (ofTorus A w * symmetrizer A) := by simp only [mul_assoc]
      _ = symmetrizer A * b * symmetrizer A * ofTorus A w := by
          rw [← half_comm, ← mul_assoc]
      _ = ofTorus A (spherePart A b : QuantumTorus ℂ A detForm) *
            (symmetrizer A * ofTorus A w) := by rw [half_mul_mul_half, mul_assoc]
      _ = _ := by rw [half_comm, Subalgebra.coe_mul, map_mul, mul_assoc]
  rw [← spherePart_ofTorus_mul_half A (spherePart A (b * ofTorus A w)), h,
    spherePart_ofTorus_mul_half]

/-- The module is a retract of its nonsymmetric module. -/
theorem exists_retraction :
    ∃ g : InducedModule ρ →+ M, (∀ m, g (toInducedModule ρ m) = m) ∧
      ∀ x, toInducedModule ρ (g x) = symmetrizer A • x := by
  let g₀ : CrossedProduct ℂ A ⊗[ℂ] M →ₗ[ℂ] M :=
    TensorProduct.lift (ρ.toLinearMap.comp (spherePart A))
  have hg₀ : ∀ b m, g₀ (b ⊗ₜ m) = ρ (spherePart A b) m := fun _ _ => rfl
  have hker : ∀ x ∈ inducedRelations ρ, ∀ c : CrossedProduct ℂ A, g₀ (c • x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro c
      rcases hy with ⟨b, w, m, rfl⟩ | ⟨b, m, rfl⟩
      · rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hg₀, hg₀,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, spherePart_mul_ofTorus, map_mul]
        exact sub_self _
      · rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hg₀, hg₀,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, spherePart_mul_s, sub_self]
    | zero => intro c; rw [smul_zero, map_zero]
    | add y z _ _ hy hz => intro c; rw [smul_add, map_add, hy c, hz c, add_zero]
    | smul a y _ hy => intro c; rw [← mul_smul]; exact hy _
  let g : InducedModule ρ →+ M := QuotientAddGroup.lift (inducedRelations ρ).toAddSubgroup
    g₀.toAddMonoidHom fun x hx => show g₀ x = 0 by simpa using hker x hx 1
  have hg : ∀ y, g ((inducedRelations ρ).mkQ y) = g₀ y := fun _ => rfl
  refine ⟨g, fun m => ?_, fun x => ?_⟩
  · rw [toInducedModule_apply, hg, hg₀, spherePart_one, map_one]
    rfl
  · obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective x
    rw [hg]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      rw [hg₀, ← ofTorus_smul_toInducedModule, ← smul_toInducedModule, ← mul_smul,
        ← symmetrizer_smul_of_s_smul (s_smul_toInducedModule ρ m), ← mul_smul, ← mul_smul,
        half_mul_mul_half]
    | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]

/-- The module is the symmetric part of its nonsymmetric module, roots of unity included. -/
theorem isNonsymmetricModule_toInducedModule :
    IsNonsymmetricModule ρ (toInducedModule ρ) :=
  isNonsymmetricModule_inducedModule ρ

/-- The nonsymmetric module of the regular module has nonzero classes. -/
theorem toInducedModule_lmul_one_ne_zero :
    toInducedModule (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm)) 1 ≠ 0 := by
  intro h
  obtain ⟨g, hg, -⟩ :=
    exists_retraction (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm))
  have h1 := congrArg g h
  rw [hg, map_zero] at h1
  exact one_ne_zero h1

theorem sigma_torusX (f : LaurentPolynomial ℂ) :
    QuantumTorus.sigma A detForm (torusX A f) = torusX A (invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | C_mul_T n a =>
    simp only [← LaurentPolynomial.smul_eq_C_mul, map_smul, torusX_T, invert_T,
      QuantumTorus.sigma_e]
    congr 2

/-- The localised nonsymmetric module of the regular module keeps the class of `1`: no nonzero
polynomial in `X` kills it. -/
theorem localizationMap_toInducedModule_lmul_one_ne_zero :
    localizationMap A _
      (toInducedModule (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm)) 1) ≠ 0 := by
  intro h
  obtain ⟨f, hf, h⟩ := (localizationMap_eq_zero_iff _).1 h
  have hk : invert f * f ≠ 0 :=
    mul_ne_zero (fun hi => hf (invert.injective (hi.trans (map_zero _).symm))) hf
  have hmem : torusX A (invert f * f) ∈ QuantumTorus.symmetricSubalgebra A detForm := by
    show QuantumTorus.sigma A detForm _ = _
    rw [sigma_torusX, map_mul, involutive_invert f, mul_comm]
    rfl
  have h2 : ofTorus A (torusX A (invert f * f)) •
      toInducedModule (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm)) 1 = 0 := by
    rw [← evalX_eq, map_mul, mul_smul, h, smul_zero]
  rw [ofTorus_smul_toInducedModule _ ⟨_, hmem⟩] at h2
  obtain ⟨g, hg, -⟩ :=
    exists_retraction (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm))
  have h3 := congrArg g h2
  rw [hg, map_zero] at h3
  have h4 := congrArg Subtype.val h3
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one, ZeroMemClass.coe_zero] at h4
  exact hk (injective_torusX A (h4.trans (map_zero (torusX A)).symm))

/-- The zero map is no nonsymmetric module of a nonzero module. -/
theorem not_isNonsymmetricModule_zero [Nontrivial M] {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct ℂ A) N] [Module ℂ N] [IsScalarTower ℂ (CrossedProduct ℂ A) N] :
    ¬ IsNonsymmetricModule ρ (0 : M →ₗ[ℂ] N) := fun h => by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (h.1 (by simp))

/-- Inside the regular module of the crossed product the symmetric part is too small: `e X` is
fixed by `e` and is not `w e` for a symmetric `w`, so no nonsymmetric module arises. -/
theorem not_isNonsymmetricModule_into_regular :
    ¬ IsNonsymmetricModule (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm))
      ((LinearMap.mulRight ℂ (symmetrizer A)).comp
        ((ofTorus A).toLinearMap.comp
          (QuantumTorus.symmetricSubalgebra A detForm).val.toLinearMap)) := by
  intro h
  obtain ⟨w, hw⟩ := (h.2.1 (symmetrizer A * X A)).2 (by
    rw [smul_eq_mul, ← mul_assoc, half_mul_half])
  have hw' : ofTorus A (w : QuantumTorus ℂ A detForm) * symmetrizer A = symmetrizer A * X A := hw
  have key : symmetrizer A * X A * s A = symmetrizer A * X A := by
    rw [← hw', mul_assoc]
    congr 1
    rw [symmetrizer_eq, smul_mul_assoc, add_mul, one_mul, s_mul_s, add_comm]
  have h1 := congrArg (fun c : CrossedProduct ℂ A => c.coeff 1) key
  rw [symmetrizer_eq, smul_mul_assoc, add_mul, one_mul, X, s_mul_ofTorus, QuantumTorus.sigma_e,
    smul_mul_assoc, add_mul, mul_assoc _ (s A) (s A), s_mul_s, mul_one] at h1
  simp only [s, ofTorus_apply, SkewMonoidAlgebra.single_mul_single, one_smul, one_mul, mul_one,
    SkewMonoidAlgebra.coeff_smul, SkewMonoidAlgebra.coeff_add, SkewMonoidAlgebra.coeff_single,
    Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 by decide),
    zero_add, add_zero] at h1
  have h2 := congrArg (fun z : QuantumTorus ℂ A detForm => (2 : ℂ) • z) h1
  simp only [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  exact absurd (QuantumTorus.linearIndependent_e.injective h2) (by decide)

end Complex

section Coefficients

variable {R : Type*} [CommRing R] {q : Rˣ} {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
  {N N' : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] [AddCommGroup N'] [Module (CrossedProduct S q') N']
  [Module S N'] [Module R N'] [IsScalarTower S (CrossedProduct S q') N'] [IsScalarTower R S N']

/-- A change of coefficients commutes with every monomial of the quantum torus, as the scalars
`q ^ n` of the commutation relations go to `q' ^ n`. -/
theorem isCoefficientExtension_ofTorus_e {ψ : N →ₗ[R] N'} (h : IsCoefficientExtension (q := q) q' ψ)
    (a : ℤ × ℤ) (x : N) :
    ψ (ofTorus q (QuantumTorus.e q detForm a) • x) =
      ofTorus q' (QuantumTorus.e q' detForm a) • ψ x := by
  let P : ℤ × ℤ → Prop := fun a => ∀ x, ψ (ofTorus q (QuantumTorus.e q detForm a) • x) =
      ofTorus q' (QuantumTorus.e q' detForm a) • ψ x
  have hz : ∀ n : ℤ, algebraMap R S ((q ^ n : Rˣ) : R) = ((q' ^ n : Sˣ) : S) := fun n => by
    have : Units.map (algebraMap R S : R →* S) q = q' := Units.ext h.2.2.2.2
    rw [← this, ← map_zpow]
    rfl
  have hadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb x => by
    have e := ha (ofTorus q (QuantumTorus.e q detForm b) • x)
    rw [hb, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, QuantumTorus.e_mul_e,
      QuantumTorus.e_mul_e, map_smul (ofTorus q), map_smul (ofTorus q'), smul_assoc, smul_assoc,
      map_smul ψ, ← algebraMap_smul S, hz] at e
    have e' := congrArg (fun z => ((q' ^ (-detForm a b) : Sˣ) : S) • z) e
    simpa [smul_smul, ← Units.val_mul, ← zpow_add] using e'
  have h0 : P 0 := fun x => by simp [QuantumTorus.e_zero]
  have hneg : ∀ a, P a → P (-a) := fun a ha x => by
    have hd : detForm a a = 0 := by simp [detForm, mul_comm]
    have e1 : ofTorus q (QuantumTorus.e q detForm a) * ofTorus q (QuantumTorus.e q detForm (-a)) =
        1 := by
      simp [← map_mul, QuantumTorus.e_mul_e, QuantumTorus.e_zero, hd]
    have e2 : ofTorus q' (QuantumTorus.e q' detForm (-a)) *
        ofTorus q' (QuantumTorus.e q' detForm a) = 1 := by
      simp [← map_mul, QuantumTorus.e_mul_e, QuantumTorus.e_zero, hd]
    have e := ha (ofTorus q (QuantumTorus.e q detForm (-a)) • x)
    rw [← mul_smul, e1, one_smul] at e
    rw [e, ← mul_smul, e2, one_smul]
  let H : AddSubgroup (ℤ × ℤ) :=
    { carrier := {a | P a}
      add_mem' := fun ha hb => hadd _ _ ha hb
      zero_mem' := h0
      neg_mem' := fun ha => hneg _ ha }
  have hX : ((1, 0) : ℤ × ℤ) ∈ H := h.2.1
  have hY : ((0, 1) : ℤ × ℤ) ∈ H := h.2.2.1
  have ha : a ∈ H := by
    have := add_mem (zsmul_mem hX a.1) (zsmul_mem hY a.2)
    simpa using this
  exact ha x

end Coefficients

section Regular

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The monomials `e (n, k)` and `e (n, k) s` as a basis of the crossed product. -/
def monomialBasis :
    Module.Basis ((_ : Multiplicative (ZMod 2)) × (ℤ × ℤ)) R (CrossedProduct R q) :=
  (Finsupp.basis fun _ : Multiplicative (ZMod 2) => QuantumTorus.basis q detForm).map
    (SkewMonoidAlgebra.coeffLinearEquiv :
      CrossedProduct R q ≃ₗ[R] Multiplicative (ZMod 2) →₀ QuantumTorus R q detForm).symm

theorem monomialBasis_apply (g : Multiplicative (ZMod 2)) (a : ℤ × ℤ) :
    monomialBasis q ⟨g, a⟩ = SkewMonoidAlgebra.single g (QuantumTorus.e q detForm a) := by
  rw [monomialBasis, Module.Basis.map_apply, Finsupp.coe_basis]
  simp only [QuantumTorus.basis_apply]
  rfl

theorem evalX_T_mul_single (n : ℤ) (g : Multiplicative (ZMod 2)) (a : ℤ × ℤ) :
    evalX q (T n : R[T;T⁻¹]) * SkewMonoidAlgebra.single g (QuantumTorus.e q detForm a) =
      ((q ^ (n * a.2) : Rˣ) : R) • monomialBasis q ⟨g, (n + a.1, a.2)⟩ := by
  obtain ⟨a₁, a₂⟩ := a
  have hd : detForm ((n, 0) : ℤ × ℤ) (a₁, a₂) = n * a₂ := by simp [detForm]
  rw [evalX_T, ofTorus_apply, SkewMonoidAlgebra.single_mul_single, one_smul, one_mul,
    QuantumTorus.e_mul_e, monomialBasis_apply, ← SkewMonoidAlgebra.smul_single, hd]
  simp [Prod.mk_add_mk]

/-- The image of a lattice vector under an element of the group of order two. -/
def act (g : Multiplicative (ZMod 2)) (a : ℤ × ℤ) : ℤ × ℤ :=
  if g = 1 then a else -a

theorem single_e_mul_single_e (g h : Multiplicative (ZMod 2)) (b a : ℤ × ℤ) :
    SkewMonoidAlgebra.single g (QuantumTorus.e q detForm b) *
        SkewMonoidAlgebra.single h (QuantumTorus.e q detForm a) =
      ((q ^ detForm b (act g a) : Rˣ) : R) •
        SkewMonoidAlgebra.single (g * h) (QuantumTorus.e q detForm (b + act g a)) := by
  rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.smul_single]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) g.toAdd with hg | hg
  · rw [show g = 1 from hg, one_smul, QuantumTorus.e_mul_e, act, if_pos rfl]
  · rw [show g = Multiplicative.ofAdd 1 from hg, act,
      if_neg (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide),
      show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm a =
        QuantumTorus.sigma q detForm (QuantumTorus.e q detForm a) from rfl,
      QuantumTorus.sigma_e, QuantumTorus.e_mul_e]

/-- The crossed product is free over the Laurent polynomials in `X`. -/
theorem isFreeOverX_self : IsFreeOverX q (CrossedProduct R q) := by
  letI : Module (LaurentPolynomial R) (CrossedProduct R q) :=
    Module.compHom (CrossedProduct R q) (evalX q).toRingHom
  haveI : IsScalarTower R (LaurentPolynomial R) (CrossedProduct R q) :=
    ⟨fun r f x => by
      show evalX q (r • f) * x = r • (evalX q f * x)
      rw [map_smul, smul_mul_assoc]⟩
  let ι := Multiplicative (ZMod 2) × ℤ
  let Φ : (ι →₀ LaurentPolynomial R) →ₗ[LaurentPolynomial R] CrossedProduct R q :=
    Finsupp.linearCombination _ fun i : ι =>
      SkewMonoidAlgebra.single i.1 (QuantumTorus.e q detForm (0, i.2))
  let eq₁ : ((_ : ι) × ℤ) ≃ ((_ : Multiplicative (ZMod 2)) × (ℤ × ℤ)) :=
    { toFun := fun x => ⟨x.1.1, (x.2, x.1.2)⟩
      invFun := fun y => ⟨(y.1, y.2.2), y.2.1⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  let bs := Finsupp.basis fun _ : ι => AddMonoidAlgebra.basis ℤ R
  let bt := ((monomialBasis q).reindex eq₁.symm).unitsSMul fun x => q ^ (x.2 * x.1.2)
  have h : Φ.restrictScalars R = (bs.equiv bt (Equiv.refl _)).toLinearMap := bs.ext fun x => by
    obtain ⟨⟨g, k⟩, n⟩ := x
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Units.smul_def]
    show Φ (bs ⟨(g, k), n⟩) = _
    simp only [bs, Finsupp.coe_basis, AddMonoidAlgebra.basis_apply, Φ,
      Finsupp.linearCombination_single]
    show evalX q (T n : R[T;T⁻¹]) * SkewMonoidAlgebra.single g _ = _
    rw [evalX_T_mul_single]
    simp [eq₁]
  have hbij : Function.Bijective Φ := by
    rw [← LinearMap.coe_restrictScalars R Φ, h]
    exact LinearEquiv.bijective _
  exact Module.Free.of_equiv (LinearEquiv.ofBijective Φ hbij)

/-- The character of the commutative torus at `q = 1` that sends every monomial to `1`. -/
def torusCharacter : QuantumTorus ℂ (1 : ℂˣ) detForm →ₐ[ℂ] ℂ :=
  QuantumTorus.lift (fun _ => (1 : ℂ)) (fun a b => by simp) rfl

theorem torusCharacter_e (a : ℤ × ℤ) : torusCharacter (QuantumTorus.e _ detForm a) = 1 :=
  QuantumTorus.lift_e _ _ _ _

theorem torusCharacter_smul (x : Multiplicative (ZMod 2)) (z : QuantumTorus ℂ (1 : ℂˣ) detForm) :
    torusCharacter (x • z) = torusCharacter z := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x.toAdd with hx | hx
  · rw [show x = 1 from hx, one_smul]
  · rw [show x = Multiplicative.ofAdd 1 from hx]
    have h : torusCharacter.toLinearMap.comp (QuantumTorus.sigma (1 : ℂˣ) detForm).toLinearMap =
        torusCharacter.toLinearMap := QuantumTorus.linearMap_ext fun a => by
      simp [QuantumTorus.sigma_e, torusCharacter_e]
    exact LinearMap.congr_fun h z

/-- The character of the crossed product at `q = 1` that sends `X`, `Y` and `s` to `1`. -/
def trivialCharacter : CrossedProduct ℂ 1 →ₐ[ℂ] ℂ :=
  SkewMonoidAlgebra.liftNCAlgHom torusCharacter 1 (by
    intro y x
    simp [torusCharacter_smul])

theorem trivialCharacter_X : trivialCharacter (X (1 : ℂˣ)) = 1 := by
  rw [X, trivialCharacter]
  simp [ofTorus_apply, SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom,
    torusCharacter_e]

/-- A character that sends `X` to `1` is not free over the Laurent polynomials in `X`, as `X - 1`
kills it; `trivialCharacter` is one. -/
theorem not_isFreeOverX_of_character (f : CrossedProduct ℂ 1 →ₐ[ℂ] ℂ) (hf : f (X 1) = 1) :
    letI : Module (CrossedProduct ℂ 1) ℂ := Module.compHom ℂ f.toRingHom
    ¬ IsFreeOverX (1 : ℂˣ) ℂ := by
  letI : Module (CrossedProduct ℂ 1) ℂ := Module.compHom ℂ f.toRingHom
  intro hfree
  letI : Module (LaurentPolynomial ℂ) ℂ := Module.compHom ℂ (evalX (1 : ℂˣ)).toRingHom
  haveI : Module.Free (LaurentPolynomial ℂ) ℂ := hfree
  have h : ((T 1 - 1 : LaurentPolynomial ℂ) • (1 : ℂ)) = 0 := by
    show f (evalX 1 (T 1 - 1)) * 1 = 0
    rw [mul_one, map_sub, map_sub, map_one, map_one, evalX_T]
    exact sub_eq_zero.2 hf
  rcases smul_eq_zero.1 h with h | h
  · have h1 : (T 1 : LaurentPolynomial ℂ) = T 0 := by rw [T_zero]; exact sub_eq_zero.1 h
    exact absurd (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℂ)) h1) (by norm_num)
  · exact one_ne_zero h

/-- A module in which the nonzero polynomials in `X` act injectively need not be free over them:
the algebra of `q`-difference operators is such a module over the crossed product. -/
theorem not_isFreeOverX_differenceAlgebra (A : ℂˣ) :
    (∀ f : ℂ[T;T⁻¹], f ≠ 0 → ∀ x : DifferenceAlgebra ℂ A, evalX A f • x = 0 → x = 0) ∧
      ¬ IsFreeOverX A (DifferenceAlgebra ℂ A) := by
  have hsmul : ∀ (a : CrossedProduct ℂ A) (x : DifferenceAlgebra ℂ A),
      a • x = toDifferenceAlgebra A a * x := fun a x =>
    ((smul_eq_mul _ _).symm.trans (OreLocalization.oreDiv_one_smul a x)).symm
  have hinv : ∀ (f : ℂ[T;T⁻¹]) (hf : f ≠ 0) (x : DifferenceAlgebra ℂ A),
      overPolynomial A f hf * (evalX A f • x) = x ∧
        evalX A f • (overPolynomial A f hf * x) = x := fun f hf x => by
    obtain ⟨h1, h2⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial A f hf
    rw [hsmul, hsmul, ← mul_assoc, h1, ← mul_assoc, h2, one_mul]
    exact ⟨rfl, rfl⟩
  refine ⟨fun f hf x h => by rw [← (hinv f hf x).1, h, mul_zero], fun hfree => ?_⟩
  let _ : Module ℂ[T;T⁻¹] (DifferenceAlgebra ℂ A) :=
    Module.compHom _ (evalX A).toRingHom
  have : Module.Free ℂ[T;T⁻¹] (DifferenceAlgebra ℂ A) := hfree
  have hne : (1 : DifferenceAlgebra ℂ A) ≠ 0 := fun h => by
    have h1 : (1 : CrossedProduct ℂ A) = 0 := injective_toDifferenceAlgebra A (by
      rw [map_one, map_zero, h])
    exact (evalX_ne_zero A (one_ne_zero (α := ℂ[T;T⁻¹]))) (by rw [map_one, h1])
  have : Nontrivial (DifferenceAlgebra ℂ A) := ⟨⟨1, 0, hne⟩⟩
  let b := Module.Free.chooseBasis ℂ[T;T⁻¹] (DifferenceAlgebra ℂ A)
  obtain ⟨i⟩ := b.index_nonempty
  have hT : (T 1 - 1 : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
    have h1 : (T 1 : ℂ[T;T⁻¹]) = T 0 := by rw [T_zero]; exact sub_eq_zero.1 h
    exact absurd (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℂ)) h1) (by norm_num)
  have h := congrArg (fun x => b.repr x i)
    (show (T 1 - 1 : ℂ[T;T⁻¹]) • (overPolynomial A _ hT * b i) = b i from (hinv _ hT _).2)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same] at h
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)) h
  simp at h1

/-- A direct summand of a free module need not be free: over the coefficients `ℚ × ℚ` the left ideal
of the crossed product generated by the idempotent `(1, 0)` is killed by `(0, 1)`. -/
theorem not_isFreeOverX_span_idempotent :
    ¬ IsFreeOverX (1 : (ℚ × ℚ)ˣ) (Submodule.span (CrossedProduct (ℚ × ℚ) 1)
      {algebraMap (ℚ × ℚ) (CrossedProduct (ℚ × ℚ) 1) (1, 0)}) := by
  intro hfree
  set N := Submodule.span (CrossedProduct (ℚ × ℚ) 1)
    {algebraMap (ℚ × ℚ) (CrossedProduct (ℚ × ℚ) 1) (1, 0)}
  let _ : Module (ℚ × ℚ)[T;T⁻¹] N := Module.compHom N (evalX (1 : (ℚ × ℚ)ˣ)).toRingHom
  have : Module.Free (ℚ × ℚ)[T;T⁻¹] N := hfree
  have he : algebraMap (ℚ × ℚ) (CrossedProduct (ℚ × ℚ) 1) (1, 0) ≠ 0 := fun h => by
    have h1 := congrArg (fun x => (monomialBasis 1).repr (x * monomialBasis 1 ⟨1, 0⟩) ⟨1, 0⟩) h
    simp only [← Algebra.smul_def, map_smul, zero_mul, map_zero, Module.Basis.repr_self,
      Finsupp.smul_single, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
    simp at h1
  have : Nontrivial N :=
    ⟨⟨_, Submodule.mem_span_singleton_self _⟩, 0, fun h => he (congrArg Subtype.val h)⟩
  have h0 : (C (0, 1) : (ℚ × ℚ)[T;T⁻¹]) = 0 := eq_of_smul_eq_smul fun x : N => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val (zero_smul _ x)).symm)
    show evalX 1 (algebraMap _ _ (0, 1)) * (x : CrossedProduct (ℚ × ℚ) 1) = 0
    rw [AlgHom.commutes, ← ha, smul_eq_mul, ← Algebra.commutes, ← mul_assoc, ← map_mul,
      Prod.mk_mul_mk, zero_mul, mul_zero, Prod.mk_zero_zero, map_zero, zero_mul]
  simpa using congrArg (eval₂ (RingHom.id (ℚ × ℚ)) 1) h0

/-- A scaling of the monomials. -/
def scale (c : Multiplicative (ZMod 2) → ℤ × ℤ → Rˣ) :
    CrossedProduct R q →ₗ[R] CrossedProduct R q :=
  ((monomialBasis q).equiv ((monomialBasis q).unitsSMul fun i => c i.1 i.2)
    (Equiv.refl _)).toLinearMap

theorem scale_single (c : Multiplicative (ZMod 2) → ℤ × ℤ → Rˣ) (g : Multiplicative (ZMod 2))
    (a : ℤ × ℤ) : scale q c (SkewMonoidAlgebra.single g (QuantumTorus.e q detForm a)) =
      (c g a : R) • SkewMonoidAlgebra.single g (QuantumTorus.e q detForm a) := by
  rw [← monomialBasis_apply, scale, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
    Equiv.refl_apply, Module.Basis.unitsSMul_apply, Units.smul_def]

/-- A scaling invariant under left multiplication by a monomial commutes with it. -/
theorem scale_mul (c : Multiplicative (ZMod 2) → ℤ × ℤ → Rˣ) (g : Multiplicative (ZMod 2))
    (b : ℤ × ℤ) (hc : ∀ h a, c (g * h) (b + act g a) = c h a) (x : CrossedProduct R q) :
    scale q c (SkewMonoidAlgebra.single g (QuantumTorus.e q detForm b) * x) =
      SkewMonoidAlgebra.single g (QuantumTorus.e q detForm b) * scale q c x := by
  have hx : x ∈ Submodule.span R (Set.range (monomialBasis q)) := by
    rw [Module.Basis.span_eq]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨h, a⟩, rfl⟩ := hy
    rw [monomialBasis_apply, single_e_mul_single_e, map_smul, scale_single, scale_single, hc,
      mul_smul_comm, single_e_mul_single_e, smul_comm]
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add y z _ _ hy hw => rw [mul_add, map_add, hy, hw, map_add, mul_add]
  | smul r y _ hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]

theorem isBaseChange_scale (c : Multiplicative (ZMod 2) → ℤ × ℤ → Rˣ) :
    IsBaseChange R (scale q c) :=
  IsBaseChange.ofEquiv _

/-- A base change of the regular module that commutes with `X` and `Y` need not commute with
`s`. -/
theorem exists_not_isCoefficientExtension_s :
    ∃ ψ : CrossedProduct ℂ (1 : ℂˣ) →ₗ[ℂ] CrossedProduct ℂ (1 : ℂˣ),
      IsBaseChange ℂ ψ ∧ (∀ x, ψ (X 1 * x) = X 1 * ψ x) ∧ (∀ x, ψ (Y 1 * x) = Y 1 * ψ x) ∧
        ¬ IsCoefficientExtension (q := (1 : ℂˣ)) (1 : ℂˣ) ψ := by
  refine ⟨scale 1 fun g _ => if g = 1 then 1 else Units.mk0 2 two_ne_zero,
    isBaseChange_scale _ _, scale_mul _ _ 1 (1, 0) (fun h a => by rw [one_mul]),
    scale_mul _ _ 1 (0, 1) (fun h a => by rw [one_mul]), fun h => ?_⟩
  have h1 := h.2.2.2.1 (SkewMonoidAlgebra.single 1 (QuantumTorus.e (1 : ℂˣ) detForm 0))
  rw [s, ← QuantumTorus.e_zero (q := (1 : ℂˣ)) (ω := detForm), smul_eq_mul, smul_eq_mul,
    scale_single, if_pos rfl, Units.val_one, one_smul, single_e_mul_single_e, map_smul,
    scale_single, mul_one, if_neg (by decide), smul_smul, ← monomialBasis_apply] at h1
  have h2 := congrArg (fun x => (monomialBasis (1 : ℂˣ)).repr x
    ⟨Multiplicative.ofAdd 1, 0 + act (Multiplicative.ofAdd 1) 0⟩) h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same] at h2
  simp at h2

/-- A base change of the regular module that commutes with `X` and `s` need not commute with
`Y`. -/
theorem exists_not_isCoefficientExtension_Y :
    ∃ ψ : CrossedProduct ℂ (1 : ℂˣ) →ₗ[ℂ] CrossedProduct ℂ (1 : ℂˣ),
      IsBaseChange ℂ ψ ∧ (∀ x, ψ (X 1 * x) = X 1 * ψ x) ∧ (∀ x, ψ (s 1 * x) = s 1 * ψ x) ∧
        ¬ IsCoefficientExtension (q := (1 : ℂˣ)) (1 : ℂˣ) ψ := by
  refine ⟨scale 1 fun _ a => if a.2 = 0 then 1 else Units.mk0 2 two_ne_zero,
    isBaseChange_scale _ _, scale_mul _ _ 1 (1, 0) (fun h a => by simp [act]),
    ?_, fun h => ?_⟩
  · intro x
    rw [s, ← QuantumTorus.e_zero (q := (1 : ℂˣ)) (ω := detForm)]
    exact scale_mul _ _ _ 0 (fun h a => by simp [act]) x
  have h1 := h.2.2.1 (SkewMonoidAlgebra.single 1 (QuantumTorus.e (1 : ℂˣ) detForm 0))
  rw [Y, ofTorus_apply, smul_eq_mul, smul_eq_mul, scale_single,
    if_pos (show (0 : ℤ × ℤ).2 = 0 from rfl), Units.val_one,
    one_smul, single_e_mul_single_e, map_smul, scale_single, smul_smul, ← monomialBasis_apply]
    at h1
  have h2 := congrArg (fun x => (monomialBasis (1 : ℂˣ)).repr x ⟨1 * 1, (0, 1) + act 1 0⟩) h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same] at h2
  simp [act] at h2

/-- A base change of the regular module that commutes with `Y` and `s` need not commute with
`X`. -/
theorem exists_not_isCoefficientExtension_X :
    ∃ ψ : CrossedProduct ℂ (1 : ℂˣ) →ₗ[ℂ] CrossedProduct ℂ (1 : ℂˣ),
      IsBaseChange ℂ ψ ∧ (∀ x, ψ (Y 1 * x) = Y 1 * ψ x) ∧ (∀ x, ψ (s 1 * x) = s 1 * ψ x) ∧
        ¬ IsCoefficientExtension (q := (1 : ℂˣ)) (1 : ℂˣ) ψ := by
  refine ⟨scale 1 fun _ a => if a.1 = 0 then 1 else Units.mk0 2 two_ne_zero,
    isBaseChange_scale _ _, scale_mul _ _ 1 (0, 1) (fun h a => by simp [act]),
    ?_, fun h => ?_⟩
  · intro x
    rw [s, ← QuantumTorus.e_zero (q := (1 : ℂˣ)) (ω := detForm)]
    exact scale_mul _ _ _ 0 (fun h a => by simp [act]) x
  have h1 := h.2.1 (SkewMonoidAlgebra.single 1 (QuantumTorus.e (1 : ℂˣ) detForm 0))
  rw [X, ofTorus_apply, smul_eq_mul, smul_eq_mul, scale_single,
    if_pos (show (0 : ℤ × ℤ).1 = 0 from rfl), Units.val_one,
    one_smul, single_e_mul_single_e, map_smul, scale_single, smul_smul, ← monomialBasis_apply]
    at h1
  have h2 := congrArg (fun x => (monomialBasis (1 : ℂˣ)).repr x ⟨1 * 1, (1, 0) + act 1 0⟩) h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same] at h2
  simp [act] at h2

/-- The monomials of the torus at `q = -1` up to sign: the base change
`e a g ↦ (-1) ^ (a₁ a₂) e a g` from the commutative torus. -/
def signChange : CrossedProduct ℂ (1 : ℂˣ) →ₗ[ℂ] CrossedProduct ℂ (-1 : ℂˣ) :=
  ((monomialBasis (1 : ℂˣ)).equiv
    ((monomialBasis (-1 : ℂˣ)).unitsSMul fun i => (-1 : ℂˣ) ^ (i.2.1 * i.2.2))
    (Equiv.refl _)).toLinearMap

theorem signChange_single (g : Multiplicative (ZMod 2)) (a : ℤ × ℤ) :
    signChange (SkewMonoidAlgebra.single g (QuantumTorus.e _ detForm a)) =
      (((-1 : ℂˣ) ^ (a.1 * a.2) : ℂˣ) : ℂ) •
        SkewMonoidAlgebra.single g (QuantumTorus.e (-1 : ℂˣ) detForm a) := by
  rw [← monomialBasis_apply, signChange, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
    Equiv.refl_apply, Module.Basis.unitsSMul_apply, Units.smul_def, monomialBasis_apply]

/-- A base change that commutes with `X`, `Y` and `s` need not carry `q` to `q'`: the relations
see only `q ^ 2`, and one is such from `q = 1` to `q' = -1`. -/
theorem exists_not_isCoefficientExtension_q :
    ∃ ψ : CrossedProduct ℂ (1 : ℂˣ) →ₗ[ℂ] CrossedProduct ℂ (-1 : ℂˣ),
      IsBaseChange ℂ ψ ∧ (∀ x, ψ (X 1 * x) = X (-1) * ψ x) ∧ (∀ x, ψ (Y 1 * x) = Y (-1) * ψ x) ∧
        (∀ x, ψ (s 1 * x) = s (-1) * ψ x) ∧
        ¬ IsCoefficientExtension (q := (1 : ℂˣ)) (-1 : ℂˣ) ψ := by
  have key : ∀ (g : Multiplicative (ZMod 2)) (b : ℤ × ℤ),
      (∀ a : ℤ × ℤ, (-1 : ℂˣ) ^ ((b + act g a).1 * (b + act g a).2) =
        (-1 : ℂˣ) ^ (a.1 * a.2) * (-1 : ℂˣ) ^ detForm b (act g a)) → ∀ x,
      signChange (SkewMonoidAlgebra.single g (QuantumTorus.e _ detForm b) * x) =
        SkewMonoidAlgebra.single g (QuantumTorus.e (-1 : ℂˣ) detForm b) * signChange x := by
    intro g b hc x
    have hx : x ∈ Submodule.span ℂ (Set.range (monomialBasis (1 : ℂˣ))) := by
      rw [Module.Basis.span_eq]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨h, a⟩, rfl⟩ := hy
      rw [monomialBasis_apply, single_e_mul_single_e, map_smul, signChange_single,
        signChange_single, mul_smul_comm, single_e_mul_single_e, smul_smul, smul_smul,
        ← Units.val_mul, ← Units.val_mul, one_zpow, one_mul, hc]
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z _ _ hy hw => rw [mul_add, map_add, hy, hw, map_add, mul_add]
    | smul r y _ hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
  refine ⟨signChange, IsBaseChange.ofEquiv _, key 1 (1, 0) fun a => ?_, key 1 (0, 1) fun a => ?_,
    fun x => ?_, fun h => ?_⟩
  · simp only [act, if_true, ← zpow_add]
    rcases a with ⟨a₁, a₂⟩
    simp [detForm, add_mul]
    ring_nf
  · simp only [act, if_true, ← zpow_add]
    rcases a with ⟨a₁, a₂⟩
    rw [show detForm ((0, 1) : ℤ × ℤ) (a₁, a₂) = -a₁ by simp [detForm], zpow_add, zpow_neg,
      show ((-1 : ℂˣ) ^ a₁)⁻¹ = (-1 : ℂˣ) ^ a₁ by rw [← inv_zpow, inv_neg, inv_one], ← zpow_add]
    congr 1
    simp [mul_add, add_comm]
  · rw [s, s, ← QuantumTorus.e_zero (q := (1 : ℂˣ)) (ω := detForm),
      ← QuantumTorus.e_zero (q := (-1 : ℂˣ)) (ω := detForm)]
    exact key _ 0 (fun a => by simp [act]) x
  · have e := h.2.2.2.2
    norm_num at e

variable {S : Type*} [CommRing S] [Algebra R S] (q' : Sˣ)
  [Module R (CrossedProduct S q')] [IsScalarTower R S (CrossedProduct S q')]

/-- The change of coefficients of the regular module, by the monomials. -/
def coefficientChange : CrossedProduct R q →ₗ[R] CrossedProduct S q' :=
  (monomialBasis q).constr R (monomialBasis q')

/-- Changing the coefficients of the crossed product is a change of coefficients of its regular
module. -/
theorem isCoefficientExtension_self (hq : algebraMap R S q = q') :
    IsCoefficientExtension (q := q) q' (coefficientChange q q') := by
  have hz : ∀ n : ℤ, algebraMap R S ((q ^ n : Rˣ) : R) = ((q' ^ n : Sˣ) : S) := fun n => by
    have : Units.map (algebraMap R S : R →* S) q = q' := Units.ext hq
    rw [← this, ← map_zpow]
    rfl
  have hψ : ∀ g a, coefficientChange q q'
      (SkewMonoidAlgebra.single g (QuantumTorus.e q detForm a)) =
        SkewMonoidAlgebra.single g (QuantumTorus.e q' detForm a) := fun g a => by
    rw [← monomialBasis_apply, coefficientChange, Module.Basis.constr_basis, monomialBasis_apply]
  have hmul : ∀ (g : Multiplicative (ZMod 2)) (b : ℤ × ℤ) (x : CrossedProduct R q),
      coefficientChange q q'
          (SkewMonoidAlgebra.single g (QuantumTorus.e q detForm b) * x) =
        SkewMonoidAlgebra.single g (QuantumTorus.e q' detForm b) * coefficientChange q q' x := by
    intro g b x
    have hx : x ∈ Submodule.span R (Set.range (monomialBasis q)) := by
      rw [Module.Basis.span_eq]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨h, a⟩, rfl⟩ := hy
      rw [monomialBasis_apply, hψ, single_e_mul_single_e, single_e_mul_single_e, map_smul, hψ,
        ← hz, algebraMap_smul]
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z _ _ hy hw => rw [mul_add, map_add, hy, hw, map_add, mul_add]
    | smul r y _ hy =>
      rw [mul_smul_comm, map_smul, hy, map_smul,
        ← algebraMap_smul S r (coefficientChange q q' y), mul_smul_comm, algebraMap_smul]
  refine ⟨?_, fun x => ?_, fun x => ?_, fun x => ?_, hq⟩
  · refine IsBaseChange.of_equiv
      ((Algebra.TensorProduct.basis S (monomialBasis q)).equiv (monomialBasis q') (Equiv.refl _))
      fun x => ?_
    refine LinearMap.congr_fun (f := (LinearMap.restrictScalars R
      ((Algebra.TensorProduct.basis S (monomialBasis q)).equiv (monomialBasis q')
        (Equiv.refl _)).toLinearMap).comp (TensorProduct.mk R S _ 1))
      ((monomialBasis q).ext fun i => ?_) x
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, coefficientChange, Module.Basis.constr_basis]
    rw [← Algebra.TensorProduct.basis_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
  · exact hmul _ _ x
  · exact hmul _ _ x
  · have := hmul (Multiplicative.ofAdd 1) 0 x
    simpa only [QuantumTorus.e_zero, smul_eq_mul, s] using this

/-- The zero map is no change of coefficients to a nonzero module. -/
theorem not_isCoefficientExtension_zero [Nontrivial S] :
    ¬ IsCoefficientExtension (q := q) q'
      (0 : CrossedProduct R q →ₗ[R] CrossedProduct S q') := fun h => by
  obtain ⟨y, hy⟩ := exists_ne (0 : CrossedProduct S q')
  refine hy (h.1.inductionOn y (fun z => z = 0) rfl (fun m => rfl) (fun s n hn => ?_)
    fun a b ha hb => ?_)
  · rw [hn, smul_zero]
  · rw [ha, hb, add_zero]

omit [Module R (CrossedProduct S q')] [IsScalarTower R S (CrossedProduct S q')] in
/-- The regular module has a change of coefficients along every algebra. -/
theorem exists_isCoefficientExtension (hq : algebraMap R S q = q') :
    letI := Module.compHom (CrossedProduct S q') (algebraMap R S)
    haveI : IsScalarTower R S (CrossedProduct S q') :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ ψ : CrossedProduct R q →ₗ[R] CrossedProduct S q', IsCoefficientExtension (q := q) q' ψ :=
  letI := Module.compHom (CrossedProduct S q') (algebraMap R S)
  haveI : IsScalarTower R S (CrossedProduct S q') :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ⟨_, isCoefficientExtension_self q q' hq⟩

end Regular

section CoefficientUniqueness

variable {R : Type*} [CommRing R] {q : Rˣ} {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
  {N N' N'' : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] [AddCommGroup N'] [Module (CrossedProduct S q') N']
  [Module S N'] [Module R N'] [IsScalarTower S (CrossedProduct S q') N'] [IsScalarTower R S N']
  [AddCommGroup N''] [Module (CrossedProduct S q') N''] [Module S N''] [Module R N'']
  [IsScalarTower S (CrossedProduct S q') N''] [IsScalarTower R S N'']

/-- **A module has one change of coefficients**: two are isomorphic over the new crossed product by
exactly one isomorphism under the module. -/
theorem existsUnique_equiv_of_isCoefficientExtension {ψ : N →ₗ[R] N'} {ψ' : N →ₗ[R] N''}
    (h : IsCoefficientExtension (q := q) q' ψ) (h' : IsCoefficientExtension (q := q) q' ψ') :
    ∃! f : N' ≃ₗ[CrossedProduct S q'] N'', ∀ x, f (ψ x) = ψ' x := by
  let e := h.1.equiv.symm ≪≫ₗ h'.1.equiv
  have he : ∀ x, e (ψ x) = ψ' x := fun x => by
    show h'.1.equiv (h.1.equiv.symm (ψ x)) = ψ' x
    rw [← one_smul S (ψ x), ← h.1.equiv_tmul, LinearEquiv.symm_apply_apply, h'.1.equiv_tmul,
      one_smul]
  have hs : ∀ (b : CrossedProduct R q) (c : CrossedProduct S q'), (∀ x, ψ (b • x) = c • ψ x) →
      (∀ x, ψ' (b • x) = c • ψ' x) → ∀ y, e (c • y) = c • e y := fun b c hb hb' y => by
    have : SMulCommClass S (CrossedProduct S q') N' := IsScalarTower.to_smulCommClass
    have : SMulCommClass S (CrossedProduct S q') N'' := IsScalarTower.to_smulCommClass
    induction y using h.1.inductionOn with
    | zero => simp
    | tmul x => rw [← hb, he, he, hb']
    | smul r y hy => rw [← smul_comm r c y, map_smul e r, map_smul e r, hy, smul_comm]
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]
  have hc : ∀ (c : CrossedProduct S q') y, e (c • y) = c • e y := fun c => by
    induction (monomialBasis q').mem_span c using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨g, a⟩, rfl⟩ := hc
      intro y
      have ha := hs _ _ (isCoefficientExtension_ofTorus_e h a)
        (isCoefficientExtension_ofTorus_e h' a)
      have e1 : monomialBasis q' ⟨g, a⟩ = ofTorus q' (QuantumTorus.e q' detForm a) *
          SkewMonoidAlgebra.single g 1 := by
        simp [monomialBasis_apply, ofTorus_apply, SkewMonoidAlgebra.single_mul_single]
      rw [e1, mul_smul, mul_smul, ha]
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) g.toAdd with hg | hg
      · rw [show g = 1 from hg, ← SkewMonoidAlgebra.one_def, one_smul, one_smul]
      · rw [show g = Multiplicative.ofAdd 1 from hg]
        exact congrArg _ (hs _ _ h.2.2.2.1 h'.2.2.2.1 y)
    | zero => simp
    | add b c _ _ hb hc => exact fun y => by rw [add_smul, map_add, hb, hc, add_smul]
    | smul r c _ hc => exact fun y => by rw [smul_assoc, map_smul e r, hc, smul_assoc]
  refine ⟨{ e with map_smul' := hc }, he, fun f hf => LinearEquiv.ext fun y => ?_⟩
  show f y = e y
  induction y using h.1.inductionOn with
  | zero => simp
  | tmul x => rw [hf, he]
  | smul r y hy =>
    rw [map_smul e r, ← hy, ← algebraMap_smul (CrossedProduct S q') r, map_smul f, algebraMap_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz]

end CoefficientUniqueness

section Kernel

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

omit [IsDomain R] in
/-- The highest coefficient of a power of `T + T⁻¹`. -/
theorem coeff_pow_T_add_T_inv (i : ℕ) (n : ℤ) (hn : (i : ℤ) ≤ n) :
    AddMonoidAlgebra.coeff ((T 1 + T (-1) : R[T;T⁻¹]) ^ i) n = if n = i then 1 else 0 := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [eq_comm]
  | succ i ih =>
    have e : ∀ m : ℤ, AddMonoidAlgebra.coeff (T m * (T 1 + T (-1) : R[T;T⁻¹]) ^ i) n =
        AddMonoidAlgebra.coeff ((T 1 + T (-1) : R[T;T⁻¹]) ^ i) (n - m) := fun m => by
      refine (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n - m) fun k _ => ?_).trans
        (one_mul _)
      constructor <;> intro h <;> linarith
    rw [pow_succ', add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, e, e,
      ih _ (by push_cast at hn; omega), ih _ (by push_cast at hn; omega)]
    push_cast at hn
    rcases eq_or_ne n (i + 1 : ℕ) with h | h
    · rw [if_pos (by omega), if_neg (by omega), if_pos h, add_zero]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h, add_zero]

omit [IsDomain R] in
/-- A nonzero polynomial in `T + T⁻¹` is nonzero. -/
theorem aeval_T_add_T_inv_ne_zero {g : Polynomial R} (hg : g ≠ 0) :
    Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) g ≠ 0 := fun h => by
  have h1 := congrArg (fun f => AddMonoidAlgebra.coeff f (g.natDegree : ℤ)) h
  rw [Polynomial.aeval_eq_sum_range] at h1
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single g.natDegree] at h1
  · rw [coeff_pow_T_add_T_inv _ _ le_rfl, if_pos rfl, smul_eq_mul, mul_one] at h1
    exact hg (Polynomial.leadingCoeff_eq_zero.1 h1)
  · intro i hi hne
    rw [coeff_pow_T_add_T_inv _ _ (by have := Finset.mem_range.1 hi; omega),
      if_neg (by omega), smul_zero]
  · simp

/-- An element dies in the localisation exactly if a nonzero polynomial in `x = X + X⁻¹`, acting
through `ρ`, kills it: the kernel is that of the localisation of `M` at polynomials in `x`. -/
theorem localizationMap_toInducedModule_eq_zero_iff_aeval [Invertible (2 : R)] (m : M) :
    localizationMap q _ (toInducedModule ρ m) = 0 ↔ ∃ g : Polynomial R, g ≠ 0 ∧
      Polynomial.aeval (ρ (QuantumTorus.threaded q detForm (1, 0))) g m = 0 := by
  have hx : evalX q (T 1 + T (-1) : R[T;T⁻¹]) =
      ofTorus q (QuantumTorus.threaded q detForm (1, 0) : QuantumTorus R q detForm) := by
    rw [map_add, evalX_T, evalX_T, ← map_add, QuantumTorus.coe_threaded]
    simp
  have hact : ∀ g : Polynomial R,
      evalX q (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) g) • toInducedModule ρ m =
        toInducedModule ρ (Polynomial.aeval (ρ (QuantumTorus.threaded q detForm (1, 0))) g m) := by
    intro g
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_subalgebra_coe, ofTorus_smul_toInducedModule,
      ← Polynomial.aeval_algHom_apply]
  rw [localizationMap_eq_zero_iff]
  constructor
  · rintro ⟨f, hf, h⟩
    have hf' : invert f ≠ 0 := fun e => hf (invert.injective (e.trans (map_zero _).symm))
    obtain ⟨g, hg⟩ := exists_aeval_eq_of_invert_eq (f := invert f * f) (by
      rw [map_mul, involutive_invert f, mul_comm])
    refine ⟨g, fun e => mul_ne_zero hf' hf (by rw [← hg, e, map_zero]), ?_⟩
    have h0 := hact g
    rw [hg, map_mul, mul_smul, h, smul_zero] at h0
    obtain ⟨π, hπ⟩ := exists_retraction_inducedModule ρ
    rw [← hπ (Polynomial.aeval (ρ (QuantumTorus.threaded q detForm (1, 0))) g m), ← h0, map_zero]
  · rintro ⟨g, hg, h⟩
    exact ⟨_, aeval_T_add_T_inv_ne_zero hg, by rw [hact, h, map_zero]⟩

/-- The localisation of `M` at the nonzero polynomials in the meridian `x = X + X⁻¹`, the symmetric
level of the source, has the same kernel. -/
theorem localizationMap_toInducedModule_eq_zero_iff_localisation [Invertible (2 : R)] (m : M) :
    localizationMap q _ (toInducedModule ρ m) = 0 ↔
      LocalizedModule.mkLinearMap (nonZeroDivisors (Polynomial R))
        (Module.AEval' (ρ (QuantumTorus.threaded q detForm (1, 0))))
        (Module.AEval'.of (ρ (QuantumTorus.threaded q detForm (1, 0))) m) = 0 := by
  rw [localizationMap_toInducedModule_eq_zero_iff_aeval,
    IsLocalizedModule.eq_zero_iff (nonZeroDivisors (Polynomial R))]
  set φ := ρ (QuantumTorus.threaded q detForm (1, 0)) with hφ
  have key : ∀ g : Polynomial R,
      g • Module.AEval'.of φ m = Module.AEval'.of φ (Polynomial.aeval φ g m) := fun g =>
    (Module.AEval.of_aeval_smul φ g m).symm
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, mem_nonZeroDivisors_of_ne_zero hg⟩, (key g).trans (by rw [h, map_zero])⟩
  · rintro ⟨⟨g, hg⟩, h⟩
    exact ⟨g, nonZeroDivisors.ne_zero hg,
      (Module.AEval'.of φ).injective (((key g).symm.trans h).trans (map_zero _).symm)⟩

/-- On a module without torsion over the polynomials in `x` the map is injective. -/
theorem injective_localizationMap_comp_toInducedModule [Invertible (2 : R)]
    (h : ∀ g : Polynomial R, g ≠ 0 → ∀ m,
      Polynomial.aeval (ρ (QuantumTorus.threaded q detForm (1, 0))) g m = 0 → m = 0) :
    Function.Injective (localizationMap q _ ∘ₗ toInducedModule ρ) :=
  (injective_iff_map_eq_zero _).2 fun m hm =>
    let ⟨g, hg, hgm⟩ := (localizationMap_toInducedModule_eq_zero_iff_aeval ρ m).1 hm
    h g hg m hgm

/-- Over the complex numbers the regular module of the symmetric part embeds. -/
theorem injective_localizationMap_comp_toInducedModule_lmul (A : ℂˣ) :
    Function.Injective (localizationMap A _ ∘ₗ
      toInducedModule (Algebra.lmul ℂ (QuantumTorus.symmetricSubalgebra A detForm))) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  refine injective_localizationMap_comp_toInducedModule _ fun g hg m hm => ?_
  rw [Polynomial.aeval_algHom_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] at hm
  have hm' : ofTorus A (Polynomial.aeval (QuantumTorus.threaded A detForm (1, 0)) g :
      QuantumTorus ℂ A detForm) * ofTorus A (m : QuantumTorus ℂ A detForm) = 0 := by
    rw [← map_mul, ← Subalgebra.coe_mul, hm, Subalgebra.coe_zero, map_zero]
  have hx : evalX A (T 1 + T (-1) : ℂ[T;T⁻¹]) =
      ofTorus A (QuantumTorus.threaded A detForm (1, 0) : QuantumTorus ℂ A detForm) := by
    rw [map_add, evalX_T, evalX_T, ← map_add, QuantumTorus.coe_threaded]
    simp
  rw [Polynomial.aeval_subalgebra_coe, ← Polynomial.aeval_algHom_apply, ← hx,
    Polynomial.aeval_algHom_apply] at hm'
  have hi := injective_localizationMap_of_isFreeOverX (isFreeOverX_self A)
  have hz : ofTorus A (m : QuantumTorus ℂ A detForm) = 0 := hi <| by
    rw [map_zero]
    exact (localizationMap_eq_zero_iff _).2 ⟨_, aeval_T_add_T_inv_ne_zero hg, hm'⟩
  have h1 := congrArg (fun c : CrossedProduct ℂ A => c.coeff 1) hz
  rw [ofTorus_apply] at h1
  exact Subtype.ext (by simpa using h1)

end Kernel

section Unknot

variable {R : Type*} [CommRing R]

/-- The substitution of `a X` for `X` in the Laurent polynomials. -/
def dilation (a : Rˣ) : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  AddMonoidAlgebra.lift R R[T;T⁻¹] ℤ
    { toFun := fun n => ((a ^ n.toAdd : Rˣ) : R) • T n.toAdd
      map_one' := by simp
      map_mul' := fun m n => by
        rw [toAdd_mul, zpow_add, Units.val_mul, T_add, smul_mul_smul_comm] }

theorem dilation_T (a : Rˣ) (n : ℤ) : dilation a (T n) = ((a ^ n : Rˣ) : R) • T n :=
  (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

/-- Linear maps out of the Laurent polynomials agree if they do on the powers of `X`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : R[T;T⁻¹] →ₗ[R] M}
    (h : ∀ n, f (T n) = g (T n)) : f = g := by
  refine LinearMap.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T n a => rw [← smul_eq_C_mul, map_smul, map_smul, h]

/-- Multiplication by `X`. -/
def mulX : (Module.End R R[T;T⁻¹])ˣ where
  val := LinearMap.mulLeft R (T 1)
  inv := LinearMap.mulLeft R (T (-1))
  val_inv := LinearMap.ext fun f => by
    rw [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      ← T_add, add_neg_cancel, T_zero, one_mul, Module.End.one_apply]
  inv_val := LinearMap.ext fun f => by
    rw [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      ← T_add, neg_add_cancel, T_zero, one_mul, Module.End.one_apply]

/-- The operator `f(X) ↦ -f(a X)`. -/
def negDilation (a : Rˣ) : (Module.End R R[T;T⁻¹])ˣ where
  val := -(dilation a).toLinearMap
  inv := -(dilation a⁻¹).toLinearMap
  val_inv := linearMap_ext fun n => by simp [dilation_T, smul_smul]
  inv_val := linearMap_ext fun n => by simp [dilation_T, smul_smul]

theorem mulX_apply (f : R[T;T⁻¹]) :
    ((mulX : (Module.End R R[T;T⁻¹])ˣ) : Module.End R R[T;T⁻¹]) f = T 1 * f := rfl

theorem inv_mulX_apply (f : R[T;T⁻¹]) :
    ((mulX⁻¹ : (Module.End R R[T;T⁻¹])ˣ) : Module.End R R[T;T⁻¹]) f = T (-1) * f := rfl

theorem negDilation_T (a : Rˣ) (n : ℤ) :
    (negDilation a : Module.End R R[T;T⁻¹]) (T n) = -(((a ^ n : Rˣ) : R) • T n) :=
  congrArg Neg.neg (dilation_T a n)

theorem inv_negDilation_T (a : Rˣ) (n : ℤ) :
    (((negDilation a)⁻¹ : (Module.End R R[T;T⁻¹])ˣ) : Module.End R R[T;T⁻¹]) (T n) =
      -(((a ^ (-n) : Rˣ) : R) • T n) :=
  (congrArg Neg.neg (dilation_T a⁻¹ n)).trans (by rw [inv_zpow'])

/-- The sign representation of the crossed product on the Laurent polynomials: `X` multiplies, `Y`
sends `f(X)` to `-f(q⁻² X)` and `s` sends it to `-f(X⁻¹)`. -/
def signRep (q : Rˣ) : TorusRep R q R[T;T⁻¹] where
  X := mulX
  Y := negDilation (q ^ 2)⁻¹
  s := -(invert (R := R)).toLinearMap
  s_mul_s := linearMap_ext fun n => by simp
  X_mul_Y := linearMap_ext fun n => by
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, mulX_apply, mulX_apply,
      ← T_add, negDilation_T, negDilation_T, mul_neg, mul_smul_comm, ← T_add, smul_neg, smul_smul,
      zpow_one_add, Units.val_mul, ← mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
  s_mul_X := linearMap_ext fun n => by
    rw [Module.End.mul_apply, Module.End.mul_apply, inv_mulX_apply, mulX_apply,
      LinearMap.neg_apply, LinearMap.neg_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.toLinearMap_apply, map_mul, invert_T, mul_neg]
  s_mul_Y := linearMap_ext fun n => by
    rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, negDilation_T, invert_T, map_neg,
      map_neg, inv_negDilation_T, map_smul, invert_T, neg_neg, neg_neg n, neg_neg]


theorem mulX_zpow_apply (n : ℤ) (f : R[T;T⁻¹]) :
    ((mulX ^ n : (Module.End R R[T;T⁻¹])ˣ) : Module.End R R[T;T⁻¹]) f = T n * f := by
  induction n generalizing f with
  | zero => rw [zpow_zero, Units.val_one, Module.End.one_apply, T_zero, one_mul]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, Module.End.mul_apply, mulX_apply, ih, ← mul_assoc, ← T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply, inv_mulX_apply, ih, ← mul_assoc,
      ← T_add, sub_eq_add_neg]

/-- The antisymmetric Laurent polynomial attached to a polynomial `f`: the product of `f(X + X⁻¹)`
and `X - X⁻¹`. -/
def antisymmetric : Polynomial R →ₗ[R] R[T;T⁻¹] :=
  LinearMap.mulRight R (T 1 - T (-1)) ∘ₗ (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹])).toLinearMap

theorem antisymmetric_apply (f : Polynomial R) :
    antisymmetric f = Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) f * (T 1 - T (-1)) := rfl

theorem antisymmetric_X_mul (f : Polynomial R) :
    antisymmetric (Polynomial.X * f) = (T 1 + T (-1)) * antisymmetric f := by
  rw [antisymmetric_apply, antisymmetric_apply, map_mul, Polynomial.aeval_X, mul_assoc]

theorem injective_antisymmetric : Function.Injective (antisymmetric (R := R)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => by_contra fun h0 => ?_
  refine aeval_T_add_T_inv_ne_zero h0 ?_
  obtain ⟨n, g, hg⟩ := (Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) f).exists_T_pow
  have h1 : Polynomial.toLaurent (g * (Polynomial.X ^ 2 - Polynomial.C 1)) = 0 := by
    rw [map_mul, map_sub, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C, hg, map_one,
      T_pow]
    have h2 := congrArg (· * (T n * T 1)) (antisymmetric_apply f ▸ hf)
    simp only [zero_mul] at h2
    rw [← h2]
    have h3 : (T (-1) * T 1 : R[T;T⁻¹]) = 1 := by rw [← T_add, neg_add_cancel, T_zero]
    have h4 : (T (((2 : ℕ) : ℤ) * 1) : R[T;T⁻¹]) = T 1 * T 1 := by rw [← T_add]; norm_num
    rw [h4]
    linear_combination ((Polynomial.aeval (T 1 + T (-1) : R[T;T⁻¹]) f) * T n) * h3
  have h5 : g = 0 := ((Polynomial.monic_X_pow_sub_C (1 : R) two_ne_zero).mul_left_eq_zero_iff).1
    ((map_eq_zero_iff _ Polynomial.toLaurent_injective).1 h1)
  rw [h5, map_zero] at hg
  exact ((isUnit_T (R := R) n).mul_left_eq_zero).1 hg.symm

theorem T_sub_T_neg_mem_range (n : ℤ) :
    (T n - T (-n) : R[T;T⁻¹]) ∈ LinearMap.range (antisymmetric (R := R)) := by
  have key : ∀ n : ℕ,
      (T (n : ℤ) - T (-n : ℤ) : R[T;T⁻¹]) ∈ LinearMap.range (antisymmetric (R := R)) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => exact ⟨1, by rw [antisymmetric_apply, map_one, one_mul]; rfl⟩
    | more n h0 h1 =>
      obtain ⟨f, hf⟩ := h0
      obtain ⟨g, hg⟩ := h1
      refine ⟨Polynomial.X * g - f, ?_⟩
      rw [map_sub, antisymmetric_X_mul, hf, hg, add_mul, mul_sub, mul_sub, ← T_add, ← T_add,
        ← T_add, ← T_add]
      push_cast
      ring_nf
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key m
  · rw [neg_neg, ← neg_sub]
    exact neg_mem (key m)

/-- The antisymmetric Laurent polynomials are the values. -/
theorem mem_range_antisymmetric_iff [Algebra ℚ R] (f : R[T;T⁻¹]) :
    f ∈ LinearMap.range (antisymmetric (R := R)) ↔ -invert f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [antisymmetric_apply, map_mul, ← Polynomial.aeval_algHom_apply, map_add, map_sub, invert_T,
      invert_T, neg_neg, ← mul_neg, neg_sub, add_comm (T (-1))]
  · intro h
    have key : ∀ f : R[T;T⁻¹], f - invert f ∈ LinearMap.range (antisymmetric (R := R)) := by
      intro f
      induction f using LaurentPolynomial.induction_on' with
      | add f g hf hg =>
        rw [map_add, add_sub_add_comm]
        exact add_mem hf hg
      | C_mul_T n a =>
        rw [← smul_eq_C_mul, map_smul, invert_T, ← smul_sub]
        exact Submodule.smul_mem _ _ (T_sub_T_neg_mem_range n)
    have h2 := Submodule.smul_mem _ (algebraMap ℚ R (1 / 2)) (key f)
    rwa [sub_eq_add_neg, h, ← two_smul R, smul_smul, mul_two, half_add_half, one_smul] at h2

/-- If the antisymmetric Laurent polynomials generate the sign representation, `q ^ 4 - 1` is
invertible: the ideal of `X² - 1` and `q ^ 4 - 1` is a submodule that contains them. -/
theorem isUnit_of_one_mem (q : Rˣ)
    (h : ∀ W : Submodule R R[T;T⁻¹], (∀ a, ∀ f ∈ W, (signRep q).crossedHom a f ∈ W) →
      (∀ g, antisymmetric g ∈ W) → 1 ∈ W) : IsUnit ((q : R) ^ 4 - 1) := by
  let I : Ideal R[T;T⁻¹] := Ideal.span {T 2 - 1, C ((q : R) ^ 4 - 1)}
  have h1 : T 2 - 1 ∈ I := Ideal.subset_span (Or.inl rfl)
  have h2 : C ((q : R) ^ 4 - 1) ∈ I := Ideal.subset_span (Or.inr rfl)
  have hI : ∀ φ : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹], φ (T 2 - 1) ∈ I → ∀ f ∈ I, -φ f ∈ I := fun φ hφ f hf =>
    I.neg_mem <| Ideal.span_le (I := I.comap φ).2 (by
      rintro _ (rfl | rfl)
      · exact hφ
      · show φ (C _) ∈ I
        rwa [C_eq_algebraMap, AlgHom.commutes, ← C_eq_algebraMap]) hf
  have hd : ∀ a : Rˣ, (q : R) ^ 4 - 1 ∣ (a : R) ^ 2 - 1 → ∀ f ∈ I, -dilation a f ∈ I :=
    fun a ⟨r, hr⟩ => hI _ <| by
      have e : dilation a (T 2 - 1) = C ((a : R) ^ 2) * (T 2 - 1) + C r * C ((q : R) ^ 4 - 1) := by
        rw [map_sub, map_one, dilation_T, smul_eq_C_mul, ← map_mul, mul_comm r, ← hr, map_sub,
          map_one, zpow_ofNat, Units.val_pow_eq_pow_val]
        ring
      rw [e]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  have hq : ((q : R) ^ 2) ^ 2 = q ^ 4 := by ring
  have hq' : ((↑(q ^ 2)⁻¹ : R)) ^ 2 * q ^ 4 = 1 := by
    rw [← hq, ← mul_pow, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_pow]
  have hY : ∀ n : ℤ, ∀ f ∈ I, (↑(negDilation (q ^ 2)⁻¹ ^ n) : Module.End R R[T;T⁻¹]) f ∈ I :=
    zpow_induction_left (P := fun a : (Module.End R R[T;T⁻¹])ˣ =>
      ∀ f ∈ I, (a : Module.End R R[T;T⁻¹]) f ∈ I) (fun _ hf => hf)
      (fun a ha f hf => hd _ ⟨-(↑(q ^ 2)⁻¹) ^ 2, by linear_combination hq'⟩ _ (ha f hf))
      fun a ha f hf =>
        hd _ ⟨1, by rw [inv_inv, Units.val_pow_eq_pow_val, hq, mul_one]⟩ _ (ha f hf)
  have hs : ∀ f ∈ I, -invert f ∈ I := hI (invert (R := R)).toAlgHom <| by
    show invert (T 2 - 1) ∈ I
    rw [map_sub, map_one, invert_T, show T (-2) - 1 = -T (-2) * (T 2 - 1 : R[T;T⁻¹]) by
      rw [mul_sub, neg_mul, ← T_add, neg_add_cancel, T_zero]; ring]
    exact I.mul_mem_left _ h1
  have h3 : 1 ∈ I := h (I.restrictScalars R) (fun a f hf => (signRep q).crossedHom_mem
    (W := I.restrictScalars R) (fun i k f hf => by
      rw [TorusRep.mono, Units.val_mul, Module.End.mul_apply]
      exact (congrArg (· ∈ I) (mulX_zpow_apply i _)).mpr (I.mul_mem_left _ (hY k f hf)))
    hs a hf) fun g => by
      show antisymmetric g ∈ I
      rw [antisymmetric_apply, show T 1 - T (-1) = T (-1) * (T 2 - 1 : R[T;T⁻¹]) by
        rw [mul_sub, ← T_add, mul_one]; rfl]
      exact I.mul_mem_left _ (I.mul_mem_left _ h1)
  have h4 : I ≤ (Ideal.span {(q : R) ^ 4 - 1}).comap (eval₂ (RingHom.id R) 1) :=
    Ideal.span_le.2 (by rintro _ (rfl | rfl) <;> simp)
  exact isUnit_of_dvd_one (by simpa [Ideal.mem_span_singleton] using h4 h3)

/-- An isomorphism `η` onto the symmetric part of a module makes it a nonsymmetric module, for the
action that `η` transports. -/
theorem exists_isNonsymmetricModule_of_range [Algebra ℚ R] {q : Rˣ} {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
    [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N}
    (hη : Function.Injective η) (hr : ∀ x, x ∈ LinearMap.range η ↔ symmetrizer q • x = x) :
    ∃ ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M,
      IsNonsymmetricModule ρ η := by
  obtain ⟨P, σ, hP, hσ⟩ := exists_isNonsymmetricModule_symmetricPart q N
  let E : M ≃ₗ[R] P := (LinearEquiv.ofInjective η hη).trans
    (LinearEquiv.ofEq _ _ (Submodule.ext fun x => (hr x).trans (hP x).symm))
  have hE : ∀ m, P.subtype (E m) = η m := fun _ => rfl
  refine ⟨(E.symm.conjAlgEquiv R).toAlgHom.comp σ, hη, hr, fun w m => ?_⟩
  rw [← hE, ← hE m, ← hσ.2.2]
  exact congrArg P.subtype (E.apply_symm_apply _)

/-- The source's module of the unknot. The polynomials in `x`, on which `y · 1 = -(q² + q⁻²)` and
`z · 1 = -q⁻³ x`, have the sign representation as nonsymmetric module: it is free over the Laurent
polynomials in `X` on a vector `v` with `s v = -v` and `Y v = -v`, and `1` goes to `(X - X⁻¹) v`.
The polynomials in `x` generate it, as they generate `A_q ⊗ M`, exactly where `q ^ 4 - 1` is
invertible. -/
theorem exists_isNonsymmetricModule_unknot.{u} {R : Type u} [CommRing R] [Algebra ℚ R] (q : Rˣ) :
    ∃ (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R (Polynomial R))
      (N : Type u) (_ : AddCommGroup N) (_ : Module (CrossedProduct R q) N) (_ : Module R N)
      (_ : IsScalarTower R (CrossedProduct R q) N) (η : Polynomial R →ₗ[R] N) (v : N),
      (∀ f, ρ (QuantumTorus.threaded q detForm (1, 0)) f = Polynomial.X * f) ∧
        ρ (QuantumTorus.threaded q detForm (0, 1)) 1 = -((q : R) ^ 2 + (↑q⁻¹ : R) ^ 2) • 1 ∧
        ρ (QuantumTorus.threaded q detForm (1, 1)) 1 = -(↑q⁻¹ : R) ^ 3 • Polynomial.X ∧
        (Function.Bijective fun f : R[T;T⁻¹] => evalX q f • v) ∧ s q • v = -v ∧ Y q • v = -v ∧
        η 1 = X q • v - Xinv q • v ∧ IsNonsymmetricModule ρ η ∧
          (Submodule.span (CrossedProduct R q) (Set.range η) = ⊤ ↔ IsUnit ((q : R) ^ 4 - 1)) := by
  let iN : Module (CrossedProduct R q) R[T;T⁻¹] :=
    Module.compHom R[T;T⁻¹] (signRep q).crossedHom.toRingHom
  have hsm : ∀ (a : CrossedProduct R q) (f : R[T;T⁻¹]), a • f = (signRep q).crossedHom a f :=
    fun _ _ => rfl
  have iS : IsScalarTower R (CrossedProduct R q) R[T;T⁻¹] :=
    ⟨fun r a f => LinearMap.congr_fun (map_smul (signRep q).crossedHom r a) f⟩
  have hs : ∀ f : R[T;T⁻¹], s q • f = -invert f := fun f => by
    rw [hsm, TorusRep.crossedHom_s]
    rfl
  have he : ∀ (a : ℤ × ℤ) (f : R[T;T⁻¹]), ofTorus q (QuantumTorus.e q detForm a) • f =
      ((q ^ (-(a.1 * a.2)) : Rˣ) : R) • (T a.1 * (((negDilation (q ^ 2)⁻¹) ^ a.2 :
        (Module.End R R[T;T⁻¹])ˣ) : Module.End R R[T;T⁻¹]) f) := fun a f => by
    rw [hsm, TorusRep.crossedHom_ofTorus, TorusRep.torusHom_e, LinearMap.smul_apply,
      TorusRep.mono, Units.val_mul, Module.End.mul_apply]
    exact congrArg _ (mulX_zpow_apply _ _)
  have hX : ∀ f : R[T;T⁻¹], evalX q f • (1 : R[T;T⁻¹]) = f := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, add_smul, hf, hg]
    | C_mul_T n a => rw [← smul_eq_C_mul, map_smul, smul_assoc, evalX_T, he]; simp
  obtain ⟨ρ, hρ⟩ := exists_isNonsymmetricModule_of_range (q := q) (injective_antisymmetric (R := R))
    fun f => by rw [mem_range_antisymmetric_iff, symmetrizer_smul_eq_self_iff, hs]
  have ha := hρ.2.2
  have h1 : antisymmetric (1 : Polynomial R) = T 1 - T (-1) := by
    rw [antisymmetric_apply, map_one, one_mul]
  have hq2 : ((q ^ (2 : ℤ) : Rˣ) : R) = (q : R) ^ 2 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have hq2' : (((q ^ (2 : ℤ))⁻¹ : Rˣ) : R) = (↑q⁻¹ : R) ^ 2 := by
    rw [zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have hY : ∀ i n : ℤ, ofTorus q (QuantumTorus.e q detForm (i, 1)) • (T n : R[T;T⁻¹]) =
      -(((q ^ (-i - 2 * n) : Rˣ) : R) • T (i + n)) := fun i n => by
    rw [he, zpow_one, negDilation_T, mul_neg, mul_smul_comm, ← T_add, smul_neg, smul_smul,
      ← Units.val_mul, inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 4
    push_cast
    ring
  have hY' : ∀ i n : ℤ, ofTorus q (QuantumTorus.e q detForm (i, -1)) • (T n : R[T;T⁻¹]) =
      -(((q ^ (i + 2 * n) : Rˣ) : R) • T (i + n)) := fun i n => by
    rw [he]
    simp only
    rw [zpow_neg_one, inv_negDilation_T, mul_neg (T i : R[T;T⁻¹]), mul_smul_comm, ← T_add,
      smul_neg, smul_smul, ← Units.val_mul, inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 4
    push_cast
    ring
  refine ⟨ρ, R[T;T⁻¹], inferInstance, iN, inferInstance, iS, antisymmetric, 1, fun f => ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hρ, fun h => isUnit_of_one_mem q fun W hW hg => ?_, fun hq => ?_⟩
  · refine injective_antisymmetric ?_
    rw [ha, antisymmetric_X_mul, QuantumTorus.coe_threaded, map_add, add_smul, he, he]
    simp [add_mul]
  · refine injective_antisymmetric ?_
    rw [ha, map_smul, h1, QuantumTorus.coe_threaded, map_add, add_smul, smul_sub, smul_sub, hY, hY,
      show -((0, 1) : ℤ × ℤ) = (0, -1) from rfl, hY', hY']
    simp only [neg_zero, zero_sub, mul_one, mul_neg, neg_neg, zero_add, zpow_neg, hq2, hq2']
    module
  · refine injective_antisymmetric ?_
    have h2 : (T 1 + T (-1)) * (T 1 - T (-1)) = (T 2 - T (-2) : R[T;T⁻¹]) := by
      rw [add_mul, mul_sub, mul_sub, ← T_add, ← T_add, ← T_add, ← T_add]
      norm_num
    rw [ha, map_smul, ← mul_one Polynomial.X, antisymmetric_X_mul, h1, h2,
      QuantumTorus.coe_threaded, map_add, add_smul, smul_sub, smul_sub, hY, hY,
      show -((1, 1) : ℤ × ℤ) = (-1, -1) from rfl, hY', hY']
    norm_num
    module
  · convert Function.bijective_id with f
    exact hX f
  · rw [hs, map_one]
  · exact (he (0, 1) 1).trans (by rw [zpow_one, ← T_zero, negDilation_T]; simp)
  · have h2 : X q • (1 : R[T;T⁻¹]) = T 1 := (he (1, 0) 1).trans (by simp)
    have h3 : Xinv q • (1 : R[T;T⁻¹]) = T (-1) := (he (-1, 0) 1).trans (by simp)
    rw [h1, h2, h3]
  · let W' : Submodule (CrossedProduct R q) R[T;T⁻¹] := { W with smul_mem' := hW }
    exact Submodule.span_le (p := W').2 (by rintro _ ⟨g, rfl⟩; exact hg g) (h ▸ Submodule.mem_top)
  · obtain ⟨f, hf, -⟩ := existsUnique_equiv_of_isNonsymmetricModule ρ hq hρ
    rw [← funext hf, ← Function.comp_def, Set.range_comp, ← LinearEquiv.coe_coe,
      Submodule.span_image, span_range_toInducedModule, Submodule.map_top, LinearEquiv.range]

/-- A module with a vector that is a basis over the Laurent polynomials in `X` is free over them,
but it is not free over the crossed product. -/
theorem isFreeOverX_of_bijective {q : Rˣ} {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] {v : N}
    (hv : Function.Bijective fun f : R[T;T⁻¹] => evalX q f • v) :
    IsFreeOverX q N ∧ (Nontrivial R → ¬ Module.Free (CrossedProduct R q) N) := by
  refine ⟨?_, fun _ hfree => ?_⟩
  · let _ : Module R[T;T⁻¹] N := Module.compHom N (evalX q).toRingHom
    exact Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R[T;T⁻¹] N v) hv)
  · have : Nontrivial N := (Equiv.ofBijective _ hv).nontrivial_congr.1 inferInstance
    have : Nontrivial (CrossedProduct R q) := Module.nontrivial _ N
    let b := Module.Free.chooseBasis (CrossedProduct R q) N
    obtain ⟨i⟩ := b.index_nonempty
    obtain ⟨f, hf : evalX q f • v = b i⟩ := hv.2 (b i)
    obtain ⟨g, hg : evalX q g • v = s q • b i⟩ := hv.2 (s q • b i)
    have h : evalX q g • b i = (evalX q f * s q) • b i := by
      rw [mul_smul, ← hg, ← hf, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]
    have h1 := congrArg (fun x => b.repr x i) h
    simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h1
    have h2 := congrArg (fun c : CrossedProduct R q => c.coeff (Multiplicative.ofAdd 1)) h1
    rw [evalX_eq, evalX_eq, ofTorus_apply, ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single,
      one_smul, mul_one, one_mul] at h2
    have h3 : torusX q f = 0 := by simpa using h2.symm
    exact b.ne_zero i (by rw [← hf, evalX_eq, h3, map_zero, zero_smul])

/-- The source's module of the unknot, the nonsymmetric module of the polynomials in `x` on which
`y · 1 = -(q² + q⁻²)`, is free over the Laurent polynomials in `X`, but not over the crossed
product. -/
theorem exists_isFreeOverX_unknot.{u} {R : Type u} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (q : Rˣ) :
    ∃ (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R (Polynomial R))
      (N : Type u) (_ : AddCommGroup N) (_ : Module (CrossedProduct R q) N) (_ : Module R N)
      (_ : IsScalarTower R (CrossedProduct R q) N) (η : Polynomial R →ₗ[R] N),
      ρ (QuantumTorus.threaded q detForm (0, 1)) 1 = -((q : R) ^ 2 + (↑q⁻¹ : R) ^ 2) • 1 ∧
        IsNonsymmetricModule ρ η ∧ IsFreeOverX q N ∧ ¬ Module.Free (CrossedProduct R q) N := by
  obtain ⟨ρ, N, _, _, _, _, η, v, -, hy, -, hv, -, -, -, hη, -⟩ :=
    exists_isNonsymmetricModule_unknot q
  obtain ⟨h1, h2⟩ := isFreeOverX_of_bijective hv
  exact ⟨ρ, N, _, _, _, _, η, hy, hη, h1, h2 inferInstance⟩

end Unknot

section TrivialPoint

open TrivialPoint

variable (f : QuantumTorus F₃ q₃ detForm →ₐ[F₃] F₃)

/-- The character restricted to the symmetric part, acting on the field. -/
abbrev pointAction : QuantumTorus.symmetricSubalgebra q₃ detForm →ₐ[F₃] Module.End F₃ F₃ :=
  (Algebra.lmul F₃ F₃).comp (f.comp (QuantumTorus.symmetricSubalgebra q₃ detForm).val)

/-- The monomial `e a` applied to the class of `1`. -/
def monomialClass (a : ℤ × ℤ) : InducedModule (pointAction f) :=
  ofTorus q₃ (QuantumTorus.e q₃ detForm a) • toInducedModule (pointAction f) 1

theorem monomialClass_add_sub (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1) (a b : ℤ × ℤ) :
    monomialClass f (b + a) + monomialClass f (b - a) = (2 : F₃) • monomialClass f b := by
  have hmem : QuantumTorus.e q₃ detForm a + QuantumTorus.e q₃ detForm (-a) ∈
      QuantumTorus.symmetricSubalgebra q₃ detForm := by
    show QuantumTorus.sigma q₃ detForm _ = _
    rw [map_add, QuantumTorus.sigma_e, QuantumTorus.sigma_e, neg_neg, add_comm]
    rfl
  have h := ofTorus_smul_toInducedModule (pointAction f) ⟨_, hmem⟩ 1
  have h2 : pointAction f ⟨_, hmem⟩ 1 = (2 : F₃) • (1 : F₃) := by
    show f (QuantumTorus.e q₃ detForm a + QuantumTorus.e q₃ detForm (-a)) * 1 = _
    rw [map_add, hf, hf]
    decide
  rw [h2, map_smul] at h
  simp only [monomialClass, sub_eq_add_neg]
  rw [smul_comm (2 : F₃), ← h, ← mul_smul, ← map_mul, mul_add, QuantumTorus.e_mul_e,
    QuantumTorus.e_mul_e, one_zpow, one_zpow, Units.val_one, one_smul, one_smul, map_add, add_smul]

theorem monomialClass_zero : monomialClass f 0 = toInducedModule (pointAction f) 1 := by
  rw [monomialClass, QuantumTorus.e_zero, map_one, one_smul]

/-- The classes are affine in the exponent. -/
def monomialShift (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1) :
    ℤ × ℤ →+ InducedModule (pointAction f) where
  toFun a := monomialClass f a - monomialClass f 0
  map_zero' := sub_self _
  map_add' a b := by
    have h2 : IsUnit (2 : F₃) := by decide
    have e0 := monomialClass_add_sub f hf (a - b) 0
    rw [zero_add, zero_sub, neg_sub] at e0
    have e1 := monomialClass_add_sub f hf a b
    have e2 := monomialClass_add_sub f hf b a
    rw [add_comm b a] at e1
    refine h2.smul_left_cancel.1 ?_
    rw [smul_add, smul_sub, smul_sub, smul_sub, ← e1, ← e2, ← e0, two_smul]
    abel

theorem monomialClass_eq (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1) (a : ℤ × ℤ) :
    monomialClass f a = monomialClass f 0 +
      ((a.1 : F₃) • monomialShift f hf (1, 0) + (a.2 : F₃) • monomialShift f hf (0, 1)) := by
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, ← map_add,
    show a.1 • ((1, 0) : ℤ × ℤ) + a.2 • (0, 1) = a by simp]
  exact (add_sub_cancel _ _).symm

/-- From the neighbourhood to the nonsymmetric module. -/
def ofNeighbourhood (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1) :
    U₃ →ₗ[F₃] InducedModule (pointAction f) where
  toFun t := t.fst • monomialClass f 0 +
    (t.snd.1 • monomialShift f hf (1, 0) + t.snd.2 • monomialShift f hf (0, 1))
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' r x := by
    simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

theorem ofNeighbourhood_firstOrder (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1) (a : ℤ × ℤ) :
    ofNeighbourhood f hf (firstOrder (QuantumTorus.e _ detForm a)) = monomialClass f a := by
  rw [monomialClass_eq f hf a]
  show (firstOrder (QuantumTorus.e _ detForm a)).fst • monomialClass f 0 +
    ((firstOrder (QuantumTorus.e _ detForm a)).snd.1 • monomialShift f hf (1, 0) +
      (firstOrder (QuantumTorus.e _ detForm a)).snd.2 • monomialShift f hf (0, 1)) = _
  simp [firstOrder_e]

/-- The sum of the two coefficients in the neighbourhood. -/
def neighbourhoodMap : CrossedProduct F₃ q₃ →ₗ[F₃] F₃ →ₗ[F₃] U₃ :=
  LinearMap.mk₂ F₃
    (fun c m => m • (firstOrder (c.coeff 1) + firstOrder (c.coeff (Multiplicative.ofAdd 1))))
    (fun c d m => by
      simp only [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, smul_add]; abel)
    (fun r c m => by
      simp only [SkewMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul, smul_add,
        smul_comm r m])
    (fun c m n => add_smul _ _ _)
    (fun r c m => by rw [smul_eq_mul, mul_smul])

/-- The nonsymmetric module of the trivial character is the first-order neighbourhood. -/
theorem nonempty_equiv_neighbourhood (hf : ∀ a, f (QuantumTorus.e _ detForm a) = 1) :
    Nonempty (InducedModule (pointAction f) ≃ U₃) := by
  have hfst : ∀ w, (firstOrder w).fst = f w := fun w => by
    refine LinearMap.congr_fun
      (f := (TrivSqZeroExt.fstHom F₃ F₃ (F₃ × F₃)).toLinearMap.comp firstOrder.toLinearMap)
      (g := f.toLinearMap) (QuantumTorus.linearMap_ext fun a => ?_) w
    simp [firstOrder_e, hf]
  let g₀ := TensorProduct.lift neighbourhoodMap
  have hg₀ : ∀ c m, g₀ (c ⊗ₜ m) =
      m • (firstOrder (c.coeff 1) + firstOrder (c.coeff (Multiplicative.ofAdd 1))) := fun _ _ => rfl
  have hker : ∀ x ∈ inducedRelations (pointAction f), ∀ c : CrossedProduct F₃ q₃,
      g₀ (c • x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro c
      rcases hy with ⟨b, w, m, rfl⟩ | ⟨b, m, rfl⟩
      · rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hg₀, hg₀,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, coeff_mul_ofTorus _ _ _ w.2,
          coeff_mul_ofTorus _ _ _ w.2, map_mul, map_mul, ← add_mul, firstOrder_of_mem w.2, hfst,
          sub_eq_zero]
        generalize firstOrder ((c * b).coeff 1) +
          firstOrder ((c * b).coeff (Multiplicative.ofAdd 1)) = u
        show m • (u * algebraMap F₃ U₃ (f w)) = (f w * m) • u
        rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]
      · rw [smul_sub, map_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hg₀, hg₀,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, coeff_mul_s, coeff_mul_s, one_mul,
          show (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 by
            decide, add_comm, sub_self]
    | zero => intro c; rw [smul_zero, map_zero]
    | add y z _ _ hy hz => intro c; rw [smul_add, map_add, hy c, hz c, add_zero]
    | smul a y _ hy => intro c; rw [← mul_smul]; exact hy _
  let g : InducedModule (pointAction f) →+ U₃ :=
    QuotientAddGroup.lift (inducedRelations (pointAction f)).toAddSubgroup g₀.toAddMonoidHom
      fun x hx => show g₀ x = 0 by simpa using hker x hx 1
  have hg : ∀ y, g ((inducedRelations (pointAction f)).mkQ y) = g₀ y := fun _ => rfl
  refine ⟨⟨g, ofNeighbourhood f hf, fun x => ?_, fun t => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := (inducedRelations (pointAction f)).mkQ_surjective x
    rw [hg]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul c m =>
      rw [hg₀, map_smul, show c ⊗ₜ[F₃] m = m • (c ⊗ₜ[F₃] (1 : F₃)) by
        rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one], LinearMap.map_smul_of_tower,
        ← smul_toInducedModule]
      congr 1
      have hc : c ∈ Submodule.span F₃ (Set.range (monomialBasis q₃)) := by
        rw [Module.Basis.span_eq]
        trivial
      induction hc using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨h, a⟩, rfl⟩ := hz
        have e1 : SkewMonoidAlgebra.single h (QuantumTorus.e q₃ detForm a) •
            toInducedModule (pointAction f) 1 = monomialClass f a := by
          have e : SkewMonoidAlgebra.single h (QuantumTorus.e q₃ detForm a) =
              ofTorus q₃ (QuantumTorus.e q₃ detForm a) * SkewMonoidAlgebra.single h 1 := by
            simp [ofTorus_apply, SkewMonoidAlgebra.single_mul_single]
          rw [e, mul_smul, monomialClass]
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) h.toAdd with hh | hh
          · rw [show h = 1 from hh, ← SkewMonoidAlgebra.one_def, one_smul]
          · rw [show h = Multiplicative.ofAdd 1 from hh, show SkewMonoidAlgebra.single
              (Multiplicative.ofAdd (1 : ZMod 2)) (1 : QuantumTorus F₃ q₃ detForm) = s q₃ from rfl,
              s_smul_toInducedModule]
        rw [monomialBasis_apply, e1, ← ofNeighbourhood_firstOrder f hf a]
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) h.toAdd with hh | hh
        · simp [show h = 1 from hh, SkewMonoidAlgebra.coeff_single]
        · simp [show h = Multiplicative.ofAdd 1 from hh, SkewMonoidAlgebra.coeff_single]
      | zero => simp
      | add u v _ _ hu hv =>
        simp only [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_smul, ← hu, ← hv]
        abel
      | smul r u _ hu =>
        simp only [SkewMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul, ← smul_add]
        rw [hu, smul_assoc]
  · have hP : ∀ a, g (monomialClass f a) = firstOrder (QuantumTorus.e _ detForm a) := fun a => by
      rw [monomialClass, smul_toInducedModule, hg, hg₀, one_smul, ofTorus_apply]
      simp [SkewMonoidAlgebra.coeff_single]
    have hg' : ∀ (r : F₃) x, g (r • x) = r • g x := ZMod.map_smul g
    simp only [ofNeighbourhood, LinearMap.coe_mk, AddHom.coe_mk, map_add, hg', monomialShift,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, hP, firstOrder_e]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Prod.ext_iff]

/-- At `q = 1` over the field with three elements the nonsymmetric module of the trivial character
has 27 elements. -/
theorem natCard_inducedModule_trivialCharacter :
    ∀ f : QuantumTorus (ZMod 3) (1 : (ZMod 3)ˣ) detForm →ₐ[ZMod 3] ZMod 3,
      (∀ a, f (QuantumTorus.e _ detForm a) = 1) →
      Nat.card (InducedModule ((Algebra.lmul (ZMod 3) (ZMod 3)).comp
        (f.comp (QuantumTorus.symmetricSubalgebra (1 : (ZMod 3)ˣ) detForm).val))) = 27 := by
  intro f hf
  obtain ⟨e⟩ := nonempty_equiv_neighbourhood f hf
  rw [Nat.card_congr e, show Nat.card U₃ = Nat.card (F₃ × F₃ × F₃) from rfl, Nat.card_prod,
    Nat.card_prod, Nat.card_zmod]

/-- A polynomial in `X`, namely `(X - 1) ^ 2`, kills the nonsymmetric module of the trivial
character, so its localisation is zero. -/
theorem subsingleton_localizedInducedModule_trivialCharacter :
    ∀ f : QuantumTorus (ZMod 3) (1 : (ZMod 3)ˣ) detForm →ₐ[ZMod 3] ZMod 3,
      (∀ a, f (QuantumTorus.e _ detForm a) = 1) →
      Subsingleton (LocalizedInducedModule ((Algebra.lmul (ZMod 3) (ZMod 3)).comp
        (f.comp (QuantumTorus.symmetricSubalgebra (1 : (ZMod 3)ˣ) detForm).val))) := by
  intro f hf
  let p : LaurentPolynomial F₃ := (T 1 - 1) * (T 1 - 1)
  have hp : p ≠ 0 := mul_self_ne_zero.2 fun h => by
    have h1 : (T 1 : LaurentPolynomial F₃) = T 0 := by rw [T_zero]; exact sub_eq_zero.1 h
    exact absurd (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := F₃)) h1) (by norm_num)
  have hP : ∀ a, evalX q₃ p • monomialClass f a = 0 := fun a => by
    have e : ∀ (n : ℤ) a, evalX q₃ (T n : LaurentPolynomial F₃) • monomialClass f a =
        monomialClass f ((n, 0) + a) := fun n a => by
      rw [evalX_T, monomialClass, ← mul_smul, ← map_mul, QuantumTorus.e_mul_e, one_zpow,
        Units.val_one, one_smul, monomialClass]
    rw [map_mul, mul_smul, map_sub, map_one, sub_smul, one_smul, sub_smul, smul_sub,
      one_smul, e, e, monomialClass_eq f hf ((1, 0) + ((1, 0) + a)),
      monomialClass_eq f hf ((1, 0) + a), monomialClass_eq f hf a]
    simp only [Prod.fst_add, Prod.snd_add, zero_add, Int.cast_add, Int.cast_one, add_smul, one_smul]
    abel
  have hall : ∀ x : InducedModule (pointAction f), evalX q₃ p • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := (inducedRelations (pointAction f)).mkQ_surjective x
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [(inducedRelations (pointAction f)).mkQ.map_add, smul_add, ha, hb, add_zero]
    | tmul c m =>
      rw [show c ⊗ₜ[F₃] m = m • (c ⊗ₜ[F₃] (1 : F₃)) by
        rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one], LinearMap.map_smul_of_tower,
        smul_comm, ← smul_toInducedModule]
      suffices h : evalX q₃ p • c • toInducedModule (pointAction f) 1 = 0 by rw [h, smul_zero]
      have hc : c ∈ Submodule.span F₃ (Set.range (monomialBasis q₃)) := by
        rw [Module.Basis.span_eq]
        trivial
      induction hc using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨h, a⟩, rfl⟩ := hz
        rw [monomialBasis_apply, show SkewMonoidAlgebra.single h (QuantumTorus.e q₃ detForm a) =
            ofTorus q₃ (QuantumTorus.e q₃ detForm a) * SkewMonoidAlgebra.single h 1 by
          simp [ofTorus_apply, SkewMonoidAlgebra.single_mul_single]]
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) h.toAdd with hh | hh
        · rw [show h = 1 from hh, ← SkewMonoidAlgebra.one_def, mul_one]
          exact hP a
        · rw [show h = Multiplicative.ofAdd 1 from hh, mul_smul, show SkewMonoidAlgebra.single
              (Multiplicative.ofAdd (1 : ZMod 2)) (1 : QuantumTorus F₃ q₃ detForm) = s q₃ from rfl,
              s_smul_toInducedModule]
          exact hP a
      | zero => simp
      | add u v _ _ hu hv => rw [add_smul, smul_add, hu, hv, add_zero]
      | smul r u _ hu => rw [smul_assoc, smul_comm, hu, smul_zero]
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using OreLocalization.ind with
  | _ x u =>
    rw [← OreLocalization.zero_oreDiv u]
    refine OreLocalization.oreDiv_eq_iff.2
      ⟨⟨evalX q₃ p, (mem_polynomialsInX_iff q₃).2 ⟨p, hp, rfl⟩⟩, evalX q₃ p, ?_, rfl⟩
    rw [smul_zero, hall x]

end TrivialPoint

end InducedModuleTests

end DAHA.RankOne

end
