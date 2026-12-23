import Canon.ClassicalLanglands.Representation.Regular
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the regular representation of `G × G` and matrix coefficients
-/

noncomputable section RegularTests

open scoped TensorProduct DirectSum
open CategoryTheory Coalgebra WithConv

universe u

namespace RegularRepresentationTests

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The pair of points `(g₁, g₂)` as a linear form on `H ⊗ H`. -/
def pairForm (g₁ g₂ : H →ₗ[k] k) : H ⊗[k] H →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map g₁ g₂

/-- `((g₁, g₂) f)(x) = f(g₁⁻¹ x g₂)`, the right side being the product of the three points. -/
theorem biregular_apply_point (g₁ g₂ x : H →ₐ[k] k) (f : H) :
    x (TensorProduct.rid k H ((pairForm g₁.toLinearMap g₂.toLinearMap).lTensor H
        ((HopfAlgebra.biregular k H).coact f))) =
      (toConv (g₁.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv x.toLinearMap *
        toConv g₂.toLinearMap).ofConv f := by
  change x (TensorProduct.rid k H ((pairForm g₁.toLinearMap g₂.toLinearMap).lTensor H
      (TensorProduct.assoc k H H H ((HopfAlgebra.leftTranslationCoact k H).rTensor H
        (comul f))))) = _
  rw [LinearMap.convMul_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.convMul_apply, HopfAlgebra.leftTranslationCoact, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add, TensorProduct.add_tmul, add_mul, hp, hq]
    | tmul p q =>
      simp [pairForm, mul_comm, mul_left_comm]

/-- The identity element of `G × G` fixes every function. -/
theorem biregular_apply_one (f : H) :
    TensorProduct.rid k H ((counit (R := k) (A := H ⊗[k] H)).lTensor H
      ((HopfAlgebra.biregular k H).coact f)) = f :=
  (congrArg (TensorProduct.rid k H) ((HopfAlgebra.biregular k H).counit_apply f)).trans
    ((TensorProduct.rid_tmul (M := H) f 1).trans (one_smul k f))

/-- On the multiplicative group, `(g₁, g₂)` multiplies the character `n` by `g₁⁻ⁿ g₂ⁿ`. -/
theorem biregular_character (n : ℤ) :
    (HopfAlgebra.biregular k (AddMonoidAlgebra k ℤ)).coact (AddMonoidAlgebra.single n 1) =
      AddMonoidAlgebra.single n 1 ⊗ₜ
        (AddMonoidAlgebra.single (-n) 1 ⊗ₜ AddMonoidAlgebra.single n 1) := by
  change Comod.pairCoact (HopfAlgebra.leftTranslationCoact k (AddMonoidAlgebra k ℤ))
    (comul (R := k) (A := AddMonoidAlgebra k ℤ)) (AddMonoidAlgebra.single n 1) = _
  simp [Comod.pairCoact_apply, HopfAlgebra.leftTranslationCoact]
  rfl

/-- Consequently the action on the functions of the multiplicative group is not trivial. -/
theorem biregular_not_trivial :
    ¬ ∀ f : AddMonoidAlgebra ℚ ℤ, (HopfAlgebra.biregular ℚ (AddMonoidAlgebra ℚ ℤ)).coact f =
      f ⊗ₜ 1 := by
  intro h
  have h1 : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) ⊗ₜ[ℚ]
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ] AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) ⊗ₜ[ℚ]
        ((1 : AddMonoidAlgebra ℚ ℤ) ⊗ₜ[ℚ] (1 : AddMonoidAlgebra ℚ ℤ)) :=
    (biregular_character 1).symm.trans (h _)
  let g : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ ℤ
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
  have hg : g (AddMonoidAlgebra.single 1 1) = 2 := by
    simp [g, -LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.lift_single]
  have h2 := congrArg (fun t => counit (R := ℚ) (A := AddMonoidAlgebra ℚ ℤ)
    (TensorProduct.rid ℚ (AddMonoidAlgebra ℚ ℤ)
      ((pairForm (counit (R := ℚ) (A := AddMonoidAlgebra ℚ ℤ)) g.toLinearMap).lTensor _ t))) h1
  simp [pairForm, hg, -LaurentPolynomial.single_eq_C_mul_T] at h2

variable (M : FDComod k H)

/-- A point `g` moves a functional `φ` to `v ↦ φ(g⁻¹ v)`. -/
theorem dual_apply_point (g : H →ₗ[k] k) (φ : Module.Dual k M) (v : M) :
    (show Module.Dual k M from FDComod.act g (FDComod.dual M) φ) v =
      φ (FDComod.act (g ∘ₗ HopfAlgebra.antipode k) M v) := by
  rw [FDComod.apply_act, LinearMap.comp_apply]
  have h : ∀ t : Module.Dual k M ⊗[k] H,
      g (dualTensorHom k M H t v) = TensorProduct.rid k _ (g.lTensor (Module.Dual k M) t) v := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul ψ a => simp [mul_comm]
  refine (h (FDComod.dualCoact M φ)).symm.trans ?_
  change g (dualTensorHomEquiv k M H (FDComod.dualCoact M φ) v) = _
  simp [FDComod.dualCoact]

/-- `(g₁, g₂)` acts on `φ ⊗ v` as `g₁ φ ⊗ g₂ v`. -/
theorem dualTensorSelf_apply_point (g₁ g₂ : H →ₗ[k] k) (φ : Module.Dual k M) (v : M) :
    FDComod.act (pairForm g₁ g₂) (FDComod.dualTensorSelf M) (φ ⊗ₜ v) =
      FDComod.act g₁ (FDComod.dual M) φ ⊗ₜ FDComod.act g₂ M v := by
  change TensorProduct.rid k _ ((pairForm g₁ g₂).lTensor _
    (TensorProduct.tensorTensorTensorComm k (Module.Dual k M) H M H
      (FDComod.dualCoact M φ ⊗ₜ M.coact v))) =
    TensorProduct.rid k _ (g₁.lTensor _ (FDComod.dualCoact M φ)) ⊗ₜ
      TensorProduct.rid k _ (g₂.lTensor _ (M.coact v))
  induction FDComod.dualCoact M φ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul ψ a =>
    induction M.coact v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul w b => simp [pairForm, TensorProduct.smul_tmul, smul_smul, mul_comm]

/-- The value at a point `x` of the coefficient of `φ` and `v` is `φ(x v)`. -/
theorem matrixCoefficient_apply_point (x : H →ₗ[k] k) (φ : Module.Dual k M) (v : M) :
    x (FDComod.matrixCoefficient M (φ ⊗ₜ v)) = φ (FDComod.act x M v) :=
  (FDComod.apply_act M φ x v).symm

/-- At the identity element the coefficient is the evaluation pairing. -/
theorem matrixCoefficient_apply_one (φ : Module.Dual k M) (v : M) :
    counit (R := k) (FDComod.matrixCoefficient M (φ ⊗ₜ v)) = φ v :=
  FDComod.counit_coeffMap M φ v

/-- The underlying map of the morphism is the coefficient map. -/
theorem matrixCoefficientHom_apply (x : Module.Dual k M ⊗[k] M) :
    Comod.Hom.toLinearMap (FDComod.matrixCoefficientHom M) x = FDComod.matrixCoefficient M x :=
  rfl

variable {ι : Type u}

/-- Each summand maps to the direct sum by an injective map of comodules. -/
theorem directSum_inclusion [DecidableEq ι] (N : ι → Comod.{u, u, u} k H) (i : ι) :
    ∃ f : N i ⟶ Comod.directSum N, Function.Injective (Comod.Hom.toLinearMap f) ∧
      ∀ m, Comod.Hom.toLinearMap f m = DirectSum.lof k ι (fun i => N i) i m :=
  ⟨Comod.ofHom (DirectSum.lof k ι (fun i => N i) i)
      (LinearMap.ext fun m => Comod.directSumCoact_lof N i m),
    DirectSum.of_injective i, fun _ => rfl⟩

/-- The direct sum contains a copy of each summand. -/
theorem directSum_exists_injective [DecidableEq ι] (N : ι → Comod.{u, u, u} k H) (i : ι) :
    ∃ f : N i ⟶ Comod.directSum N, Function.Injective (Comod.Hom.toLinearMap f) :=
  (directSum_inclusion N i).imp fun _ h => h.1

/-- Every member of a finite family is counted: the dimensions add up, repeated members included. -/
theorem directSum_finrank [Fintype ι] (N : ι → Comod.{u, u, u} k H)
    [∀ i, Module.Finite k (N i)] :
    Module.finrank k (Comod.directSum N) = ∑ i, Module.finrank k (N i) :=
  Module.finrank_directSum k fun i => N i

/-- The direct sum is the coproduct: a family of maps out of the summands extends in one way. -/
theorem directSum_existsUnique [DecidableEq ι] (N : ι → Comod.{u, u, u} k H)
    (P : Comod.{u, u, u} k H) (f : ∀ i, N i ⟶ P) :
    ∃! g : Comod.directSum N ⟶ P, ∀ i m,
      Comod.Hom.toLinearMap g (DirectSum.lof k ι (fun i => N i) i m) =
        Comod.Hom.toLinearMap (f i) m := by
  let g := DirectSum.toModule k ι P fun i => Comod.Hom.toLinearMap (f i)
  have hg : P.coact ∘ₗ g = g.rTensor H ∘ₗ Comod.directSumCoact N := by
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, Comod.directSumCoact_lof, g, DirectSum.toModule_lof]
    rw [← LinearMap.rTensor_comp_apply, Comod.Hom.comm_apply]
    congr 2
    exact LinearMap.ext fun y => (DirectSum.toModule_lof
      (φ := fun i => Comod.Hom.toLinearMap (f i)) k i y).symm
  refine ⟨Comod.ofHom g hg,
    fun i m => DirectSum.toModule_lof (φ := fun i => Comod.Hom.toLinearMap (f i)) k i m,
    fun g' hg' => ?_⟩
  exact Comod.hom_ext (DirectSum.linearMap_ext k fun i => LinearMap.ext fun m =>
    (hg' i m).trans (DirectSum.toModule_lof (φ := fun i => Comod.Hom.toLinearMap (f i)) k i m).symm)

open Classical in
/-- On each summand the map of a family is the coefficient map of that representation. -/
theorem matrixCoefficientSum_lof (V : ι → FDComod k H) (i : ι)
    (x : Module.Dual k (V i) ⊗[k] V i) :
    Comod.Hom.toLinearMap (FDComod.matrixCoefficientSum V)
        (DirectSum.lof k ι (fun i => Module.Dual k (V i) ⊗[k] V i) i x) =
      FDComod.matrixCoefficient (V i) x := by
  exact DirectSum.toModule_lof (φ := fun i => FDComod.matrixCoefficient (V i)) k i x

/-- The regular family of a single line: the unit representation gives the constants. -/
theorem matrixCoefficient_unit (φ : Module.Dual k k) (c : k) :
    FDComod.matrixCoefficient (FDComod.unitObj k H) (φ ⊗ₜ c) = algebraMap k H (φ c) := by
  rw [FDComod.matrixCoefficient_tmul]
  change TensorProduct.lid k H (φ.rTensor H (c ⊗ₜ (1 : H))) = _
  simp [Algebra.algebraMap_eq_smul_one]

open AddMonoidAlgebra in
/-- The one-dimensional representation of the multiplicative group by the character `n`. -/
abbrev charRep (k : Type u) [Field k] (n : ℤ) : FDComod k k[ℤ] where
  carrier := k
  coact := (TensorProduct.mk k k k[ℤ]).flip (single n 1)
  coassoc := by
    ext
    simp
  counit := by
    ext
    simp

open AddMonoidAlgebra in
/-- The coefficient of the character `n` is that character. -/
theorem matrixCoefficient_charRep (n : ℤ) (φ : Module.Dual k k) (c : k) :
    FDComod.matrixCoefficient (charRep k n) (φ ⊗ₜ c) = single n (φ c) := by
  rw [FDComod.matrixCoefficient_tmul]
  change TensorProduct.lid k k[ℤ] (φ.rTensor k[ℤ] (c ⊗ₜ single n 1)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_single, smul_eq_mul, mul_one]

open AddMonoidAlgebra in
/-- The dual of the character `n` is the character `-n`. -/
theorem dual_charRep (n : ℤ) (φ : Module.Dual k k) :
    (FDComod.dual (charRep k n)).coact φ = φ ⊗ₜ single (-n) 1 := by
  change FDComod.dualCoact (charRep k n) φ = _
  apply (dualTensorHomEquiv k k k[ℤ]).injective
  simp only [FDComod.dualCoact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.llcomp_apply, TensorProduct.curry_apply]
  change HopfAlgebra.antipode k (FDComod.matrixCoefficient (charRep k n) (φ ⊗ₜ c)) = _
  rw [matrixCoefficient_charRep, antipode_single]
  change single (-n) (φ c) = dualTensorHom k k k[ℤ] (φ ⊗ₜ single (-n) 1) c
  rw [dualTensorHom_apply, smul_single, smul_eq_mul, mul_one]

open Classical AddMonoidAlgebra in
/-- The functions on the multiplicative group are the sum of the coefficients of its characters. -/
theorem bijective_matrixCoefficientSum_characters :
    Function.Bijective (Comod.Hom.toLinearMap
      (FDComod.matrixCoefficientSum fun n : ULift.{u} ℤ => charRep k n.down)) := by
  let : DecidableEq (ULift.{u} ℤ) := fun a b => Classical.propDecidable (a = b)
  let V : ULift.{u} ℤ → FDComod k k[ℤ] := fun n => charRep k n.down
  let f := DirectSum.toModule k (ULift.{u} ℤ) k[ℤ] fun i => FDComod.matrixCoefficient (V i)
  let g : k[ℤ] →ₗ[k] ⨁ i : ULift.{u} ℤ, Module.Dual k (V i) ⊗[k] V i :=
    Finsupp.linearCombination k (fun n : ℤ =>
      DirectSum.lof k (ULift.{u} ℤ) (fun i => Module.Dual k (V i) ⊗[k] V i) ⟨n⟩
        ((LinearMap.id : k →ₗ[k] k) ⊗ₜ[k] (1 : k))) ∘ₗ (coeffLinearEquiv k).toLinearMap
  have hg : ∀ (n : ℤ) (c : k), g (single n c) =
      c • DirectSum.lof k (ULift.{u} ℤ) (fun i => Module.Dual k (V i) ⊗[k] V i) ⟨n⟩
        ((LinearMap.id : k →ₗ[k] k) ⊗ₜ[k] (1 : k)) := fun n c => by
    simp [g, -LaurentPolynomial.single_eq_C_mul_T]
  have hgf : ∀ x, g (f x) = x := fun x => by
    refine LinearMap.congr_fun (?_ : g ∘ₗ f = LinearMap.id) x
    refine DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun φ c => ?_
    simp only [LinearMap.comp_apply, f, DirectSum.toModule_lof, LinearMap.id_apply]
    rw [matrixCoefficient_charRep, hg, ← map_smul]
    congr 1
    show φ c • ((LinearMap.id : k →ₗ[k] k) ⊗ₜ[k] (1 : k)) = (φ : k →ₗ[k] k) ⊗ₜ[k] (c : k)
    have hφ : φ 1 • (LinearMap.id : k →ₗ[k] k) = φ := LinearMap.ext_ring (by simp)
    conv_rhs => rw [← hφ, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_smul]
    congr 1
    show (φ : k →ₗ[k] k) c * 1 = (φ : k →ₗ[k] k) 1 * (c : k)
    have := LinearMap.map_smul (φ : k →ₗ[k] k) (c : k) 1
    simpa [mul_comm] using this
  show Function.Bijective f
  refine ⟨fun x y h => by rw [← hgf x, ← hgf y]; exact congrArg g h, fun a => ?_⟩
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ x y⟩
  | single n c =>
    refine ⟨DirectSum.lof k (ULift.{u} ℤ) (fun i => Module.Dual k (V i) ⊗[k] V i) ⟨n⟩
      ((LinearMap.id : k →ₗ[k] k) ⊗ₜ[k] c), ?_⟩
    exact (DirectSum.toModule_lof k _ _).trans (matrixCoefficient_charRep n LinearMap.id c)

/-- The linear form on `ℚ[ℤ]` reading the coefficient of the character `1`. -/
def readOne : AddMonoidAlgebra ℚ ℤ →ₗ[ℚ] ℚ :=
  Finsupp.lapply 1 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- A sum of standard characters is not the trivial representation. -/
theorem exists_directSum_not_trivial :
    ∃ (N : Bool → Comod.{0, 0, 0} ℚ (AddMonoidAlgebra ℚ ℤ)) (x : Comod.directSum N),
      (Comod.directSum N).coact x ≠ x ⊗ₜ 1 := by
  classical
  refine ⟨fun _ => (charRep ℚ 1).toComod,
    DirectSum.lof ℚ Bool (fun _ => (charRep ℚ 1).toComod) true (1 : ℚ), fun h => ?_⟩
  have h1 := (Comod.directSumCoact_lof (fun _ : Bool => (charRep ℚ 1).toComod) true
    (1 : ℚ)).symm.trans h
  have h2 : DirectSum.lof ℚ Bool (fun _ => ℚ) true 1 ⊗ₜ[ℚ] AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) =
      DirectSum.lof ℚ Bool (fun _ => ℚ) true 1 ⊗ₜ[ℚ] (1 : AddMonoidAlgebra ℚ ℤ) := h1
  have h3 := congrArg (fun t => readOne (TensorProduct.lid ℚ (AddMonoidAlgebra ℚ ℤ)
    ((DirectSum.component ℚ Bool (fun _ => ℚ) true).rTensor _ t))) h2
  simp [readOne, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T] at h3

end RegularRepresentationTests

end RegularTests
