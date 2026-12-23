import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne.Complex
import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Kaehler.Polynomial

universe u

open CategoryTheory TensorProduct KaehlerDifferential MvPolynomial

noncomputable section

/-- `𝔽₂[X₀, X₁]`, the coordinate ring of `𝔸²_{𝔽₂}`. -/
abbrev P2 : Type := MvPolynomial (Fin 2) (ZMod 2)

/-- Left multiplication by `e₁` on `⋀(P2²)`, basis `1, e₁, e₂, e₁e₂`. -/
def eOne : Matrix (Fin 4) (Fin 4) P2 := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- Left multiplication by `e₂` on `⋀(P2²)`, basis `1, e₁, e₂, e₁e₂`. -/
def eTwo : Matrix (Fin 4) (Fin 4) P2 := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]

theorem eOne_mul_eOne : eOne * eOne = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [eOne, Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Fin.sum_univ_four, mul_zero, Matrix.cons_val_one, mul_one, add_zero,
      Matrix.cons_val, coeff_zero, Matrix.zero_apply, Fin.mk_one, Fin.reduceFinMk]

theorem eTwo_mul_eTwo : eTwo * eTwo = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [eTwo, Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Fin.sum_univ_four, mul_zero, Matrix.cons_val_one, add_zero,
      Matrix.cons_val, mul_one, coeff_zero, Matrix.zero_apply, Fin.mk_one, mul_neg, neg_zero,
      Fin.reduceFinMk]

theorem eTwo_mul_eOne : eTwo * eOne = -(eOne * eTwo) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [eTwo, eOne, Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Fin.sum_univ_four, mul_zero, Matrix.cons_val_one, mul_one, add_zero,
      Matrix.cons_val, coeff_zero, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.vecMul_cons, Matrix.head_cons, zero_smul, Matrix.tail_cons, Matrix.empty_vecMul,
      one_smul, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.neg_apply, Pi.zero_apply,
      neg_zero, Fin.mk_one, Fin.reduceFinMk, coeff_neg, ZMod.neg_eq_self_mod_two]

/-- The `i`-th coordinate `Ω[P2⁄𝔽₂] → P2` in the basis `dX₀, dX₁`. -/
def coordD (i : Fin 2) : Ω[P2⁄ZMod 2] →ₗ[P2] P2 :=
  Finsupp.lapply i ∘ₗ (mvPolynomialBasis (ZMod 2) (Fin 2)).repr.toLinearMap

/-- `dX₀ ↦ e₁`, `dX₁ ↦ e₂`. -/
def wedgeRep : Ω[P2⁄ZMod 2] →ₗ[P2] Matrix (Fin 4) (Fin 4) P2 :=
  (coordD 0).smulRight eOne + (coordD 1).smulRight eTwo

theorem wedgeRep_sq (m : Ω[P2⁄ZMod 2]) : wedgeRep m * wedgeRep m = 0 := by
  simp only [wedgeRep, LinearMap.add_apply, LinearMap.smulRight_apply, add_mul, mul_add,
    smul_mul_smul_comm, eOne_mul_eOne, eTwo_mul_eTwo, eTwo_mul_eOne, smul_zero, zero_add,
    add_zero, smul_neg]
  rw [mul_comm (coordD 1 m) (coordD 0 m), neg_add_cancel]

theorem wedgeRep_D_X_zero : wedgeRep (D (ZMod 2) P2 (X 0)) = eOne := by
  simp only [wedgeRep, coordD, Fin.isValue, LinearMap.add_apply, LinearMap.coe_smulRight,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, mvPolynomialBasis_repr_D_X,
      Finsupp.lapply_apply, Finsupp.single_eq_same, one_smul, ne_eq, one_ne_zero, not_false_eq_true,
      Finsupp.single_eq_of_ne, zero_smul, add_zero]

theorem wedgeRep_D_X_one : wedgeRep (D (ZMod 2) P2 (X 1)) = eTwo := by
  simp only [wedgeRep, coordD, Fin.isValue, LinearMap.add_apply, LinearMap.coe_smulRight,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, mvPolynomialBasis_repr_D_X,
      Finsupp.lapply_apply, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
      zero_smul, Finsupp.single_eq_same, one_smul, zero_add]

namespace KaehlerDifferential

section General

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- `d(b da) = db ∧ da`. -/
theorem exteriorD_smul_D (a b : R) :
    exteriorD k R (b • D k R a) =
      ExteriorAlgebra.ι R (D k R b) * ExteriorAlgebra.ι R (D k R a) := by
  have h : b • D k R a = quotKerTotalEquiv k R ((kerTotal k R).mkQ (Finsupp.single a b)) := by
    change b • D k R a = Finsupp.linearCombination R (D k R) (Finsupp.single a b)
    rw [Finsupp.linearCombination_single]
  rw [h]
  simp only [exteriorD, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.mkQ_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply, exteriorDFinsupp,
    Finsupp.lsum_single, LinearMap.mulRight_apply, Derivation.coeFn_coe]

/-- Exact forms are closed: `d(df) = 0`. -/
theorem D_mem_closedForms (f : R) : D k R f ∈ closedForms k R := by
  rw [closedForms, LinearMap.mem_ker, ← one_smul R (D k R f), exteriorD_smul_D,
    Derivation.map_one_eq_zero, map_zero, zero_mul]

/-- `O_X` acts on `Ω¹_{X'/S,cl}` through `p`-th powers: `f · ω = fᵖ ω`. -/
theorem untwist_smul {p : ℕ} [Fact p.Prime] [CharP R p] (r : R) (ω : closedFormsTwist k R p) :
    FrobeniusTwist.untwist k R p ((r • ω : closedFormsTwist k R p) : FrobeniusTwist k R p) =
      r ^ p • FrobeniusTwist.untwist k R p ω :=
  rfl

/-- `ω ∈ Ω¹_{X'/S,cl}` iff its underlying form in `Ω¹_{X/S}` is closed. -/
theorem mem_closedFormsTwist_iff {p : ℕ} [Fact p.Prime] [CharP R p] (ω : FrobeniusTwist k R p) :
    ω ∈ closedFormsTwist k R p ↔ FrobeniusTwist.untwist k R p ω ∈ closedForms k R :=
  Iff.rfl

end General

/-- `x₀ dx₁` is not closed on `𝔸²_{𝔽₂}`: `d(x₀ dx₁) = dx₀ ∧ dx₁ ≠ 0`. -/
theorem X_smul_D_X_notMem_closedForms :
    (X 0 : P2) • D (ZMod 2) P2 (X 1) ∉ closedForms (ZMod 2) P2 := by
  intro h
  rw [closedForms, LinearMap.mem_ker, exteriorD_smul_D] at h
  have h' := congrArg (ExteriorAlgebra.lift P2 ⟨wedgeRep, wedgeRep_sq⟩) h
  rw [map_mul, map_zero, ExteriorAlgebra.lift_ι_apply, ExteriorAlgebra.lift_ι_apply,
    wedgeRep_D_X_zero, wedgeRep_D_X_one] at h'
  have := congrFun (congrFun h' 3) 0
  simp only [eOne, eTwo, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.sum_univ_four, mul_zero, add_zero, mul_one, zero_add, Matrix.zero_apply,
      one_ne_zero] at this

/-- The twisted `x₀ dx₁` on `𝔸²_{𝔽₂}` is not in `Ω¹_{X'/S,cl}`. -/
theorem X_smul_D_X_notMem_closedFormsTwist :
    (((X 0 : P2) • D (ZMod 2) P2 (X 1) : Ω[P2⁄ZMod 2]) : FrobeniusTwist (ZMod 2) P2 2) ∉
      closedFormsTwist (ZMod 2) P2 2 :=
  fun h => X_smul_D_X_notMem_closedForms h

/-- The closed form `X₀ dX₀ = X₀^(2-1) dX₀` on `𝔸²_{𝔽₂}`, in `Ω¹_{X'/S,cl}`. -/
def xDx : closedFormsTwist (ZMod 2) P2 2 :=
  ⟨(((X 0 : P2) ^ (2 - 1) • D (ZMod 2) P2 (X 0) : Ω[P2⁄ZMod 2]) : FrobeniusTwist (ZMod 2) P2 2), by
    show exteriorD (ZMod 2) P2 ((X 0 : P2) ^ (2 - 1) • D (ZMod 2) P2 (X 0)) = 0
    rw [exteriorD_smul_D, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ExteriorAlgebra.ι_sq_zero]⟩

/-- A Cartier operator on `𝔸²_{𝔽₂}` is not zero: `C(x₀ dx₀) = dx₀ ≠ 0`. -/
theorem CartierOperator.toLinearMap_ne_zero (C : CartierOperator (ZMod 2) P2 2) :
    C.toLinearMap ≠ 0 := by
  intro h0
  have h := C.map_eq_D (X 0) xDx rfl
  rw [h0, LinearMap.zero_apply] at h
  exact (mvPolynomialBasis (ZMod 2) (Fin 2)).ne_zero 0
    (by rw [mvPolynomialBasis_apply]; exact h.symm)

end KaehlerDifferential

section Nabla

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The p-Lie algebra of `μ_p`: `R` with `x ↦ xᵖ`. -/
abbrev muPLieAlgebra (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    PLieAlgebra R p where
  carrier := ModuleCat.of R R
  finitePresentation := inferInstanceAs (Module.FinitePresentation R R)
  pMap :=
    { toFun := fun x : R => x ^ p
      map_add' := fun _ _ => add_pow_char ..
      map_smul' := fun r x => by simp only [smul_eq_mul, mul_pow, frobenius_def] }

/-- The p-Lie algebra of `α_p`: `R` with `x ↦ 0`. -/
abbrev alphaPLieAlgebra (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    PLieAlgebra R p where
  carrier := ModuleCat.of R R
  finitePresentation := inferInstanceAs (Module.FinitePresentation R R)
  pMap := 0

/-- On an exact form, `∇(n ⊗ df) = -(n^(p) ⊗ df)` (`C` kills exact forms). -/
theorem PLieAlgebra.nabla_tmul_of_exact (L : PLieAlgebra R p) (C : CartierOperator k R p)
    (n : L.carrier) (ω : closedFormsTwist k R p) (f : R)
    (hf : D k R f = FrobeniusTwist.untwist k R p ω) :
    L.nabla C (n ⊗ₜ ω) = -(L.pMap n ⊗ₜ D k R f) := by
  simp only [PLieAlgebra.nabla, PLieAlgebra.nablaOne, AddMonoidHom.sub_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, liftAddHom_tmul,
    AddMonoidHom.mk'_apply, (C.map_eq_zero_iff ω).2 ⟨f, hf⟩, tmul_zero, zero_sub, ← hf]

/-- For `μ_p` (`n^(p) = nᵖ`): `∇(n ⊗ ω) = n ⊗ Cω - nᵖ ⊗ ω`; on `n = 1`, `∇ = C - 1`. -/
theorem PLieAlgebra.nabla_mu_tmul (C : CartierOperator k R p) (n : R)
    (ω : closedFormsTwist k R p) :
    (muPLieAlgebra R p).nabla C (n ⊗ₜ ω) =
      n ⊗ₜ C.toLinearMap ω - (n ^ p) ⊗ₜ FrobeniusTwist.untwist k R p ω := by
  simp only [PLieAlgebra.nabla, PLieAlgebra.nablaOne, AddMonoidHom.sub_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, liftAddHom_tmul,
    AddMonoidHom.mk'_apply, muPLieAlgebra]
  rfl

/-- For `α_p` (zero p-map): `∇ = 1 ⊗ C`. -/
theorem PLieAlgebra.nabla_alpha_tmul (C : CartierOperator k R p) (n : R)
    (ω : closedFormsTwist k R p) :
    (alphaPLieAlgebra R p).nabla C (n ⊗ₜ ω) = n ⊗ₜ C.toLinearMap ω := by
  simp only [PLieAlgebra.nabla, PLieAlgebra.nablaOne, AddMonoidHom.sub_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, liftAddHom_tmul,
    AddMonoidHom.mk'_apply, alphaPLieAlgebra, LinearMap.zero_apply, zero_tmul, sub_zero]

/-- `U^•(N)` is supported in degrees `0` and `1`: zero in degrees `2` and `-1`. -/
theorem PLieAlgebra.uComplex_isZero_X (L : PLieAlgebra R p) (C : CartierOperator k R p) :
    Limits.IsZero ((L.uComplex C).X 2) ∧ Limits.IsZero ((L.uComplex C).X (-1)) :=
  ⟨HomologicalComplex.isZero_double_X _ _ _ (by decide) (by decide),
    HomologicalComplex.isZero_double_X _ _ _ (by decide) (by decide)⟩

/-- The differential `U⁰ → U¹` is `∇`. -/
theorem PLieAlgebra.uComplex_d (L : PLieAlgebra R p) (C : CartierOperator k R p) :
    (L.uComplex C).d 0 1 =
      (HomologicalComplex.doubleXIso₀ (AddCommGrpCat.ofHom (L.nabla C))
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).hom ≫
        AddCommGrpCat.ofHom (L.nabla C) ≫
          (HomologicalComplex.doubleXIso₁ (AddCommGrpCat.ofHom (L.nabla C))
            (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv :=
  HomologicalComplex.double_d _ _ _

end Nabla

section VComplex

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- `φ = φ₀ - φ₁` on `B`-points: `φ(t)(y) = t(ψ y) - t(y)ᵖ`. -/
theorem Module.vectorGroupPhiNatTrans_app_apply (M : Type u) [AddCommGroup M] [Module R M]
    (ψ : Module.Dual R M →ₛₗ[frobenius R p] Module.Dual R M) (B : CommAlgCat.{u} R)
    (t : Module.Dual R M →ₗ[R] B) (y : Module.Dual R M) :
    (show Module.Dual R M →ₛₗ[(algebraMap R B).comp (frobenius R p)] B from
        ((Module.vectorGroupPhiNatTrans R M p ψ).app B).hom t) y = t (ψ y) - t y ^ p :=
  rfl

variable (A : Type u) [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A]

/-- `V^•(N^D)` is supported in degrees `0` and `1`: zero in degrees `2` and `-1`. -/
theorem HopfAlgebra.vComplex_isZero_X :
    Limits.IsZero ((HopfAlgebra.vComplex R A p).X 2) ∧
      Limits.IsZero ((HopfAlgebra.vComplex R A p).X (-1)) :=
  ⟨HomologicalComplex.isZero_double_X _ _ _ (by decide) (by decide),
    HomologicalComplex.isZero_double_X _ _ _ (by decide) (by decide)⟩

/-- The differential `V⁰ → V¹` is `φ = φ₀ - φ₁`, where `φ₀` is the transpose of the `p`-map. -/
theorem HopfAlgebra.vComplex_d :
    (HopfAlgebra.vComplex R A p).d 0 1 =
      (HomologicalComplex.doubleXIso₀
          (Module.vectorGroupPhiNatTrans R _ p (HopfAlgebra.tangentPMap R A p))
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).hom ≫
        Module.vectorGroupPhiNatTrans R _ p (HopfAlgebra.tangentPMap R A p) ≫
          (HomologicalComplex.doubleXIso₁
            (Module.vectorGroupPhiNatTrans R _ p (HopfAlgebra.tangentPMap R A p))
            (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv :=
  HomologicalComplex.double_d _ _ _

variable {R A}

omit [CharP R p] [Coalgebra.IsCocomm R A] in
/-- Functionals on `A` are evaluated at a character of `N`, a group-like element, multiplicatively
for the convolution product. -/
theorem GroupLike.conv_pow_apply (g : GroupLike R A) (f : WithConv (A →ₗ[R] R)) (n : ℕ) :
    (f ^ n) (g : A) = f g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, LinearMap.convOne_apply, g.2.counit_eq_one, map_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, LinearMap.convMul_apply, g.2.comul_eq_tmul_self, ← ih]
    rfl

/-- `φ₀` and `φ₁` agree on the image of `λ(N) : N^D → ω_N`: on `R`-points the Cartier dual of `N`
lies in the kernel of `V⁰ → V¹`. -/
theorem HopfAlgebra.tangentPMap_cartierDualToCotangent (g : Additive (GroupLike R A))
    (y : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    HopfAlgebra.tangentPMap R A p y (HopfAlgebra.cartierDualToCotangent R A g) =
      y (HopfAlgebra.cartierDualToCotangent R A g) ^ p := by
  have h (g : GroupLike R A) : Bialgebra.CotangentSpace.proj R A g =
      HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul g) := by
    simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk,
      g.2.counit_eq_one, map_one]
    rfl
  have h1 : HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul 1) = 0 :=
    (Ideal.toCotangent_eq_zero _ _).2 (by simp)
  have hp (g : GroupLike R A) :
      (WithConv.toConv (y ∘ₗ Bialgebra.CotangentSpace.proj R A) ^ p) (g : A) =
        y (HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul g)) ^ p := by
    rw [← h]
    exact GroupLike.conv_pow_apply g _ p
  have h2 := hp 1
  rw [h1, map_zero, zero_pow (Fact.out : p.Prime).ne_zero] at h2
  refine Eq.trans ?_ (hp g.toMul)
  exact (map_sub _ _ _).trans ((congrArg _ h2).trans (sub_zero _))

/-- For `N = μ₃` over `𝔽₃` the map `φ : V⁰ → V¹` is not injective on `𝔽₃`-points: its kernel contains
the non-zero image of a character of `μ₃`.
Catches `φ₀ = 0`, for which `φ` is injective on the points with values in a field. -/
theorem HopfAlgebra.exists_vectorGroupPhi_muThree_eq_zero :
    ∃ t : Module.Dual (ZMod 3) (Bialgebra.CotangentSpace (ZMod 3) MuThree) →ₗ[ZMod 3] ZMod 3,
      t ≠ 0 ∧ Module.vectorGroupPhi (ZMod 3) (Bialgebra.CotangentSpace (ZMod 3) MuThree) 3
        (HopfAlgebra.tangentPMap (ZMod 3) MuThree 3) (CommAlgCat.of (ZMod 3) (ZMod 3)) t = 0 := by
  let x := HopfAlgebra.cartierDualToCotangent (ZMod 3) MuThree (Additive.ofMul muThreeGroupLike)
  refine ⟨Module.Dual.eval (ZMod 3) _ x, fun h => ?_, LinearMap.ext fun y => ?_⟩
  · obtain ⟨y, hy⟩ := Module.Projective.exists_dual_ne_zero (ZMod 3)
      Bialgebra.cotangentSpace_muThree_ne_zero
    exact hy (DFunLike.congr_fun h y)
  · change HopfAlgebra.tangentPMap (ZMod 3) MuThree 3 y x - y x ^ 3 = 0
    rw [HopfAlgebra.tangentPMap_cartierDualToCotangent, sub_self]

end VComplex

namespace KaehlerDifferential.AffineLine

open Polynomial (contract divX coeff_contract coeff_divX coeff_C_mul_X_pow coeff_X_pow_mul'
  coeff_derivative derivative derivative_add derivative_mul derivative_monomial)

/-- `𝔽₂[X]`, the coordinate ring of `𝔸¹_{𝔽₂}`. -/
abbrev A1 : Type := Polynomial (ZMod 2)

/-- The Cartier operator on coefficients: `g ↦ Σⱼ g_{2j+1} Xʲ`. -/
def cartFun (g : A1) : A1 := contract 2 (divX g)

theorem coeff_cartFun (g : A1) (j : ℕ) : (cartFun g).coeff j = g.coeff (2 * j + 1) := by
  rw [cartFun, coeff_contract two_ne_zero, coeff_divX, mul_comm]

/-- `cartFun` as an additive map. -/
def cart : A1 →+ A1 where
  toFun := cartFun
  map_zero' := by ext j; simp only [coeff_cartFun, Polynomial.coeff_zero]
  map_add' f g := by ext j; simp only [coeff_cartFun, Polynomial.coeff_add]

theorem coeff_cart (g : A1) (j : ℕ) : (cart g).coeff j = g.coeff (2 * j + 1) :=
  coeff_cartFun g j

theorem zmod_two_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

theorem natCast_odd_add_one (j : ℕ) : ((2 * j + 1 : ℕ) : ZMod 2) + 1 = 0 := by
  have h : ((2 * j + 1 : ℕ) : ZMod 2) + 1 = ((2 * (j + 1) : ℕ) : ZMod 2) := by push_cast; ring
  rw [h, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

theorem natCast_even_add_one (j : ℕ) : ((2 * j : ℕ) : ZMod 2) + 1 = 1 := by
  rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- Law (i) on coefficients: `C(f² g) = f C(g)`. -/
theorem cart_sq_mul (f g : A1) : cart (f ^ 2 * g) = f * cart g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [add_pow_char, add_mul, map_add, h₁, h₂, add_mul]
  | monomial n a =>
    ext j
    rw [coeff_cart, Polynomial.monomial_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', pow_two, zmod_two_mul_self]
    by_cases hn : n ≤ j
    · rw [if_pos (by omega), if_pos hn, coeff_cart]
      congr 2
      omega
    · rw [if_neg (by omega), if_neg hn]

/-- `C` kills exact forms: `C(f' dX) = 0`. -/
theorem cart_derivative (f : A1) : cart (derivative f) = 0 := by
  ext j
  rw [coeff_cart, coeff_derivative, natCast_odd_add_one, mul_zero, Polynomial.coeff_zero]

/-- Law (ii) on coefficients: `C(g dX) = 0` iff `g dX` is exact. -/
theorem cart_eq_zero_iff (g : A1) : cart g = 0 ↔ ∃ f : A1, derivative f = g := by
  refine ⟨fun h => ⟨Polynomial.X * g, ?_⟩, fun ⟨f, hf⟩ => hf ▸ cart_derivative f⟩
  ext n
  rw [coeff_derivative, Polynomial.coeff_X_mul]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [natCast_even_add_one, mul_one]
  · have hj := congrArg (fun q : A1 => q.coeff j) h
    simp only [coeff_cart, Polynomial.coeff_zero] at hj
    rw [hj, zero_mul]

/-- Law (iii) on coefficients: `C(f f' dX) = f' dX`. -/
theorem cart_mul_derivative (f : A1) : cart (f * derivative f) = derivative f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    have e : (f₁ + f₂) * derivative (f₁ + f₂) =
        f₁ * derivative f₁ + f₂ * derivative f₂ + derivative (f₁ * f₂) := by
      rw [derivative_add, derivative_mul]; ring
    rw [e, map_add, map_add, h₁, h₂, cart_derivative, add_zero, derivative_add]
  | monomial n a =>
    ext j
    have e : Polynomial.C a * Polynomial.X ^ n * (Polynomial.C (a * n) * Polynomial.X ^ (n - 1)) =
        Polynomial.C (a * (a * n)) * Polynomial.X ^ (n + (n - 1)) := by
      rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul, pow_add]; ring
    rw [coeff_cart, derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, e, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ← mul_assoc,
      zmod_two_mul_self]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_tsub, add_zero, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or, one_ne_zero, and_false, ↓reduceIte, Nat.cast_zero, mul_zero, ite_self]
    · by_cases hj : j = n - 1
      · rw [if_pos (by omega), if_pos hj]
      · rw [if_neg (by omega), if_neg hj]

/-- The Cartier operator of `X = 𝔸¹_{𝔽₂}` as an additive map: `ω = g dX ↦ (cart g) dX`. -/
def cartierAdd : closedFormsTwist (ZMod 2) A1 2 →+ Ω[A1⁄ZMod 2] :=
  (polynomialEquiv (ZMod 2)).symm.toLinearMap.toAddMonoidHom.comp <| cart.comp <|
    (polynomialEquiv (ZMod 2)).toLinearMap.toAddMonoidHom.comp <|
      (FrobeniusTwist.untwist (ZMod 2) A1 2).comp
        (closedFormsTwist (ZMod 2) A1 2).subtype.toAddMonoidHom

theorem cartierAdd_apply (ω : closedFormsTwist (ZMod 2) A1 2) :
    cartierAdd ω = (polynomialEquiv (ZMod 2)).symm
      (cart (polynomialEquiv (ZMod 2) (FrobeniusTwist.untwist (ZMod 2) A1 2 ω))) :=
  rfl

/-- The Cartier operator `Ω¹_{X'/S,cl} → Ω¹_{X/S}` of `X = 𝔸¹_{𝔽₂}`, `O_X`-linear (law (i)). -/
def cartierMap : closedFormsTwist (ZMod 2) A1 2 →ₗ[A1] Ω[A1⁄ZMod 2] where
  toFun := cartierAdd
  map_add' := cartierAdd.map_add
  map_smul' r ω := by
    rw [RingHom.id_apply, cartierAdd_apply, cartierAdd_apply, untwist_smul, map_smul,
      smul_eq_mul, cart_sq_mul, ← smul_eq_mul, map_smul]

/-- The Cartier operator of the affine line `𝔸¹_{𝔽₂} = Spec 𝔽₂[X]` over the perfect field `𝔽₂`
(Milne ADT III 5.8, p. 270): `C(g dX) = (Σⱼ g_{2j+1} Xʲ) dX`, so `C(X dX) = dX`, `C(dX) = 0`. -/
def cartierOperator : CartierOperator (ZMod 2) A1 2 where
  toLinearMap := cartierMap
  map_eq_zero_iff ω := by
    rw [show cartierMap ω = cartierAdd ω from rfl, cartierAdd_apply,
      LinearEquiv.map_eq_zero_iff, cart_eq_zero_iff]
    refine exists_congr fun f => ?_
    rw [← polynomialEquiv_D, (polynomialEquiv (ZMod 2)).injective.eq_iff]
  map_eq_D f ω h := by
    rw [show cartierMap ω = cartierAdd ω from rfl, cartierAdd_apply, h, map_smul,
      smul_eq_mul, show 2 - 1 = 1 from rfl, pow_one, polynomialEquiv_D, cart_mul_derivative,
      LinearEquiv.symm_apply_eq, polynomialEquiv_D]

/-- The closed form `X dX = X^(2-1) dX` on `𝔸¹_{𝔽₂}`, in `Ω¹_{X'/S,cl}`. -/
def xDX : closedFormsTwist (ZMod 2) A1 2 :=
  ⟨(((Polynomial.X : A1) ^ (2 - 1) • D (ZMod 2) A1 Polynomial.X : Ω[A1⁄ZMod 2]) :
      FrobeniusTwist (ZMod 2) A1 2), by
    show exteriorD (ZMod 2) A1 ((Polynomial.X : A1) ^ (2 - 1) • D (ZMod 2) A1 Polynomial.X) = 0
    rw [exteriorD_smul_D, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ExteriorAlgebra.ι_sq_zero]⟩

/-- Non-degeneracy: `C(X dX) = dX ≠ 0` on `𝔸¹_{𝔽₂}`. -/
theorem cartierOperator_toLinearMap_ne_zero : cartierOperator.toLinearMap ≠ 0 := by
  intro h0
  have h := cartierOperator.map_eq_D Polynomial.X xDX rfl
  rw [h0, LinearMap.zero_apply, eq_comm, ← (polynomialEquiv (ZMod 2)).map_eq_zero_iff,
    polynomialEquiv_D, Polynomial.derivative_X] at h
  exact one_ne_zero h

end KaehlerDifferential.AffineLine
