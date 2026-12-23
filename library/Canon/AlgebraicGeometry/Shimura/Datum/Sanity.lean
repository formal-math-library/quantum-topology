import Canon.AlgebraicGeometry.Shimura.Datum
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section

open CategoryTheory TensorProduct

local notation "𝔸f" => CommAlgCat.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)

namespace ShimuraDatum.Sanity

open ShimuraDatum

/-- The trivial torus `A ↦ 1`. -/
abbrev trivialTorus : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} :=
  (Functor.const _).obj (CommGrpCat.of PUnit)

/-- The trivial homomorphism `h = 1 : 𝕊 → G_ℝ`. -/
def trivialHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) : DeligneHom G where
  hom :=
    { app := fun _ => GrpCat.ofHom 1
      naturality := fun _ _ f => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        (map_one ((restrictScalarsReal ⋙ G).map f).hom).symm) }

/-- The trivial group functor is a torus (split over `ℚ`, of rank `0`). -/
theorem isTorus_trivialTorus : AlgebraicTorus.IsTorus trivialTorus := by
  refine ⟨⟨CommAlgCat.of ℚ ℚ, ⟨{ homEquiv := ?_, homEquiv_comp := fun _ _ => rfl }⟩⟩,
    ℚ, inferInstance, inferInstance, 0, inferInstance, inferInstance, ?_, ?_⟩
  · exact
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ _)
        left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }
  · exact fun R _ _ _ _ =>
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _ }
  · intros
    exact funext fun i => i.elim0

section Gaussian

open QuadraticAlgebra MvPolynomial

instance fact_gauss : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- `ℚ(i) = ℚ[ω]/(ω² + 1)`. -/
abbrev Gauss : Type := QuadraticAlgebra ℚ (-1) 0

/-- The `ℚ`-algebra structure of `QuadraticAlgebra`, preferred to the one through `Field`. -/
instance (priority := high) algebraGauss : Algebra ℚ Gauss := QuadraticAlgebra.instAlgebra

theorem omega_mul_omega_gauss : (ω : Gauss) * ω = -1 := by
  ext <;> simp only [re_mul, omega_re, mul_zero, omega_im, mul_one, zero_add, re_neg, re_one,
      im_mul, add_zero, im_neg, im_one, neg_zero]

/-- `T = Res_{ℚ(i)/ℚ} 𝔾_m`, `A ↦ (ℚ(i) ⊗ A)ˣ`. -/
abbrev gaussTorus : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} := AlgebraicTorus.weilRestrictionGm Gauss

section Coordinates

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- The coordinate `re` of `x = 1 ⊗ re x + ω ⊗ im x` in `ℚ(i) ⊗ A`. -/
def reT : Gauss ⊗[ℚ] A →ₗ[ℚ] A := TensorProduct.lid ℚ A ∘ₗ (reₗ (-1 : ℚ) 0).rTensor A

/-- The coordinate `im` of `x = 1 ⊗ re x + ω ⊗ im x` in `ℚ(i) ⊗ A`. -/
def imT : Gauss ⊗[ℚ] A →ₗ[ℚ] A := TensorProduct.lid ℚ A ∘ₗ (imₗ (-1 : ℚ) 0).rTensor A

theorem reT_tmul (q : Gauss) (a : A) : reT (q ⊗ₜ a) = q.re • a := by
  simp only [reT, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.rTensor_tmul, reₗ_apply, lid_tmul]

theorem imT_tmul (q : Gauss) (a : A) : imT (q ⊗ₜ a) = q.im • a := by
  simp only [imT, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.rTensor_tmul, imₗ_apply, lid_tmul]

theorem eq_tmul_add (x : Gauss ⊗[ℚ] A) : x = 1 ⊗ₜ reT x + ω ⊗ₜ imT x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero, add_zero]
  | tmul q a =>
    rw [reT_tmul, imT_tmul, ← smul_tmul, ← smul_tmul, ← add_tmul]
    congr 1
    ext <;> simp only [Rat.smul_one_eq_cast, re_add, re_ratCast, Rat.cast_eq_id, id_eq, re_smul,
        omega_re, smul_eq_mul, mul_zero, add_zero, im_add, im_ratCast, im_smul, omega_im, mul_one,
        zero_add]
  | add x y hx hy =>
    rw [map_add, map_add, tmul_add, tmul_add]
    exact (congrArg₂ (· + ·) hx hy).trans (by abel)

theorem reT_mk (a b : A) : reT ((1 : Gauss) ⊗ₜ[ℚ] a + ω ⊗ₜ b) = a := by
  simp only [map_add, reT_tmul, re_one, one_smul, omega_re, zero_smul, add_zero]

theorem imT_mk (a b : A) : imT ((1 : Gauss) ⊗ₜ[ℚ] a + ω ⊗ₜ b) = b := by
  simp only [map_add, imT_tmul, im_one, zero_smul, omega_im, one_smul, zero_add]

theorem mk_mul_mk (a b c d : A) :
    ((1 : Gauss) ⊗ₜ[ℚ] a + ω ⊗ₜ b) * (1 ⊗ₜ c + ω ⊗ₜ d) =
      1 ⊗ₜ (a * c - b * d) + ω ⊗ₜ (a * d + b * c) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    omega_mul_omega_gauss, neg_tmul, tmul_sub, tmul_add]
  abel

theorem reT_one : reT (1 : Gauss ⊗[ℚ] A) = 1 := by
  rw [Algebra.TensorProduct.one_def, reT_tmul]
  simp only [re_one, one_smul]

theorem reT_mul (x y : Gauss ⊗[ℚ] A) : reT (x * y) = reT x * reT y - imT x * imT y := by
  conv_lhs => rw [eq_tmul_add x, eq_tmul_add y, mk_mul_mk, reT_mk]

theorem imT_mul (x y : Gauss ⊗[ℚ] A) : imT (x * y) = reT x * imT y + imT x * reT y := by
  conv_lhs => rw [eq_tmul_add x, eq_tmul_add y, mk_mul_mk, imT_mk]

theorem reT_val_mul_inv (u : (Gauss ⊗[ℚ] A)ˣ) :
    reT (u : Gauss ⊗[ℚ] A) * reT (↑u⁻¹ : Gauss ⊗[ℚ] A) - imT (u : Gauss ⊗[ℚ] A) *
      imT (↑u⁻¹ : Gauss ⊗[ℚ] A) = 1 := by
  rw [← reT_mul, Units.mul_inv, reT_one]

theorem imT_val_mul_inv (u : (Gauss ⊗[ℚ] A)ˣ) :
    reT (u : Gauss ⊗[ℚ] A) * imT (↑u⁻¹ : Gauss ⊗[ℚ] A) + imT (u : Gauss ⊗[ℚ] A) *
      reT (↑u⁻¹ : Gauss ⊗[ℚ] A) = 0 := by
  rw [← imT_mul, Units.mul_inv, Algebra.TensorProduct.one_def, imT_tmul]
  simp only [im_one, zero_smul]

/-- The unit `a + bω` of `ℚ(i) ⊗ A` with inverse `c + dω`. -/
def mkUnit (a b c d : A) (h₁ : a * c - b * d = 1) (h₂ : a * d + b * c = 0) :
    (Gauss ⊗[ℚ] A)ˣ where
  val := 1 ⊗ₜ a + ω ⊗ₜ b
  inv := 1 ⊗ₜ c + ω ⊗ₜ d
  val_inv := by
    rw [mk_mul_mk, h₁, h₂, tmul_zero, add_zero, Algebra.TensorProduct.one_def]
  inv_val := by
    rw [mul_comm (1 ⊗ₜ c + ω ⊗ₜ d), mk_mul_mk, h₁, h₂, tmul_zero, add_zero,
      Algebra.TensorProduct.one_def]

end Coordinates

/-- The relations `xu - yv = 1`, `xv + yu = 0` of `(x + yω)(u + vω) = 1`. -/
def gaussRel : Ideal (MvPolynomial (Fin 4) ℚ) :=
  Ideal.span {X 0 * X 2 - X 1 * X 3 - 1, X 0 * X 3 + X 1 * X 2}

/-- The coordinate ring `ℚ[x, y, u, v]/(xu - yv - 1, xv + yu)` of `T`. -/
abbrev gaussRing : Type := MvPolynomial (Fin 4) ℚ ⧸ gaussRel

/-- The coordinate functions of `T`. -/
abbrev gx (i : Fin 4) : gaussRing := Ideal.Quotient.mk gaussRel (X i)

theorem gx_rel₁ : gx 0 * gx 2 - gx 1 * gx 3 = 1 := by
  have h : Ideal.Quotient.mk gaussRel (X 0 * X 2 - X 1 * X 3 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
  rw [map_sub, map_sub, map_mul, map_mul, map_one] at h
  exact sub_eq_zero.1 h

theorem gx_rel₂ : gx 0 * gx 3 + gx 1 * gx 2 = 0 := by
  have h : Ideal.Quotient.mk gaussRel (X 0 * X 3 + X 1 * X 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rwa [map_add, map_mul, map_mul] at h

/-- The point of `T(Y)` with coordinates `v`. -/
def gaussLift {Y : Type} [CommRing Y] [Algebra ℚ Y] (v : Fin 4 → Y)
    (h₁ : v 0 * v 2 - v 1 * v 3 = 1) (h₂ : v 0 * v 3 + v 1 * v 2 = 0) : gaussRing →ₐ[ℚ] Y :=
  Ideal.Quotient.liftₐ gaussRel (aeval v) fun a ha => by
    have hle : gaussRel ≤ RingHom.ker (aeval v : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] Y) := by
      refine Ideal.span_le.2 ?_
      rintro p (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sub, map_mul, map_mul, aeval_X,
          aeval_X, aeval_X, aeval_X, map_one, h₁, sub_self]
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_add, map_mul, map_mul, aeval_X, aeval_X,
          aeval_X, aeval_X, h₂]
    exact (RingHom.mem_ker).1 (hle ha)

theorem gaussLift_gx {Y : Type} [CommRing Y] [Algebra ℚ Y] (v : Fin 4 → Y)
    (h₁ : v 0 * v 2 - v 1 * v 3 = 1) (h₂ : v 0 * v 3 + v 1 * v 2 = 0) (i : Fin 4) :
    gaussLift v h₁ h₂ (gx i) = v i := by
  exact aeval_X v i

theorem gaussRing_hom_ext {Y : Type} [CommRing Y] [Algebra ℚ Y] {f g : gaussRing →ₐ[ℚ] Y}
    (h : ∀ i, f (gx i) = g (gx i)) : f = g :=
  Ideal.Quotient.algHom_ext ℚ (MvPolynomial.algHom_ext fun i => h i)

/-- The coordinates `(re u, im u, re u⁻¹, im u⁻¹)` of a unit of `ℚ(i) ⊗ Y`. -/
def unitCoords {Y : Type} [CommRing Y] [Algebra ℚ Y] (u : (Gauss ⊗[ℚ] Y)ˣ) : Fin 4 → Y :=
  ![reT (u : Gauss ⊗[ℚ] Y), imT (u : Gauss ⊗[ℚ] Y), reT (↑u⁻¹ : Gauss ⊗[ℚ] Y),
    imT (↑u⁻¹ : Gauss ⊗[ℚ] Y)]

/-- `T` is corepresented by `ℚ[x, y, u, v]/(xu - yv - 1, xv + yu)`. -/
def gaussCorep :
    (gaussTorus ⋙ forget CommGrpCat).CorepresentableBy (CommAlgCat.of ℚ gaussRing) where
  homEquiv {Y} :=
    { toFun := fun f => mkUnit (f.hom (gx 0)) (f.hom (gx 1)) (f.hom (gx 2)) (f.hom (gx 3))
        (by simpa only [map_mul, map_sub, map_one] using congrArg f.hom gx_rel₁)
        (by simpa only [map_mul, map_add, map_zero] using congrArg f.hom gx_rel₂)
      invFun := fun u => CommAlgCat.ofHom (gaussLift (unitCoords (Y := Y) u)
        (reT_val_mul_inv (A := Y) u) (imT_val_mul_inv (A := Y) u))
      left_inv := fun f => CommAlgCat.hom_ext (gaussRing_hom_ext fun i => by
        erw [CommAlgCat.hom_ofHom, gaussLift_gx]
        fin_cases i
        · exact reT_mk _ _
        · exact imT_mk _ _
        · exact reT_mk _ _
        · exact imT_mk _ _)
      right_inv := fun u => by
        have e := gaussLift_gx (unitCoords (Y := Y) u) (reT_val_mul_inv (A := Y) u)
          (imT_val_mul_inv (A := Y) u)
        apply Units.ext
        exact (congrArg₂ (fun a b => (1 : Gauss) ⊗ₜ[ℚ] a + ω ⊗ₜ b) (e 0) (e 1)).trans
          (eq_tmul_add (Units.val (α := Gauss ⊗[ℚ] Y) u)).symm }
  homEquiv_comp f g := by
    apply Units.ext
    change (1 : Gauss) ⊗ₜ[ℚ] f.hom (g.hom (gx 0)) + ω ⊗ₜ f.hom (g.hom (gx 1)) =
      Algebra.TensorProduct.map (AlgHom.id ℚ Gauss) f.hom (1 ⊗ₜ g.hom (gx 0) + ω ⊗ₜ g.hom (gx 1))
    rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.id_apply]

section Split

variable (R : Type) [CommRing R] [Algebra ℚ R] [Algebra Gauss R] [IsScalarTower ℚ Gauss R]

/-- `i ∈ R` for a `ℚ(i)`-algebra `R`. -/
abbrev iR : R := algebraMap Gauss R ω

theorem iR_mul_iR : iR R * iR R = -1 := by
  rw [← map_mul, omega_mul_omega_gauss, map_neg, map_one]

theorem conj_omega_mul : (-ω : Gauss) * -ω = (-1 : ℚ) • 1 + (0 : ℚ) • -ω := by
  rw [neg_mul_neg, omega_mul_omega_gauss, zero_smul, add_zero, neg_one_smul]

theorem conjGauss_omega : QuadraticAlgebra.lift ⟨-ω, conj_omega_mul⟩ (ω : Gauss) = -ω := by
  rw [QuadraticAlgebra.lift_apply_apply, omega_re, omega_im, zero_smul, zero_add, one_smul]

/-- `ℚ(i) ⊗ R ≅ R × R`, `e ⊗ r ↦ (er, ēr)`. -/
def gaussSplit : Gauss ⊗[ℚ] R →ₐ[ℚ] R × R :=
  (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom ℚ Gauss R) (AlgHom.id ℚ R)).prod
    (Algebra.TensorProduct.productMap
      ((IsScalarTower.toAlgHom ℚ Gauss R).comp (QuadraticAlgebra.lift ⟨-ω, conj_omega_mul⟩))
      (AlgHom.id ℚ R))

theorem gaussSplit_mk (a b : R) :
    gaussSplit R ((1 : Gauss) ⊗ₜ a + ω ⊗ₜ b) = (a + iR R * b, a - iR R * b) := by
  simp only [gaussSplit, AlgHom.prod_apply, map_add, Algebra.TensorProduct.productMap_apply_tmul,
      IsScalarTower.coe_toAlgHom', map_one, AlgHom.coe_id, id_eq, one_mul, AlgHom.comp_apply,
      lift_apply_apply, one_smul, im_one, smul_neg, zero_smul, neg_zero, add_zero, omega_re,
      omega_im, zero_add, map_neg, neg_mul, sub_eq_add_neg, Prod.mk_add_mk]

theorem gaussSplit_bijective : Function.Bijective (gaussSplit R) := by
  have hc : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hi := iR_mul_iR R
  refine ⟨fun x y h => ?_, fun v => ?_⟩
  · rw [eq_tmul_add x, eq_tmul_add y, gaussSplit_mk, gaussSplit_mk] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hb : imT x = imT y := by
      linear_combination (-(iR R) * algebraMap ℚ R (1 / 2)) * (h₁ - h₂) +
        2 * algebraMap ℚ R (1 / 2) * (imT x - imT y) * hi + (-(imT x - imT y)) * hc
    have ha : reT x = reT y := by linear_combination h₁ - iR R * hb
    rw [eq_tmul_add x, eq_tmul_add y, ha, hb]
  · refine ⟨(1 : Gauss) ⊗ₜ (algebraMap ℚ R (1 / 2) * (v.1 + v.2)) +
      ω ⊗ₜ (-(iR R) * algebraMap ℚ R (1 / 2) * (v.1 - v.2)), ?_⟩
    rw [gaussSplit_mk]
    ext
    · linear_combination (-(algebraMap ℚ R (1 / 2) * (v.1 - v.2))) * hi + v.1 * hc
    · linear_combination (algebraMap ℚ R (1 / 2) * (v.1 - v.2)) * hi + v.2 * hc

/-- `M × M ≃ M^{Fin 2}`. -/
def prodFinTwo (M : Type) [Monoid M] : M × M ≃* (Fin 2 → M) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i <;> rfl
  map_mul' _ _ := funext fun i => by fin_cases i <;> rfl

/-- `T(R) = (ℚ(i) ⊗ R)ˣ ≅ (Rˣ)²` for a `ℚ(i)`-algebra `R`. -/
def gaussEquiv : gaussTorus.obj (.of ℚ R) ≃* (Fin 2 → Rˣ) :=
  (Units.mapEquiv (AlgEquiv.ofBijective _ (gaussSplit_bijective R)).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (prodFinTwo Rˣ))

end Split

theorem gaussSplit_map {R S : Type} [CommRing R] [Algebra ℚ R] [Algebra Gauss R]
    [IsScalarTower ℚ Gauss R] [CommRing S] [Algebra ℚ S] [Algebra Gauss S]
    [IsScalarTower ℚ Gauss S] (f : R →ₐ[Gauss] S) (x : Gauss ⊗[ℚ] R) :
    gaussSplit S (Algebra.TensorProduct.map (AlgHom.id ℚ Gauss) (f.restrictScalars ℚ) x) =
      Prod.map f f (gaussSplit R x) := by
  rw [eq_tmul_add x, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgHom.id_apply, gaussSplit_mk, gaussSplit_mk]
  simp only [AlgHom.coe_restrictScalars', iR, Prod.map_apply, map_add, map_mul, AlgHom.commutes,
      map_sub]

/-- `T = Res_{ℚ(i)/ℚ} 𝔾_m` is a torus, split by `ℚ(i)`. -/
theorem isTorus_gaussTorus : AlgebraicTorus.IsTorus gaussTorus := by
  refine ⟨gaussCorep.isCorepresentable, Gauss, inferInstance, inferInstance, 2, inferInstance,
    inferInstance, fun R _ _ _ _ => gaussEquiv R, fun R S _ _ _ _ _ _ _ _ f t => ?_⟩
  funext i
  apply Units.ext
  have h := gaussSplit_map f (Units.val (α := Gauss ⊗[ℚ] R) t)
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- `GL₂` as a group functor over `ℚ`. -/
def GL2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (GL (Fin 2) A)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (f.hom : _ →+* _))
  map_id _ := rfl
  map_comp _ _ := rfl

section Matrix

variable (A : Type) [CommRing A] [Algebra ℚ A]

/-- `J = (0 -1; 1 0)`. -/
def matJ : Matrix (Fin 2) (Fin 2) A := !![0, -1; 1, 0]

theorem matJ_mul_matJ : matJ A * matJ A = (-1 : ℚ) • 1 + (0 : ℚ) • matJ A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [matJ, Fin.zero_eta, Fin.isValue, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Fin.sum_univ_two, mul_zero, Matrix.cons_val_one, mul_one, zero_add, neg_smul, one_smul,
      zero_smul, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      add_zero, Fin.mk_one, mul_neg, neg_zero, Nat.reduceAdd, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, one_ne_zero]

/-- `ℚ(i) ⊗ A → M₂(A)`, `1 ⊗ a + ω ⊗ b ↦ (a -b; b a)`. -/
def gaussMat : Gauss ⊗[ℚ] A →ₐ[ℚ] Matrix (Fin 2) (Fin 2) A :=
  Algebra.TensorProduct.lift (QuadraticAlgebra.lift ⟨matJ A, matJ_mul_matJ A⟩)
    ((Algebra.ofId A _).restrictScalars ℚ) fun _ y => by
      rw [AlgHom.restrictScalars_apply, Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_right y _

theorem gaussMat_mk (a b : A) :
    gaussMat A ((1 : Gauss) ⊗ₜ a + ω ⊗ₜ b) = !![a, -b; b, a] := by
  rw [gaussMat, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul, QuadraticAlgebra.lift_apply_apply, omega_re, omega_im, zero_smul, zero_add, one_smul,
    AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [matJ, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul,
      mul_zero, mul_neg, mul_one, Matrix.smul_empty, Fin.zero_eta, Fin.isValue, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, add_zero, Fin.mk_one, Nat.reduceAdd, ne_eq,
      zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, Matrix.cons_val_one, zero_add,
      one_ne_zero]

end Matrix

/-- `T ↪ GL₂`: `ℚ(i)ˣ` acting on `ℚ(i) = ℚ²` by multiplication. -/
def gaussToGL2 : gaussTorus ⋙ forget₂ CommGrpCat GrpCat ⟶ GL2 where
  app A := GrpCat.ofHom (Units.map (gaussMat A).toMonoidHom)
  naturality A B f := GrpCat.hom_ext <| MonoidHom.ext fun t => Units.ext <| by
    change gaussMat B (Algebra.TensorProduct.map (AlgHom.id ℚ Gauss) f.hom
        (Units.val (α := Gauss ⊗[ℚ] A) t)) =
      (gaussMat A (Units.val (α := Gauss ⊗[ℚ] A) t)).map f.hom
    rw [eq_tmul_add (Units.val (α := Gauss ⊗[ℚ] A) t), map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, gaussMat_mk, gaussMat_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.map_apply,
        Fin.mk_one, Matrix.cons_val_one, map_neg]

theorem gaussToGL2_injective (A : CommAlgCat.{0} ℚ) :
    Function.Injective (gaussToGL2.app A).hom := fun t t' h => Units.ext <| by
  have h' : gaussMat A (Units.val (α := Gauss ⊗[ℚ] A) t) =
      gaussMat A (Units.val (α := Gauss ⊗[ℚ] A) t') :=
    congrArg (fun g : GL (Fin 2) A => (g : Matrix (Fin 2) (Fin 2) A)) h
  rw [eq_tmul_add (Units.val (α := Gauss ⊗[ℚ] A) t),
    eq_tmul_add (Units.val (α := Gauss ⊗[ℚ] A) t'), gaussMat_mk,
    gaussMat_mk] at h'
  have h00 := congrFun (congrFun h' 0) 0
  have h10 := congrFun (congrFun h' 1) 0
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one] at h00 h10
  rw [eq_tmul_add (Units.val (α := Gauss ⊗[ℚ] A) t),
    eq_tmul_add (Units.val (α := Gauss ⊗[ℚ] A) t'), h00, h10]

section CMMap

variable (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A]

/-- `ℚ(i) ⊗_ℚ A` as an `ℝ`-algebra through `A`. -/
abbrev cmAlgebra : Algebra ℝ (Gauss ⊗[ℚ] A) :=
  ((Algebra.TensorProduct.includeRight : A →ₐ[ℚ] Gauss ⊗[ℚ] A).toRingHom.comp
    (algebraMap ℝ A)).toAlgebra

theorem omega_tmul_one_sq : (ω ⊗ₜ[ℚ] (1 : A) : Gauss ⊗[ℚ] A) * (ω ⊗ₜ 1) = -1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, omega_mul_omega_gauss, mul_one, neg_tmul,
    ← Algebra.TensorProduct.one_def]

/-- `ℂ ⊗_ℝ A → ℚ(i) ⊗_ℚ A`, `1 ⊗ a + i ⊗ b ↦ 1 ⊗ a + ω ⊗ b` (an isomorphism). -/
def cmMap : ℂ ⊗[ℝ] A →+* Gauss ⊗[ℚ] A :=
  letI : Algebra ℝ (Gauss ⊗[ℚ] A) := cmAlgebra A
  (Algebra.TensorProduct.productMap (Complex.lift ⟨ω ⊗ₜ 1, omega_tmul_one_sq A⟩)
    { (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] Gauss ⊗[ℚ] A).toRingHom with
      commutes' := fun _ => rfl }).toRingHom

theorem cmMap_mk (a b : A) :
    cmMap A ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) = (1 : Gauss) ⊗ₜ[ℚ] a + ω ⊗ₜ b := by
  letI : Algebra ℝ (Gauss ⊗[ℚ] A) := cmAlgebra A
  rw [map_add]
  erw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    map_one, Complex.liftAux_apply_I (ω ⊗ₜ[ℚ] (1 : A)) (omega_tmul_one_sq A)]
  change (1 : Gauss ⊗[ℚ] A) * (1 ⊗ₜ a) + (ω ⊗ₜ 1) * (1 ⊗ₜ b) = _
  rw [one_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end CMMap

/-- The CM-type homomorphism `h : 𝕊 → T_ℝ` of `(ℚ(i), {id})`, on points `ℂ ⊗_ℝ A ≅ ℚ(i) ⊗_ℚ A`. -/
def cmHom : DeligneHom (gaussTorus ⋙ forget₂ CommGrpCat GrpCat) where
  hom :=
    { app := fun A =>
        letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
        GrpCat.ofHom (Units.map (cmMap A).toMonoidHom)
      naturality := fun A B f => GrpCat.hom_ext <| MonoidHom.ext fun x => Units.ext <| by
        letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
        letI : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ ℝ)
        obtain ⟨a, b, hx⟩ := exists_eq_one_tmul_add_I_tmul (Units.val (α := ℂ ⊗[ℝ] A) x)
        change cmMap B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f.hom
            (Units.val (α := ℂ ⊗[ℝ] A) x)) =
          Algebra.TensorProduct.map (AlgHom.id ℚ Gauss) f.hom.toRingHom.toRatAlgHom
            (cmMap A (Units.val (α := ℂ ⊗[ℝ] A) x))
        rw [hx, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgHom.id_apply, cmMap_mk, cmMap_mk, map_add,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
        rfl }

/-- `h_i = ι ∘ h : 𝕊 → GL₂,ℝ`, `a + bi ↦ (a -b; b a)` on real points: the CM point `i` of
`(GL₂, ℍ±)` (Milne, Example 12.7). -/
def hI : DeligneHom GL2 :=
  ⟨cmHom.hom ≫ Functor.whiskerLeft restrictScalarsReal gaussToGL2⟩

theorem tmul_one_eq (z : ℂ) :
    z ⊗ₜ[ℝ] (1 : ℝ) = (1 : ℂ) ⊗ₜ z.re + Complex.I ⊗ₜ z.im := by
  rw [← mul_one z.re, ← mul_one z.im, ← smul_eq_mul, ← smul_eq_mul, ← smul_tmul, ← smul_tmul,
    ← add_tmul]
  congr 1
  apply Complex.ext <;> simp only [Complex.real_smul, mul_one, Complex.re_add_im]

theorem cmHom_toFun (w : ℂˣ) :
    (Units.val (α := Gauss ⊗[ℚ] ℝ) (cmHom.toFun w)) = 1 ⊗ₜ (w : ℂ).re + ω ⊗ₜ (w : ℂ).im := by
  change cmMap ℝ ((Algebra.TensorProduct.rid ℝ ℝ ℂ).symm (w : ℂ)) = _
  rw [Algebra.TensorProduct.rid_symm_apply, tmul_one_eq, cmMap_mk]

/-- `h_i(a + bi) = (a -b; b a)`. -/
theorem hI_toFun (w : ℂˣ) :
    ((show GL (Fin 2) ℝ from hI.toFun w) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re] := by
  change gaussMat ℝ (Units.val (α := Gauss ⊗[ℚ] ℝ) (cmHom.toFun w)) = _
  rw [cmHom_toFun, gaussMat_mk]

/-- Test (Example 12.7, positive half at `z = i`): for `G = GL₂`, any `h` whose real points are
`h_i(a + bi) = (a -b; b a)` is special, with `T = Res_{ℚ(i)/ℚ} 𝔾_m ↪ GL₂`. -/
theorem isSpecialPoint_of_toFun_eq (h : DeligneHom GL2)
    (hh : ∀ w : ℂˣ, ((show GL (Fin 2) ℝ from h.toFun w) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re]) :
    IsSpecialPoint h :=
  ⟨gaussTorus, gaussToGL2, isTorus_gaussTorus, gaussToGL2_injective, fun _ hy => by
    obtain ⟨w, rfl⟩ := MonoidHom.mem_range.1 hy
    refine MonoidHom.mem_range.2 ⟨cmHom.toFun w, Units.ext ?_⟩
    change gaussMat ℝ (Units.val (α := Gauss ⊗[ℚ] ℝ) (cmHom.toFun w)) = _
    rw [cmHom_toFun, gaussMat_mk, hh]⟩

/-- Test instance: `h_i` is a special point of `GL₂`. -/
theorem isSpecialPoint_hI : IsSpecialPoint hI :=
  isSpecialPoint_of_toFun_eq hI hI_toFun

/-- Convention: `μ_h(z) = h_ℂ(z, 1)`; for the CM type `{id}` of `ℚ(i)` it is
`1 ⊗ (z + 1)/2 + ω ⊗ (-i(z - 1)/2)`, i.e. `(z, 1)` under `ℚ(i) ⊗ ℂ ≅ ℂ × ℂ`. -/
theorem quotientCocharacter_cmHom (z : ℂˣ) :
    Units.val (α := Gauss ⊗[ℚ] ℂ) (quotientCocharacter (𝟙 _) cmHom z) =
      1 ⊗ₜ (((z : ℂ) + 1) / 2) + ω ⊗ₜ (-Complex.I * ((z : ℂ) - 1) / 2) := by
  have hs : complexSplitting.symm ((z : ℂ), 1) =
      (1 : ℂ) ⊗ₜ (((z : ℂ) + 1) / 2) + Complex.I ⊗ₜ (-Complex.I * ((z : ℂ) - 1) / 2) := by
    rw [AlgEquiv.symm_apply_eq, map_add, complexSplitting_tmul, complexSplitting_tmul]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_one, one_mul, Complex.conj_I]
    · linear_combination (((z : ℂ) - 1) / 2) * Complex.I_sq
    · linear_combination (-((z : ℂ) - 1) / 2) * Complex.I_sq
  change cmMap ℂ (complexSplitting.symm ((z : ℂ), 1)) = _
  rw [hs, cmMap_mk]

/-- `N(A) = T(A)` if `-1` is a square in `A`, and `N(A) = 1` otherwise. -/
def sqrtNegOneSubgroup (A : CommAlgCat.{0} ℚ) : Subgroup (gaussTorus.obj A) := by
  classical exact if ∃ v : A, v * v = -1 then ⊤ else ⊥

theorem sqrtNegOneSubgroup_le {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) :
    sqrtNegOneSubgroup A ≤ (sqrtNegOneSubgroup B).comap (gaussTorus.map f).hom := by
  unfold sqrtNegOneSubgroup
  split_ifs with hA hB
  · exact fun _ _ => Subgroup.mem_top _
  · exact absurd ⟨f.hom hA.choose, by rw [← map_mul, hA.choose_spec, map_neg, map_one]⟩ hB
  · exact bot_le
  · exact bot_le

instance (A : CommAlgCat.{0} ℚ) : (sqrtNegOneSubgroup A).Normal :=
  Subgroup.normal_of_isMulCommutative _

/-- The (non-algebraic) quotient `A ↦ T(A)/N(A)`: `T(A)` if `-1` is not a square in `A`, trivial
if it is. -/
def gaussQuot : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of (gaussTorus.obj A ⧸ sqrtNegOneSubgroup A)
  map f := CommGrpCat.ofHom
    (QuotientGroup.map _ _ (gaussTorus.map f).hom (sqrtNegOneSubgroup_le f))
  map_id A := CommGrpCat.hom_ext <| QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun x =>
    congrArg (QuotientGroup.mk (s := sqrtNegOneSubgroup A))
      (congrArg (fun g => CommGrpCat.Hom.hom g x) (gaussTorus.map_id A))
  map_comp {A B C} f g := CommGrpCat.hom_ext <| QuotientGroup.monoidHom_ext _ <|
    MonoidHom.ext fun x => congrArg (QuotientGroup.mk (s := sqrtNegOneSubgroup C))
      (congrArg (fun k => CommGrpCat.Hom.hom k x) (gaussTorus.map_comp f g))

/-- `h` followed by `T → T/N`. -/
def hN : DeligneHom (gaussQuot ⋙ forget₂ CommGrpCat GrpCat) where
  hom :=
    { app := fun A =>
        letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
        GrpCat.ofHom ((QuotientGroup.mk' (sqrtNegOneSubgroup (restrictScalarsReal.obj A))).comp
          (Units.map (cmMap A).toMonoidHom))
      naturality := fun A B f => GrpCat.hom_ext <| MonoidHom.ext fun x =>
        congrArg (QuotientGroup.mk' (sqrtNegOneSubgroup (restrictScalarsReal.obj B)))
          (congrArg (fun g => GrpCat.Hom.hom g x) (cmHom.hom.naturality f)) }

theorem hN_toFun (w : ℂˣ) :
    hN.toFun w = QuotientGroup.mk' (sqrtNegOneSubgroup (.of ℚ ℝ)) (cmHom.toFun w) :=
  rfl

theorem hN_toFun_I_ne_one : hN.toFun (Units.mk0 Complex.I Complex.I_ne_zero) ≠ 1 := by
  intro h
  have hR : ¬ ∃ v : ℝ, v * v = -1 := fun ⟨v, hv⟩ => by nlinarith [mul_self_nonneg v]
  have h' : cmHom.toFun (Units.mk0 Complex.I Complex.I_ne_zero) ∈
      sqrtNegOneSubgroup (.of ℚ ℝ) :=
    (QuotientGroup.eq_one_iff (N := sqrtNegOneSubgroup (.of ℚ ℝ)) _).1 h
  rw [sqrtNegOneSubgroup, if_neg hR, Subgroup.mem_bot] at h'
  replace h := h'
  have h1 : reT (Units.val (α := Gauss ⊗[ℚ] ℝ) (cmHom.toFun (Units.mk0 Complex.I
      Complex.I_ne_zero))) = reT (1 : Gauss ⊗[ℚ] ℝ) :=
    congrArg (fun u : (Gauss ⊗[ℚ] ℝ)ˣ => reT (Units.val (α := Gauss ⊗[ℚ] ℝ) u)) h
  simp only [cmHom_toFun, reT_mk, reT_one, Units.val_mk0, Complex.I_re] at h1
  exact zero_ne_one h1

/-- Non-instance: `h` followed by `T → T/N` is not special. A torus `T'` injecting into `T/N` has
`T'(ℂ) = 1` (as `(T/N)(ℂ) = 1`), hence `T'(ℝ) = 1` by corepresentability, while `h(i) ≠ 1`. -/
theorem not_isSpecialPoint_hN : ¬ IsSpecialPoint hN := by
  rintro ⟨T, ι, hT, hinj, hle⟩
  have := hT.1
  let e := (T ⋙ forget CommGrpCat).corepresentableBy
  let incl : CommAlgCat.of ℚ ℝ ⟶ CommAlgCat.of ℚ ℂ :=
    CommAlgCat.ofHom (algebraMap ℝ ℂ).toRatAlgHom
  have hmap : Function.Injective (T.map incl).hom := by
    intro t t' htt
    have key : ∀ s, (T.map incl).hom s = e.homEquiv (e.homEquiv.symm s ≫ incl) := fun s => by
      rw [e.homEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [key, key] at htt
    have hcomp := e.homEquiv.injective htt
    refine e.homEquiv.symm.injective (CommAlgCat.hom_ext (AlgHom.ext fun x =>
      Complex.ofReal_injective ?_))
    exact congrArg (fun g => CommAlgCat.Hom.hom g x) hcomp
  have hC : ∀ y y' : (gaussQuot ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℂ), y = y' := by
    have hI : ∃ v : ℂ, v * v = -1 := ⟨Complex.I, Complex.I_mul_I⟩
    intro y y'
    induction y using QuotientGroup.induction_on with | H y =>
    induction y' using QuotientGroup.induction_on with | H y' =>
    refine QuotientGroup.eq.2 ?_
    rw [sqrtNegOneSubgroup, if_pos hI]
    exact Subgroup.mem_top _
  have htriv : ∀ t : T.obj (.of ℚ ℝ), t = 1 := fun t =>
    hmap ((hinj _ (hC _ _)).trans (map_one _).symm)
  obtain ⟨t, ht⟩ := MonoidHom.mem_range.1
    (hle (MonoidHom.mem_range.2 ⟨Units.mk0 Complex.I Complex.I_ne_zero, rfl⟩))
  rw [htriv t, map_one] at ht
  exact hN_toFun_I_ne_one ht.symm

end Gaussian

/-- Convention: `h(z) = h_ℂ(z, z̄)` in `G(ℂ)`. -/
theorem deligneHom_map_real {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (h : DeligneHom G) (z : ℂˣ) :
    (G.map (CommAlgCat.ofHom (algebraMap ℝ ℂ).toRatAlgHom)).hom (h.toFun z) =
      h.complex (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) := by
  have hnat := congrArg (fun f => GrpCat.Hom.hom f
    (Units.map (Algebra.TensorProduct.rid ℝ ℝ ℂ).symm.toMonoidHom z))
    (h.hom.naturality (CommAlgCat.ofHom (Algebra.ofId ℝ ℂ)))
  refine hnat.symm.trans
    (congrArg (h.hom.app (.of ℝ ℂ)).hom (Units.ext (complexSplitting.injective ?_)))
  change complexSplitting
      (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) (Algebra.ofId ℝ ℂ) ((z : ℂ) ⊗ₜ 1)) =
    complexSplitting (complexSplitting.symm ((z : ℂ), (starRingEnd ℂ) z))
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    complexSplitting_tmul, mul_one, mul_one]

/-- Degenerate case: the trivial `h` is special in every `G` (the trivial torus). -/
theorem isSpecialPoint_trivialHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) :
    IsSpecialPoint (trivialHom G) :=
  ⟨trivialTorus,
    { app := fun _ => GrpCat.ofHom 1
      naturality := fun _ _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one _).symm) },
    isTorus_trivialTorus, fun _ _ _ _ => rfl, fun _ hy => by
      obtain ⟨z, rfl⟩ := MonoidHom.mem_range.1 hy
      exact MonoidHom.mem_range.2 ⟨1, map_one _⟩⟩

section Hecke

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {X : Type*} [MulAction (G.obj (.of ℚ ℚ)) X]

/-- The class `[x, a]_K`. -/
abbrev mk (K : Subgroup (G.obj 𝔸f)) (p : X × G.obj 𝔸f) : ComplexPoints G X K := Quot.mk _ p

/-- `G(ℚ)` acts diagonally: `[qx, qa]_K = [x, a]_K`. -/
theorem mk_smul (K : Subgroup (G.obj 𝔸f)) (q : G.obj (.of ℚ ℚ)) (x : X) (a : G.obj 𝔸f) :
    mk K (x, a) = mk K (q • x,
      (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)))).hom q *
        a) :=
  Quot.sound ⟨q, 1, K.one_mem, rfl, (mul_one _).symm⟩

/-- Level `K = G(𝔸_f)`: `Sh_K(G,X)(ℂ) = G(ℚ)\X`, i.e. `[x, a] = [x, 1]`. -/
theorem mk_top (x : X) (a : G.obj 𝔸f) : mk ⊤ (x, a) = mk ⊤ (x, 1) :=
  Quot.sound ⟨1, a⁻¹, Subgroup.mem_top _, (one_smul _ _).symm, by simp only [map_one, one_mul,
      mul_inv_cancel]⟩

/-- Level `1`: `g⁻¹ 1 g ⊆ 1`. -/
theorem inv_mul_mul_mem_bot (g : G.obj 𝔸f) :
    ∀ k ∈ (⊥ : Subgroup (G.obj 𝔸f)), g⁻¹ * k * g ∈ (⊥ : Subgroup (G.obj 𝔸f)) := by
  intro k hk
  rw [Subgroup.mem_bot] at hk ⊢
  simp only [hk, mul_one, inv_mul_cancel]

/-- `T(g)` is a right action: `T(g') ∘ T(g) = T(gg')` (level `1`). -/
theorem heckeMap_heckeMap (g g' : G.obj 𝔸f) (z : ComplexPoints G X ⊥) :
    heckeMap g' (K := ⊥) (K' := ⊥) (inv_mul_mul_mem_bot g')
        (heckeMap g (K := ⊥) (K' := ⊥) (inv_mul_mul_mem_bot g) z) =
      heckeMap (g * g') (K := ⊥) (K' := ⊥) (inv_mul_mul_mem_bot (g * g')) z := by
  revert z
  refine Quot.ind fun p => ?_
  exact congrArg (fun a => Quot.mk _ (p.1, a)) (mul_assoc p.2 g g')

/-- `T(1) = id` on `Sh_K(G,X)(ℂ)`. -/
theorem heckeMap_one (K : Subgroup (G.obj 𝔸f)) (z : ComplexPoints G X K) :
    heckeMap (1 : G.obj 𝔸f) (K := K) (K' := K)
      (by intro k hk; simpa only [inv_one, one_mul, mul_one] using hk) z = z := by
  revert z
  refine Quot.ind fun p => ?_
  exact congrArg (fun a => Quot.mk _ (p.1, a)) (mul_one p.2)

end Hecke

/-- For `E` with only the identity embedding (`E = ℚ`), `r(T, μ)` on `ℂ`-points is `μ` itself. -/
theorem reciprocityHom_app_of_embedding_eq (E : Subfield ℂ) [FiniteDimensional ℚ E]
    (hE : ∀ (σ : E →ₐ[ℚ] ℂ) (x : E), σ x = x) {D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}}
    (μ : ℂˣ →* D.obj (.of ℚ ℂ)) (r : ReciprocityHom E μ) (y : (E ⊗[ℚ] ℂ)ˣ) :
    (r.toHom.app (.of ℚ ℂ)).hom y = μ (Units.map (Algebra.TensorProduct.productMap
      E.subtype.toRatAlgHom (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) y) := by
  rw [r.app_complex (fun _ => 1) (fun σ x => (hE σ x).symm),
    finprod_eq_single _ E.subtype.toRatAlgHom fun σ hσ =>
      absurd (AlgHom.ext fun x => (hE σ x).trans (hE E.subtype.toRatAlgHom x).symm) hσ,
    show CommAlgCat.ofHom ((1 : ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₐ[ℚ] ℂ) = 𝟙 _ from rfl, D.map_id]
  exact congrArg μ (Units.ext rfl)

/-- Degenerate case: the trivial cocharacter has the trivial `r(T, 1)`. -/
theorem nonempty_reciprocityHom_one (E : Subfield ℂ) [FiniteDimensional ℚ E]
    (D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) :
    Nonempty (ReciprocityHom E (1 : ℂˣ →* D.obj (.of ℚ ℂ))) :=
  ⟨{ toHom := { app := fun _ => CommGrpCat.ofHom 1
                naturality := fun _ _ f => CommGrpCat.hom_ext (MonoidHom.ext fun _ =>
                  show (1 : D.obj _) = (D.map f).hom 1 from (map_one _).symm) }
     app_complex := fun _ _ _ => by simp only [MonoidHom.one_apply, map_one, finprod_one]; rfl }⟩

namespace GaussianCM

open Complex

/-- Products of elements `p + qi` with `p q : ℚ`. -/
theorem gauss_mul (p q p' q' : ℚ) :
    ((p : ℂ) + q * I) * ((p' : ℂ) + q' * I) =
      ((p * p' - q * q' : ℚ) : ℂ) + ((p * q' + q * p' : ℚ) : ℂ) * I := by
  push_cast
  linear_combination (q * q' : ℂ) * I_sq

/-- Inverses of elements `p + qi` with `p q : ℚ`. -/
theorem gauss_inv (p q : ℚ) :
    ((p : ℂ) + q * I)⁻¹ =
      ((p / (p ^ 2 + q ^ 2) : ℚ) : ℂ) + ((-q / (p ^ 2 + q ^ 2) : ℚ) : ℂ) * I := by
  by_cases h : p ^ 2 + q ^ 2 = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    subst hp hq
    simp only [Rat.cast_zero, zero_mul, add_zero, inv_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, neg_zero]
  have h' : ((p ^ 2 + q ^ 2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  push_cast at h' ⊢
  field_simp
  linear_combination (-(q : ℂ) ^ 2) * I_sq

/-- The Gaussian field `ℚ(i) = {p + qi | p, q ∈ ℚ}` as a subfield of `ℂ`. -/
def gaussField : Subfield ℂ where
  carrier := {z | ∃ p q : ℚ, z = p + q * I}
  zero_mem' := ⟨0, 0, by simp only [Rat.cast_zero, zero_mul, add_zero]⟩
  one_mem' := ⟨1, 0, by simp only [Rat.cast_one, Rat.cast_zero, zero_mul, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨p + p', q + q', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨p, q, rfl⟩
    exact ⟨-p, -q, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨_, _, gauss_mul p q p' q'⟩
  inv_mem' := by
    rintro _ ⟨p, q, rfl⟩
    exact ⟨_, _, gauss_inv p q⟩

local notation "E" => gaussField

/-- `i ∈ ℚ(i)`. -/
def iE : E := ⟨I, 0, 1, by simp only [Rat.cast_zero, Rat.cast_one, one_mul, zero_add]⟩

theorem iE_mul_iE : iE * iE = -1 := Subtype.ext (by simp only [iE, Subfield.coe_mul, I_mul_I,
    NegMemClass.coe_neg, OneMemClass.coe_one])

/-- Every `e ∈ ℚ(i)` is `p • 1 + q • i`. -/
theorem exists_eq_smul (e : E) : ∃ p q : ℚ, e = p • (1 : E) + q • iE := by
  obtain ⟨p, q, h⟩ := e.2
  exact ⟨p, q, Subtype.ext (by simp only [h, Rat.smul_def, mul_one, iE, Subfield.coe_add,
      SubfieldClass.coe_ratCast, Subfield.coe_mul])⟩

instance : FiniteDimensional ℚ E := by
  classical
  refine ⟨⟨{1, iE}, eq_top_iff.2 fun e _ => ?_⟩⟩
  obtain ⟨p, q, rfl⟩ := exists_eq_smul e
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact Submodule.mem_span_pair.2 ⟨p, q, rfl⟩

/-- The embedding `σ₁ : ℚ(i) ⊆ ℂ`, `i ↦ i`. -/
def σ₁ : E →ₐ[ℚ] ℂ := gaussField.subtype.toRatAlgHom

/-- The embedding `σ₂ = conj ∘ σ₁`, `i ↦ -i`. -/
def σ₂ : E →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp gaussField.subtype).toRatAlgHom

@[simp] theorem σ₁_iE : σ₁ iE = I := rfl

@[simp] theorem σ₂_iE : σ₂ iE = -I := conj_I

theorem algHom_apply (σ : E →ₐ[ℚ] ℂ) (p q : ℚ) :
    σ (p • (1 : E) + q • iE) = p + q * σ iE := by
  simp only [Rat.smul_def, mul_one, map_add, map_ratCast, map_mul]

/-- An embedding is fixed by the image of `i`. -/
theorem algHom_ext (σ σ' : E →ₐ[ℚ] ℂ) (h : σ iE = σ' iE) : σ = σ' := by
  ext e
  obtain ⟨p, q, rfl⟩ := exists_eq_smul e
  rw [algHom_apply, algHom_apply, h]

theorem algHom_iE (σ : E →ₐ[ℚ] ℂ) : σ iE = I ∨ σ iE = -I := by
  have h : σ iE * σ iE = -1 := by rw [← map_mul, iE_mul_iE, map_neg, map_one]
  have h' : (σ iE - I) * (σ iE + I) = 0 := by linear_combination h - I_sq
  rcases mul_eq_zero.1 h' with h' | h'
  · exact Or.inl (sub_eq_zero.1 h')
  · exact Or.inr (eq_neg_of_add_eq_zero_left h')

/-- `σ₁` and `σ₂` are the only embeddings `ℚ(i) → ℂ`. -/
theorem algHom_cases (σ : E →ₐ[ℚ] ℂ) : σ = σ₁ ∨ σ = σ₂ := by
  rcases algHom_iE σ with h | h
  · exact Or.inl (algHom_ext _ _ (h.trans σ₁_iE.symm))
  · exact Or.inr (algHom_ext _ _ (h.trans σ₂_iE.symm))

theorem σ₁_ne_σ₂ : σ₁ ≠ σ₂ := fun h => by
  have := congrArg (fun σ : E →ₐ[ℚ] ℂ => σ iE) h
  simp only [σ₁_iE, σ₂_iE] at this
  have h2 : (2 : ℂ) * I = 0 := by linear_combination this
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero, or_self] at h2

/-- Every `x ∈ E ⊗ ℂ` is `1 ⊗ a + i ⊗ b`. -/
theorem exists_tmul (x : E ⊗[ℚ] ℂ) : ∃ a b : ℂ, x = (1 : E) ⊗ₜ a + iE ⊗ₜ b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp only [tmul_zero, add_zero]⟩
  | tmul e z =>
    obtain ⟨p, q, rfl⟩ := exists_eq_smul e
    exact ⟨p • z, q • z, by rw [add_tmul, smul_tmul, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [tmul_add, tmul_add]; abel⟩

/-- The coordinate `e ⊗ z ↦ σ(e) z` of `E ⊗ ℂ`. -/
abbrev coord (σ : E →ₐ[ℚ] ℂ) : E ⊗[ℚ] ℂ →ₐ[ℚ] ℂ :=
  Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ)

theorem coord_tmul (σ : E →ₐ[ℚ] ℂ) (a b : ℂ) :
    coord σ ((1 : E) ⊗ₜ a + iE ⊗ₜ b) = a + σ iE * b := by
  simp only [map_add, Algebra.TensorProduct.productMap_apply_tmul, map_one, AlgHom.coe_id, id_eq,
      one_mul]

theorem splitting_injective {x y : E ⊗[ℚ] ℂ} (h₁ : coord σ₁ x = coord σ₁ y)
    (h₂ : coord σ₂ x = coord σ₂ y) : x = y := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  obtain ⟨a', b', rfl⟩ := exists_tmul y
  simp only [coord_tmul, σ₁_iE, σ₂_iE] at h₁ h₂
  have hb : I * (2 * (b - b')) = 0 := by linear_combination h₁ - h₂
  have hb' : b = b' := by
    rcases mul_eq_zero.1 hb with h | h
    · exact absurd h I_ne_zero
    · linear_combination h / 2
  have ha : a = a' := by linear_combination h₁ - I * hb'
  rw [ha, hb']

/-- `E ⊗ ℂ ≅ ℂ × ℂ`, `e ⊗ z ↦ (ez, ēz)`. -/
def splitting : E ⊗[ℚ] ℂ ≃ₐ[ℚ] ℂ × ℂ :=
  AlgEquiv.ofBijective ((coord σ₁).prod (coord σ₂))
    ⟨fun x y h => splitting_injective (congrArg Prod.fst h) (congrArg Prod.snd h), fun v =>
      ⟨(1 : E) ⊗ₜ ((v.1 + v.2) / 2) + iE ⊗ₜ (-I * (v.1 - v.2) / 2), by
        ext <;> simp only [AlgHom.prod_apply, coord_tmul, σ₁_iE, σ₂_iE]
        · linear_combination -(v.1 - v.2) / 2 * I_sq
        · linear_combination (v.1 - v.2) / 2 * I_sq⟩⟩

theorem coord_σ₁_splitting_symm (v : ℂ × ℂ) : coord σ₁ (splitting.symm v) = v.1 :=
  congrArg Prod.fst (splitting.apply_symm_apply v)

theorem coord_σ₂_splitting_symm (v : ℂ × ℂ) : coord σ₂ (splitting.symm v) = v.2 :=
  congrArg Prod.snd (splitting.apply_symm_apply v)

/-- Twisting by `τ ∈ Aut(ℂ)`: if `σ(i) = τ(i)`, the `σ`-coordinate of `(1 ⊗ τ) x` is `τ` of the
`σ₁`-coordinate of `x`; if `σ(i) = -τ(i)`, it is `τ` of the `σ₂`-coordinate. -/
theorem coord_map_of_eq (τ : ℂ ≃ₐ[ℚ] ℂ) (σ : E →ₐ[ℚ] ℂ) (h : σ iE = τ I) (x : E ⊗[ℚ] ℂ) :
    coord σ (Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) x) = τ (coord σ₁ x) := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply, coord_tmul, coord_tmul, σ₁_iE, map_add, map_mul, h]
  rfl

theorem coord_map_of_eq_neg (τ : ℂ ≃ₐ[ℚ] ℂ) (σ : E →ₐ[ℚ] ℂ) (h : σ iE = -τ I)
    (x : E ⊗[ℚ] ℂ) :
    coord σ (Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) x) = τ (coord σ₂ x) := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply, coord_tmul, coord_tmul, σ₂_iE, map_add, map_mul, map_neg, h]
  simp only [AlgEquiv.coe_toAlgHom, neg_mul]

/-- The CM torus `T = Res_{E/ℚ} 𝔾_m`, `A ↦ (E ⊗ A)ˣ`. -/
abbrev cmTorus : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} := AlgebraicTorus.weilRestrictionGm E

/-- The cocharacter `μ_Φ` of `T` for the CM type `Φ = {σ₁}`: `μ(z) = (z, 1)` in `ℂ × ℂ`. -/
def muId : ℂˣ →* cmTorus.obj (.of ℚ ℂ) :=
  (Units.map splitting.symm.toRingEquiv.toMonoidHom).comp
    ((MulEquiv.prodUnits (M := ℂ) (N := ℂ)).symm.toMonoidHom.comp (MonoidHom.inl ℂˣ ℂˣ))

/-- The cocharacter `μ_Φ` of `T` for the CM type `Φ = {σ₂}`: `μ(z) = (1, z)` in `ℂ × ℂ`. -/
def muConj : ℂˣ →* cmTorus.obj (.of ℚ ℂ) :=
  (Units.map splitting.symm.toRingEquiv.toMonoidHom).comp
    ((MulEquiv.prodUnits (M := ℂ) (N := ℂ)).symm.toMonoidHom.comp (MonoidHom.inr ℂˣ ℂˣ))

theorem muId_apply (w : ℂˣ) :
    Units.val (α := E ⊗[ℚ] ℂ) (muId w) = splitting.symm ((w : ℂ), 1) := rfl

theorem muConj_apply (w : ℂˣ) :
    Units.val (α := E ⊗[ℚ] ℂ) (muConj w) = splitting.symm (1, (w : ℂ)) := rfl

theorem map_val (τ : ℂ ≃ₐ[ℚ] ℂ) (u : cmTorus.obj (.of ℚ ℂ)) :
    Units.val (α := E ⊗[ℚ] ℂ) ((cmTorus.map (CommAlgCat.ofHom (τ : ℂ →ₐ[ℚ] ℂ))).hom u) =
      Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) (Units.val (α := E ⊗[ℚ] ℂ) u) :=
  rfl

open Classical in
/-- For `τ` extending `σ`, `(1 ⊗ τ)` carries `v ∈ ℂ × ℂ ≅ E ⊗ ℂ` to the element with
`σ`-coordinate `τ v.1` and other coordinate `τ v.2`. -/
theorem coord_map_splitting_symm (τ : ℂ ≃ₐ[ℚ] ℂ) (σ σ' : E →ₐ[ℚ] ℂ) (hτ : τ I = σ iE)
    (v : ℂ × ℂ) :
    coord σ' (Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) (splitting.symm v)) =
      if σ' = σ then τ v.1 else τ v.2 := by
  rcases algHom_cases σ with rfl | rfl <;> rcases algHom_cases σ' with rfl | rfl <;>
    simp only [σ₁_iE, σ₂_iE] at hτ <;>
    simp only [σ₁_ne_σ₂, σ₁_ne_σ₂.symm, if_true, if_false]
  · rw [coord_map_of_eq τ σ₁ (by rw [hτ, σ₁_iE]), coord_σ₁_splitting_symm]
  · rw [coord_map_of_eq_neg τ σ₂ (by rw [hτ, σ₂_iE]), coord_σ₂_splitting_symm]
  · rw [coord_map_of_eq_neg τ σ₁ (by rw [hτ, σ₁_iE, neg_neg]), coord_σ₂_splitting_symm]
  · rw [coord_map_of_eq τ σ₂ (by rw [hτ, σ₂_iE]), coord_σ₁_splitting_symm]

/-- `r(T, μ_Φ)` for the CM torus `T = Res_{E/ℚ} 𝔾_m`, `E = ℚ(i)`, and the CM type `Φ = {σ₁}`:
the reflex norm `N_{Φ*} = id` (the reflex of `(ℚ(i), {σ₁})` is itself). Its `ℂ`-points satisfy
`y = ∏_σ τ_σ(μ_Φ(τ_σ⁻¹ y_σ))` for every choice of extensions `τ_σ`. -/
def inhabitant_ReciprocityHom : ShimuraDatum.ReciprocityHom gaussField muId where
  toHom := 𝟙 _
  app_complex τ hτ y := by
    classical
    rw [finprod_eq_prod_of_mulSupport_subset (s := {σ₁, σ₂}) _ fun σ _ => by
      rcases algHom_cases σ with rfl | rfl <;> simp only [Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true], Finset.prod_pair σ₁_ne_σ₂]
    apply Units.ext
    show (y : E ⊗[ℚ] ℂ) =
      Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ σ₁ : ℂ →ₐ[ℚ] ℂ)
          (splitting.symm ((τ σ₁).symm (coord σ₁ y), 1)) *
        Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ σ₂ : ℂ →ₐ[ℚ] ℂ)
          (splitting.symm ((τ σ₂).symm (coord σ₂ y), 1))
    apply splitting_injective <;>
    · rw [map_mul, coord_map_splitting_symm _ σ₁ _ (hτ σ₁ iE),
        coord_map_splitting_symm _ σ₂ _ (hτ σ₂ iE)]
      simp only [↓reduceIte, AlgEquiv.apply_symm_apply, σ₁_ne_σ₂, map_one, mul_one, σ₁_ne_σ₂.symm,
          one_mul]

/-- The reciprocity homomorphism of the Gaussian CM point exists (`Φ = {σ₁}`). -/
theorem nonempty_reciprocityHom_muId : Nonempty (ReciprocityHom gaussField muId) :=
  ⟨inhabitant_ReciprocityHom⟩

end GaussianCM

/-- Degenerate case: `X⁺ = ∅` is never of primitive abelian type. -/
theorem not_isPrimitiveAbelianType_of_empty (S : ConnectedPair) (hS : S.X = ∅) :
    ¬ S.IsPrimitiveAbelianType := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, hne, -⟩
  exact hne.ne_empty hS

/-- `X⁺` may be shrunk: `(G^der, X⁺)` only asks `X⁺ ⊆ {u_h}` (a component, under SU1–SU3). -/
theorem isPrimitiveAbelianType_mono (S : ConnectedPair) (X' : Set (Circle →* S.Had.obj (.of ℚ ℝ)))
    (hX' : X' ⊆ S.X) (hne : X'.Nonempty) (hS : S.IsPrimitiveAbelianType) :
    ({ S with X := X' } : ConnectedPair).IsPrimitiveAbelianType := by
  obtain ⟨G, D, ν, ι, adG, X, h1, h2, h3, h4, h5, -, h7⟩ := hS
  exact ⟨G, D, ν, ι, adG, X, h1, h2, h3, h4, h5, hne, fun u hu => h7 u (hX' hu)⟩

/-- Primitive abelian type implies abelian type (`r = 1`, the identity isogeny). -/
theorem isAbelianType_of_isPrimitiveAbelianType (S : ConnectedPair)
    (hS : S.IsPrimitiveAbelianType) : S.IsAbelianType := by
  refine ⟨1, fun _ => S, fun A => Pi.evalMonoidHom (fun _ : Fin 1 => S.H.obj A) 0,
    Pi.evalMonoidHom _ 0, fun _ => hS, fun _ _ _ _ => rfl, fun y => ⟨fun _ => y, rfl⟩, ?_,
    fun _ => rfl, fun u => ?_⟩
  · have : Subsingleton (Pi.evalMonoidHom (fun _ : Fin 1 => S.H.obj (.of ℚ ℂ)) 0).ker :=
      ⟨fun a b => Subtype.ext (funext fun i => by
        rw [Fin.fin_one_eq_zero i]
        exact (MonoidHom.mem_ker.1 a.2).trans (MonoidHom.mem_ker.1 b.2).symm)⟩
    infer_instance
  · rw [show (Pi.evalMonoidHom _ 0).comp (MonoidHom.pi fun i => (u i).1) = (u 0).1 from
      MonoidHom.ext fun _ => rfl]
    exact (u 0).2

/-- Degenerate case: `X⁺ = ∅` is never of abelian type (also for `r = 0`). -/
theorem not_isAbelianType_of_empty (S : ConnectedPair) (hS : S.X = ∅) : ¬ S.IsAbelianType := by
  rintro ⟨r, T, _, _, hT, _, _, _, _, hX⟩
  have hne : ∀ i, (T i).X.Nonempty := fun i => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hne, -⟩ := hT i
    exact hne
  rw [hS] at hX
  exact (Set.mem_empty_iff_false _).1 (hX fun i => ⟨(hne i).some, (hne i).some_mem⟩)

/-- The trivial group functor `A ↦ 1`. -/
abbrev trivialGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group is its own adjoint group. -/
theorem isAdjointQuotient_trivialGroup : AlgebraicGroup.IsAdjointQuotient (𝟙 trivialGroup) where
  corepresentable := Functor.CorepresentableBy.isCorepresentable
    { homEquiv {R} :=
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId ℚ R)
          left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      homEquiv_comp := fun _ _ => rfl }
  ker_eq_center _ := Subgroup.ext fun x => by
    rw [show x = 1 from Subsingleton.elim (α := PUnit) x 1]
    exact iff_of_true (one_mem _) (one_mem _)
  locally_surjective R _ := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, 1, rfl⟩

/-- Degenerate case: the trivial pair `H = H^ad = 1`, `X⁺ = {1}`. -/
def degenerateConnectedPair : ConnectedPair where
  H := trivialGroup
  Had := trivialGroup
  ad := 𝟙 _
  isAdjointQuotient := isAdjointQuotient_trivialGroup
  X := {1}

/-- The trivial quotient `1 → 1`. -/
def trivialQuot : trivialGroup ⟶ trivialTorus ⋙ forget₂ CommGrpCat GrpCat where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

theorem trivialGroup_eq_one {A : CommAlgCat.{0} ℚ} (x : trivialGroup.obj A) : x = 1 :=
  Subsingleton.elim (α := PUnit) x 1

/-- The trivial morphism `1 → T`. -/
def trivialToTorus (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) : trivialTorus ⟶ T where
  app _ := CommGrpCat.ofHom 1
  naturality _ _ f := CommGrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (T.map f).hom).symm)

/-- Degenerate case: `1 → 1` is the quotient by the derived group. -/
theorem isQuotientByDerivedGroup_trivialQuot :
    AlgebraicGroup.IsQuotientByDerivedGroup trivialQuot := by
  refine ⟨isTorus_trivialTorus.1, fun T _ φ => ⟨trivialToTorus T, ?_, fun ψ _ => ?_⟩⟩
  · refine NatTrans.ext (funext fun A => GrpCat.hom_ext (MonoidHom.ext fun x => ?_))
    rw [trivialGroup_eq_one x, map_one]
    exact (map_one _).symm
  · refine NatTrans.ext (funext fun A => CommGrpCat.hom_ext (MonoidHom.ext fun x => ?_))
    rw [show x = 1 from Subsingleton.elim (α := PUnit) x 1, map_one]
    rfl

/-- Degenerate case: `(1, {1})` is of Hodge type, with `V = ℚ⁰`, `ψ = 0`. -/
theorem isHodgeType_trivialHom :
    IsHodgeType ({trivialHom trivialGroup} : Set (DeligneHom trivialGroup)) :=
  ⟨0, 0, fun _ => 1, ⟨fun x _ => Subsingleton.elim x 0, fun x _ => Subsingleton.elim x 0⟩,
    fun _ => rfl, fun _ x y _ => (trivialGroup_eq_one x).trans (trivialGroup_eq_one y).symm,
    fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨1, fun _ _ => (one_mul _).symm⟩, fun _ _ => ⟨HodgeStructure.pureOfType ℚ _ 0,
      fun _ h => absurd Submodule.eq_bot_of_subsingleton h,
      Or.inl ⟨fun _ _ _ _ x _ _ _ _ _ _ => by rw [Subsingleton.elim x 0, map_zero,
        LinearMap.zero_apply], fun x _ y _ => by rw [Subsingleton.elim x y],
        fun x _ _ hx => absurd (Subsingleton.elim x 0) hx⟩,
      MonoidHom.ext fun _ => Units.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩⟩

/-- Degenerate case: the trivial pair `H = H^ad = 1`, `X⁺ = {1}` is of primitive abelian type
(`G = D = 1`, `ψ = 0` on `ℚ⁰`, `X = {1}`). -/
theorem isPrimitiveAbelianType_degenerateConnectedPair :
    degenerateConnectedPair.IsPrimitiveAbelianType :=
  ⟨trivialGroup, trivialTorus, trivialQuot, 𝟙 _, 𝟙 _, {trivialHom trivialGroup},
    isQuotientByDerivedGroup_trivialQuot, isHodgeType_trivialHom,
    fun _ => ⟨fun x y _ => (trivialGroup_eq_one x).trans (trivialGroup_eq_one y).symm,
      Subgroup.ext fun x => by
      rw [trivialGroup_eq_one x]
      exact iff_of_true (one_mem _) (one_mem _)⟩,
    isAdjointQuotient_trivialGroup, Category.id_comp _, Set.singleton_nonempty _,
    fun _ _ => ⟨trivialHom trivialGroup, rfl, fun _ => Subsingleton.elim (α := PUnit) _ _⟩⟩

/-- Degenerate case: the trivial pair is of abelian type (`r = 1`). -/
theorem isAbelianType_degenerateConnectedPair : degenerateConnectedPair.IsAbelianType :=
  isAbelianType_of_isPrimitiveAbelianType _ isPrimitiveAbelianType_degenerateConnectedPair

end ShimuraDatum.Sanity

namespace LinearMap.BilinForm.Sanity

open LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {ψ : LinearMap.BilinForm ℚ V}

/-- Non-instance: for `ψ ≠ 0`, `L = V(ℂ)` is not isotropic, so it is never half of a pair. -/
theorem left_ne_top (hψ : ψ ≠ 0) (P : ψ.ComplementaryLagrangianPair) : P.left ≠ ⊤ := by
  intro h
  apply hψ
  refine LinearMap.ext₂ fun v w => ?_
  have hv : (1 : ℂ) ⊗ₜ[ℚ] v ∈ P.left := by rw [h]; exact Submodule.mem_top
  have hw : (1 : ℂ) ⊗ₜ[ℚ] w ∈ P.left := by rw [h]; exact Submodule.mem_top
  simpa only [LinearMap.zero_apply, baseChange_tmul, mul_one, Rat.smul_one_eq_cast,
    Rat.cast_eq_zero] using P.left_isotropic _ hv _ hw

/-- Non-instance: in `V = ℚ`, `(0, 0)` is not a pair (`L ⊕ L'` must be all of `V(ℂ) ≠ 0`). -/
theorem not_bot_bot (ψ : LinearMap.BilinForm ℚ ℚ) (P : ψ.ComplementaryLagrangianPair) :
    ¬ (P.left = ⊥ ∧ P.right = ⊥) := by
  rintro ⟨hl, hr⟩
  have h := P.isCompl.sup_eq_top
  rw [hl, hr, bot_sup_eq] at h
  have h1 : (1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ) ∈ (⊥ : Submodule ℂ (ℂ ⊗[ℚ] ℚ)) := by
    rw [h]; exact Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  have h2 := congrArg (TensorProduct.rid ℚ ℂ) h1
  simp only [rid_tmul, one_smul, map_zero, one_ne_zero] at h2

/-- `μ_{L,L'}(z)(a + b) = za + b` for `a ∈ L`, `b ∈ L'`. -/
theorem cocharacter_apply_add (P : ψ.ComplementaryLagrangianPair) (z : ℂˣ) {a b : ℂ ⊗[ℚ] V}
    (ha : a ∈ P.left) (hb : b ∈ P.right) : (P.cocharacter z).val (a + b) = z • a + b := by
  have key : a + b = Submodule.prodEquivOfIsCompl _ _ P.isCompl (⟨a, ha⟩, ⟨b, hb⟩) :=
    (Submodule.coe_prodEquivOfIsCompl' _ _ P.isCompl (⟨a, ha⟩, ⟨b, hb⟩)).symm
  rw [key]
  show Submodule.prodEquivOfIsCompl _ _ P.isCompl
    (((LinearEquiv.smulOfUnit z).prodCongr (LinearEquiv.refl ℂ P.right))
      ((Submodule.prodEquivOfIsCompl _ _ P.isCompl).symm
        (Submodule.prodEquivOfIsCompl _ _ P.isCompl (⟨a, ha⟩, ⟨b, hb⟩)))) = _
  rw [LinearEquiv.symm_apply_apply, Submodule.coe_prodEquivOfIsCompl']
  rfl

/-- `μ_{L,L'}(z)` is `z` on `L`. -/
theorem cocharacter_apply_of_mem_left (P : ψ.ComplementaryLagrangianPair) (z : ℂˣ)
    {a : ℂ ⊗[ℚ] V} (ha : a ∈ P.left) : (P.cocharacter z).val a = z • a := by
  simpa only [add_zero] using cocharacter_apply_add P z ha P.right.zero_mem

/-- `μ_{L,L'}(z)` is a symplectic similitude with multiplier `z`: it lies in `GSp(ψ)(ℂ)`. -/
theorem cocharacter_similitude (P : ψ.ComplementaryLagrangianPair) (z : ℂˣ) (x y : ℂ ⊗[ℚ] V) :
    ψ.baseChange ℂ ((P.cocharacter z).val x) ((P.cocharacter z).val y) =
      (z : ℂ) * ψ.baseChange ℂ x y := by
  have hdec : ∀ x : ℂ ⊗[ℚ] V, ∃ a ∈ P.left, ∃ b ∈ P.right, a + b = x := fun x =>
    Submodule.mem_sup.1 (by rw [P.isCompl.sup_eq_top]; exact Submodule.mem_top)
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
  obtain ⟨a', ha', b', hb', rfl⟩ := hdec y
  rw [cocharacter_apply_add P z ha hb, cocharacter_apply_add P z ha' hb']
  simp only [Units.smul_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, P.left_isotropic a ha a' ha', P.right_isotropic b hb b' hb']
  ring

/-- The standard symplectic form `ψ(x, y) = x₀y₁ - x₁y₀` on `V = ℚ²`. -/
def stdSymplectic : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem stdSymplectic_apply (x y : Fin 2 → ℚ) :
    stdSymplectic x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- The vector `1 ⊗ eᵢ` of `V(ℂ) = ℂ ⊗ ℚ²`. -/
abbrev basisC (i : Fin 2) : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ Pi.single i 1

/-- `V(ℂ) ≅ ℂ²`. -/
abbrev coordsC : ℂ ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[ℂ] (Fin 2 → ℂ) := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 2)

theorem coordsC_basisC (i j : Fin 2) : coordsC (basisC i) j = if j = i then 1 else 0 := by
  simp only [basisC, piScalarRight_apply, piScalarRightHom_tmul, Pi.single_apply, ite_smul,
    one_smul, zero_smul]

/-- The line `ℂ eᵢ` is totally isotropic for `ψ`. -/
theorem stdSymplectic_isotropic (i : Fin 2) : ∀ x ∈ ℂ ∙ basisC i, ∀ y ∈ ℂ ∙ basisC i,
    stdSymplectic.baseChange ℂ x y = 0 := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  fin_cases i <;>
    simp only [basisC, Fin.zero_eta, Fin.mk_one, Fin.isValue, map_smul, smul_apply,
      baseChange_tmul, stdSymplectic_apply, Pi.single_eq_same, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, mul_zero, mul_one, sub_self, zero_smul, smul_eq_mul]

/-- The coordinate lagrangians `L = ℂ e₀`, `L' = ℂ e₁` of `V(ℂ)` for the standard symplectic
space `(ℚ², ψ)`: the smallest symplectic space over `ℚ`, `V(ℂ) = L ⊕ L'`. -/
def stdLagrangians : stdSymplectic.ComplementaryLagrangianPair where
  left := ℂ ∙ basisC 0
  right := ℂ ∙ basisC 1
  left_isotropic := stdSymplectic_isotropic 0
  right_isotropic := stdSymplectic_isotropic 1
  isCompl := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
      have h := congrArg (fun v => coordsC v 0) hb
      simp only [map_smul, Pi.smul_apply, coordsC_basisC, smul_eq_mul] at h
      norm_num at h
      simp only [← h, Fin.isValue, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = coordsC x 0 • basisC 0 + coordsC x 1 • basisC 1 := by
        apply coordsC.injective
        funext j
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, piScalarRight_apply,
          map_add, map_smul, piScalarRightHom_tmul, Rat.smul_one_eq_cast, Pi.add_apply,
          Pi.smul_apply, Pi.single_eq_same, Rat.cast_one, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
          one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, Rat.cast_zero, mul_zero, add_zero,
          zero_add]
      rw [hx]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
        (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)

end LinearMap.BilinForm.Sanity

namespace RootPairing.Base.Sanity

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base) {Γ : Type*} [Group Γ] (ρ : Γ →* RootPairing.Aut P)

/-- If `Γ` acts through the Weyl group (e.g. `G` split, `ρ = 1`), the `*`-action is trivial:
`w_σ = ρ(σ)⁻¹`. -/
theorem exists_starAction_trivial (hρ : ∀ σ, ρ σ ∈ P.weylGroup) :
    ∃ A : b.StarAction Γ ρ, ∀ σ i, A.toFun σ i = i :=
  ⟨{ toFun := fun _ i => i
     exists_weylGroup := fun σ => ⟨(ρ σ)⁻¹, inv_mem (hρ σ), fun i => by
       rw [map_inv]; exact (Equiv.symm_apply_apply _ _).symm⟩ }, fun _ _ => rfl⟩

/-- Quasi-split case: if `ρ` preserves the base `Δ`, the `*`-action is the given action
(`w_σ = 1`). -/
theorem exists_starAction_of_mem_support
    (hρ : ∀ σ (i : b.support), RootPairing.Equiv.indexHom P (ρ σ) i ∈ b.support) :
    ∃ A : b.StarAction Γ ρ, ∀ σ i, (A.toFun σ i : ι) = RootPairing.Equiv.indexHom P (ρ σ) i :=
  ⟨{ toFun := fun σ i => ⟨_, hρ σ i⟩
     exists_weylGroup := fun _ => ⟨1, one_mem _, fun _ => by simp only [Equiv.indexHom_apply,
         Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply]⟩ }, fun _ _ => rfl⟩

/-- Each `σ *` is a permutation of the simple roots. -/
theorem StarAction.bijective (A : b.StarAction Γ ρ) (σ : Γ) : Function.Bijective (A.toFun σ) := by
  refine Finite.injective_iff_bijective.1 fun i j hij => ?_
  obtain ⟨w, -, hw⟩ := A.exists_weylGroup σ
  have := congrArg Subtype.val hij
  rw [hw, hw] at this
  exact Subtype.ext (by
    simpa only [SetLike.coe_eq_coe, Equiv.indexHom_apply, EmbeddingLike.apply_eq_iff_eq] using this)

end RootPairing.Base.Sanity

namespace RootPairing.Base.Sanity

/-- The roots `±2e₀, ±2e₁` of `A₁ × A₁` in `ℤ²`. -/
def rootA1A1 : Fin 4 ↪ (Fin 2 → ℤ) :=
  ⟨![![2, 0], ![0, 2], ![-2, 0], ![0, -2]], by decide⟩

/-- The coroots `±e₀*, ±e₁*`. -/
def corootA1A1 : Fin 4 ↪ Module.Dual ℤ (Fin 2 → ℤ) :=
  ⟨![LinearMap.proj 0, LinearMap.proj 1, -LinearMap.proj 0, -LinearMap.proj 1], fun i j h => by
    have h0 := LinearMap.congr_fun h (Pi.single 0 1)
    have h1 := LinearMap.congr_fun h (Pi.single 1 1)
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
        LinearMap.coe_proj, Function.eval, Pi.single_eq_same, ne_eq, zero_ne_one,
        not_false_eq_true, Pi.single_eq_of_ne, Fin.mk_one, Matrix.cons_val_one, one_ne_zero,
        Fin.reduceFinMk, Matrix.cons_val, LinearMap.neg_apply, Int.reduceNeg, reduceCtorEq,
        neg_zero, zero_eq_neg, neg_eq_zero] at h0 h1 ⊢⟩

theorem rootA1A1_apply (i : Fin 4) : rootA1A1 i = ![![2, 0], ![0, 2], ![-2, 0], ![0, -2]] i := rfl

theorem corootA1A1_apply (i : Fin 4) :
    corootA1A1 i = ![LinearMap.proj 0, LinearMap.proj 1, -LinearMap.proj 0, -LinearMap.proj 1] i :=
  rfl

/-- The root datum `A₁ × A₁` on `ℤ²`. -/
def rootDatumA1A1 : RootPairing (Fin 4) ℤ (Fin 2 → ℤ) (Module.Dual ℤ (Fin 2 → ℤ)) where
  toLinearMap := Module.Dual.eval ℤ _
  root := rootA1A1
  coroot := corootA1A1
  root_coroot_two i := by fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, LinearMap.coe_proj, Function.eval, Fin.mk_one, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val, Int.reduceNeg, rootA1A1_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, corootA1A1_apply, Module.Dual.eval_apply, Matrix.cons_val_fin_one, neg_neg,
      map_neg]
  reflectionPerm := ![Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2, Equiv.swap 1 3]
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> (ext k; fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta,
        Matrix.cons_val_zero, LinearMap.coe_proj, Function.eval, zero_ne_one, Fin.mk_one,
        Matrix.cons_val_one, one_ne_zero, Fin.reduceFinMk, Matrix.cons_val, Int.reduceNeg,
        neg_zero, rootA1A1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, corootA1A1_apply,
        Module.Dual.eval_apply, Matrix.cons_val_fin_one, neg_neg, Matrix.smul_cons,
        Int.zsmul_eq_mul, Int.reduceMul, mul_zero, Matrix.smul_empty, Pi.sub_apply, Int.reduceSub,
        Equiv.swap_apply_left, Matrix.cons_val', sub_self, zero_smul, Pi.zero_apply, sub_zero,
        neg_smul, Matrix.neg_cons, Matrix.neg_empty, sub_neg_eq_add, Int.reduceAdd,
        Equiv.swap_apply_right, smul_neg, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
        map_neg])
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> (ext k; fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta,
        Matrix.cons_val_zero, LinearMap.coe_proj, Function.eval, Pi.single_eq_same, ne_eq,
        zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, Fin.mk_one, Matrix.cons_val_one,
        one_ne_zero, Fin.reduceFinMk, Matrix.cons_val, LinearMap.neg_apply, Int.reduceNeg,
        neg_zero, rootA1A1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, corootA1A1_apply,
        Module.Dual.eval_apply, Matrix.cons_val_fin_one, neg_neg, Int.zsmul_eq_mul, mul_zero,
        Int.reduceSub, Equiv.swap_apply_left, sub_self, zero_smul, sub_zero, neg_smul,
        sub_neg_eq_add, Int.reduceAdd, Equiv.swap_apply_right, LinearMap.coe_comp,
        LinearMap.coe_single, Function.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        mul_one, LinearMap.neg_comp, LinearMap.add_apply, add_zero, smul_neg,
        Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, map_neg])

theorem rootDatumA1A1_root (i : Fin 4) :
    rootDatumA1A1.root i = ![![2, 0], ![0, 2], ![-2, 0], ![0, -2]] i :=
  rfl

theorem rootDatumA1A1_coroot (i : Fin 4) :
    rootDatumA1A1.coroot i = ![LinearMap.proj 0, LinearMap.proj 1, -LinearMap.proj 0,
        -LinearMap.proj 1] i :=
  rfl

/-- The base `Δ = {2e₀, 2e₁}`. -/
def baseA1A1 : rootDatumA1A1.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.reduceNeg,
        rootA1A1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_fin_one,
        Matrix.smul_cons, Int.zsmul_eq_mul, mul_zero, Matrix.smul_empty, Pi.zero_apply, add_zero,
        Pi.add_apply, mul_eq_zero, OfNat.ofNat_ne_zero, or_false, zero_add, rootDatumA1A1] at h0 h1
    exact ⟨h0, h1⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := LinearMap.congr_fun h (Pi.single 0 1)
    have h1 := LinearMap.congr_fun h (Pi.single 1 1)
    simp only [Fin.isValue, Matrix.cons_val_zero, LinearMap.coe_proj, Function.eval,
        Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
        Matrix.cons_val_one, one_ne_zero, Nat.succ_eq_add_one, Nat.reduceAdd, corootA1A1_apply,
        Int.zsmul_eq_mul, mul_zero, LinearMap.smul_apply, mul_one, LinearMap.add_apply, add_zero,
        zero_add, LinearMap.zero_apply, rootDatumA1A1] at h0 h1
    exact ⟨h0, h1⟩
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, zero_ne_one,
        or_false, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Fin.isValue, one_ne_zero,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_true], rfl⟩)
    · refine Or.inr (AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, zero_ne_one,
        or_false, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff], ?_⟩)
      ext k; fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
          Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Int.reduceNeg,
          neg_zero, rootA1A1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_fin_one,
          neg_neg, Matrix.cons_val', Pi.neg_apply, rootDatumA1A1]
    · refine Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Fin.isValue, one_ne_zero,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_true], ?_⟩)
      ext k; fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
          Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Int.reduceNeg,
          neg_zero, rootA1A1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_fin_one,
          neg_neg, Matrix.cons_val', Pi.neg_apply, rootDatumA1A1]
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, zero_ne_one,
        or_false, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Fin.isValue, one_ne_zero,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_true], rfl⟩)
    · refine Or.inr (AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, zero_ne_one,
        or_false, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff], ?_⟩)
      simp only [Fin.isValue, Matrix.cons_val_zero, Fin.reduceFinMk, Matrix.cons_val,
          Nat.succ_eq_add_one, Nat.reduceAdd, corootA1A1_apply, neg_neg, rootDatumA1A1]
    · refine Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Fin.isValue, one_ne_zero,
        Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_true], ?_⟩)
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk,
          Matrix.cons_val, Nat.succ_eq_add_one, Nat.reduceAdd, corootA1A1_apply, neg_neg,
          rootDatumA1A1]

/-- The coordinate swap `e₀ ↔ e₁` of `ℤ²`. -/
abbrev swapA1A1 : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap 0 1)

/-- The diagram automorphism of `A₁ × A₁` swapping the two factors. -/
def swapAut : RootPairing.Aut rootDatumA1A1 where
  weightMap := swapA1A1
  coweightMap := swapA1A1.dualMap
  indexEquiv := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)
  weight_coweight_transpose := by
    ext f x
    simp only [Fin.isValue, Module.Dual.eval_apply, LinearMap.coe_comp, LinearMap.coe_single,
        Function.comp_apply, rootDatumA1A1, flip_toLinearMap, LinearEquiv.coe_coe,
        LinearMap.toLinearMap_toPerfPair, LinearMap.dualMap_apply, LinearEquiv.funCongrLeft_apply,
        LinearMap.flip_apply, LinearEquiv.comp_coe, LinearEquiv.trans_apply,
        LinearEquiv.dualMap_apply]
  root_weightMap := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Int.reduceNeg,
        rootA1A1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_fin_one,
        Equiv.swap_apply_left, Matrix.cons_val', Equiv.swap_apply_right, Function.comp_apply,
        rootDatumA1A1, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
        LinearMap.funLeft_apply, Equiv.coe_trans, Equiv.swap_apply_def, Fin.reduceEq,
        ↓reduceIte]
  coroot_coweightMap := by
    funext i
    apply LinearMap.ext
    intro x
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
        LinearMap.coe_proj, Function.eval, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
        Matrix.cons_val, LinearMap.neg_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
        corootA1A1_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Function.comp_apply,
        rootDatumA1A1, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
        LinearEquiv.dualMap_apply, LinearMap.funLeft_apply, Equiv.coe_trans, Equiv.symm_trans,
        Equiv.symm_swap, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, map_neg]
  bijective_weightMap := swapA1A1.bijective
  bijective_coweightMap := swapA1A1.dualMap.bijective

/-- The swap is an involution. -/
theorem swapAut_mul_self : swapAut * swapAut = 1 := by
  apply RootPairing.Equiv.weightHom_injective
  rw [map_mul, map_one]
  ext x k
  fin_cases k <;> rfl

/-- `Γ = Gal(ℚ(i)/ℚ) ≅ ℤˣ` on the root datum of `Res_{ℚ(i)/ℚ} SL₂`: conjugation swaps the
factors. -/
def galoisActionA1A1 : ℤˣ →* RootPairing.Aut rootDatumA1A1 where
  toFun u := if u = 1 then 1 else swapAut
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp only [mul_one, ↓reduceIte]
    · simp only [mul_neg, mul_one, neg_units_ne_self, ↓reduceIte, one_mul]
    · simp only [mul_one, neg_units_ne_self, ↓reduceIte]
    · simp only [mul_neg, mul_one, neg_neg]
      exact swapAut_mul_self.symm

theorem galoisActionA1A1_mem_support (σ : ℤˣ) (i : baseA1A1.support) :
    RootPairing.Equiv.indexHom _ (galoisActionA1A1 σ) i ∈ baseA1A1.support := by
  obtain ⟨i, hi⟩ := i
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa only [galoisActionA1A1, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte,
      Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply] using hi
  · simp only [baseA1A1, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, galoisActionA1A1,
      swapAut, MonoidHom.coe_mk, OneHom.coe_mk, neg_units_ne_self, ↓reduceIte, Equiv.indexHom_apply,
      Equiv.trans_apply] at hi ⊢
    rcases hi with rfl | rfl <;> decide

/-- The `*`-action of `Gal(ℚ(i)/ℚ)` on the Dynkin diagram `A₁ × A₁ = {2e₀, 2e₁}` of the
quasi-split group `Res_{ℚ(i)/ℚ} SL₂`: `ρ` preserves the base, so `w_σ = 1` and conjugation swaps
the two nodes. -/
def starActionA1A1 : baseA1A1.StarAction ℤˣ galoisActionA1A1 :=
  (RootPairing.Base.Sanity.exists_starAction_of_mem_support baseA1A1 galoisActionA1A1
    galoisActionA1A1_mem_support).choose

/-- The `*`-action of `Res_{ℚ(i)/ℚ} SL₂` is not trivial: `(-1) * 2e₀ = 2e₁`. -/
theorem starActionA1A1_toFun_neg_one_ne_id : starActionA1A1.toFun (-1) ≠ id := by
  intro h
  have h0 := (RootPairing.Base.Sanity.exists_starAction_of_mem_support baseA1A1 galoisActionA1A1
    galoisActionA1A1_mem_support).choose_spec (-1) ⟨0, by
      simp only [baseA1A1, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
        or_false]⟩
  rw [← starActionA1A1, h] at h0
  simp only [Fin.isValue, id_eq, galoisActionA1A1, swapAut, MonoidHom.coe_mk, OneHom.coe_mk,
    neg_units_ne_self, ↓reduceIte, Equiv.indexHom_apply, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_def, Fin.reduceEq, zero_ne_one] at h0

end RootPairing.Base.Sanity

namespace ShimuraDatum.Sanity

open LinearMap.BilinForm.Sanity Complex

/-- `V(A) = A ⊗ ℚ² ≅ A²`. -/
abbrev coordsA (A : Type) [CommRing A] [Algebra ℚ A] :
    A ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[A] (Fin 2 → A) :=
  TensorProduct.piScalarRight ℚ A A (Fin 2)

theorem coordsA_tmul {A : Type} [CommRing A] [Algebra ℚ A] (a : A) (v : Fin 2 → ℚ) :
    coordsA A (a ⊗ₜ v) = fun i => v i • a := by
  simp only [coordsA, piScalarRight_apply, piScalarRightHom_tmul]

/-- `ψ_A(x, y) = x₀y₁ - x₁y₀` in the coordinates of `A ⊗ ℚ² = A²`. -/
theorem stdSymplectic_baseChange {A : Type} [CommRing A] [Algebra ℚ A]
    (x y : A ⊗[ℚ] (Fin 2 → ℚ)) :
    stdSymplectic.baseChange A x y =
      coordsA A x 0 * coordsA A y 1 - coordsA A x 1 * coordsA A y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_mul, sub_self]
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply, mul_zero, sub_self]
    | tmul b w =>
      simp only [LinearMap.BilinForm.baseChange_tmul, stdSymplectic_apply, coordsA_tmul,
        Algebra.smul_def, map_sub, map_mul]
      ring
    | add y y' hy hy' =>
      simp only [map_add, Pi.add_apply]
      linear_combination hy + hy'
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    linear_combination hx + hx'

theorem stdSymplectic_nondegenerate : stdSymplectic.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 := hx (Pi.single 1 1)
    have h1 := hx (Pi.single 0 1)
    simp only [stdSymplectic_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
      Pi.single_eq_of_ne zero_ne_one, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · have h0 := hy (Pi.single 1 1)
    have h1 := hy (Pi.single 0 1)
    simp only [stdSymplectic_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
      Pi.single_eq_of_ne zero_ne_one, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1

/-- The standard representation `ρ : GL₂ → GL(ℚ²)`: `ρ_A(g)` acts on `A ⊗ ℚ² = A²` by `g`. -/
def stdRep (A : CommAlgCat.{0} ℚ) :
    GL2.obj A →* LinearMap.GeneralLinearGroup A (A ⊗[ℚ] (Fin 2 → ℚ)) :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv (coordsA A).symm).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := A)).toMonoidHom

theorem coordsA_stdRep (A : CommAlgCat.{0} ℚ) (g : GL2.obj A) (x : A ⊗[ℚ] (Fin 2 → ℚ)) :
    coordsA A ((stdRep A g : Module.End A (A ⊗[ℚ] (Fin 2 → ℚ))) x) =
      (Units.val (α := Matrix (Fin 2) (Fin 2) A) g).mulVec (coordsA A x) := by
  change coordsA A ((coordsA A).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem coordsA_stdRep_complex (g : GL2.obj (.of ℚ ℂ)) (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    coordsA ℂ ((stdRep (.of ℚ ℂ) g : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) x) =
      (Units.val (α := Matrix (Fin 2) (Fin 2) ℂ) g).mulVec (coordsA ℂ x) :=
  coordsA_stdRep (.of ℚ ℂ) g x

theorem coe_GL2_map {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) (g : GL2.obj A) :
    Units.val (α := Matrix (Fin 2) (Fin 2) B) ((GL2.map f).hom g) =
      (Units.val (α := Matrix (Fin 2) (Fin 2) A) g).map f.hom :=
  rfl

theorem coordsA_rTensor {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : A ⊗[ℚ] (Fin 2 → ℚ)) :
    coordsA B (f.toLinearMap.rTensor _ x) = fun i => f (coordsA A x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]; rfl
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, coordsA_tmul, map_smul]
  | add x y hx hy =>
    funext i
    simp only [map_add, Pi.add_apply, hx, hy]

/-- `(1, -i) ∈ ℂ ⊗ ℚ²`. -/
def vMinus : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (coordsA ℂ).symm ![1, -I]

/-- `(1, i) ∈ ℂ ⊗ ℚ²`. -/
def vPlus : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (coordsA ℂ).symm ![1, I]

theorem coordsA_vMinus : coordsA ℂ vMinus = ![1, -I] :=
  LinearEquiv.apply_symm_apply _ _

theorem coordsA_vPlus : coordsA ℂ vPlus = ![1, I] :=
  LinearEquiv.apply_symm_apply _ _

theorem eq_smul_vMinus_add_smul_vPlus (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x = ((coordsA ℂ x 0 + I * coordsA ℂ x 1) / 2) • vMinus +
      ((coordsA ℂ x 0 - I * coordsA ℂ x 1) / 2) • vPlus := by
  apply (coordsA ℂ).injective
  rw [map_add, map_smul, map_smul, coordsA_vMinus, coordsA_vPlus]
  generalize coordsA ℂ x = v
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp only [Fin.isValue, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.smul_cons, smul_eq_mul, mul_one, mul_neg, Matrix.smul_empty,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ring
  · linear_combination (v 1) * I_sq

theorem isCompl_vMinus_vPlus : IsCompl (ℂ ∙ vMinus) (ℂ ∙ vPlus) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    have h0 := congrArg (fun v => coordsA ℂ v 0) hb
    have h1 := congrArg (fun v => coordsA ℂ v 1) hb
    simp only [vPlus, Fin.isValue, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, mul_one, vMinus, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_neg] at h0 h1
    have ha : a * (2 * I) = 0 := by linear_combination h1 - I * h0
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero, or_self, or_false] at ha
    simp only [ha, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [eq_smul_vMinus_add_smul_vPlus x]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem coordsA_complexConj (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) (i : Fin 2) :
    coordsA ℂ (TensorProduct.complexConj ℚ (Fin 2 → ℚ) x) i =
      starRingEnd ℂ (coordsA ℂ x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul z v => simp only [complexConj, map_tmul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.coe_restrictScalars, conjAe_coe, LinearMap.id_coe, id_eq, piScalarRight_apply,
      piScalarRightHom_tmul, Rat.smul_def, map_mul, map_ratCast]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem complexConj_smul_vMinus (c : ℂ) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) (c • vMinus) = starRingEnd ℂ c • vPlus := by
  apply (coordsA ℂ).injective
  funext i
  rw [coordsA_complexConj]
  fin_cases i <;> simp only [vMinus, Fin.zero_eta, Fin.isValue, map_smul,
      LinearEquiv.apply_symm_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      vPlus, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, map_neg, map_mul,
      conj_I, neg_neg]

theorem complexConj_smul_vPlus (c : ℂ) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) (c • vPlus) = starRingEnd ℂ c • vMinus := by
  apply (coordsA ℂ).injective
  funext i
  rw [coordsA_complexConj]
  fin_cases i <;> simp only [vPlus, Fin.zero_eta, Fin.isValue, map_smul,
      LinearEquiv.apply_symm_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      vMinus, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, conj_I, mul_neg]

/-- `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)`, and `V^{p,q} = 0` otherwise. -/
def hodgeComponentI (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  if pq = (-1, 0) then ℂ ∙ vMinus else if pq = (0, -1) then ℂ ∙ vPlus else ⊥

theorem hodgeComponentI_neg_one_zero : hodgeComponentI (-1, 0) = ℂ ∙ vMinus :=
  if_pos rfl

theorem hodgeComponentI_zero_neg_one : hodgeComponentI (0, -1) = ℂ ∙ vPlus := by
  simp only [hodgeComponentI, Int.reduceNeg, Prod.mk.injEq, zero_eq_neg, one_ne_zero, neg_eq_zero,
      and_self, ↓reduceIte]

theorem hodgeComponentI_of_ne {pq : ℤ × ℤ} (h₁ : pq ≠ (-1, 0)) (h₂ : pq ≠ (0, -1)) :
    hodgeComponentI pq = ⊥ := by
  simp only [hodgeComponentI, h₁, h₂, ↓reduceIte]

theorem mem_hodgeComponentI {pq : ℤ × ℤ} {x : ℂ ⊗[ℚ] (Fin 2 → ℚ)}
    (hx : x ∈ hodgeComponentI pq) :
    (pq = (-1, 0) ∧ ∃ c : ℂ, c • vMinus = x) ∨ (pq = (0, -1) ∧ ∃ c : ℂ, c • vPlus = x) ∨
      x = 0 := by
  by_cases h₁ : pq = (-1, 0)
  · rw [h₁, hodgeComponentI_neg_one_zero] at hx
    exact Or.inl ⟨h₁, Submodule.mem_span_singleton.1 hx⟩
  · by_cases h₂ : pq = (0, -1)
    · rw [h₂, hodgeComponentI_zero_neg_one] at hx
      exact Or.inr (Or.inl ⟨h₂, Submodule.mem_span_singleton.1 hx⟩)
    · rw [hodgeComponentI_of_ne h₁ h₂] at hx
      exact Or.inr (Or.inr ((Submodule.mem_bot ℂ).1 hx))

/-- The Hodge structure of `h_i` on `V = ℚ²`, of type `{(-1,0),(0,-1)}`. -/
def hodgeI : HodgeStructure ℚ (Fin 2 → ℚ) where
  component := hodgeComponentI
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h₁ : i = (-1, 0)
      · subst h₁
        rw [hodgeComponentI_neg_one_zero]
        refine isCompl_vMinus_vPlus.disjoint.mono_right (iSup₂_le fun j hj => ?_)
        by_cases h₂ : j = (0, -1)
        · rw [h₂, hodgeComponentI_zero_neg_one]
        · rw [hodgeComponentI_of_ne hj h₂]
          exact bot_le
      · by_cases h₂ : i = (0, -1)
        · subst h₂
          rw [hodgeComponentI_zero_neg_one]
          refine isCompl_vMinus_vPlus.disjoint.symm.mono_right (iSup₂_le fun j hj => ?_)
          by_cases h₁' : j = (-1, 0)
          · rw [h₁', hodgeComponentI_neg_one_zero]
          · rw [hodgeComponentI_of_ne h₁' hj]
            exact bot_le
        · rw [hodgeComponentI_of_ne h₁ h₂]
          exact disjoint_bot_left
    · rw [← isCompl_vMinus_vPlus.sup_eq_top]
      exact sup_le (le_iSup_of_le (-1, 0) hodgeComponentI_neg_one_zero.ge)
        (le_iSup_of_le (0, -1) hodgeComponentI_zero_neg_one.ge)
  conj_mem p q x hx := by
    rcases mem_hodgeComponentI hx with ⟨h, c, rfl⟩ | ⟨h, c, rfl⟩ | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [complexConj_smul_vMinus, hodgeComponentI_zero_neg_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [complexConj_smul_vPlus, hodgeComponentI_neg_one_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [map_zero]
      exact zero_mem _

theorem type_hodgeI : hodgeI.type ⊆ {(-1, 0), (0, -1)} := fun pq hpq => by
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hpq (hodgeComponentI_of_ne h.1 h.2)

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem {V : Type*} [AddCommGroup V] [Module ℚ V]
    (D : HodgeStructure ℚ V) (z : ℂˣ × ℂˣ) {p q : ℤ} {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ D.component (p, q)) :
    (D.hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap D.component) D.isInternal
  have h : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun pq => D.component pq) (p, q) ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
    exact (DirectSum.coeLinearMap_of (A := D.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := D.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => D.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [h]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := D.component) (p, q) _).trans ?_
  simp only [zpow_neg, SetLike.mk_smul_of_tower_mk, Units.smul_def, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]

theorem complexSplitting_symm_apply (u v : ℂ) :
    complexSplitting.symm (u, v) = (1 : ℂ) ⊗ₜ ((u + v) / 2) + I ⊗ₜ (-I * (u - v) / 2) := by
  rw [AlgEquiv.symm_apply_eq, map_add, complexSplitting_tmul, complexSplitting_tmul]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, map_one, one_mul, Complex.conj_I]
  · linear_combination ((u - v) / 2) * I_sq
  · linear_combination (-(u - v) / 2) * I_sq

/-- `h_ℂ(z₁, z₂) = (a -b; b a)` with `a = (z₁ + z₂)/2`, `b = -i(z₁ - z₂)/2`. -/
theorem hI_complex (z : ℂˣ × ℂˣ) :
    Units.val (α := Matrix (Fin 2) (Fin 2) ℂ) (hI.complex z) =
      !![((z.1 : ℂ) + z.2) / 2, -(-I * ((z.1 : ℂ) - z.2) / 2);
        -I * ((z.1 : ℂ) - z.2) / 2, ((z.1 : ℂ) + z.2) / 2] := by
  change gaussMat ℂ (cmMap ℂ (complexSplitting.symm ((z.1 : ℂ), (z.2 : ℂ)))) = _
  rw [complexSplitting_symm_apply, cmMap_mk, gaussMat_mk]

theorem stdRep_hI_complex_vMinus (z : ℂˣ × ℂˣ) :
    (stdRep (.of ℚ ℂ) (hI.complex z) : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) vMinus =
      (z.1 : ℂ) • vMinus := by
  apply (coordsA ℂ).injective
  rw [coordsA_stdRep_complex, hI_complex, map_smul, coordsA_vMinus]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [Matrix.mulVec, dotProduct, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_neg, neg_neg, Pi.smul_apply,
        smul_eq_mul]
  · linear_combination (-((z.1 : ℂ) - z.2) / 2) * I_sq
  · ring

theorem stdRep_hI_complex_vPlus (z : ℂˣ × ℂˣ) :
    (stdRep (.of ℚ ℂ) (hI.complex z) : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) vPlus =
      (z.2 : ℂ) • vPlus := by
  apply (coordsA ℂ).injective
  rw [coordsA_stdRep_complex, hI_complex, map_smul, coordsA_vPlus]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [Matrix.mulVec, dotProduct, neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.sum_univ_two, mul_one, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  · linear_combination (((z.1 : ℂ) - z.2) / 2) * I_sq
  · ring

/-- `ρ ∘ h_ℂ` is the Hodge action of `hodgeI`. -/
theorem stdRep_comp_hI_complex : (stdRep (.of ℚ ℂ)).comp hI.complex = hodgeI.hodgeActionC := by
  refine MonoidHom.ext fun z => Units.ext (LinearMap.ext fun x => ?_)
  rw [eq_smul_vMinus_add_smul_vPlus x]
  simp only [MonoidHom.comp_apply, map_add, map_smul]
  rw [stdRep_hI_complex_vMinus, stdRep_hI_complex_vPlus,
    hodgeActionC_apply_of_mem hodgeI z (p := -1) (q := 0)
      (hodgeComponentI_neg_one_zero.ge (Submodule.mem_span_singleton_self _)),
    hodgeActionC_apply_of_mem hodgeI z (p := 0) (q := -1)
      (hodgeComponentI_zero_neg_one.ge (Submodule.mem_span_singleton_self _))]
  simp only [Fin.isValue, piScalarRight_apply, Int.reduceNeg, neg_neg, zpow_ofNat, pow_one,
      neg_zero, pow_zero, mul_one, one_mul]

/-- The Weil operator `C = h(i)` is `(0 -1; 1 0)` on `ℂ ⊗ ℚ² = ℂ²`. -/
theorem coordsA_hodgeAction_I (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    coordsA ℂ ((hodgeI.hodgeAction (Units.mk0 I I_ne_zero) :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) x) = ![-coordsA ℂ x 1, coordsA ℂ x 0] := by
  rw [show hodgeI.hodgeAction (Units.mk0 I I_ne_zero) = hodgeI.hodgeActionC
      (Units.mk0 I I_ne_zero, Units.map (starRingEnd ℂ : ℂ →* ℂ) (Units.mk0 I I_ne_zero)) from rfl,
    ← stdRep_comp_hI_complex, MonoidHom.comp_apply, coordsA_stdRep_complex, hI_complex]
  generalize coordsA ℂ x = v
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [Matrix.mulVec, dotProduct, Units.val_mk0, Units.coe_map, MonoidHom.coe_coe, conj_I,
        add_neg_cancel, zero_div, sub_neg_eq_add, neg_mul, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, zero_mul,
        Matrix.cons_val_one, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, neg_inj, add_zero]
  · linear_combination (-(v 1)) * I_sq
  · linear_combination (-(v 0)) * I_sq

/-- `ψ` polarizes `hodgeI`: `ψ(x, Cx) = x₀² + x₁² > 0` on real `x ≠ 0`. -/
theorem isPolarization_hodgeI : hodgeI.IsPolarization (-1) stdSymplectic := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨fun p q p' q' x y _ _ hx hy hne => ?_, fun x _ y _ => ?_, fun x _ hx hx0 => ?_⟩
  · rcases mem_hodgeComponentI hx with ⟨h, c, rfl⟩ | ⟨h, c, rfl⟩ | rfl
    · rcases mem_hodgeComponentI hy with ⟨h', d, rfl⟩ | ⟨h', d, rfl⟩ | rfl
      · rw [stdSymplectic_baseChange, map_smul, map_smul, coordsA_vMinus]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.smul_apply,
            Matrix.cons_val_zero, smul_eq_mul, mul_one, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mul_neg, neg_mul, sub_neg_eq_add]
        ring
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        norm_num at hne
      · exact map_zero _
    · rcases mem_hodgeComponentI hy with ⟨h', d, rfl⟩ | ⟨h', d, rfl⟩ | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        norm_num at hne
      · rw [stdSymplectic_baseChange, map_smul, map_smul, coordsA_vPlus]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.smul_apply,
            Matrix.cons_val_zero, smul_eq_mul, mul_one, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
        ring
      · exact map_zero _
    · rw [map_zero, LinearMap.zero_apply]
  · rw [stdSymplectic_baseChange, stdSymplectic_baseChange, coordsA_hodgeAction_I,
      coordsA_hodgeAction_I]
    generalize coordsA ℂ x = u
    generalize coordsA ℂ y = v
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_neg, sub_neg_eq_add]
    ring
  · have hc : ∀ i, starRingEnd ℂ (coordsA ℂ x i) = coordsA ℂ x i := fun i => by
      rw [← coordsA_complexConj, hx]
    have h0 := Complex.conj_eq_iff_re.1 (hc 0)
    have h1 := Complex.conj_eq_iff_re.1 (hc 1)
    have hpos : 0 < (coordsA ℂ x 0).re ^ 2 + (coordsA ℂ x 1).re ^ 2 := by
      by_contra hle
      have e0 : (coordsA ℂ x 0).re = 0 := by
        nlinarith [sq_nonneg (coordsA ℂ x 0).re, sq_nonneg (coordsA ℂ x 1).re]
      have e1 : (coordsA ℂ x 1).re = 0 := by
        nlinarith [sq_nonneg (coordsA ℂ x 0).re, sq_nonneg (coordsA ℂ x 1).re]
      apply hx0
      apply (coordsA ℂ).injective
      rw [map_zero]
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [Pi.zero_apply, ← h0, e0, ofReal_zero]
      · rw [Pi.zero_apply, ← h1, e1, ofReal_zero]
    rw [stdSymplectic_baseChange, coordsA_hodgeAction_I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← h0, ← h1]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · ring
    · nlinarith

/-- Test (Milne p. 127, the Siegel case `n = 1`): the CM point `h_i` of `(GL₂, ℍ±)` is of Hodge
type, with `V = ℚ²`, `ψ(x, y) = x₀y₁ - x₁y₀`, `ρ` the standard representation (multiplier
`det g`), `V^{-1,0} = ℂ(1, -i)`, `V^{0,-1} = ℂ(1, i)` and `C = h(i) = (0 -1; 1 0)`, so that
`ψ(x, Cx) = x₀² + x₁² > 0`. -/
theorem isHodgeType_hI : IsHodgeType ({hI} : Set (DeligneHom GL2)) := by
  refine ⟨2, stdSymplectic, stdRep, stdSymplectic_nondegenerate, fun x => ?_, fun A => ?_,
    fun A B f g x => ?_, fun A g => ⟨Matrix.GeneralLinearGroup.det g, fun x y => ?_⟩,
    fun h hh => ?_⟩
  · rw [stdSymplectic_apply]
    ring
  · exact (LinearMap.GeneralLinearGroup.congrLinearEquiv _).injective.comp
      Matrix.GeneralLinearGroup.toLin.injective
  · apply (coordsA B).injective
    rw [coordsA_stdRep, coordsA_rTensor, coordsA_rTensor, coordsA_stdRep, coe_GL2_map]
    generalize coordsA A x = v
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.map_apply, Fin.sum_univ_two,
          map_add, map_mul]
  · have hd : ((Matrix.GeneralLinearGroup.det g : (↑A)ˣ) : ↑A) =
        (Units.val (α := Matrix (Fin 2) (Fin 2) A) g).det := rfl
    rw [stdSymplectic_baseChange, stdSymplectic_baseChange, coordsA_stdRep, coordsA_stdRep, hd,
      Matrix.det_fin_two]
    generalize Units.val (α := Matrix (Fin 2) (Fin 2) A) g = M
    generalize coordsA A x = u
    generalize coordsA A y = v
    simp only [Matrix.mulVec, dotProduct, Fin.isValue, Fin.sum_univ_two]
    ring
  · rw [Set.mem_singleton_iff] at hh
    subst hh
    exact ⟨hodgeI, type_hodgeI, Or.inl isPolarization_hodgeI, stdRep_comp_hI_complex⟩

/-- Non-instance: `h = 1` is not of Hodge type in `GL₂`. All of `V(ℂ)` would be of type `(0, 0)`,
so the type `⊆ {(-1,0),(0,-1)}` forces `V = 0`, and no `ρ` into `GL(0)` is injective on
`GL₂(ℚ)`. -/
theorem not_isHodgeType_trivialHom_GL2 :
    ¬ IsHodgeType ({trivialHom GL2} : Set (DeligneHom GL2)) := by
  rintro ⟨n, ψ, ρ, -, -, hinj, -, -, hX⟩
  obtain ⟨s, hs, -, hρ⟩ := hX _ rfl
  have hbot : ∀ pq, s.component pq = ⊥ := fun ⟨p, q⟩ => by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let u : ℂˣ := Units.mk0 2 two_ne_zero
    have h1 : s.hodgeActionC (u, u) = 1 := by
      rw [← hρ, MonoidHom.comp_apply]
      exact map_one _
    have h2 := hodgeActionC_apply_of_mem s (u, u) hx
    rw [h1] at h2
    have h3 : ((2 : ℂ) ^ (-p) * (2 : ℂ) ^ (-q) - 1) • x = 0 := by
      rw [sub_smul, one_smul]
      simpa only [u, zpow_neg, sub_eq_zero, Units.val_mk0, Units.val_one,
          Module.End.one_apply] using h2.symm
    rcases hs hne with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> norm_num at h3 <;>
      exact hx0 h3
  have htop : (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin n → ℚ))) = ⊥ := by
    rw [← s.isInternal.submodule_iSup_eq_top]
    exact iSup_eq_bot.2 hbot
  have hall : ∀ y : ℂ ⊗[ℚ] (Fin n → ℚ), y = 0 := fun y => by
    have hy : y ∈ (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin n → ℚ))) := Submodule.mem_top
    rw [htop] at hy
    exact (Submodule.mem_bot ℂ).1 hy
  have hempty : IsEmpty (Fin n) := ⟨fun i => by
    have h := congrArg (fun y => TensorProduct.piScalarRight ℚ ℂ ℂ (Fin n) y i)
      (hall ((1 : ℂ) ⊗ₜ[ℚ] Pi.single i 1))
    simp only [piScalarRight_apply, piScalarRightHom_tmul, Pi.single_eq_same, one_smul,
      map_zero, Pi.zero_apply] at h
    exact one_ne_zero h⟩
  have hsub : Subsingleton (ℚ ⊗[ℚ] (Fin n → ℚ)) :=
    (TensorProduct.piScalarRight ℚ ℚ ℚ (Fin n)).injective.subsingleton
  have h := hinj (.of ℚ ℚ) (a₁ := (-1 : GL (Fin 2) ℚ)) (a₂ := 1)
    (Units.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  have h00 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  exact absurd (h00.trans (Matrix.one_apply_eq (0 : Fin 2))) (by norm_num)

end ShimuraDatum.Sanity

namespace ShimuraDatum.Sanity.PGL2

open Complex Matrix

section SO21

open Matrix

variable (R : Type*) [CommRing R]

/-- The Gram matrix `J = diag(1, 1, -1)` of `q = x² + y² - z²`. -/
def jmat : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![1, 1, -1]

theorem jmat_mul_jmat : jmat R * jmat R = 1 := by
  rw [jmat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

variable {R}

theorem jmat_map {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) :
    (jmat R).map f = jmat S := by
  rw [jmat, jmat, Matrix.diagonal_map (map_zero f)]
  congr 1; ext i; fin_cases i <;> simp

variable (R)

/-- `SO(q)(R) = {g ∈ GL₃(R) | gᵀ J g = J, det g = 1}`. -/
def so21 : Subgroup (GL (Fin 3) R) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * g = jmat R ∧
    (g : Matrix (Fin 3) (Fin 3) R).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · change ((a * b : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R *
          ((a * b : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = jmat R
      rw [Units.val_mul, Matrix.transpose_mul]
      calc _ = (b : Matrix (Fin 3) (Fin 3) R)ᵀ *
            ((a : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * a) * b := by simp only [Matrix.mul_assoc]
        _ = jmat R := by rw [ha.1, hb.1]
    · rw [Units.val_mul, Matrix.det_mul, ha.2, hb.2, one_mul]
  inv_mem' {a} ha := by
    have h1 : (a : Matrix (Fin 3) (Fin 3) R) * ((a⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
        1 := a.mul_inv
    refine ⟨?_, ?_⟩
    · calc (↑a⁻¹ : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * ↑a⁻¹
          = (↑a⁻¹ : Matrix (Fin 3) (Fin 3) R)ᵀ *
              ((a : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * a) * ↑a⁻¹ := by rw [ha.1]
        _ = ((a : Matrix (Fin 3) (Fin 3) R) * ((a⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R))ᵀ *
              jmat R * ((a : Matrix (Fin 3) (Fin 3) R) *
                ((a⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = jmat R := by rw [h1]; simp
    · have := congrArg Matrix.det h1
      rw [Matrix.det_mul, ha.2, one_mul, Matrix.det_one] at this
      exact this

variable {R}

/-- The element of `SO(q)(R)` given by a matrix `M` with `MᵀJM = J`, `det M = 1`. -/
def so21Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * jmat R * M = jmat R) (hd : M.det = 1) :
    so21 R :=
  have hi : jmat R * Mᵀ * jmat R * M = 1 := by
    calc _ = jmat R * (Mᵀ * jmat R * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, jmat_mul_jmat]
  ⟨⟨M, jmat R * Mᵀ * jmat R, mul_eq_one_comm.mp hi, hi⟩, h, hd⟩

/-- The matrix of an element of `SO(q)(R)`. -/
abbrev mat21 (g : so21 R) : Matrix (Fin 3) (Fin 3) R := ((g : GL (Fin 3) R) : Matrix _ _ R)

@[simp]
theorem mat21_so21Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * jmat R * M = jmat R)
    (hd : M.det = 1) : mat21 (so21Mk M h hd) = M := rfl

theorem mat21_orth (g : so21 R) : (mat21 g)ᵀ * jmat R * mat21 g = jmat R := g.2.1

theorem det_mat21 (g : so21 R) : (mat21 g).det = 1 := g.2.2

theorem so21_ext {g h : so21 R} (e : mat21 g = mat21 h) : g = h := Subtype.ext (Units.ext e)

/-- `SO(q)(R) → SO(q)(S)` induced by a ring map. -/
def so21Map {S : Type*} [CommRing S] (f : R →+* S) : so21 R →* so21 S :=
  ((Matrix.GeneralLinearGroup.map f).comp (so21 R).subtype).codRestrict (so21 S) fun g => by
    refine ⟨?_, ?_⟩
    · change (f.mapMatrix (mat21 g))ᵀ * jmat S * f.mapMatrix (mat21 g) = jmat S
      rw [← jmat_map f, RingHom.mapMatrix_apply, ← Matrix.transpose_map,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← map_mul, ← map_mul, mat21_orth]
    · change (f.mapMatrix (mat21 g)).det = 1
      rw [← RingHom.map_det, det_mat21, map_one]

end SO21

/-- The group scheme `SO(q) ≅ PGL₂` over `ℚ`, `q = x² + y² - z²`, as a group functor. -/
def so21Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (so21 R)
  map f := GrpCat.ofHom (so21Map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so21_ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so21_ext rfl)

section Corep

open MvPolynomial Matrix

/-- The generic matrix `X = (x_ij)` over `ℚ[x_ij]`. -/
def genMat21 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Matrix.of fun i j => X (i, j)

/-- The relation matrix `XᵀJX - J` over `ℚ[x_ij]`. -/
def relMat21 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  genMat21ᵀ * jmat _ * genMat21 - jmat _

/-- The ideal `(XᵀJX - J, det X - 1)` of `ℚ[x_ij]`. -/
def so21Ideal : Ideal (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Ideal.span (Set.range (fun p : Fin 3 × Fin 3 => relMat21 p.1 p.2) ∪ {genMat21.det - 1})

/-- The coordinate ring `ℚ[x_ij] / (XᵀJX - J, det X - 1)` of `SO(q)`. -/
abbrev so21Ring : Type := MvPolynomial (Fin 3 × Fin 3) ℚ ⧸ so21Ideal

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem map_genMat21_relations (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    relMat21.map φ = (genMat21.map φ)ᵀ * jmat A * genMat21.map φ - jmat A := by
  unfold relMat21
  have := map_sub φ.toRingHom.mapMatrix (genMat21ᵀ * jmat _ * genMat21) (jmat _)
  rw [map_mul, map_mul] at this
  simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, jmat_map] using this

theorem so21Ideal_le_ker_iff (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    so21Ideal ≤ RingHom.ker φ ↔
      (genMat21.map φ)ᵀ * jmat A * genMat21.map φ = jmat A ∧ (genMat21.map φ).det = 1 := by
  have hd : φ (genMat21.det - 1) = (genMat21.map φ).det - 1 := by
    rw [map_sub, map_one]; exact congrArg (· - 1) (RingHom.map_det φ.toRingHom genMat21)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, ← map_genMat21_relations]
      ext i j
      exact h (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
    · rw [← sub_eq_zero, ← hd]
      exact h (Ideal.subset_span (Or.inr rfl))
  · rintro ⟨h1, h2⟩
    refine Ideal.span_le.mpr ?_
    rintro x (⟨p, rfl⟩ | hx)
    · change φ _ = 0
      have := congrFun (congrFun (map_genMat21_relations φ) p.1) p.2
      rw [Matrix.map_apply, h1, sub_self] at this
      exact this
    · rw [Set.mem_singleton_iff.mp hx]
      change φ _ = 0
      rw [hd, h2, sub_self]

theorem so21Ideal_le_ker_comp (q : so21Ring →ₐ[ℚ] A) :
    so21Ideal ≤ RingHom.ker (q.comp (Ideal.Quotient.mkₐ ℚ so21Ideal)) := fun x hx => by
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- The point of `SO(q)(A)` given by `q : ℚ[x_ij] / (XᵀJX - J, det X - 1) → A`. -/
def toSO21 (q : so21Ring →ₐ[ℚ] A) : so21 A :=
  so21Mk (genMat21.map (q.comp (Ideal.Quotient.mkₐ ℚ so21Ideal)))
    ((so21Ideal_le_ker_iff _).mp (so21Ideal_le_ker_comp q)).1
    ((so21Ideal_le_ker_iff _).mp (so21Ideal_le_ker_comp q)).2

theorem mat21_toSO21 (q : so21Ring →ₐ[ℚ] A) (i j : Fin 3) :
    mat21 (toSO21 q) i j = q (Ideal.Quotient.mk so21Ideal (X (i, j))) := rfl

theorem genMat21_map_aeval (g : so21 A) :
    genMat21.map (aeval fun p : Fin 3 × Fin 3 => mat21 g p.1 p.2) = mat21 g := by
  ext i j; simp [genMat21]

/-- The map `ℚ[x_ij] / (XᵀJX - J, det X - 1) → A`, `x_ij ↦ g_ij`, of a point `g ∈ SO(q)(A)`. -/
def ofSO21 (g : so21 A) : so21Ring →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ so21Ideal (aeval fun p => mat21 g p.1 p.2) fun _ hx =>
    (so21Ideal_le_ker_iff _).mpr
      (by rw [genMat21_map_aeval]; exact ⟨mat21_orth g, det_mat21 g⟩) hx

theorem ofSO21_mk (g : so21 A) (p : Fin 3 × Fin 3) :
    ofSO21 g (Ideal.Quotient.mk so21Ideal (X p)) = mat21 g p.1 p.2 :=
  aeval_X (fun p : Fin 3 × Fin 3 => mat21 g p.1 p.2) p

theorem ofSO21_toSO21 (q : so21Ring →ₐ[ℚ] A) : ofSO21 (toSO21 q) = q :=
  Ideal.Quotient.algHom_ext ℚ (MvPolynomial.algHom_ext fun p => by
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ofSO21_mk, mat21_toSO21])

theorem toSO21_ofSO21 (g : so21 A) : toSO21 (ofSO21 g) = g :=
  so21_ext (by ext i j; rw [mat21_toSO21, ofSO21_mk])

end Corep

/-- `SO(q)` is affine: it is corepresented by `ℚ[x_ij] / (XᵀJX - J, det X - 1)`. -/
def so21CorepresentableBy :
    (so21Functor ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ so21Ring) where
  homEquiv :=
    { toFun := fun q => toSO21 q.hom
      invFun := fun g => CommAlgCat.ofHom (ofSO21 g)
      left_inv := fun q => CommAlgCat.hom_ext (ofSO21_toSO21 q.hom)
      right_inv := fun g => toSO21_ofSO21 g }
  homEquiv_comp _ _ := so21_ext rfl

/-- A `ℚ`-algebra `R` has `2` invertible: `x + x = 0 → x = 0`. -/
theorem eq_zero_of_add_self {R : Type*} [CommRing R] [Algebra ℚ R] {x : R} (h : x + x = 0) :
    x = 0 := by
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [← one_mul x, ← h2, mul_assoc, two_mul, h, mul_zero]

/-- A `ℚ`-algebra `R` has `4/3` invertible: `(4/3) x = 0 → x = 0`. -/
theorem eq_zero_of_four_thirds {R : Type*} [CommRing R] [Algebra ℚ R] {x : R}
    (h : algebraMap ℚ R (4 / 3) * x = 0) : x = 0 := by
  have h2 : algebraMap ℚ R (3 / 4) * algebraMap ℚ R (4 / 3) = 1 := by
    rw [← map_mul]; norm_num
  rw [← one_mul x, ← h2, mul_assoc, h, mul_zero]

/-- `SO(q)(R)` has trivial centre for a `ℚ`-algebra `R`: an element commuting with
`diag(1, -1, -1)`, `diag(-1, 1, -1)`, the swap `e₁ ↔ e₂` (with `e₃ ↦ -e₃`) and the boost
`(5/3, 4/3)` in the `(e₁, e₃)`-plane is `1`. -/
theorem so21_eq_one_of_commute {R : Type*} [CommRing R] [Algebra ℚ R] (g : so21 R)
    (hg : ∀ h : so21 R, Commute g h) : g = 1 := by
  let c : R := algebraMap ℚ R (5 / 3)
  let s : R := algebraMap ℚ R (4 / 3)
  have hcs : c * c - s * s = 1 := by
    simp only [c, s, ← map_mul, ← map_sub]; norm_num
  let D₁ : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let D₂ : Matrix (Fin 3) (Fin 3) R := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  let P : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 1, 0, 0; 0, 0, -1]
  let B : Matrix (Fin 3) (Fin 3) R := !![c, 0, s; 0, 1, 0; s, 0, c]
  have hD₁ : D₁ᵀ * jmat R * D₁ = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₁, jmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hD₂ : D₂ᵀ * jmat R * D₂ = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, jmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hP : Pᵀ * jmat R * P = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, jmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hB : Bᵀ * jmat R * B = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, jmat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination hcs | linear_combination -hcs
  have dD₁ : D₁.det = 1 := by simp [D₁, Matrix.det_fin_three]
  have dD₂ : D₂.det = 1 := by simp [D₂, Matrix.det_fin_three]
  have dP : P.det = 1 := by simp [P, Matrix.det_fin_three]
  have dB : B.det = 1 := by simp [B, Matrix.det_fin_three]; linear_combination hcs
  have key : ∀ (M : Matrix (Fin 3) (Fin 3) R) (hM : Mᵀ * jmat R * M = jmat R) (hd : M.det = 1),
      mat21 g * M = M * mat21 g := fun M hM hd =>
    congrArg mat21 (hg (so21Mk M hM hd)).eq
  have e₁ := key D₁ hD₁ dD₁
  have e₂ := key D₂ hD₂ dD₂
  have e₃ := key P hP dP
  have e₄ := key B hB dB
  set a := mat21 g with ha
  have o := mat21_orth g
  have d := det_mat21 g
  rw [← ha] at o d
  have t1 := congrFun (congrFun e₁ 0) 1
  have t2 := congrFun (congrFun e₁ 0) 2
  have t3 := congrFun (congrFun e₁ 1) 0
  have t4 := congrFun (congrFun e₁ 2) 0
  have t5 := congrFun (congrFun e₂ 1) 2
  have t6 := congrFun (congrFun e₂ 2) 1
  have t7 := congrFun (congrFun e₃ 0) 1
  have t8 := congrFun (congrFun e₄ 0) 2
  have t9 := congrFun (congrFun o 0) 0
  simp [D₁, D₂, P, B, jmat, Matrix.mul_apply, Fin.sum_univ_three] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  rw [Matrix.det_fin_three] at d
  have z01 : a 0 1 = 0 := eq_zero_of_add_self (by linear_combination -t1)
  have z02 : a 0 2 = 0 := eq_zero_of_add_self (by linear_combination -t2)
  have z10 : a 1 0 = 0 := eq_zero_of_add_self (by linear_combination t3)
  have z20 : a 2 0 = 0 := eq_zero_of_add_self (by linear_combination t4)
  have z12 : a 1 2 = 0 := eq_zero_of_add_self (by linear_combination -t5)
  have z21 : a 2 1 = 0 := eq_zero_of_add_self (by linear_combination t6)
  simp only [z01, z02, z10, z20, z12, z21, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    at d t7 t8 t9
  have h11 : a 1 1 = a 0 0 := by linear_combination -t7
  have h22 : a 2 2 = a 0 0 := by
    have := eq_zero_of_four_thirds (R := R) (x := a 2 2 - a 0 0) (by linear_combination -t8)
    linear_combination this
  rw [h11, h22] at d
  have h00 : a 0 0 = 1 := by linear_combination d - a 0 0 * t9
  refine so21_ext ?_
  change a = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z01, z02, z10, z20, z12, z21, h00, h11, h22]

/-- `SO(q) ≅ PGL₂` is its own adjoint group (`ad = id`): its centre is trivial over `ℚ`. -/
theorem isAdjointQuotient_so21_id : AlgebraicGroup.IsAdjointQuotient (𝟙 so21Functor) where
  corepresentable := so21CorepresentableBy.isCorepresentable
  ker_eq_center R := by
    ext g
    rw [MonoidHom.mem_ker]
    change g = 1 ↔ _
    constructor
    · rintro rfl; exact (AlgebraicGroup.center so21Functor R).one_mem
    · rintro ⟨-, hc⟩
      refine so21_eq_one_of_commute g fun h => ?_
      have e := (hc R (𝟙 R) h trivial).eq
      have hid : so21Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g = g := so21_ext rfl
      change so21Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g * h =
        h * so21Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g at e
      rwa [hid] at e
  locally_surjective R g' := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, g', rfl⟩

/-- The rotation matrix of `z ∈ U₁` in the `(e₁, e₂)`-plane, fixing `e₃`. -/
def rotMat (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im, 0; (z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1]

theorem re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  have := Circle.normSq_coe z
  rwa [Complex.normSq_apply] at this

theorem rotMat_orth (z : Circle) : (rotMat z)ᵀ * jmat ℝ * rotMat z = jmat ℝ := by
  have h := re_sq_add_im_sq z
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, jmat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem rotMat_det (z : Circle) : (rotMat z).det = 1 := by
  simp [rotMat, Matrix.det_fin_three]; linear_combination re_sq_add_im_sq z

/-- `u₀ = u_h : U₁ → SO(q)(ℝ) ≅ PGL₂(ℝ)`, `z ↦` rotation by `arg z` in the `(e₁, e₂)`-plane:
`u₀(z²) = ad h(z)` for `h(a + bi) = (a -b; b a)`. -/
def u₀ : Circle →* so21Functor.obj (.of ℚ ℝ) where
  toFun z := so21Mk (rotMat z) (rotMat_orth z) (rotMat_det z)
  map_one' := so21_ext (by
    change rotMat 1 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat])
  map_mul' z w := so21_ext (by
    change rotMat (z * w) = rotMat z * rotMat w
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)

/-- `X⁺ = ℍ`: the conjugates `g u₀ g⁻¹` by `g ∈ SO⁺(2,1)(ℝ)` (`g₃₃ > 0`, the identity component,
which preserves the upper sheet `{q = -1, z > 0}`; the centraliser of `u₀` is `SO(2)`). -/
def hPlus : Set (Circle →* so21Functor.obj (.of ℚ ℝ)) :=
  {u | ∃ g : so21Functor.obj (.of ℚ ℝ), 0 < mat21 g 2 2 ∧
    u = (MulAut.conj g).toMonoidHom.comp u₀}

/-- Non-degenerate inhabitant of `ConnectedPair`: `(PGL₂, ℍ)`, the connected Shimura datum of the
modular curves in its adjoint form — `H = H^ad = SO(x² + y² - z²) ≅ PGL₂` over `ℚ`, `ad = id`,
and `X⁺ = ℍ ⊆ Hom(U₁, PGL₂(ℝ))` the `PGL₂(ℝ)⁺`-conjugacy class of `u_h`, `h(a + bi) = (a -b; b a)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 9.2(b), p. 91 (the pair `(H, X⁺)`).
Catalogue: nt-def-connected-shimura-datum-of-abelian-type. -/
def pgl2Pair_prepWitness : ConnectedPair where
  H := so21Functor
  Had := so21Functor
  ad := 𝟙 _
  isAdjointQuotient := isAdjointQuotient_so21_id
  X := hPlus

/-- `u₀ ∈ X⁺`.
Catalogue: nt-def-connected-shimura-datum-of-abelian-type. -/
theorem u₀_mem_pgl2Pair_prepWitness : u₀ ∈ pgl2Pair_prepWitness.X :=
  ⟨1, by change (0 : ℝ) < (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2; simp,
    MonoidHom.ext fun z => by simp⟩

/-- `u₀` is not trivial: `u₀(i)` is the quarter turn. -/
theorem u₀_ne_one : u₀ ≠ 1 := fun h => by
  have := congrArg (fun g => mat21 g 0 0) (DFunLike.congr_fun h (Circle.exp (Real.pi / 2)))
  change (rotMat (Circle.exp (Real.pi / 2))) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 at this
  simp [rotMat, Circle.coe_exp] at this

/-- Non-degeneracy: `X⁺` of `(PGL₂, ℍ)` contains a non-trivial `u : U₁ → H^ad(ℝ)`.
Catalogue: nt-def-connected-shimura-datum-of-abelian-type. -/
theorem exists_ne_one_mem_pgl2Pair_prepWitness :
    ∃ u ∈ pgl2Pair_prepWitness.X, u ≠ 1 :=
  ⟨u₀, u₀_mem_pgl2Pair_prepWitness, u₀_ne_one⟩

/-- Non-degeneracy: `H(ℚ) = SO(q)(ℚ)` of `(PGL₂, ℍ)` is not trivial: `diag(-1, 1, -1)` is a
non-identity point.
Catalogue: nt-def-connected-shimura-datum-of-abelian-type. -/
theorem nontrivial_pgl2Pair_prepWitness_H :
    Nontrivial (pgl2Pair_prepWitness.H.obj (.of ℚ ℚ)) := by
  refine ⟨⟨so21Mk !![-1, 0, 0; 0, 1, 0; 0, 0, -1] ?_ ?_, 1, fun h => ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [jmat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]
  · have := congrArg (fun g => mat21 g 0 0) h
    change (-1 : ℚ) = (1 : Matrix (Fin 3) (Fin 3) ℚ) 0 0 at this
    norm_num at this

end ShimuraDatum.Sanity.PGL2

