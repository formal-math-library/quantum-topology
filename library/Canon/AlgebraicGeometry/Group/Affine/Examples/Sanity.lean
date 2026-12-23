import Canon.AlgebraicGeometry.Group.Affine.Examples
import Canon.NumberTheory.Automorphic.Generic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RootsOfUnity.Complex

universe u

open CategoryTheory TensorProduct
open scoped Matrix

namespace AlgebraicGeometry.AffineGroupScheme.ExamplesSanity

/-- The matrix underlying `mkOfDetNeZero A h` is `A`. -/
theorem coe_mkOfDetNeZero {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ)
    (h : A.det ≠ 0) : (Matrix.GeneralLinearGroup.mkOfDetNeZero A h : Matrix n n ℚ) = A := rfl

/-- `ℚ` as a `ℚ`-algebra. -/
abbrev ratAlg : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ

/-- `diag(2, 1/2) ∈ GL_2(ℚ)`. -/
noncomputable def diagTwoHalf : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1 / 2] (by norm_num [Matrix.det_fin_two_of])

/-- `[[1, 1], [0, 1]] ∈ GL_2(ℚ)`. -/
noncomputable def elemUpper : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by norm_num [Matrix.det_fin_two_of])

/-- `[[1, 0], [1, 1]] ∈ GL_2(ℚ)`. -/
noncomputable def elemLower : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by norm_num [Matrix.det_fin_two_of])

/-- Degenerate case: `GL_0(R)` is the trivial group. -/
theorem generalLinear_zero_eq_one {k : Type u} [CommRing k] (R : CommAlgCat.{u} k)
    (g : (generalLinear k 0).obj R) : g = 1 := by
  have key : ∀ h : Matrix.GeneralLinearGroup (Fin 0) R, h = 1 := fun h =>
    Matrix.GeneralLinearGroup.ext fun i => i.elim0
  exact key g

/-- `GL_1 ≅ Gm`: the determinant is an isomorphism `GL_1(R) ≅ Rˣ = Gm(R)`. -/
theorem generalLinear_one_mulEquiv_units {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) :
    Nonempty ((generalLinear k 1).obj R ≃* (R : Type u)ˣ) := by
  refine ⟨MulEquiv.ofBijective
    (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 1) R →* (R : Type u)ˣ)
    ⟨fun (g h : Matrix.GeneralLinearGroup (Fin 1) R) hgh => ?_,
      Matrix.GeneralLinearGroup.det_surjective⟩⟩
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hv : (g : Matrix (Fin 1) (Fin 1) R).det = (h : Matrix (Fin 1) (Fin 1) R).det :=
    congrArg Units.val hgh
  rwa [Matrix.det_fin_one, Matrix.det_fin_one] at hv

/-- `GL_n(R) ≃* GL(R ⊗_k kⁿ)`, a matrix acting through `R ⊗_k kⁿ ≃ Rⁿ`. -/
noncomputable def glEquivGLV (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [CommRing R]
    [Algebra k R] :
    Matrix.GeneralLinearGroup (Fin n) R ≃* LinearMap.GeneralLinearGroup R (R ⊗[k] (Fin n → k)) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.congrLinearEquiv (piScalarRight k R R (Fin n)).symm)

/-- `R ⊗_k kⁿ ≃ Rⁿ` commutes with base change along `φ : R → S`. -/
theorem piScalarRight_rTensor {k : Type u} [CommRing k] {n : ℕ} {R S : Type u} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (w : R ⊗[k] (Fin n → k)) :
    piScalarRight k S S (Fin n) (φ.toLinearMap.rTensor _ w) =
      φ ∘ piScalarRight k R R (Fin n) w := by
  induction w using TensorProduct.induction_on with
  | zero => funext i; simp
  | tmul r v => funext i; simp [piScalarRightHom_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]; funext i; simp

/-- The natural isomorphism `GL_n ≅ GL_{kⁿ}` (`glEquivGLV` at each `R`). -/
noncomputable def generalLinearIsoGeneralLinearGroupFunctor (k : Type u) [CommRing k] (n : ℕ) :
    generalLinear k n ≅ Module.generalLinearGroupFunctor k (Fin n → k) :=
  NatIso.ofComponents (fun R => (glEquivGLV k n R).toGrpIso) fun {R S} φ => by
    refine GrpCat.ext fun (g : Matrix.GeneralLinearGroup (Fin n) R) => Units.ext ?_
    refine LinearMap.ext fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s v =>
      change ((glEquivGLV k n S (Matrix.GeneralLinearGroup.map φ.hom.toRingHom g) :
          Module.End S (S ⊗[k] (Fin n → k))) (s ⊗ₜ v)) =
        ((Units.map (Module.End.baseChangeAlgHom φ.hom) (glEquivGLV k n R g) :
          Module.End S (S ⊗[k] (Fin n → k))) (s ⊗ₜ v))
      apply (piScalarRight k S S (Fin n)).injective
      simp only [glEquivGLV, Module.End.baseChangeAlgHom, Matrix.GeneralLinearGroup.toLin]
      simp
      rw [← piScalarRight_apply, piScalarRight_rTensor, LinearEquiv.apply_symm_apply]
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum, Algebra.smul_def, mul_comm,
        mul_assoc]

/-- Agreement with `Module.generalLinearGroupFunctor` of
`Canon.AlgebraicGeometry.Group.Affine.Basic`: `GL_n ≅ GL_{kⁿ}` naturally in `R`, a matrix
`g ∈ GL_n(R)` acting on `R ⊗_k kⁿ ≃ Rⁿ` by `g v`. -/
theorem nonempty_generalLinear_iso_generalLinearGroupFunctor (k : Type u) [CommRing k] (n : ℕ) :
    Nonempty (generalLinear k n ≅ Module.generalLinearGroupFunctor k (Fin n → k)) :=
  ⟨generalLinearIsoGeneralLinearGroupFunctor k n⟩

/-- Non-instance: `-1 ∈ GL_1(ℚ)` (determinant `-1`) is not in `SL_1(ℚ)`. -/
theorem neg_one_not_mem_specialLinear :
    Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : ℚˣ) ∉ (specialLinear ℚ 1).carrier ratAlg := by
  intro h
  have h1 :
      Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : ℚˣ)) = 1 :=
    MonoidHom.mem_ker.1 h
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one] at h1
  exact absurd (congrArg Units.val h1) (by norm_num)

/-- Instance: `diag(2, 1/2) ∈ SL_2(ℚ)`. -/
theorem diagTwoHalf_mem_specialLinear : diagTwoHalf ∈ (specialLinear ℚ 2).carrier ratAlg := by
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  rw [Matrix.GeneralLinearGroup.val_det_apply, diagTwoHalf,
    coe_mkOfDetNeZero, Matrix.det_fin_two_of, Units.val_one]
  norm_num

/-- Agreement with Mathlib: `SL_n(R)` is the image of `Matrix.SpecialLinearGroup (Fin n) R` in
`GL_n(R)`. -/
theorem mem_specialLinear_iff_exists_toGL {k : Type u} [CommRing k] (n : ℕ)
    (R : CommAlgCat.{u} k) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    g ∈ (specialLinear k n).carrier R ↔
      ∃ s : Matrix.SpecialLinearGroup (Fin n) R, Matrix.SpecialLinearGroup.toGL s = g := by
  change Matrix.GeneralLinearGroup.det g = 1 ↔ _
  rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  constructor
  · intro h
    exact ⟨⟨g, h⟩, Units.ext rfl⟩
  · rintro ⟨s, rfl⟩
    exact s.2

/-- Instance: `[[1, 1], [0, 1]] ∈ U_2(ℚ)`. -/
theorem elemUpper_mem_upperUnitriangular :
    elemUpper ∈ (upperUnitriangular ℚ 2).carrier ratAlg := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [elemUpper]
  · fin_cases i <;> simp [elemUpper]

/-- Non-instance: `diag(2, 1/2)`, upper triangular but not unipotent, is not in `U_2(ℚ)`. -/
theorem diagTwoHalf_not_mem_upperUnitriangular :
    diagTwoHalf ∉ (upperUnitriangular ℚ 2).carrier ratAlg := by
  intro h
  have h0 : (diagTwoHalf : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := h.2 0
  norm_num [diagTwoHalf, coe_mkOfDetNeZero] at h0

/-- Degenerate case: `U_1(R)` is trivial. -/
theorem upperUnitriangular_one_eq_bot {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) :
    (upperUnitriangular k 1).carrier R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun (g : Matrix.GeneralLinearGroup (Fin 1) R) hg => ?_
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact (hg.2 0).trans (Matrix.one_apply_eq (0 : Fin 1)).symm

/-- Agreement with the `Matrix.GeneralLinearGroup.upperUnitriangular`
(`Canon.NumberTheory.Automorphic.Generic`): over a field the two unitriangular subgroups of
`GL_m(F)` coincide. -/
theorem upperUnitriangularOfLinearOrder_fin_eq (m : ℕ) (F : Type u) [Field F] :
    Matrix.GeneralLinearGroup.upperUnitriangularOfLinearOrder (Fin m) F =
      Matrix.GeneralLinearGroup.upperUnitriangular m F :=
  Subgroup.ext fun _ => Iff.rfl

/-- Degenerate case: `G` is a subgroup scheme of itself (closed, cut out by the zero ideal). -/
theorem exists_subgroupScheme_top {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    ∃ H : SubgroupScheme G, ∀ R, H.carrier R = ⊤ :=
  ⟨{ carrier := fun _ => ⊤
     map_mem := fun _ _ _ => Subgroup.mem_top _
     isClosed := fun _ _ => ⟨⊥, fun _ φ => ⟨fun _ i hi => by
       rw [(Submodule.mem_bot _).1 hi, map_zero], fun _ => Subgroup.mem_top _⟩⟩ },
    fun _ => rfl⟩

/-- Non-instance: the constant subgroup `GL_1(ℚ) ⊆ GL_1(R)` (the image of `GL_1(ℚ)`) is stable
under base change but is not a subgroup scheme of `GL_1` over `ℚ`: it is not closed (test point
`(1, 2) ∈ GL_1(ℚ × ℚ)`). -/
theorem not_exists_subgroupScheme_constant :
    ¬ ∃ H : SubgroupScheme (generalLinear ℚ 1), ∀ (R : CommAlgCat.{0} ℚ)
      (g : Matrix.GeneralLinearGroup (Fin 1) R),
      g ∈ H.carrier R ↔ ∃ c : Matrix.GeneralLinearGroup (Fin 1) ℚ,
        Matrix.GeneralLinearGroup.map (algebraMap ℚ R) c = g := by
  rintro ⟨H, hH⟩
  let B : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (ℚ × ℚ)
  let x : Matrix.GeneralLinearGroup (Fin 1) (ℚ × ℚ) :=
    Matrix.GeneralLinearGroup.scalar (Fin 1) (MulEquiv.prodUnits.symm (1, Units.mk0 2 two_ne_zero))
  obtain ⟨I, hI⟩ := H.isClosed B x
  have hmem : ∀ (A : CommAlgCat.{0} ℚ) (φ : B ⟶ A) (c : Matrix.GeneralLinearGroup (Fin 1) ℚ),
      Matrix.GeneralLinearGroup.map (algebraMap ℚ A) c =
        Matrix.GeneralLinearGroup.map φ.hom.toRingHom x → ∀ i ∈ I, φ.hom i = 0 :=
    fun A φ c hc => (hI A φ).1 ((hH A _).2 ⟨c, hc⟩)
  have h1 := hmem ratAlg (CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ)) 1
    (Matrix.GeneralLinearGroup.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)
  have h2 := hmem ratAlg (CommAlgCat.ofHom (AlgHom.snd ℚ ℚ ℚ))
    (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 two_ne_zero))
    (Matrix.GeneralLinearGroup.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)
  obtain ⟨c, hc⟩ := (hH B _).1 ((hI B (𝟙 B)).2 fun i hi => Prod.ext (h1 i hi) (h2 i hi))
  have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) (ℚ × ℚ) =>
    (g : Matrix (Fin 1) (Fin 1) (ℚ × ℚ)) 0 0) hc
  have hf : (c : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 1 := congrArg Prod.fst h
  have hs : (c : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 := congrArg Prod.snd h
  norm_num [hf] at hs

/-- The inclusion `ι : H → G` is injective on `R`-points, with image `H(R)`. -/
theorem subgroupScheme_ι_injective_range {k : Type u} [CommRing k]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (H : SubgroupScheme G) (R : CommAlgCat.{u} k) :
    Function.Injective (H.ι.app R).hom ∧ (H.ι.app R).hom.range = H.carrier R :=
  ⟨Subtype.val_injective, (H.carrier R).range_subtype⟩

/-- `SL_2 ⊆ GL_2` over `ℚ`, the closed subgroup scheme cut out by `det - 1`
(poonen-rational-points, §5.1.5, item (4)). -/
noncomputable def specialLinearTwoRat : SubgroupScheme (generalLinear ℚ 2) :=
  specialLinear ℚ 2

/-- The model is a proper subgroup scheme: `diag(2, 1) ∉ SL_2(ℚ)`. -/
theorem specialLinearTwoRat_ne_top :
    specialLinearTwoRat.carrier ratAlg ≠ ⊤ := by
  intro h
  have hmem : Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℚ), 0; 0, 1]
      (by norm_num [Matrix.det_fin_two_of]) ∈ specialLinearTwoRat.carrier ratAlg :=
    h ▸ Subgroup.mem_top _
  have h1 := congrArg Units.val (MonoidHom.mem_ker.1 hmem)
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_mkOfDetNeZero, Matrix.det_fin_two_of,
    Units.val_one] at h1
  norm_num at h1

/-- Instance: `SL_n` is a normal subgroup scheme of `GL_n`. -/
theorem specialLinear_isNormal (k : Type u) [CommRing k] (n : ℕ) :
    (specialLinear k n).IsNormal := fun R => by
  show (Matrix.GeneralLinearGroup.det (n := Fin n) (R := R)).ker.Normal
  infer_instance

/-- Non-instance: `U_2` is not normal in `GL_2` over `ℚ` (conjugating `[[1, 1], [0, 1]]` by
`[[1, 0], [1, 1]]` leaves `U_2(ℚ)`); nor is `U_2(R)` normal for every `R`. -/
theorem upperUnitriangular_not_isNormal : ¬ (upperUnitriangular ℚ 2).IsNormal := by
  intro h
  obtain ⟨m, hm, hmL⟩ : ∃ m : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      m ∈ (upperUnitriangular ℚ 2).carrier ratAlg ∧ m * elemLower = elemLower * elemUpper :=
    ⟨elemLower * elemUpper * elemLower⁻¹,
      (h ratAlg).conj_mem _ elemUpper_mem_upperUnitriangular _, by group⟩
  have h11 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ =>
    (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1) hmL
  have hm11 : (m : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := hm.2 1
  norm_num [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, elemLower, elemUpper,
    coe_mkOfDetNeZero, hm11] at h11

/-- Degenerate case: a subgroup scheme with every `H(R) = G(R)` (the whole group) is normal. -/
theorem isNormal_of_carrier_eq_top {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (H : SubgroupScheme G) (h : ∀ R, H.carrier R = ⊤) : H.IsNormal := fun R => by
  rw [h R]
  infer_instance

/-- The subgroup `{diag(a, 1) : a³ = 1}` of `GL_2(R)`. -/
def muThreeCarrier (R : Type u) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 0 0 ^ 3 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) R) 1 1 = 1}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    obtain ⟨g1, g2, g3, g4⟩ := hg
    obtain ⟨h1, h2, h3, h4⟩ := hh
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, g2, g3, g4,
      h2, h3, h4, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    exact ⟨by rw [mul_pow, g1, h1, one_mul], trivial, trivial, trivial⟩
  inv_mem' := fun {g} hg => by
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have h := Units.mul_inv g
    have e : ∀ i j, ((g : Matrix (Fin 2) (Fin 2) R) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) i j =
        (1 : Matrix (Fin 2) (Fin 2) R) i j := fun i j => by rw [h]
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, g2, g3, g4, zero_mul, add_zero, zero_add,
      one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
    set a := (g : Matrix (Fin 2) (Fin 2) R) 0 0
    set N := (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
    have hN : N 0 0 = a ^ 2 := by
      calc N 0 0 = a ^ 3 * N 0 0 := by rw [g1, one_mul]
        _ = a ^ 2 * (a * N 0 0) := by ring
        _ = a ^ 2 := by rw [e00, mul_one]
    refine ⟨?_, ?_, e10, e11⟩
    · show N 0 0 ^ 3 = 1
      rw [hN, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, g1, one_pow]
    · show N 0 1 = 0
      calc N 0 1 = a ^ 3 * N 0 1 := by rw [g1, one_mul]
        _ = a ^ 2 * (a * N 0 1) := by ring
        _ = 0 := by rw [e01, mul_zero]

/-- `μ_3 = {diag(a, 1) : a³ = 1}` as a subgroup scheme of `GL_2` over `ℚ`, cut out at a point
`x ∈ GL_2(B)` by `x₀₀³ - 1, x₀₁, x₁₀, x₁₁ - 1`. -/
noncomputable def muThree : SubgroupScheme (generalLinear ℚ 2) where
  carrier R := muThreeCarrier R
  map_mem := fun {R _} φ {g : Matrix.GeneralLinearGroup (Fin 2) R} hg => by
    obtain ⟨g1, g2, g3, g4⟩ := hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · change φ.hom ((g : Matrix (Fin 2) (Fin 2) R) 0 0) ^ 3 = 1
      rw [← map_pow, g1, map_one]
    · change φ.hom ((g : Matrix (Fin 2) (Fin 2) R) 0 1) = 0
      rw [g2, map_zero]
    · change φ.hom ((g : Matrix (Fin 2) (Fin 2) R) 1 0) = 0
      rw [g3, map_zero]
    · change φ.hom ((g : Matrix (Fin 2) (Fin 2) R) 1 1) = 1
      rw [g4, map_one]
  isClosed := fun B (x : Matrix.GeneralLinearGroup (Fin 2) B) => by
    let M : Matrix (Fin 2) (Fin 2) B := x
    refine ⟨Ideal.span {M 0 0 ^ 3 - 1, M 0 1, M 1 0, M 1 1 - 1}, fun A φ => ?_⟩
    change (φ.hom (M 0 0) ^ 3 = 1 ∧ φ.hom (M 0 1) = 0 ∧ φ.hom (M 1 0) = 0 ∧
      φ.hom (M 1 1) = 1) ↔ _
    have key : ∀ s : Set B, (∀ i ∈ Ideal.span s, φ.hom i = 0) ↔ ∀ i ∈ s, φ.hom i = 0 := fun s =>
      ⟨fun h i hi => h i (Ideal.subset_span hi), fun h i hi => RingHom.mem_ker.1
        ((Ideal.span_le (I := RingHom.ker φ.hom)).2 (fun j hj => RingHom.mem_ker.2 (h j hj)) hi)⟩
    rw [key]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub,
      map_pow, map_one, sub_eq_zero]

/-- The swap matrix `[[0, 1], [1, 0]]` in `GL_2(R)`. -/
def swapTwo (R : Type u) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The diagonal matrix `diag(a, 1)` in `GL_2(R)` for a unit `a`. -/
def diagUnit {R : Type u} [CommRing R] (a : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨!![(a : R), 0; 0, 1], !![(a⁻¹ : Rˣ), 0; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- Normality is tested on `R`-points for every `R`, not only on `k`-points: `μ_3 ⊆ GL_2` over `ℚ`
has normal `ℚ`-points (they are trivial, as `a³ = 1` forces `a = 1` in `ℚ`) but is not a normal
subgroup scheme (over `ℂ`, conjugating `diag(ω, 1)` by the swap gives `diag(1, ω)`). -/
theorem muThree_normal_rat_not_isNormal :
    (muThree.carrier ratAlg).Normal ∧ ¬ muThree.IsNormal := by
  refine ⟨?_, fun h => ?_⟩
  · have hbot : muThree.carrier ratAlg = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).2
        fun (g : Matrix.GeneralLinearGroup (Fin 2) ℚ) hg => ?_
      obtain ⟨g1, g2, g3, g4⟩ := hg
      have ha : (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by
        have := sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 + 1 / 2)
        nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 - 1)]
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      change (g : Matrix (Fin 2) (Fin 2) ℚ) i j = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j
      fin_cases i <;> fin_cases j <;> simp [ha, g2, g3, g4]
    rw [hbot]
    infer_instance
  · let C : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℂ
    have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
    have hmem : diagUnit (hω.isUnit (by norm_num)).unit ∈ muThree.carrier C :=
      ⟨by simp [diagUnit, hω.pow_eq_one], by simp [diagUnit], by simp [diagUnit],
        by simp [diagUnit]⟩
    have hc := (h C).conj_mem _ hmem (swapTwo ℂ)
    have h11 : ((swapTwo ℂ * diagUnit (hω.isUnit (by norm_num)).unit * (swapTwo ℂ)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := hc.2.2.2
    have hinv : ((swapTwo ℂ)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) = swapTwo ℂ := rfl
    rw [hinv] at h11
    simp [swapTwo, diagUnit, Matrix.mul_apply, Fin.sum_univ_two] at h11
    exact hω.ne_one (by norm_num) h11

variable (k : Type u) [CommRing k]

/-- Affine `n`-space, `𝔸ⁿ(R) = Rⁿ`. -/
def affineSpace (n : ℕ) : CommAlgCat.{u} k ⥤ Type u where
  obj R := Fin n → R
  map φ := TypeCat.ofHom fun v => φ.hom ∘ v
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The square-zero points `X(R) = {x ∈ R : x² = 0}`. -/
def squareZero : CommAlgCat.{u} k ⥤ Type u where
  obj R := {x : R // x * x = 0}
  map {R _} φ := TypeCat.ofHom fun (x : {y : (R : Type u) // y * y = 0}) =>
    ⟨φ.hom x.1, by rw [← map_mul, x.2, map_zero]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `GL_1` acting on square-zero points by scaling, `g • x = det(g) x`. -/
noncomputable def scaling : Action (generalLinear k 1) (squareZero k) where
  smul R g (x : {y : (R : Type u) // y * y = 0}) := (⟨(Matrix.GeneralLinearGroup.det
      (show Matrix.GeneralLinearGroup (Fin 1) R from g) : R) * x.1,
    by rw [mul_mul_mul_comm, x.2, mul_zero]⟩ : {y : (R : Type u) // y * y = 0})
  one_smul R (x : {y : (R : Type u) // y * y = 0}) := Subtype.ext <| by
    show ((Matrix.GeneralLinearGroup.det (1 : Matrix.GeneralLinearGroup (Fin 1) R) : _ˣ) : R) *
      x.1 = x.1
    rw [map_one, Units.val_one, one_mul]
  mul_smul R g h (x : {y : (R : Type u) // y * y = 0}) := Subtype.ext <| by
    show ((Matrix.GeneralLinearGroup.det ((show Matrix.GeneralLinearGroup (Fin 1) R from g) *
      (show Matrix.GeneralLinearGroup (Fin 1) R from h)) : _ˣ) : R) * x.1 =
      (Matrix.GeneralLinearGroup.det (show Matrix.GeneralLinearGroup (Fin 1) R from g) : R) *
        ((Matrix.GeneralLinearGroup.det (show Matrix.GeneralLinearGroup (Fin 1) R from h) : R) *
          x.1)
    rw [map_mul, Units.val_mul, mul_assoc]
  map_smul {R S} φ g (x : {y : (R : Type u) // y * y = 0}) := Subtype.ext <| by
    show φ.hom ((Matrix.GeneralLinearGroup.det (show Matrix.GeneralLinearGroup (Fin 1) R from g) :
      R) * x.1) = (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ.hom.toRingHom
        (show Matrix.GeneralLinearGroup (Fin 1) R from g)) : S) * φ.hom x.1
    rw [map_mul, Matrix.GeneralLinearGroup.map_det, Units.coe_map]
    rfl

/-- The trivial action of `GL_1` on a point. -/
def trivialAction :
    Action (generalLinear ℚ 1) ((Functor.const (CommAlgCat.{0} ℚ)).obj PUnit.{1}) where
  smul _ _ x := x
  one_smul _ _ := rfl
  mul_smul _ _ _ _ := rfl
  map_smul _ _ _ := rfl

/-- Instance: the standard action `g • v = g v` of `GL_n` on `𝔸ⁿ` is an action, and it is
faithful. -/
theorem exists_faithful_standardAction (n : ℕ) :
    ∃ a : Action (generalLinear k n) (affineSpace k n),
      (∀ (R : CommAlgCat.{u} k) (g : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R),
        a.smul R g v = (g : Matrix (Fin n) (Fin n) R) *ᵥ v) ∧ a.IsFaithful := by
  refine ⟨{ smul := fun R g v =>
              ((show Matrix.GeneralLinearGroup (Fin n) R from g) : Matrix (Fin n) (Fin n) R) *ᵥ v
            one_smul := fun R v => Matrix.one_mulVec (show Fin n → R from v)
            mul_smul := fun R g h v => (Matrix.mulVec_mulVec (show Fin n → R from v) _ _).symm
            map_smul := fun φ g v => funext fun i =>
              RingHom.map_mulVec φ.hom.toRingHom _ (show Fin n → _ from v) i },
    fun _ _ _ => rfl, ?_⟩
  refine fun R (g : Matrix.GeneralLinearGroup (Fin n) R) hg => ?_
  obtain ⟨i, j, hij⟩ : ∃ i j,
      (g : Matrix (Fin n) (Fin n) R) i j ≠ (1 : Matrix (Fin n) (Fin n) R) i j := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hg (Matrix.GeneralLinearGroup.ext hne)
  refine ⟨R, 𝟙 R, (Pi.single j 1 : Fin n → R), fun h => hij ?_⟩
  have h' : ((g : Matrix (Fin n) (Fin n) R) *ᵥ Pi.single j 1) i = (Pi.single j 1 : Fin n → R) i :=
    congrFun h i
  rw [Matrix.mulVec_single_one] at h'
  have h'' : (g : Matrix (Fin n) (Fin n) R) i j = (Pi.single j 1 : Fin n → R) i := h'
  rw [h'', Pi.single_apply, Matrix.one_apply]

/-- Non-instance: the trivial action of `GL_1` on a point is not faithful (`2 ∈ GL_1(ℚ)` moves
nothing). -/
theorem trivialAction_not_isFaithful : ¬ trivialAction.IsFaithful := by
  have hne : Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 1 := by
    intro h1
    have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℚ =>
      (g : Matrix (Fin 1) (Fin 1) ℚ) 0 0) h1
    norm_num [Matrix.GeneralLinearGroup.coe_scalar] at h
  intro h
  obtain ⟨_, _, _, hx⟩ := h ratAlg _ hne
  exact hx rfl

/-- Faithfulness needs base change: `GL_1` acting on `x² = 0` by scaling is faithful (every
`g ≠ 1` moves `ε ∈ R[ε]`), although `GL_1(ℚ)` fixes the only `ℚ`-point `0`. -/
theorem scaling_isFaithful : (scaling k).IsFaithful := by
  refine fun R (g : Matrix.GeneralLinearGroup (Fin 1) R) hg => ?_
  let I : Ideal (Polynomial R) := Ideal.span {Polynomial.X ^ 2}
  let φ : R ⟶ CommAlgCat.of k (Polynomial R ⧸ I) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R ⧸ I))
  have hε : Ideal.Quotient.mk I Polynomial.X * Ideal.Quotient.mk I Polynomial.X = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact Ideal.subset_span rfl
  refine ⟨_, φ, (⟨Ideal.Quotient.mk I Polynomial.X, hε⟩ :
    {y : Polynomial R ⧸ I // y * y = 0}), fun h => hg ?_⟩
  have h1 : Ideal.Quotient.mk I (Polynomial.C (Matrix.GeneralLinearGroup.det g : R)) *
      Ideal.Quotient.mk I Polynomial.X = Ideal.Quotient.mk I Polynomial.X := by
    have h0 := congrArg Subtype.val h
    change (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ.hom.toRingHom g) :
      Polynomial R ⧸ I) * Ideal.Quotient.mk I Polynomial.X = Ideal.Quotient.mk I Polynomial.X at h0
    rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map] at h0
    exact h0
  have h2 : Ideal.Quotient.mk I
      (Polynomial.C ((Matrix.GeneralLinearGroup.det g : R) - 1) * Polynomial.X) = 0 := by
    simp only [map_mul, map_sub, map_one, sub_mul, one_mul]
    rw [h1, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
  have h3 := h2 1 (by norm_num)
  rw [Polynomial.coeff_C_mul_X, if_pos rfl, sub_eq_zero, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_fin_one] at h3
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h3.trans (Matrix.one_apply_eq (0 : Fin 1)).symm

/-- The standard action `g • v = g v` of `GL_2` on `𝔸²` over `ℚ` (poonen-rational-points, p. 118). -/
def standardActionTwoRat : Action (generalLinear ℚ 2) (affineSpace ℚ 2) where
  smul R g v := ((show Matrix.GeneralLinearGroup (Fin 2) R from g) : Matrix (Fin 2) (Fin 2) R) *ᵥ
    (show Fin 2 → R from v)
  one_smul R v := Matrix.one_mulVec (show Fin 2 → R from v)
  mul_smul R _ _ v := (Matrix.mulVec_mulVec (show Fin 2 → R from v) _ _).symm
  map_smul φ _ v := funext fun i => RingHom.map_mulVec φ.hom.toRingHom _ (show Fin 2 → _ from v) i

/-- The model is faithful: `g ≠ 1` moves some standard basis vector. -/
theorem standardActionTwoRat_isFaithful : standardActionTwoRat.IsFaithful := by
  refine fun R (g : Matrix.GeneralLinearGroup (Fin 2) R) hg => ?_
  obtain ⟨i, j, hij⟩ : ∃ i j,
      (g : Matrix (Fin 2) (Fin 2) R) i j ≠ (1 : Matrix (Fin 2) (Fin 2) R) i j := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hg (Matrix.GeneralLinearGroup.ext hne)
  refine ⟨R, 𝟙 R, (Pi.single j 1 : Fin 2 → R), fun h => hij ?_⟩
  have h' : ((g : Matrix (Fin 2) (Fin 2) R) *ᵥ Pi.single j 1) i = (Pi.single j 1 : Fin 2 → R) i :=
    congrFun h i
  rw [Matrix.mulVec_single_one] at h'
  have h'' : (g : Matrix (Fin 2) (Fin 2) R) i j = (Pi.single j 1 : Fin 2 → R) i := h'
  rw [h'', Pi.single_apply, Matrix.one_apply]

end AlgebraicGeometry.AffineGroupScheme.ExamplesSanity
