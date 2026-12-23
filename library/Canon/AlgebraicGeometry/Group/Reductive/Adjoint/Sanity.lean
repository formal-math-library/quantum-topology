import Canon.AlgebraicGeometry.Group.Reductive.Adjoint
import Canon.AlgebraicGeometry.Group.Affine.Basic.Sanity
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Flat.Basic

universe u

open CategoryTheory TensorProduct ComplexConjugate NumberField

noncomputable section

namespace AlgebraicGroup

/-- The commutative group functor `𝔾_m : R ↦ Rˣ` over `k`. -/
def adjointUnitsFunctor (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of Rˣ
  map f := CommGrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- `𝔾_m` is affine, corepresented by `k[ℤ]` (helper, from
`multiplicativeGroupCorepresentableBy`). -/
instance unitsFunctor_isCorepresentable (k : Type u) [CommRing k] :
    (adjointUnitsFunctor k ⋙ forget CommGrpCat).IsCorepresentable :=
  Functor.CorepresentableBy.isCorepresentable
    { homEquiv :=
        (AlgebraicGeometry.AffineGroupScheme.multiplicativeGroupCorepresentableBy k).homEquiv
      homEquiv_comp := fun f g =>
        (AlgebraicGeometry.AffineGroupScheme.multiplicativeGroupCorepresentableBy k).homEquiv_comp
          f g }

/-- The group functor `GL_n : R ↦ GL_n(R)` over `k`. -/
def glFunctor (k : Type u) [CommRing k] (n : ℕ) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin n) R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

/-- `det : GL_n → 𝔾_m`. -/
def detHom (k : Type u) [CommRing k] (n : ℕ) :
    glFunctor k n ⟶ adjointUnitsFunctor k ⋙ forget₂ CommGrpCat GrpCat where
  app _ := GrpCat.ofHom Matrix.GeneralLinearGroup.det
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun g =>
    Matrix.GeneralLinearGroup.map_det (f := f.hom.toRingHom) g)

/-- The trivial morphism `A → B` of group functors. -/
def adjointTrivialHom {C : Type*} [Category C] (A B : C ⥤ GrpCat.{u}) : A ⟶ B where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (B.map f).hom).symm)

/-- The trivial morphism `A → B` of commutative group functors. -/
def adjointTrivialCommHom {C : Type*} [Category C] (A B : C ⥤ CommGrpCat.{u}) : A ⟶ B where
  app _ := CommGrpCat.ofHom 1
  naturality _ _ f := CommGrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (B.map f).hom).symm)

end AlgebraicGroup

namespace AlgebraicTorus

/-- The CM field `ℚ(ζ₄) = ℚ(i)`. -/
abbrev L₄ : Type := CyclotomicField 4 ℚ

end AlgebraicTorus

/-- `ℚ(ζ₄)` is the fourth cyclotomic extension of `ℚ`, for the `ℚ`-algebra structure of a
characteristic-zero field. -/
instance AlgebraicTorus.isCyclotomicExtension_L₄ :
    IsCyclotomicExtension {4} ℚ AlgebraicTorus.L₄ := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  convert CyclotomicField.isCyclotomicExtension 4 ℚ
  all_goals rfl

/-- `ℚ(ζ₄)` is a CM field. -/
instance AlgebraicTorus.isCMField_L₄ : IsCMField AlgebraicTorus.L₄ :=
  IsCyclotomicExtension.Rat.isCMField _ (S := {4}) ⟨4, Set.mem_singleton 4, by norm_num⟩

/-- `ζ₄ ∈ ℚ(ζ₄)`. -/
abbrev AlgebraicTorus.ζ₄ : AlgebraicTorus.L₄ := IsCyclotomicExtension.zeta 4 ℚ AlgebraicTorus.L₄

/-- `-1 ∈ GL_2(ℚ)` is the scalar matrix of `-1`. -/
theorem Matrix.GeneralLinearGroup.scalar_neg_one_fin_two :
    Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℚˣ) = -1 :=
  Units.ext (by rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_neg,
    Units.val_one, Units.val_one, map_neg, map_one])

/-- Complex conjugation moves `ζ₄`: `ι(ζ₄) = ζ₄⁻¹ ≠ ζ₄`, since `ζ₄² = -1` is not a real square. -/
theorem AlgebraicTorus.complexConj_ζ₄_ne :
    IsCMField.complexConj AlgebraicTorus.L₄ AlgebraicTorus.ζ₄ ≠ AlgebraicTorus.ζ₄ := by
  intro h
  let φ : AlgebraicTorus.L₄ →+* ℂ := Classical.choice inferInstance
  have h1 : conj (φ AlgebraicTorus.ζ₄) = φ AlgebraicTorus.ζ₄ := by
    rw [← IsCMField.complexEmbedding_complexConj, h]
  have h2 : AlgebraicTorus.ζ₄ ^ 2 = -1 :=
    ((IsCyclotomicExtension.zeta_spec 4 ℚ AlgebraicTorus.L₄).pow (by norm_num)
      (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  have h3 : (φ AlgebraicTorus.ζ₄) ^ 2 = -1 := by rw [← map_pow, h2, map_neg, map_one]
  rw [Complex.conj_eq_iff_im] at h1
  have h4 := congrArg Complex.re h3
  simp only [sq, Complex.mul_re, h1, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at h4
  nlinarith [mul_self_nonneg (φ AlgebraicTorus.ζ₄).re]

namespace AlgebraicGroup

section Adjoint

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `G` is adjoint iff it is connected semisimple and `id : G → G` is its adjoint quotient `G/Z`. -/
theorem isAdjoint_iff_isAdjointQuotient_id :
    IsAdjoint G ↔ IsSemisimple G ∧ AlgebraicGeometry.AffineGroupScheme.IsConnected G ∧
      IsAdjointQuotient (𝟙 G) := by
  constructor
  · rintro ⟨hs, hc, hz⟩
    refine ⟨hs, hc, ⟨inferInstance, fun R => ?_, fun R g => ⟨R, 𝟙 R,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id R,
      g, by rw [CategoryTheory.Functor.map_id]; rfl⟩⟩⟩
    rw [hz R]
    exact eq_bot_iff.mpr fun _ hg => Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hg)
  · rintro ⟨hs, hc, h⟩
    refine ⟨hs, hc, fun R => ?_⟩
    rw [← h.ker_eq_center R]
    exact eq_bot_iff.mpr fun _ hg => Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hg)

/-- `𝔾_m` over `ℚ` is not adjoint: `-1` is a nontrivial central point. -/
theorem not_isAdjoint_multiplicativeGroup :
    ¬ IsAdjoint (AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup ℚ) := by
  rintro ⟨-, -, hz⟩
  have hmem : (-1 : ℚˣ) ∈ center (AlgebraicGeometry.AffineGroupScheme.multiplicativeGroup ℚ)
      (.of ℚ ℚ) := ⟨trivial, fun S _ _ _ => mul_comm (G := Sˣ) _ _⟩
  rw [hz] at hmem
  have h1 : (-1 : ℚˣ) = 1 := Subgroup.mem_bot.mp hmem
  exact absurd (congrArg Units.val h1) (by norm_num)

end Adjoint

open AlgebraicGeometry.AffineGroupScheme.Example in
/-- The degenerate case, a positive instance: the trivial group over a field is adjoint. -/
theorem isAdjoint_trivialGroup (K : Type u) [Field K] : IsAdjoint (trivialGroup K) :=
  ⟨⟨isSmooth_trivialGroup K, fun _ _ _ => eq_bot_iff.mpr fun _ _ => Subgroup.mem_bot.mpr rfl⟩,
    isConnected_trivialGroup K, fun _ => eq_bot_iff.mpr fun _ _ => Subgroup.mem_bot.mpr rfl⟩

section Quotient

/-- The case `n = 1`: `det : GL_1 → 𝔾_m` is the largest commutative quotient of `GL_1`. -/
theorem isLargestCommutativeQuotient_det_one : IsLargestCommutativeQuotient (detHom ℚ 1) := by
  have key : ∀ (R : CommAlgCat.{0} ℚ) (g : Matrix.GeneralLinearGroup (Fin 1) R),
      Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g) = g :=
    fun R g => Units.ext (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      simp only [Fin.zero_eta, Fin.isValue, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique, Fin.default_eq_zero,
        Matrix.scalar_apply, Matrix.diagonal_apply_eq])
  have hdet : ∀ (R : CommAlgCat.{0} ℚ) (c : Rˣ),
      Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) c) = c := by
    intro R c
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  have hmap : ∀ (R S : CommAlgCat.{0} ℚ) (f : R ⟶ S) (c : Rˣ),
      Matrix.GeneralLinearGroup.map f.hom.toRingHom (Matrix.GeneralLinearGroup.scalar (Fin 1) c) =
        Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.map (f.hom : R →* S) c) := by
    intro R S f c
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i; fin_cases j
    simp only [AlgHom.toRingHom_eq_coe, Fin.zero_eta, Fin.isValue,
      Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq, RingHom.coe_coe, Units.coe_map,
      MonoidHom.coe_coe]
  refine ⟨inferInstance, fun A _ φ => ⟨
    { app R := CommGrpCat.ofHom ((φ.app R).hom.comp (Matrix.GeneralLinearGroup.scalar (Fin 1)))
      naturality R S f := CommGrpCat.hom_ext (MonoidHom.ext fun c =>
        (congrArg (φ.app S).hom (hmap R S f c)).symm.trans
          (congrArg (fun m => m.hom (Matrix.GeneralLinearGroup.scalar (Fin 1) c))
            (φ.naturality f))) }, ?_, fun ψ hψ => ?_⟩⟩
  · exact NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g =>
      congrArg (φ.app R).hom (key R g)))
  · refine NatTrans.ext (funext fun R => CommGrpCat.hom_ext (MonoidHom.ext fun c => ?_))
    exact (congrArg (ψ.app R).hom (hdet R c)).symm.trans
      (congrArg (fun α : glFunctor ℚ 1 ⟶ A ⋙ forget₂ CommGrpCat GrpCat =>
        (α.app R).hom (Matrix.GeneralLinearGroup.scalar (Fin 1) c)) hψ)

/-- Uniqueness matters: the map from the trivial group to `𝔾_m` is not its largest commutative
quotient (both `id` and the trivial endomorphism of `𝔾_m` extend the trivial map). -/
theorem not_isLargestCommutativeQuotient_of_trivial :
    ¬ IsLargestCommutativeQuotient (adjointTrivialHom ((Functor.const (CommAlgCat.{0} ℚ)).obj
      (GrpCat.of PUnit.{1})) (adjointUnitsFunctor ℚ ⋙ forget₂ CommGrpCat GrpCat)) := by
  rintro ⟨-, h⟩
  obtain ⟨ψ, -, huniq⟩ := h (adjointUnitsFunctor ℚ) inferInstance (adjointTrivialHom _ _)
  have h1 := huniq (𝟙 _) (NatTrans.ext (funext fun R => GrpCat.hom_ext
    (MonoidHom.ext fun y => rfl)))
  have h2 := huniq (adjointTrivialCommHom _ _) (NatTrans.ext (funext fun R => GrpCat.hom_ext
    (MonoidHom.ext fun y => rfl)))
  have h3 : (-1 : ℚˣ) = 1 := congrArg (fun α : adjointUnitsFunctor ℚ ⟶ adjointUnitsFunctor ℚ =>
    (α.app (.of ℚ ℚ)).hom (-1 : ℚˣ)) (h1.trans h2.symm)
  exact absurd (congrArg Units.val h3) (by norm_num)

/-- Over a field the largest commutative quotient is the quotient `G → G/G^der` of
`IsQuotientByDerivedGroup`. -/
theorem isLargestCommutativeQuotient_iff_isQuotientByDerivedGroup {F : Type u} [Field F]
    {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
    {ν : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat} :
    IsLargestCommutativeQuotient ν ↔ IsQuotientByDerivedGroup ν :=
  Iff.rfl

end Quotient

section Sharp

variable {k : Type u} [CommRing k]

/-- `Z ∩ G^der` lies in the centre `Z(G^der)` of the derived group (equality for reductive `G`). -/
theorem centerInfKer_le_derivedCenter {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}} (ν : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat)
    (R : CommAlgCat.{u} k) : centerInfKer ν R ≤ derivedCenter ν R :=
  fun _ hg => ⟨(Subgroup.mem_inf.mp hg).2,
    fun S f h _ => (Subgroup.mem_inf.mp hg).1.2 S f h trivial⟩

/-- For `GL_n` with `ν = det`, `Z^♮(R) = μ_n(R)`, the scalars `c` with `c^n = 1`. -/
theorem mem_centerInfKer_detHom_iff (n : ℕ) (R : CommAlgCat.{u} k)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    g ∈ centerInfKer (detHom k n) R ↔
      ∃ c : Rˣ, c ^ n = 1 ∧ Matrix.GeneralLinearGroup.scalar (Fin n) c = g := by
  constructor
  · intro hg
    obtain ⟨⟨-, hz⟩, hk⟩ := Subgroup.mem_inf.mp hg
    have hc : g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) :=
      Subgroup.mem_center_iff.mpr fun h => by
        have e := (hz R (𝟙 R) h trivial).eq
        rw [CategoryTheory.Functor.map_id, GrpCat.hom_id] at e
        exact e.symm
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨c, rfl⟩ := hc
    refine ⟨c, ?_, rfl⟩
    have h1 : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) c) = 1 :=
      MonoidHom.mem_ker.mp hk
    rwa [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at h1
  · rintro ⟨c, hc, rfl⟩
    refine Subgroup.mem_inf.mpr ⟨⟨trivial, fun S f h _ => ?_⟩, MonoidHom.mem_ker.mpr ?_⟩
    · have hm : Matrix.GeneralLinearGroup.map f.hom.toRingHom
          (Matrix.GeneralLinearGroup.scalar (Fin n) c) =
            Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map (f.hom : R →* S) c) := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        by_cases hij : i = j
        · subst hij
          simp only [AlgHom.toRingHom_eq_coe, Matrix.GeneralLinearGroup.map_apply,
            Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
            RingHom.coe_coe, Units.coe_map, MonoidHom.coe_coe]
        · simp only [AlgHom.toRingHom_eq_coe, Matrix.GeneralLinearGroup.map_apply,
            Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ne_eq, hij,
            not_false_eq_true, Matrix.diagonal_apply_ne, map_zero, Units.coe_map, MonoidHom.coe_coe]
      change Commute (Matrix.GeneralLinearGroup.map f.hom.toRingHom
        (Matrix.GeneralLinearGroup.scalar (Fin n) c)) h
      rw [hm]
      exact Matrix.GeneralLinearGroup.scalar_commute _ _
    · change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) c) = 1
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, hc]

/-- At `GL_2(ℚ)`: `Z^♮(ℚ) = μ_2(ℚ) = {±1}`. -/
theorem mem_centerInfKer_detHom_two_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
    g ∈ centerInfKer (detHom ℚ 2) (.of ℚ ℚ) ↔ g = 1 ∨ g = -1 := by
  rw [mem_centerInfKer_detHom_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h1 : (c : ℚ) ^ 2 = 1 := by
      have := congrArg Units.val hc
      rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
    rcases sq_eq_one_iff.mp h1 with h | h
    · left
      rw [show c = 1 from Units.ext h, map_one]
    · right
      rw [show c = -1 from Units.ext (by rw [h, Units.val_neg, Units.val_one]),
        Matrix.GeneralLinearGroup.scalar_neg_one_fin_two]
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, map_one _⟩
    · exact ⟨-1, by rw [neg_one_sq], Matrix.GeneralLinearGroup.scalar_neg_one_fin_two⟩

end Sharp

end AlgebraicGroup

open LaurentPolynomial in
/-- `L ⊗_ℚ ℚ[T;T⁻¹] → L[T;T⁻¹]`. -/
def AlgebraicTorus.laurentTensor (L : Type) [Field L] [NumberField L] :
    L ⊗[ℚ] LaurentPolynomial ℚ →ₐ[ℚ] LaurentPolynomial L :=
  Algebra.TensorProduct.productMap (C : L →+* LaurentPolynomial L).toRatAlgHom
    (eval₂ ((C : L →+* LaurentPolynomial L).comp (algebraMap ℚ L)) (isUnit_T 1).unit).toRatAlgHom

/-- Evaluation `ℚ[T;T⁻¹] → R`, `T ↦ t`. -/
def AlgebraicTorus.laurentEval (R : CommAlgCat.{0} ℚ) (t : Rˣ) :
    CommAlgCat.of ℚ (LaurentPolynomial ℚ) ⟶ R :=
  CommAlgCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℚ R) t).toRatAlgHom

namespace LaurentPolynomial

/-- A unit of `K[T;T⁻¹]`, `K` a field, is a monomial `c Tᵏ`. -/
theorem exists_C_mul_T_of_mul_eq_one {K : Type*} [Field K] {p q : LaurentPolynomial K}
    (h : p * q = 1) : ∃ (c : K) (k : ℤ), p = C c * T k := by
  obtain ⟨n, f, hf⟩ := exists_T_pow p
  obtain ⟨m, g, hg⟩ := exists_T_pow q
  have hfg : f * g = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf, hg, Polynomial.toLaurent_X_pow]
    calc p * T n * (q * T m) = p * q * (T n * T m) := by ring
      _ = T ((n + m : ℕ) : ℤ) := by rw [h, one_mul, ← T_add]; push_cast; rfl
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp ⟨g, hfg.symm⟩
  obtain ⟨w, hw⟩ := hi.symm
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨c, i - n, ?_⟩
  have h1 : p * T n = C c * T i := by
    rw [← hf, ← hw, ← hc, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]
  calc p = p * T n * T (-n) := by rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = C c * T (i - n) := by rw [h1, mul_T_assoc, sub_eq_add_neg]

/-- `(T 1)ⁿ = T n` for the unit `T 1`, `n ∈ ℤ`. -/
theorem val_isUnit_T_one_unit_zpow {R : Type*} [CommRing R] (n : ℤ) :
    (((isUnit_T (R := R) 1).unit ^ n : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = T n := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih,
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]),
      ← T_add, sub_eq_add_neg]

end LaurentPolynomial

open LaurentPolynomial in
/-- `(id ⊗ ev_t) = ev_{1 ⊗ t} ∘ laurentTensor` on `L ⊗_ℚ ℚ[T;T⁻¹]`. -/
theorem AlgebraicTorus.map_laurentEval_eq (L : Type) [Field L] [NumberField L]
    (R : CommAlgCat.{0} ℚ) (t : Rˣ) (x : L ⊗[ℚ] LaurentPolynomial ℚ) :
    Algebra.TensorProduct.map (AlgHom.id ℚ L) (laurentEval R t).hom x =
      eval₂ (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[ℚ] R)
        (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] L ⊗[ℚ] R).toMonoidHom t)
        (laurentTensor L x) := by
  let Ψ := (eval₂ (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[ℚ] R)
    (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] L ⊗[ℚ] R).toMonoidHom t)).toRatAlgHom
  have h : Algebra.TensorProduct.map (AlgHom.id ℚ L) (laurentEval R t).hom =
      Ψ.comp (laurentTensor L) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) ?_
    · simp [Ψ, laurentTensor]
    · refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
      change (1 : L) ⊗ₜ[ℚ] (eval₂ (algebraMap ℚ R) t (T n)) =
        Ψ (laurentTensor L (1 ⊗ₜ T n))
      simp only [Ψ, laurentTensor, Algebra.TensorProduct.productMap_apply_tmul,
        RingHom.toRatAlgHom_apply, map_one, one_mul,
        LaurentPolynomial.eval₂_T, val_isUnit_T_one_unit_zpow, ← map_zpow, Units.coe_map]
      rfl
  exact DFunLike.congr_fun h x

open LaurentPolynomial in
/-- `σ ⊗ id` on `L ⊗_ℚ ℚ[T;T⁻¹]` is coefficientwise `σ` on `L[T;T⁻¹]`. -/
theorem AlgebraicTorus.laurentTensor_map (L : Type) [Field L] [NumberField L] (σ : L →ₐ[ℚ] L)
    (x : L ⊗[ℚ] LaurentPolynomial ℚ) :
    laurentTensor L (Algebra.TensorProduct.map σ (AlgHom.id ℚ (LaurentPolynomial ℚ)) x) =
      eval₂ ((C : L →+* LaurentPolynomial L).comp σ) (isUnit_T 1).unit (laurentTensor L x) := by
  let Ψ :=
    (eval₂ ((C : L →+* LaurentPolynomial L).comp (σ : L →+* L)) (isUnit_T 1).unit).toRatAlgHom
  have h : (laurentTensor L).comp (Algebra.TensorProduct.map σ (AlgHom.id ℚ _)) =
      Ψ.comp (laurentTensor L) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) ?_
    · simp [Ψ, laurentTensor]
    · refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
      change laurentTensor L (σ 1 ⊗ₜ T n) = Ψ (laurentTensor L (1 ⊗ₜ T n))
      simp only [Ψ, laurentTensor, Algebra.TensorProduct.productMap_apply_tmul,
        RingHom.toRatAlgHom_apply, map_one, one_mul, LaurentPolynomial.eval₂_T,
        val_isUnit_T_one_unit_zpow]
  exact DFunLike.congr_fun h x

open LaurentPolynomial in
/-- Coefficientwise `σ` on a monomial. -/
theorem AlgebraicTorus.eval₂_C_comp_C_mul_T {L : Type} [Field L] (σ : L →+* L) (c : L) (k : ℤ) :
    eval₂ ((C : L →+* LaurentPolynomial L).comp σ) (isUnit_T 1).unit (C c * T k) =
      C (σ c) * T k := by
  rw [eval₂_C_mul_T, RingHom.comp_apply, val_isUnit_T_one_unit_zpow]

namespace AlgebraicTorus

section Plus

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

/-- The character `x ↦ x / ι(x)` of `Res_{L/ℚ} 𝔾_m`. -/
def conjQuotient : weilRestrictionGm (F := ℚ) L ⟶ weilRestrictionGm L where
  app R := CommGrpCat.ofHom
    ({ toFun := fun x => x /
          ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app R).hom x
       map_one' := by rw [map_one, div_one]
       map_mul' := fun x y => by rw [map_mul, mul_div_mul_comm] } :
      (weilRestrictionGm (F := ℚ) L).obj R →* (weilRestrictionGm (F := ℚ) L).obj R)
  naturality R S f := CommGrpCat.hom_ext (MonoidHom.ext fun x => by
    let c := weilRestrictionGmMap (F := ℚ) (IsCMField.complexConj L : L →+* L).toRatAlgHom
    have h : (c.app S).hom (((weilRestrictionGm L).map f).hom x) =
        ((weilRestrictionGm L).map f).hom ((c.app R).hom x) :=
      congrArg (fun m => m.hom x) (c.naturality f)
    change ((weilRestrictionGm L).map f).hom x /
        (c.app S).hom (((weilRestrictionGm L).map f).hom x) =
      ((weilRestrictionGm L).map f).hom (x / (c.app R).hom x)
    rw [map_div, h])

/-- `ι ⊗ id` is an involution of `Res_{L/ℚ} 𝔾_m`. -/
theorem conj_conj (R : CommAlgCat.{0} ℚ) (y : (weilRestrictionGm (F := ℚ) L).obj R) :
    ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app R).hom
      (((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app R).hom y) =
        y := by
  have hι : ((IsCMField.complexConj L : L →+* L).toRatAlgHom).comp
      (IsCMField.complexConj L : L →+* L).toRatAlgHom = AlgHom.id ℚ L :=
    AlgHom.ext fun x => IsCMField.complexConj_apply_apply L x
  have hm : (Algebra.TensorProduct.map (IsCMField.complexConj L : L →+* L).toRatAlgHom
      (AlgHom.id ℚ R)).comp (Algebra.TensorProduct.map
        (IsCMField.complexConj L : L →+* L).toRatAlgHom (AlgHom.id ℚ R)) =
          AlgHom.id ℚ (L ⊗[ℚ] R) := by
    rw [← Algebra.TensorProduct.map_comp, hι, AlgHom.comp_id, Algebra.TensorProduct.map_id]
  exact Units.ext (DFunLike.congr_fun hm (show (L ⊗[ℚ] R)ˣ from y).val)

/-- `T^+` of `Res_{L/ℚ} 𝔾_m` consists of `ι`-fixed points: `x / ι(x)` is an anti-invariant
character, so it is trivial on `T^+`. -/
theorem conj_eq_of_mem_plusSubgroup (R : CommAlgCat.{0} ℚ)
    (x : (weilRestrictionGm (F := ℚ) L).obj R) (hx : x ∈ plusSubgroup L (weilRestrictionGm L) R) :
    ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app R).hom x = x := by
  have hanti : ∀ (S : CommAlgCat.{0} ℚ) (t : (weilRestrictionGm (F := ℚ) L).obj S),
      ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app S).hom
        (((conjQuotient L).app S).hom t) = (((conjQuotient L).app S).hom t)⁻¹ := by
    intro S t
    change ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app S).hom
      (t / ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app S).hom t) =
        (t / ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app S).hom t)⁻¹
    rw [map_div, conj_conj, inv_div]
  have h := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx (conjQuotient L)) hanti
  have h1 : x / ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app R).hom
      x = 1 := MonoidHom.mem_ker.mp h
  exact (div_eq_one.mp h1).symm

end Plus

/-- The point `ζ₄ ⊗ 1 ∈ (ℚ(ζ₄) ⊗ ℚ)ˣ = Res_{ℚ(ζ₄)/ℚ} 𝔾_m(ℚ)`. -/
def ζ₄Point : (weilRestrictionGm (F := ℚ) L₄).obj (.of ℚ ℚ) :=
  Units.map ((Algebra.TensorProduct.includeLeft : L₄ →ₐ[ℚ] L₄ ⊗[ℚ] (CommAlgCat.of ℚ ℚ)) :
    L₄ →* L₄ ⊗[ℚ] (CommAlgCat.of ℚ ℚ))
    (Units.mk0 ζ₄ ((IsCyclotomicExtension.zeta_spec 4 ℚ L₄).ne_zero (by norm_num)))

/-- For `T = Res_{ℚ(i)/ℚ} 𝔾_m`, `ζ₄ = i ∉ T^+(ℚ)` (`T^+ = Res_{ℚ/ℚ} 𝔾_m`, and
`i ∉ ℚ`). -/
theorem ζ₄Point_notMem_plusSubgroup :
    ζ₄Point ∉ plusSubgroup L₄ (weilRestrictionGm L₄) (.of ℚ ℚ) := by
  intro hx
  have h := congrArg Units.val (conj_eq_of_mem_plusSubgroup L₄ _ _ hx)
  apply complexConj_ζ₄_ne
  refine Algebra.TensorProduct.includeLeft_injective (R := ℚ) (S := ℚ) (A := L₄)
    (B := CommAlgCat.of ℚ ℚ) (algebraMap ℚ (CommAlgCat.of ℚ ℚ)).injective ?_
  exact h

open LaurentPolynomial in
/-- Anti-invariant characters of `𝔾_m` are trivial: a morphism `ψ : 𝔾_m → Res_{L/ℚ} 𝔾_m` with
`(σ ⊗ id) ∘ ψ = ψ⁻¹` is `1`. By Yoneda at the generic point `T ∈ ℚ[T;T⁻¹]ˣ`, `ψ` is
`t ↦ c ⊗ tᵏ`, and anti-invariance forces `k = 0` (and then `c = ψ(1) = 1`). -/
theorem eq_one_of_antiInvariant_unitsFunctor (L : Type) [Field L] [NumberField L]
    (σ : L →ₐ[ℚ] L) (ψ : AlgebraicGroup.adjointUnitsFunctor ℚ ⟶ weilRestrictionGm L)
    (hψ : ∀ (S : CommAlgCat.{0} ℚ) (t : (AlgebraicGroup.adjointUnitsFunctor ℚ).obj S),
      ((weilRestrictionGmMap σ).app S).hom ((ψ.app S).hom t) = ((ψ.app S).hom t)⁻¹)
    (R : CommAlgCat.{0} ℚ) (t : Rˣ) : (ψ.app R).hom t = 1 := by
  let S : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (LaurentPolynomial ℚ)
  let τ : (AlgebraicGroup.adjointUnitsFunctor ℚ).obj S := (isUnit_T (R := ℚ) 1).unit
  let u : (L ⊗[ℚ] LaurentPolynomial ℚ)ˣ := (ψ.app S).hom τ
  have hval : ∀ (R : CommAlgCat.{0} ℚ) (t : Rˣ),
      Units.val (α := L ⊗[ℚ] R) ((ψ.app R).hom t) =
        eval₂ (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[ℚ] R)
          (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] L ⊗[ℚ] R).toMonoidHom t)
          (laurentTensor L (u : L ⊗[ℚ] LaurentPolynomial ℚ)) := by
    intro R t
    have h1 : ((AlgebraicGroup.adjointUnitsFunctor ℚ).map (laurentEval R t)).hom τ = t :=
      Units.ext (by
        change eval₂ (algebraMap ℚ R) t (T 1) = t
        rw [eval₂_T, zpow_one])
    have h2 := congrArg (fun φ => φ.hom τ) (ψ.naturality (laurentEval R t))
    simp only [CommGrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply, h1] at h2
    rw [h2, ← map_laurentEval_eq]
    rfl
  have hinv : laurentTensor L (u : L ⊗[ℚ] LaurentPolynomial ℚ) *
      laurentTensor L ((u⁻¹ : (L ⊗[ℚ] LaurentPolynomial ℚ)ˣ) : L ⊗[ℚ] LaurentPolynomial ℚ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  obtain ⟨c, k, hp⟩ := exists_C_mul_T_of_mul_eq_one hinv
  have ha : eval₂ ((C : L →+* LaurentPolynomial L).comp σ) (isUnit_T 1).unit
      (laurentTensor L (u : L ⊗[ℚ] LaurentPolynomial ℚ)) =
        laurentTensor L ((u⁻¹ : (L ⊗[ℚ] LaurentPolynomial ℚ)ˣ) : L ⊗[ℚ] LaurentPolynomial ℚ) := by
    rw [← laurentTensor_map]
    exact congrArg (fun w => laurentTensor L (Units.val w)) (hψ S τ)
  rw [hp, eval₂_C_comp_C_mul_T, AlgHom.coe_toRingHom] at ha
  have h2 : C (c * σ c) * T (k + k) = (1 : LaurentPolynomial L) := by
    rw [map_mul, T_add, mul_mul_mul_comm, ha, ← hp, hinv]
  have hc : c * σ c ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h2
    exact zero_ne_one h2
  have hk : k = 0 := by
    have h3 := congrArg degree h2
    rw [degree_C_mul_T _ _ hc, ← map_one C, degree_C one_ne_zero] at h3
    have h4 : k + k = 0 := by exact_mod_cast h3
    omega
  rw [hk, T_zero, mul_one] at hp
  have h1 : (Algebra.TensorProduct.includeLeftRingHom c : L ⊗[ℚ] R) = 1 := by
    have h0 := hval R 1
    rw [hp, eval₂_C] at h0
    rw [← h0]
    exact congrArg Units.val (map_one (ψ.app R).hom)
  exact Units.ext ((hval R t).trans (by rw [hp, eval₂_C, h1]; rfl))

section PlusGm

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

/-- Degenerate case: `𝔾_m` is split over `ℚ` and `ι` acts trivially on
`X^*(𝔾_m) = ℤ`, so no nontrivial character is anti-invariant and `T^+ = T`. -/
theorem plusSubgroup_adjointUnitsFunctor (R : CommAlgCat.{0} ℚ) :
    plusSubgroup L (AlgebraicGroup.adjointUnitsFunctor ℚ) R = ⊤ :=
  eq_top_iff.mpr fun t _ => Subgroup.mem_iInf.mpr fun ψ => Subgroup.mem_iInf.mpr fun hψ =>
    MonoidHom.mem_ker.mpr (eq_one_of_antiInvariant_unitsFunctor L _ ψ hψ R t)

/-- `𝔾_m → Res_{L/ℚ} 𝔾_m`, `t ↦ 1 ⊗ t`. -/
def unitsToWeilRestrictionGm :
    AlgebraicGroup.adjointUnitsFunctor ℚ ⟶ weilRestrictionGm (F := ℚ) L where
  app R := CommGrpCat.ofHom
    (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] L ⊗[ℚ] R).toMonoidHom)
  naturality _ _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

/-- For `T = Res_{L/ℚ} 𝔾_m`, `Res_{ℚ/ℚ} 𝔾_m ⊆ T^+ = Res_{L⁺/ℚ} 𝔾_m`: every `1 ⊗ t`, `t ∈ Rˣ`, lies
in `T^+(R)` (e.g. `1 ⊗ 2 ∈ T^+(ℚ)`). -/
theorem unitsToWeilRestrictionGm_mem_plusSubgroup (R : CommAlgCat.{0} ℚ) (t : Rˣ) :
    ((unitsToWeilRestrictionGm L).app R).hom t ∈ plusSubgroup L (weilRestrictionGm L) R :=
  Subgroup.mem_iInf.mpr fun ψ => Subgroup.mem_iInf.mpr fun hψ => MonoidHom.mem_ker.mpr
    (eq_one_of_antiInvariant_unitsFunctor L _ (unitsToWeilRestrictionGm L ≫ ψ)
      (fun S _ => hψ S _) R t)

end PlusGm

end AlgebraicTorus

