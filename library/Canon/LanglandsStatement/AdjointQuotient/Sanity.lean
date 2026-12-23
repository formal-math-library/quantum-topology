import Canon.LanglandsStatement.AdjointQuotient
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.DerivedGeometry.QuotientPrestack.Sanity
import Canon.Lemmas.LanglandsStatement.AdjointQuotient

/-!
# Tests of the adjoint quotient

The Lie algebra consists of the derivations at the unit.  It is the line for the multiplicative
group and the matrices of trace zero for `SL_n`, which acts on them by conjugation.  Points of the
quotient are isomorphic when they are conjugate, and the classifying prestack of the group is the
full subcategory of the points at the origin.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry WithConv HopfAlgebra SatakeTheory.DerivedFoundations
open scoped MatrixGroups

namespace LanglandsStatement.AdjointQuotientSanity

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-! ### The Lie algebra as derivations -/

/-- The constant coefficient of an element of the Lie algebra is the counit. -/
theorem fst_apply {R : CommAlgCat.{u} k} (x : (lieAlgebraFunctor k H).obj R) (a : H) :
    (algHom x.1 a).fst = algebraMap k R (Coalgebra.counit (R := k) a) :=
  congrArg (fun p : Points k H R => algHom p a) (MonoidHom.mem_ker.1 x.2)

/-- **The Lie algebra consists of the derivations at the unit**: the points over `R` are, naturally
in `R`, the derivations of the functions on the group at the unit with values in `R`, as the
coefficients of `ε`. -/
theorem exists_equiv_derivations :
    ∃ e : ∀ R : CommAlgCat.{u} k, (lieAlgebraFunctor k H).obj R ≃ {D : H →ₗ[k] R //
        ∀ a b, D (a * b) =
          Coalgebra.counit (R := k) a • D b + Coalgebra.counit (R := k) b • D a},
      (∀ R x a, (e R x).1 a = (algHom x.1 a).snd) ∧
      ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : (lieAlgebraFunctor k H).obj R) (a : H),
        (e S ((lieAlgebraFunctor k H).map f x)).1 a = f.hom ((e R x).1 a) := by
  refine ⟨fun R => Equiv.ofBijective (fun x => ⟨(TrivSqZeroExt.sndHom R R).restrictScalars k ∘ₗ
    (algHom x.1).toLinearMap, fun a b => ?_⟩) ⟨fun x y h => ?_, fun D => ?_⟩, fun R x a => rfl,
    fun f x a => rfl⟩
  · change (algHom x.1 (a * b)).snd = _
    rw [map_mul, DualNumber.snd_mul, fst_apply, fst_apply, Algebra.smul_def, Algebra.smul_def,
      mul_comm (algHom x.1 a).snd]
    rfl
  · refine Subtype.ext (algHom_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_))
    · exact (fst_apply x a).trans (fst_apply y a).symm
    · exact LinearMap.congr_fun (congrArg Subtype.val h) a
  · have h1 : D.1 1 = 0 := by simpa using D.2 1 1
    let φ : H →ₐ[k] DualNumber R :=
      { toFun := fun a => TrivSqZeroExt.inl (algebraMap k R (Coalgebra.counit (R := k) a)) +
          TrivSqZeroExt.inr (D.1 a)
        map_one' := TrivSqZeroExt.ext (by simp) (by simp [h1])
        map_mul' := fun a b => TrivSqZeroExt.ext (by simp) <| by
          simp [D.2 a b, Algebra.smul_def, mul_comm, TrivSqZeroExt.algebraMap_eq_inl]
        map_zero' := by simp
        map_add' := fun a b => TrivSqZeroExt.ext (by simp) (by simp)
        commutes' := fun r => TrivSqZeroExt.ext (by simp; rfl) <| by
          simp [Algebra.algebraMap_eq_smul_one, h1] }
    refine ⟨⟨Points.ofAlgHom k H φ,
      MonoidHom.mem_ker.2 (algHom_injective (AlgHom.ext fun a => ?_))⟩,
      Subtype.ext (LinearMap.ext fun a => ?_)⟩
    · change (φ a).fst = algebraMap k R _
      simp [φ]
    · change (φ a).snd = D.1 a
      simp [φ]

/-- **The Lie algebra of the multiplicative group is the line**: `r` is the point `1 + r ε`. -/
theorem exists_equiv_line :
    ∃ e : ∀ R : CommAlgCat.{u} k, (lieAlgebraFunctor k (AddMonoidAlgebra k ℤ)).obj R ≃ R,
      ∀ R x, algHom x.1 (AddMonoidAlgebra.single 1 1) = 1 + e R x • DualNumber.eps := by
  obtain ⟨e, he, -⟩ := AdjointQuotient.exists_multiplicative k
  exact ⟨e, fun R x => (he R x).trans (by rw [DualNumber.inr_eq_smul_eps])⟩

/-! ### The adjoint action -/

/-- The constant coefficient of a linear map to the dual numbers. -/
def fstPart (F : WithConv (H →ₗ[k] DualNumber k)) : WithConv (H →ₗ[k] k) :=
  toConv ((TrivSqZeroExt.fstHom k k k).toLinearMap ∘ₗ F.ofConv)

/-- The coefficient of `ε` of a linear map to the dual numbers. -/
def sndPart (F : WithConv (H →ₗ[k] DualNumber k)) : WithConv (H →ₗ[k] k) :=
  toConv ((TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ F.ofConv)

/-- The product rule for the coefficient of `ε` of a convolution. -/
theorem sndPart_mul (F G : WithConv (H →ₗ[k] DualNumber k)) :
    sndPart (F * G) = fstPart F * sndPart G + sndPart F * fstPart G := by
  refine ofConv_injective (LinearMap.ext fun c => ?_)
  simp only [sndPart, fstPart, ofConv_add, LinearMap.add_apply, LinearMap.convMul_apply,
    ofConv_toConv, LinearMap.comp_apply]
  induction Coalgebra.comul (R := k) c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a b => simp

/-- The constant coefficient is multiplicative. -/
theorem fstPart_mul (F G : WithConv (H →ₗ[k] DualNumber k)) :
    fstPart (F * G) = fstPart F * fstPart G :=
  ofConv_injective (LinearMap.algHom_comp_convMul_distrib _ F G)

/-- The linear map of a point. -/
def linearPart {R : Type u} [CommRing R] [Algebra k R] (x : Points k H R) :
    WithConv (H →ₗ[k] R) :=
  toConv (algHom x).toLinearMap

/-- The tangent vector of a point of the Lie algebra over `k`: the coefficient of `ε`. -/
def tangentVector (x : (lieAlgebraFunctor k H).obj (CommAlgCat.of k k)) : PointDerivation k H :=
  PointDerivation.mk (sndPart (linearPart x.1)).ofConv fun a b => by
    change (algHom x.1 (a * b)).snd = _
    rw [map_mul, DualNumber.snd_mul, fst_apply, fst_apply]
    rfl

/-- Conjugation by constant points is the adjoint action on point derivations. -/
theorem tangentVector_act (g : Points k H k)
    (x : (lieAlgebraFunctor k H).obj (CommAlgCat.of k k)) :
    tangentVector ((adjointActedFunctor k H).act (CommAlgCat.of k k) g x) =
      PointDerivation.adjoint (algHom g) (tangentVector x) := by
  refine PointDerivation.ext fun a => LinearMap.congr_fun (congrArg ofConv ?_) a
  rw [PointDerivation.toConv_toForm_adjoint]
  have hinv : pointInv (algHom g) = algHom g⁻¹ := by
    rw [algHom, algHom, Units.val_inv_eq_inv_val]
    rfl
  have hprod : ∀ a b : Points k H (DualNumber k),
      linearPart (a * b) = linearPart a * linearPart b :=
    fun a b => AlgHom.toLinearMap_convMul a.val b.val
  rw [hinv]
  change sndPart (linearPart (constantPoint k H (CommAlgCat.of k k) g * x.1 *
      (constantPoint k H (CommAlgCat.of k k) g)⁻¹)) =
    toConv (algHom g).toLinearMap * sndPart (linearPart x.1) * toConv (algHom g⁻¹).toLinearMap
  rw [← map_inv, hprod, hprod]
  have h₀ : ∀ p : Points k H k,
      sndPart (linearPart (constantPoint k H (CommAlgCat.of k k) p)) = 0 :=
    fun p => ofConv_injective (LinearMap.ext fun a => rfl)
  have h₁ : ∀ p : Points k H k,
      fstPart (linearPart (constantPoint k H (CommAlgCat.of k k) p)) =
        toConv (algHom p).toLinearMap :=
    fun p => ofConv_injective (LinearMap.ext fun a => rfl)
  have h₂ : fstPart (linearPart x.1) = 1 :=
    ofConv_injective (LinearMap.ext fun a => fst_apply x a)
  rw [sndPart_mul, sndPart_mul, fstPart_mul, h₀, h₀, h₁, h₁, h₂]
  simp

/-- The tangent vectors at the unit are all the point derivations. -/
theorem tangentVector_bijective : Function.Bijective (tangentVector (k := k) (H := H)) := by
  obtain ⟨e, he, -⟩ := exists_equiv_derivations (k := k) (H := H)
  refine ⟨fun x y h => (e _).injective (Subtype.ext (LinearMap.ext fun a => ?_)), fun ξ => ?_⟩
  · rw [he, he]
    exact congrArg (fun ξ => PointDerivation.toForm k H ξ a) h
  · refine ⟨(e (CommAlgCat.of k k)).symm ⟨PointDerivation.toForm k H ξ, fun a b => ?_⟩,
      PointDerivation.ext fun a => ?_⟩
    · rw [PointDerivation.toForm_mul]
      simp [mul_comm]
    · refine (he (CommAlgCat.of k k) _ a).symm.trans ?_
      rw [Equiv.apply_symm_apply]

/-- **The Lie algebra with its adjoint action**: its points over `k` are the point derivations at
the unit, on which the group acts by the adjoint representation. -/
theorem exists_equiv_pointDerivation :
    ∃ e : (lieAlgebraFunctor k H).obj (CommAlgCat.of k k) ≃ PointDerivation k H,
      ∀ (g : Points k H k) x, e ((adjointActedFunctor k H).act (CommAlgCat.of k k) g x) =
        PointDerivation.adjoint (algHom g) (e x) :=
  ⟨Equiv.ofBijective _ tangentVector_bijective, tangentVector_act⟩

/-- A torus acts trivially on its Lie algebra. -/
theorem torus_act_trivial (X : Type u) [AddCommGroup X] (R : CommAlgCat.{u} k)
    (g : Points k (AddMonoidAlgebra k X) R)
    (x : (lieAlgebraFunctor k (AddMonoidAlgebra k X)).obj R) :
    (adjointActedFunctor k (AddMonoidAlgebra k X)).act R g x = x := by
  refine Subtype.ext ?_
  change _ * x.1 * _ = x.1
  have : ∀ a b : Points k (AddMonoidAlgebra k X) (DualNumber R), a * b = b * a :=
    fun a b => Units.ext (mul_comm a.val b.val)
  rw [this _ x.1, mul_inv_cancel_right]

variable (n : ℕ)

/-- **The Lie algebra of `SL_n`** consists of the matrices of trace zero, and `SL_n` acts by
conjugation. -/
theorem exists_equiv_traceless :
    ∃ e : ∀ R : CommAlgCat.{u} k, (lieAlgebraFunctor k (SpecialLinearFunctions k n)).obj R ≃
        {A : Matrix (Fin n) (Fin n) R // A.trace = 0},
      (∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) x,
        (e S ((lieAlgebraFunctor k (SpecialLinearFunctions k n)).map f x)).1 =
          (e R x).1.map f.hom) ∧
      ∀ (R : CommAlgCat.{u} k) (g : Points k (SpecialLinearFunctions k n) R) x,
        (e R ((adjointActedFunctor k (SpecialLinearFunctions k n)).act R g x)).1 =
          (matrixOfPoint g).1 * (e R x).1 * (matrixOfPoint g)⁻¹.1 :=
  AdjointQuotient.exists_specialLinear k n

/-- The diagonal matrix of `2` and `1 / 2` conjugates the nilpotent matrix `E` to `4E`. -/
theorem exists_conj_eq : ∃ g : SL(2, ℚ), g.1 * !![0, 1; 0, 0] * g⁻¹.1 = !![0, 4; 0, 0] := by
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℚ), g.1 = !![2, 0; 0, 1 / 2] :=
    ⟨⟨_, by simp [Matrix.det_fin_two_of]⟩, rfl⟩
  refine ⟨g, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_inv, hg, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

/-- `SL₂` does not act trivially: the diagonal matrix of `2` and `1 / 2` takes the nilpotent matrix
`E` to `4E`. -/
theorem special_linear_act_ne :
    ∃ (g : Points ℚ (SpecialLinearFunctions ℚ 2) ℚ)
      (x : (pointReduction ℚ (SpecialLinearFunctions ℚ 2) (CommAlgCat.of ℚ ℚ)).ker),
      (adjointActedFunctor ℚ (SpecialLinearFunctions ℚ 2)).act (CommAlgCat.of ℚ ℚ) g x ≠ x := by
  obtain ⟨m, -, hm⟩ := exists_equiv_traceless (k := ℚ) 2
  obtain ⟨g, hg⟩ := exists_conj_eq
  obtain ⟨p, rfl⟩ := bijective_matrixOfPoint (k := ℚ).2 g
  let x := (m (CommAlgCat.of ℚ ℚ)).symm ⟨!![0, 1; 0, 0], by simp [Matrix.trace_fin_two]⟩
  have hx : (m (CommAlgCat.of ℚ ℚ) x).1 = !![0, 1; 0, 0] := by simp [x]
  refine ⟨p, x, fun h => ?_⟩
  have h4 := hm (CommAlgCat.of ℚ ℚ) p x
  rw [h, hx] at h4
  have := congrFun (congrFun (h4.trans hg) 0) 1
  norm_num at this

/-! ### The quotient -/

/-- **The quotient of `𝔰𝔩ₙ` by `SLₙ`.**  Its points over `R` are the matrices of trace zero, and two
of them are isomorphic over `R` exactly when a matrix of determinant one conjugates the one to the
other. -/
theorem exists_traceless_points (R : CommAlgCat.{u} k) :
    ∃ e : {A : Matrix (Fin n) (Fin n) R // A.trace = 0} →
        {a : (adjointQuotient k (SpecialLinearFunctions k n)).obj //
          (adjointQuotient k (SpecialLinearFunctions k n)).p.obj a = R},
      Function.Bijective e ∧ ∀ A B,
        (∃ φ : (e A).1 ⟶ (e B).1,
          (adjointQuotient k (SpecialLinearFunctions k n)).p.IsHomLift (𝟙 R) φ) ↔
            ∃ g : Matrix.SpecialLinearGroup (Fin n) R, g.1 * A.1 * g⁻¹.1 = B.1 := by
  obtain ⟨e, he, hiso⟩ := QuotientPrestackSanity.exists_points_equiv
    (adjointActedFunctor k (SpecialLinearFunctions k n)) R
  obtain ⟨m, -, hm⟩ := exists_equiv_traceless (k := k) n
  refine ⟨e ∘ (m R).symm, he.comp (m R).symm.bijective, fun A B => (hiso _ _).trans ?_⟩
  constructor
  · rintro ⟨g, h⟩
    refine ⟨matrixOfPoint g, ?_⟩
    have := (hm R g ((m R).symm A)).symm.trans (congrArg (fun x => (m R x).1) h)
    simpa using this
  · rintro ⟨g, h⟩
    obtain ⟨p, rfl⟩ := bijective_matrixOfPoint (k := k).2 g
    refine ⟨p, (m R).injective (Subtype.ext ((hm R p _).trans ?_))⟩
    simpa using h

/-- In the quotient of `𝔰𝔩₂` over `ℚ` the nilpotent matrices `E` and `4E` are different isomorphic
points, and the diagonal matrix of `1` and `-1` is not isomorphic to them. -/
theorem exists_conjugate_points :
    ∃ a b c : {a : (adjointQuotient ℚ (SpecialLinearFunctions ℚ 2)).obj //
        (adjointQuotient ℚ (SpecialLinearFunctions ℚ 2)).p.obj a = CommAlgCat.of ℚ ℚ},
      a ≠ b ∧
      (∃ φ : a.1 ⟶ b.1, (adjointQuotient ℚ (SpecialLinearFunctions ℚ 2)).p.IsHomLift
        (𝟙 (CommAlgCat.of ℚ ℚ)) φ) ∧
      ¬ ∃ φ : a.1 ⟶ c.1, (adjointQuotient ℚ (SpecialLinearFunctions ℚ 2)).p.IsHomLift
        (𝟙 (CommAlgCat.of ℚ ℚ)) φ := by
  obtain ⟨e, he, hiso⟩ := exists_traceless_points 2 (CommAlgCat.of ℚ ℚ)
  change ∀ A B : {A : Matrix (Fin 2) (Fin 2) ℚ // A.trace = 0},
    _ ↔ ∃ g : SL(2, ℚ), g.1 * A.1 * g⁻¹.1 = B.1 at hiso
  refine ⟨e ⟨!![0, 1; 0, 0], by simp [Matrix.trace_fin_two]⟩,
    e ⟨!![0, 4; 0, 0], by simp [Matrix.trace_fin_two]⟩,
    e ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two]⟩, fun h => ?_, (hiso _ _).2 ?_,
    fun h => ?_⟩
  · have := congrFun (congrFun (congrArg Subtype.val (he.1 h)) 0) 1
    norm_num at this
  · exact exists_conj_eq
  · obtain ⟨g, hg⟩ := (hiso _ _).1 h
    have := congrArg Matrix.det hg
    simp [Matrix.det_fin_two_of] at this

/-! ### The origin -/

/-- **The origin is a full subcategory of the quotient**, the classifying prestack of the group. -/
theorem adjointQuotientZero_full_faithful :
    (adjointQuotientZero k H).toFunctor.Full ∧ (adjointQuotientZero k H).toFunctor.Faithful :=
  ⟨(AdjointQuotient.zero_fullyFaithful k H).1, (AdjointQuotient.zero_fullyFaithful k H).2.1⟩

/-- Its objects are the points whose coefficients of `ε` vanish. -/
theorem adjointQuotientZero_essImage_iff (b : (adjointQuotient k H).obj) :
    (adjointQuotientZero k H).toFunctor.essImage b ↔
      ∀ a : H, (algHom (ActedFunctor.QuotientPoint.point b).1 a).snd = 0 := by
  obtain ⟨R, x⟩ := b
  have key : (∀ a : H, (algHom x.1 a).snd = 0) ↔ x = (1 : (pointReduction k H R).ker) := by
    refine ⟨fun h => Subtype.ext (algHom_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_)),
      ?_⟩
    · exact (fst_apply x a).trans (fst_apply (1 : (pointReduction k H R).ker) a).symm
    · exact h a
    · rintro rfl a
      rfl
  exact ((AdjointQuotient.zero_fullyFaithful k H).2.2 ⟨R, x⟩).trans key.symm

/-- The quotient of the Lie algebra of the multiplicative group over `ℚ` has two points over one
algebra with no map between them: the origin and the tangent vector `1`. -/
theorem exists_adjointQuotient_points :
    ∃ a b : (adjointQuotient ℚ (AddMonoidAlgebra ℚ ℤ)).toBasedCategory.obj,
      (adjointQuotient ℚ (AddMonoidAlgebra ℚ ℤ)).toBasedCategory.p.obj a =
        (adjointQuotient ℚ (AddMonoidAlgebra ℚ ℤ)).toBasedCategory.p.obj b ∧
      IsEmpty (a ⟶ b) := by
  obtain ⟨e, he⟩ := exists_equiv_line (k := ℚ)
  let o : (lieAlgebraFunctor ℚ (AddMonoidAlgebra ℚ ℤ)).obj (CommAlgCat.of ℚ ℚ) :=
    (1 : (pointReduction ℚ (AddMonoidAlgebra ℚ ℤ) (CommAlgCat.of ℚ ℚ)).ker)
  refine ⟨⟨CommAlgCat.of ℚ ℚ, o⟩, ⟨CommAlgCat.of ℚ ℚ, (e _).symm 1⟩, rfl, ⟨fun f => ?_⟩⟩
  have h1 : (lieAlgebraFunctor ℚ (AddMonoidAlgebra ℚ ℤ)).map f.base o = o :=
    Subtype.ext (map_one (HopfAlgebra.pointsMap ℚ _ (dualNumberMap f.base.hom)))
  have h2 : o = (e (CommAlgCat.of ℚ ℚ)).symm 1 :=
    h1.symm.trans ((torus_act_trivial ℤ _ f.elem _).symm.trans f.act_map)
  have h3 := congrArg TrivSqZeroExt.snd (he (CommAlgCat.of ℚ ℚ) o)
  rw [h2, Equiv.apply_symm_apply, ← h2] at h3
  have h4 : (algHom o.1 (AddMonoidAlgebra.single 1 1)).snd = 0 := rfl
  rw [h4] at h3
  simp at h3

end LanglandsStatement.AdjointQuotientSanity

end
