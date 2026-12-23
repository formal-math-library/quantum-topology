import Canon.Lemmas.AlgebraicGeometry.Grassmannian.CoordinateRing
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Charts of the Grassmannian

An algebra map out of the degree-zero part of the coordinate ring localised at a Plücker
coordinate `J` is the same as a `d × ι` matrix whose columns `J` form the identity matrix.
-/

open HomogeneousLocalization MvPolynomial

universe u v

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- The inclusion of scalars in degree zero. -/
noncomputable def scalarHom : k →+* grading k ι d 0 where
  toFun c := ⟨algebraMap k (CoordinateRing k ι d) c,
    mem_grading.2 ⟨C c, isHomogeneous_C _ _, AlgHom.commutes _ c⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

noncomputable instance awayAlgebra (f : CoordinateRing k ι d) :
    Algebra k (Away (grading k ι d) f) :=
  ((fromZeroRingHom (grading k ι d) _).comp scalarHom).toAlgebra

lemma algebraMap_away (f : CoordinateRing k ι d) (c : k) :
    algebraMap k (Away (grading k ι d) f) c = fromZeroRingHom (grading k ι d) _ (scalarHom c) :=
  rfl

variable {A : Type v} [CommRing A] [Algebra k A]

section Lift

variable (M : Matrix (Fin d) ι A) {f : CoordinateRing k ι d} {m : ℕ}
  (h : IsUnit (eval M f))

/-- Evaluation at a matrix, on the degree-zero part of a localisation. -/
noncomputable def liftPoint : Away (grading k ι d) f →ₐ[k] A where
  __ := (IsLocalization.Away.lift (S := Localization.Away f) f
    (g := (eval (k := k) M).toRingHom) h).comp
      (algebraMap (Away (grading k ι d) f) (Localization.Away f))
  commutes' c := by
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
    rw [algebraMap_away, HomogeneousLocalization.algebraMap_apply]
    have : (fromZeroRingHom (grading k ι d) (Submonoid.powers f) (scalarHom c)).val =
        algebraMap (CoordinateRing k ι d) (Localization.Away f) (algebraMap k _ c) :=
      Localization.mk_one_eq_algebraMap _
    rw [this, IsLocalization.Away.lift_eq]
    exact (eval M).commutes c

lemma liftPoint_mk (hf : f ∈ grading k ι d m) (n : ℕ) (s : CoordinateRing k ι d)
    (hs : s ∈ grading k ι d (n • m)) :
    liftPoint M h (Away.mk _ hf n s hs) = eval M s * (↑h.unit⁻¹ : A) ^ n := by
  show IsLocalization.Away.lift f h (Away.mk _ hf n s hs).val = _
  rw [Away.val_mk, Localization.mk_eq_mk']
  have key := IsLocalization.mk'_spec (Localization.Away f) s
    (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
  apply_fun IsLocalization.Away.lift (S := Localization.Away f) f
    (g := (eval (k := k) M).toRingHom) h at key
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at key
  simp only [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at key
  rw [← key, mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, mul_one]
  rfl

end Lift

lemma eval_mul_isUnit {M : Matrix (Fin d) ι A} {g : Matrix (Fin d) (Fin d) A} (hg : IsUnit g.det)
    {f : CoordinateRing k ι d} {m : ℕ} (hf : f ∈ grading k ι d m) (h : IsUnit (eval M f)) :
    IsUnit (eval (g * M) f) := by
  rw [eval_mul g M hf]
  exact (hg.pow m).mul h

lemma liftPoint_mul {M : Matrix (Fin d) ι A} {g : Matrix (Fin d) (Fin d) A} (hg : IsUnit g.det)
    {f : CoordinateRing k ι d} {m : ℕ} (hf : f ∈ grading k ι d m) (h : IsUnit (eval M f)) :
    liftPoint (g * M) (eval_mul_isUnit hg hf h) = liftPoint M h := by
  ext z
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ hf z
  rw [liftPoint_mk, liftPoint_mk, eval_mul g M hs]
  have hu : (↑(eval_mul_isUnit hg hf h).unit⁻¹ : A) =
      (↑hg.unit⁻¹ : A) ^ m * (↑h.unit⁻¹ : A) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [IsUnit.unit_spec, eval_mul g M hf, mul_mul_mul_comm, ← mul_pow, IsUnit.mul_val_inv,
      one_pow, one_mul, IsUnit.mul_val_inv]
  rw [hu, mul_pow, ← pow_mul, smul_eq_mul, mul_comm m n]
  calc g.det ^ (n * m) * eval M s * ((↑hg.unit⁻¹ : A) ^ (n * m) * (↑h.unit⁻¹ : A) ^ n)
      = (g.det * (↑hg.unit⁻¹ : A)) ^ (n * m) * (eval M s * (↑h.unit⁻¹ : A) ^ n) := by ring
    _ = _ := by rw [IsUnit.mul_val_inv, one_pow, one_mul]

lemma liftPoint_awayMap (M : Matrix (Fin d) ι A) {f g x : CoordinateRing k ι d} {m e : ℕ}
    (hf : f ∈ grading k ι d m) (hg : g ∈ grading k ι d e) (hx : x = f * g)
    (h : IsUnit (eval M f)) (h' : IsUnit (eval M x)) :
    (liftPoint M h').toRingHom.comp (awayMap (grading k ι d) hg hx) =
      (liftPoint M h).toRingHom := by
  ext z
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ hf z
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    awayMap_mk, liftPoint_mk, map_mul, map_pow]
  have hu : eval M g * (↑h'.unit⁻¹ : A) = (↑h.unit⁻¹ : A) := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    rw [IsUnit.unit_spec, ← mul_assoc, ← map_mul, ← hx, IsUnit.mul_val_inv]
  rw [mul_assoc, ← mul_pow, hu]

/-! ### The chart of a Plücker coordinate -/

section Chart

variable (J : Fin d → ι)

/-- The coordinate of the columns `K` divided by that of the columns `J`. -/
noncomputable def chartCoordinate (K : Fin d → ι) :
    Away (grading k ι d) (coordinate (k := k) J) :=
  Away.mk _ (coordinate_mem_grading J) 1 (coordinate K) (coordinate_mem_grading K)

/-- The matrix of the chart `J`: the generic matrix brought to the identity on the columns `J`. -/
noncomputable def chartMatrix : Matrix (Fin d) ι (Away (grading k ι d) (coordinate (k := k) J)) :=
  Matrix.of fun a i ↦ chartCoordinate J (Function.update J a i)

variable {J}

lemma isUnit_eval_coordinate {M : Matrix (Fin d) ι A} (h : IsUnit (M.submatrix id J).det) :
    IsUnit (eval (k := k) M (coordinate J)) := by
  rwa [eval_coordinate]

omit [CommRing A] [Algebra k A] in
lemma submatrix_update_eq (M : Matrix (Fin d) ι A) (J : Fin d → ι) (a : Fin d) (i : ι) :
    M.submatrix id (Function.update J a i) = (M.submatrix id J).updateCol a fun b ↦ M b i := by
  ext b c
  rcases eq_or_ne c a with rfl | hc
  · simp
  · simp [hc]

lemma map_liftPoint_chartMatrix (M : Matrix (Fin d) ι A) (h : IsUnit (M.submatrix id J).det) :
    (chartMatrix (k := k) J).map (liftPoint M (isUnit_eval_coordinate h)) =
      (M.submatrix id J)⁻¹ * M := by
  ext a i
  simp only [Matrix.map_apply, chartMatrix, Matrix.of_apply, chartCoordinate, liftPoint_mk,
    pow_one]
  rw [← Ring.inverse_of_isUnit (isUnit_eval_coordinate (k := k) h)]
  simp only [eval_coordinate, submatrix_update_eq]
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

variable (k J) in
/-- The generic matrix, over the ring where its minor of the columns `J` is inverted. -/
noncomputable def localizedGenericMatrix : Matrix (Fin d) ι
    (Localization.Away ((genericMatrix k ι d).submatrix id J).det) :=
  (genericMatrix k ι d).map (algebraMap _ _)

lemma isUnit_minor_localizedGenericMatrix :
    IsUnit ((localizedGenericMatrix k J).submatrix id J).det := by
  rw [localizedGenericMatrix, Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma eval_genericMatrix {m : ℕ} {s : CoordinateRing k ι d} (hs : s ∈ grading k ι d m) :
    eval (k := k) (genericMatrix k ι d) s = (s : Ambient k ι d).coeff m := by
  show Polynomial.aevalTower (aeval fun p ↦ genericMatrix k ι d p.1 p.2) 1
    (s : Ambient k ι d) = _
  rw [← monomial_coeff_of_mem hs, Polynomial.coeff_monomial, if_pos rfl,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X, one_pow, mul_one]
  exact MvPolynomial.aeval_X_left_apply _

lemma liftPoint_localizedGenericMatrix_injective :
    Function.Injective (liftPoint (k := k) (localizedGenericMatrix k J)
      (isUnit_eval_coordinate isUnit_minor_localizedGenericMatrix)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ (coordinate_mem_grading J) z
  rw [liftPoint_mk, IsUnit.mul_left_eq_zero (Units.isUnit _ |>.pow n)] at hz
  rw [smul_eq_mul, mul_one] at hs
  have he : eval (k := k) (localizedGenericMatrix k J) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin d × ι) k) _).comp
        (eval (genericMatrix k ι d)) :=
    eval_map (IsScalarTower.toAlgHom k (MvPolynomial (Fin d × ι) k)
      (Localization.Away ((genericMatrix k ι d).submatrix id J).det)) _
  rw [he, AlgHom.comp_apply, eval_genericMatrix hs] at hz
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers ((genericMatrix k ι d).submatrix id J).det) _ _).1 hz
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨coordinate J ^ r, r, rfl⟩, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← monomial_coeff_of_mem hs, coe_coordinate,
    minorInAmbient, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, hr]
  simp

lemma eval_chartMatrix {n : ℕ} {s : CoordinateRing k ι d} (hs : s ∈ grading k ι d (n • 1)) :
    eval (k := k) (chartMatrix (k := k) J) s = Away.mk _ (coordinate_mem_grading J) n s hs := by
  refine liftPoint_localizedGenericMatrix_injective (k := k) (J := J) ?_
  have hcomp := AlgHom.congr_fun (eval_map (k := k)
    (liftPoint (localizedGenericMatrix k J)
      (isUnit_eval_coordinate isUnit_minor_localizedGenericMatrix)) (chartMatrix J)) s
  rw [map_liftPoint_chartMatrix _ isUnit_minor_localizedGenericMatrix, AlgHom.comp_apply] at hcomp
  rw [← hcomp, eval_mul _ _ hs, liftPoint_mk, Matrix.det_nonsing_inv, smul_eq_mul, mul_one]
  rw [mul_comm]
  congr 2
  rw [← eval_coordinate (k := k) (localizedGenericMatrix k J) J,
    Ring.inverse_of_isUnit (isUnit_eval_coordinate isUnit_minor_localizedGenericMatrix)]

lemma chartMatrix_submatrix : (chartMatrix (k := k) J).submatrix id J = 1 := by
  classical
  have hinj := liftPoint_localizedGenericMatrix_injective (k := k) (J := J)
  apply Matrix.map_injective hinj
  dsimp only
  rw [← Matrix.submatrix_map, map_liftPoint_chartMatrix _ isUnit_minor_localizedGenericMatrix,
    Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.nonsing_inv_mul _ isUnit_minor_localizedGenericMatrix, Matrix.map_one _ (map_zero _)
      (map_one _)]

lemma isUnit_minor_map_chartMatrix (θ : Away (grading k ι d) (coordinate J) →ₐ[k] A) :
    IsUnit (((chartMatrix J).map θ).submatrix id J).det := by
  rw [Matrix.submatrix_map, chartMatrix_submatrix, Matrix.map_one _ (map_zero θ) (map_one θ),
    Matrix.det_one]
  exact isUnit_one

/-- Every algebra map out of a chart is evaluation at the image of the chart matrix. -/
lemma liftPoint_map_chartMatrix (θ : Away (grading k ι d) (coordinate J) →ₐ[k] A) :
    liftPoint ((chartMatrix J).map θ)
      (isUnit_eval_coordinate (isUnit_minor_map_chartMatrix θ)) = θ := by
  ext z
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ (coordinate_mem_grading J) z
  rw [liftPoint_mk, ← eval_chartMatrix hs, AlgHom.congr_fun (eval_map θ (chartMatrix J)) s,
    AlgHom.comp_apply]
  have h1 : eval (k := k) ((chartMatrix J).map θ) (coordinate J) = 1 := by
    rw [eval_coordinate, Matrix.submatrix_map, chartMatrix_submatrix,
      Matrix.map_one _ (map_zero θ) (map_one θ), Matrix.det_one]
  have h2 : ((isUnit_eval_coordinate (k := k) (isUnit_minor_map_chartMatrix θ)).unit⁻¹ : Aˣ).val
      = 1 := Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, h1, one_mul])
  rw [h2, one_pow, mul_one]

end Chart

end Grassmannian
