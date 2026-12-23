/-
Linear substitutions on the Plücker coordinate ring.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Substitutions in the Plücker coordinate ring

A map of rings `φ : k → k'` and a matrix `C` over `k'` carry the generic `d × ι` matrix to
`X' * C`, and so induce a graded map of Plücker coordinate rings.  When `C` has a right inverse its
image generates in degree one, so it induces a map of projective spectra.
-/

open MvPolynomial HomogeneousIdeal CategoryTheory AlgebraicGeometry

universe u

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u}
  {k' : Type u} [CommRing k'] {ι' : Type u} [Fintype ι'] {d : ℕ}

/-- A minor of `M * C` is a combination of the minors of `M`. -/
theorem det_mul_submatrix {A : Type*} [CommRing A] (M : Matrix (Fin d) ι' A)
    (C : Matrix ι' ι A) (J : Fin d → ι) :
    ((M * C).submatrix id J).det =
      ∑ K : Fin d → ι', (∏ j, C (K j) (J j)) * (M.submatrix id K).det := by
  classical
  rw [← Matrix.det_transpose]
  have h : ((M * C).submatrix id J).transpose =
      fun j ↦ ∑ i : ι', C i (J j) • fun a ↦ M a i := by
    ext j a
    simp [Matrix.mul_apply, mul_comm]
  rw [h]
  change (Matrix.detRowAlternating (R := A) (n := Fin d)).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, ← Matrix.det_transpose (M.submatrix id K)]
  rfl

variable (φ : k →+* k') (C : Matrix ι' ι k') (d)

/-- The entries of `X' * C`. -/
noncomputable def substitutedMatrix : Matrix (Fin d) ι (MvPolynomial (Fin d × ι') k') :=
  genericMatrix k' ι' d * C.map MvPolynomial.C

/-- The substitution `X ↦ X' * C` on the ambient rings. -/
noncomputable def ambientSubstitution : Ambient k ι d →+* Ambient k' ι' d :=
  Polynomial.mapRingHom
    (eval₂Hom (MvPolynomial.C.comp φ) fun p ↦ substitutedMatrix d C p.1 p.2)

theorem ambientSubstitution_minor (J : Fin d → ι) :
    ambientSubstitution d φ C (minorInAmbient k ι d J) =
      Polynomial.monomial 1 ((substitutedMatrix d C).submatrix id J).det := by
  rw [ambientSubstitution, minorInAmbient, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
    RingHom.map_det]
  congr 2
  ext a b
  simp [genericMatrix]

theorem substituted_minor_mem (J : Fin d → ι) :
    ∃ p : MvPolynomial (Fin d → ι') k', p.IsHomogeneous 1 ∧
      pluckerMap k' ι' d p = ambientSubstitution d φ C (minorInAmbient k ι d J) := by
  classical
  refine ⟨∑ K : Fin d → ι', MvPolynomial.C (∏ j, C (K j) (J j)) * X K,
    IsHomogeneous.sum _ _ _ fun K _ ↦ (isHomogeneous_X k' K).C_mul _, ?_⟩
  rw [ambientSubstitution_minor, substitutedMatrix, det_mul_submatrix, map_sum, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [map_mul, pluckerMap, aeval_C, aeval_X, minorInAmbient,
    IsScalarTower.algebraMap_apply k' (MvPolynomial (Fin d × ι') k') (Ambient k' ι' d),
    Polynomial.algebraMap_eq, Polynomial.C_mul_monomial, MvPolynomial.algebraMap_eq]
  congr 2
  rw [map_prod]
  rfl

/-- The homogeneous polynomial of degree one in the coordinates giving a substituted minor. -/
noncomputable def substitutedCoordinate (J : Fin d → ι) : MvPolynomial (Fin d → ι') k' :=
  (substituted_minor_mem d φ C J).choose

theorem ambientSubstitution_pluckerMap (p : MvPolynomial (Fin d → ι) k) :
    ambientSubstitution d φ C (pluckerMap k ι d p) =
      pluckerMap k' ι' d (eval₂Hom (MvPolynomial.C.comp φ) (substitutedCoordinate d φ C) p) := by
  refine RingHom.congr_fun (f := (ambientSubstitution d φ C).comp (pluckerMap k ι d).toRingHom)
    (g := (pluckerMap k' ι' d).toRingHom.comp
      (eval₂Hom (MvPolynomial.C.comp φ) (substitutedCoordinate d φ C))) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun J ↦ ?_
  · simp [ambientSubstitution, pluckerMap, Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d × ι) k) (Ambient k ι d),
      IsScalarTower.algebraMap_apply k' (MvPolynomial (Fin d × ι') k') (Ambient k' ι' d)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      eval₂Hom_X']
    rw [show pluckerMap k ι d (X J) = minorInAmbient k ι d J from aeval_X _ J]
    exact (substituted_minor_mem d φ C J).choose_spec.2.symm

/-- The graded map of Plücker coordinate rings given by `φ` and `C`. -/
noncomputable def substitutionHom : grading k ι d →+*ᵍ grading k' ι' d where
  toRingHom := RingHom.codRestrict ((ambientSubstitution d φ C).comp
      (pluckerMap k ι d).range.val.toRingHom) (pluckerMap k' ι' d).range fun s ↦ by
    obtain ⟨p, hp⟩ := s.2
    refine ⟨_, (ambientSubstitution_pluckerMap d φ C p).symm.trans ?_⟩
    exact congrArg (ambientSubstitution d φ C) hp
  map_mem {m s} hs := by
    obtain ⟨p, hp, rfl⟩ := mem_grading.1 hs
    refine mem_grading.2
      ⟨eval₂Hom (MvPolynomial.C.comp φ) (substitutedCoordinate d φ C) p, ?_, ?_⟩
    · have h := hp.eval₂ (MvPolynomial.C.comp φ) (substitutedCoordinate d φ C)
        (fun c ↦ isHomogeneous_C _ _) fun J ↦ (substituted_minor_mem d φ C J).choose_spec.1
      simpa using h
    · exact Subtype.ext (ambientSubstitution_pluckerMap d φ C p).symm

theorem substitutionHom_coordinate (J : Fin d → ι) :
    (substitutionHom d φ C (coordinate J) : Ambient k' ι' d) =
      Polynomial.monomial 1 ((substitutedMatrix d C).submatrix id J).det := by
  change ambientSubstitution d φ C ((coordinate (k := k) J : CoordinateRing k ι d) : Ambient k ι d) = _
  rw [coe_coordinate, ambientSubstitution_minor]

/-- The substitution is `φ` on scalars. -/
theorem substitutionHom_algebraMap (c : k) :
    substitutionHom d φ C (algebraMap k (CoordinateRing k ι d) c) =
      algebraMap k' (CoordinateRing k' ι' d) (φ c) := by
  apply Subtype.ext
  change ambientSubstitution d φ C (algebraMap k (Ambient k ι d) c) = _
  simp [ambientSubstitution, Polynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d × ι) k) (Ambient k ι d),
    IsScalarTower.algebraMap_apply k' (MvPolynomial (Fin d × ι') k') (Ambient k' ι' d)]

omit [Fintype ι'] in
/-- The coordinates generate the irrelevant ideal. -/
theorem irrelevant_le_span_coordinate :
    (HomogeneousIdeal.irrelevant (grading k' ι' d)).toIdeal ≤
      Ideal.span (Set.range (coordinate (k := k') (ι := ι') (d := d))) := by
  refine (toIdeal_irrelevant_le _).2 fun m hm s hs ↦ ?_
  obtain ⟨p, hp, rfl⟩ := mem_grading.1 hs
  have hmem : p ∈ Ideal.span (Set.range (X (R := k') (σ := Fin d → ι'))) := by
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    have hne : e ≠ 0 := by
      intro h0
      subst h0
      have := hp (mem_support_iff.1 he)
      simp only [map_zero] at this
      omega
    obtain ⟨J, hJ⟩ := Finsupp.support_nonempty_iff.2 hne
    have hdvd : X J ∣ monomial e (p.coeff e) :=
      MvPolynomial.X_dvd_monomial.2 (Or.inr (Finsupp.mem_support_iff.1 hJ))
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨J, rfl⟩)
  have := Ideal.mem_map_of_mem (pluckerMap k' ι' d).rangeRestrict.toRingHom hmem
  rw [Ideal.map_span, ← Set.range_comp] at this
  exact this

/-- The substitution is admissible for functoriality of `Proj` when `C` has a right inverse. -/
theorem irrelevant_le_map_substitutionHom [Fintype ι] [DecidableEq ι']
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) :
    HomogeneousIdeal.irrelevant (grading k' ι' d) ≤
      (HomogeneousIdeal.irrelevant (grading k ι d)).map (substitutionHom d φ C) := by
  obtain ⟨D, hD⟩ := hC
  refine toIdeal_le_toIdeal_iff.1 ((irrelevant_le_span_coordinate d).trans (Ideal.span_le.2 ?_))
  rintro _ ⟨K, rfl⟩
  have key : coordinate (k := k') K = ∑ J : Fin d → ι,
      algebraMap k' _ (∏ j, D (J j) (K j)) * substitutionHom d φ C (coordinate J) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, coe_coordinate, minorInAmbient]
    simp only [MulMemClass.coe_mul, substitutionHom_coordinate]
    have h := det_mul_submatrix (substitutedMatrix d C) (D.map MvPolynomial.C) K
    rw [substitutedMatrix, Matrix.mul_assoc, ← Matrix.map_mul, hD,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply k' (MvPolynomial (Fin d × ι') k') (Ambient k' ι' d),
      Polynomial.algebraMap_eq, Polynomial.C_mul_monomial, MvPolynomial.algebraMap_eq]
    congr 2
    rw [map_prod]
    rfl
  rw [key]
  exact Ideal.sum_mem _ fun J _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
    (mem_irrelevant_of_mem _ one_pos (coordinate_mem_grading J)))

/-- The map of Grassmannians given by a map of rings `φ : k → k'` and a matrix `C` over `k'` with a
right inverse: on spans of rows it is `M ↦ M * C`, from subspaces of `k'^ι'` to subspaces of `k^ι`
after base change. -/
noncomputable def substitution [Fintype ι] [DecidableEq ι']
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) : scheme k' ι' d ⟶ scheme k ι d :=
  Proj.map (substitutionHom d φ C) (irrelevant_le_map_substitutionHom d φ C hC)

/-- A substitution lies over the map of base schemes. -/
theorem substitution_toBase [Fintype ι] [DecidableEq ι']
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) :
    substitution d φ C hC ≫ toBase k ι d =
      toBase k' ι' d ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [substitution, toBase, toBase, ← Category.assoc, Proj.map_toSpecZero, Category.assoc,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext c : 2
  apply Subtype.ext
  exact substitutionHom_algebraMap d φ C c

end Grassmannian
