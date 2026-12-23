import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Substitution

/-!
# Substitutions on the points of the Grassmannian

A substitution sends the point of a matrix `M` to the point of `M * C`, so substitutions compose as
matrices do, and the inverse image of a chart is where the corresponding minor of `M * C` is
invertible.

## Main results

* `Grassmannian.chartPoint_substitution`: the image of the point of a matrix.
* `Grassmannian.point_preimage_basicOpen`: where the point of a matrix lies in a basic open.
* `Grassmannian.substitution_comp`, `Grassmannian.substitution_one`: substitutions compose.
-/

open MvPolynomial HomogeneousLocalization CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} {k' : Type u} [CommRing k'] {ι' : Type u}
  [Fintype ι'] {d : ℕ} {R : Type u} [CommRing R] [Algebra k R] [Algebra k' R]

/-- The value at `M` of a substituted element is the value at `M * C`. -/
theorem eval_substitutionHom {φ : k →+* k'} (hφ : (algebraMap k' R).comp φ = algebraMap k R)
    (C : Matrix ι' ι k') (M : Matrix (Fin d) ι' R) (s : CoordinateRing k ι d) :
    eval (k := k') M (substitutionHom d φ C s) = eval (M * C.map (algebraMap k' R)) s := by
  obtain ⟨p, rfl⟩ := (pluckerMap k ι d).rangeRestrict_surjective s
  refine RingHom.congr_fun (f := (eval (k := k') M).toRingHom.comp
      ((substitutionHom d φ C).toRingHom.comp (pluckerMap k ι d).rangeRestrict.toRingHom))
    (g := (eval (k := k) (M * C.map (algebraMap k' R))).toRingHom.comp
      (pluckerMap k ι d).rangeRestrict.toRingHom) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun J ↦ ?_
  · change eval (k := k') M (substitutionHom d φ C ((pluckerMap k ι d).rangeRestrict
      (algebraMap k _ c))) = eval (k := k) _ ((pluckerMap k ι d).rangeRestrict (algebraMap k _ c))
    rw [AlgHom.commutes, substitutionHom_algebraMap, AlgHom.commutes, AlgHom.commutes, ← hφ]
    rfl
  · change eval (k := k') M (substitutionHom d φ C (coordinate J)) =
      eval (k := k) _ (coordinate J)
    rw [eval_coordinate]
    show Polynomial.aevalTower (aeval fun p ↦ M p.1 p.2) (1 : R)
      (substitutionHom d φ C (coordinate J) : Ambient k' ι' d) = _
    rw [substitutionHom_coordinate, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, one_pow, mul_one, AlgHom.map_det]
    congr 1
    ext a b
    simp [substitutedMatrix, genericMatrix, Matrix.mul_apply]

/-- A substitution sends the point of `M` to the point of `M * C`. -/
theorem point_substitution [Fintype ι] [DecidableEq ι'] {φ : k →+* k'}
    (hφ : (algebraMap k' R).comp φ = algebraMap k R) (C : Matrix ι' ι k')
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) (M : Matrix (Fin d) ι' R) {s : CoordinateRing k ι d}
    {m : ℕ} (hs : s ∈ grading k ι d m) (hm : 0 < m)
    (h : IsUnit (eval (k := k') M (substitutionHom d φ C s))) :
    point M (GradedFunLike.map_mem (substitutionHom d φ C) hs) hm h ≫ substitution d φ C hC =
      point (M * C.map (algebraMap k' R)) hs hm (by rwa [← eval_substitutionHom hφ C M s]) := by
  rw [point, point, substitution, Category.assoc, Proj.awayι_comp_map _ _ hm _ hs,
    ← Spec.map_comp_assoc]
  congr 2
  ext z
  obtain ⟨n, t, ht, rfl⟩ := Away.mk_surjective _ hs z
  show liftPoint M h (Away.map (substitutionHom d φ C) s (Away.mk _ hs n t ht)) =
    liftPoint (M * C.map (algebraMap k' R)) _ (Away.mk _ hs n t ht)
  rw [Away.map_mk, liftPoint_mk, liftPoint_mk, eval_substitutionHom hφ]
  congr 2
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [IsUnit.unit_spec]
  exact (congrArg (· * _) (eval_substitutionHom hφ C M s)).trans (IsUnit.mul_val_inv _)

/-- A substitution sends the point of `M` in one chart to the point of `M * C` in any chart. -/
theorem chartPoint_substitution [Fintype ι] [DecidableEq ι'] {φ : k →+* k'}
    (hφ : (algebraMap k' R).comp φ = algebraMap k R) (C : Matrix ι' ι k')
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) (M : Matrix (Fin d) ι' R) (J : Fin d → ι')
    (h : IsUnit (M.submatrix id J).det) (J' : Fin d → ι)
    (h' : IsUnit ((M * C.map (algebraMap k' R)).submatrix id J').det) :
    chartPoint M J h ≫ substitution d φ C hC =
      chartPoint (M * C.map (algebraMap k' R)) J' h' := by
  have h'' : IsUnit (eval (k := k') M (substitutionHom d φ C (coordinate J'))) := by
    rw [eval_substitutionHom hφ, eval_coordinate]; exact h'
  rw [chartPoint, point_eq_point M (coordinate_mem_grading J) one_pos (isUnit_eval_coordinate h)
    (GradedFunLike.map_mem (substitutionHom d φ C) (coordinate_mem_grading J')) one_pos h'',
    point_substitution hφ C hC M (coordinate_mem_grading J') one_pos h'']
  rfl

omit [Fintype ι'] [Algebra k' R] in
/-- The point of `M` lies in a basic open exactly where the element is invertible at `M`. -/
theorem point_preimage_basicOpen (M : Matrix (Fin d) ι R) {f g : CoordinateRing k ι d} {m e : ℕ}
    (hf : f ∈ grading k ι d m) (hm : 0 < m) (h : IsUnit (eval M f))
    (hg : g ∈ grading k ι d e) (he : 0 < e) :
    point M hf hm h ⁻¹ᵁ Proj.basicOpen (grading k ι d) g =
      PrimeSpectrum.basicOpen (eval M g) := by
  rw [point, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ hf hm hg he]
  refine (PrimeSpectrum.comap_basicOpen (liftPoint M h).toRingHom _).trans ?_
  simp only [Away.isLocalizationElem, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, liftPoint_mk,
    map_pow, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_pow _ m hm]
  rw [inf_eq_left]
  rintro x -
  exact fun hx ↦ x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx ((Units.isUnit _).pow e))

section Comp

variable {k'' : Type u} [CommRing k''] {ι'' : Type u} [Fintype ι''] [DecidableEq ι'']

omit [Algebra k R] [Algebra k' R] [DecidableEq ι''] in
/-- Substitutions compose as matrices do. -/
theorem substitutionHom_comp_apply (φ : k →+* k') (C : Matrix ι' ι k') (ψ : k' →+* k'')
    (D : Matrix ι'' ι' k'') (s : CoordinateRing k ι d) :
    substitutionHom d ψ D (substitutionHom d φ C s) =
      substitutionHom d (ψ.comp φ) (D * C.map ψ) s := by
  obtain ⟨p, rfl⟩ := (pluckerMap k ι d).rangeRestrict_surjective s
  refine RingHom.congr_fun (f := (substitutionHom d ψ D).toRingHom.comp
      ((substitutionHom d φ C).toRingHom.comp (pluckerMap k ι d).rangeRestrict.toRingHom))
    (g := (substitutionHom d (ψ.comp φ) (D * C.map ψ)).toRingHom.comp
      (pluckerMap k ι d).rangeRestrict.toRingHom) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun J ↦ ?_
  · change substitutionHom d ψ D (substitutionHom d φ C ((pluckerMap k ι d).rangeRestrict
      (algebraMap k _ c))) = substitutionHom d _ _ ((pluckerMap k ι d).rangeRestrict
        (algebraMap k _ c))
    rw [AlgHom.commutes, substitutionHom_algebraMap, substitutionHom_algebraMap,
      substitutionHom_algebraMap]
    rfl
  · apply Subtype.ext
    change ambientSubstitution d ψ D (substitutionHom d φ C (coordinate J) : Ambient k' ι' d) =
      (substitutionHom d (ψ.comp φ) (D * C.map ψ) (coordinate J) : Ambient k'' ι'' d)
    rw [substitutionHom_coordinate, substitutionHom_coordinate, ambientSubstitution,
      Polynomial.coe_mapRingHom, Polynomial.map_monomial, RingHom.map_det]
    congr 2
    rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    congr 1
    simp only [substitutedMatrix]
    refine (Matrix.map_mul (L := genericMatrix k' ι' d)).trans ?_
    refine Eq.trans ?_ (congrArg (genericMatrix k'' ι'' d * ·) Matrix.map_mul).symm
    rw [← Matrix.mul_assoc]
    congr 1
    · ext a b
      simp [genericMatrix]
    · ext a b
      simp

omit [Algebra k R] [Algebra k' R] in
/-- Substitutions compose as matrices do. -/
theorem substitution_comp [Fintype ι] [DecidableEq ι'] (φ : k →+* k') (C : Matrix ι' ι k')
    (hC : ∃ E : Matrix ι ι' k', C * E = 1) (ψ : k' →+* k'') (D : Matrix ι'' ι' k'')
    (hD : ∃ E : Matrix ι' ι'' k'', D * E = 1)
    (h : ∃ E : Matrix ι ι'' k'', D * C.map ψ * E = 1) :
    substitution d ψ D hD ≫ substitution d φ C hC = substitution d (ψ.comp φ) (D * C.map ψ) h := by
  rw [substitution, substitution, substitution, ← Proj.map_comp]
  congr 1
  exact GradedRingHom.ext fun s ↦ substitutionHom_comp_apply φ C ψ D s

omit [Algebra k R] [Algebra k' R] [Fintype ι''] [DecidableEq ι''] in
theorem substitutionHom_one_apply [DecidableEq ι'] (s : CoordinateRing k' ι' d) :
    substitutionHom d (RingHom.id k') (1 : Matrix ι' ι' k') s = s := by
  obtain ⟨p, rfl⟩ := (pluckerMap k' ι' d).rangeRestrict_surjective s
  refine RingHom.congr_fun (f := (substitutionHom d (RingHom.id k') (1 : Matrix ι' ι' k')).toRingHom
      |>.comp (pluckerMap k' ι' d).rangeRestrict.toRingHom)
    (g := (pluckerMap k' ι' d).rangeRestrict.toRingHom) ?_ p
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun J ↦ ?_
  · change substitutionHom d _ _ ((pluckerMap k' ι' d).rangeRestrict (algebraMap k' _ c)) =
      (pluckerMap k' ι' d).rangeRestrict (algebraMap k' _ c)
    rw [AlgHom.commutes, substitutionHom_algebraMap]
    rfl
  · apply Subtype.ext
    change (substitutionHom d (RingHom.id k') (1 : Matrix ι' ι' k') (coordinate J) :
      Ambient k' ι' d) = (coordinate (k := k') J : Ambient k' ι' d)
    rw [substitutionHom_coordinate, coe_coordinate, minorInAmbient, substitutedMatrix,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

omit [Algebra k R] [Algebra k' R] [Fintype ι''] [DecidableEq ι''] in
/-- The substitution by the identity matrix is the identity. -/
theorem substitution_one [DecidableEq ι'] (h : ∃ E : Matrix ι' ι' k', 1 * E = 1) :
    substitution d (RingHom.id k') (1 : Matrix ι' ι' k') h = 𝟙 _ := by
  rw [substitution, ← Proj.map_id (𝒜 := grading k' ι' d)]
  congr 1
  exact GradedRingHom.ext substitutionHom_one_apply

end Comp

end Grassmannian
