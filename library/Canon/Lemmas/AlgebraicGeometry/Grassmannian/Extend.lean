/-
Adding coordinate lines to the subspaces of a Grassmannian.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Substitution
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.GroupTheory.Perm.Sign

/-!
# Adding coordinate lines

A subspace `W` of `k^ι` of dimension `d` gives the subspace `W ⊕ k^b` of `k^(ι ⊕ Fin b)` of
dimension `d + b`; on matrices, the block matrix with blocks `M` and the identity.  Its minors are
the minors of `M` up to sign or zero, so this is a map of Plücker coordinate rings and of
Grassmannians.
-/

open MvPolynomial HomogeneousIdeal CategoryTheory AlgebraicGeometry

universe u

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- A maximal minor of the block matrix of `M` and an identity is an integral combination of
maximal minors of `M`. -/
theorem det_fromBlocks_one_submatrix [Fintype ι] {b : ℕ}
    (J : Fin d ⊕ Fin b → ι ⊕ Fin b) :
    ∃ c : (Fin d → ι) → ℤ, ∀ {A : Type u} [CommRing A] (M : Matrix (Fin d) ι A),
      ((Matrix.fromBlocks M 0 0 (1 : Matrix (Fin b) (Fin b) A)).submatrix id J).det =
        ∑ K : Fin d → ι, (c K : A) * (M.submatrix id K).det := by
  classical
  by_cases hy : ∀ y : Fin b, ∃ j, J j = Sum.inr y
  swap
  · obtain ⟨y, hy⟩ := not_forall.1 hy
    refine ⟨0, fun {A} _ M ↦ ?_⟩
    rw [Matrix.det_eq_zero_of_row_eq_zero (Sum.inr y) fun j ↦ ?_]
    · simp
    rcases hj : J j with i | y'
    · simp [hj]
    · have : y ≠ y' := fun h ↦ hy ⟨j, h ▸ hj⟩
      simp [hj, Matrix.one_apply_ne this]
  by_cases hJ : Function.Injective J
  swap
  · obtain ⟨a, a', he, hne⟩ : ∃ a a', J a = J a' ∧ a ≠ a' := Function.not_injective_iff.1 hJ
    refine ⟨0, fun {A} _ M ↦ ?_⟩
    rw [Matrix.det_zero_of_column_eq hne fun i ↦ by simp [he]]
    simp
  choose g hg using hy
  have hgi : Function.Injective g := fun y y' h ↦ by
    have := hg y
    rw [h, hg y'] at this
    exact (Sum.inr_injective this).symm
  have hcard : Fintype.card {j // j ∉ Set.range g} = d := by
    have h : Fintype.card {j // j ∉ Set.range g} =
        Fintype.card (Fin d ⊕ Fin b) - Fintype.card {j // j ∈ Set.range g} :=
      Fintype.card_subtype_compl _
    rw [h, show Fintype.card {j // j ∈ Set.range g} = b from
      (Set.card_range_of_injective hgi).trans (Fintype.card_fin b)]
    simp
  let e : Fin d ≃ {j // j ∉ Set.range g} := (Fintype.equivFinOfCardEq hcard).symm
  have hleft : ∀ a, (J (e a).1).isLeft := fun a ↦ by
    rcases hj : J (e a).1 with i | y
    · rfl
    · exact absurd ⟨y, hJ ((hg y).trans hj.symm)⟩ (e a).2
  let K : Fin d → ι := fun a ↦ (J (e a).1).getLeft (hleft a)
  have hσ : Function.Bijective (Sum.elim (fun a ↦ (e a).1) g) := by
    refine Finite.injective_iff_bijective.1 (Function.Injective.sumElim
      (Subtype.val_injective.comp e.injective) hgi fun a y h ↦ (e a).2 ⟨y, h.symm⟩)
  let σ : Equiv.Perm (Fin d ⊕ Fin b) := Equiv.ofBijective _ hσ
  refine ⟨Pi.single K ((Equiv.Perm.sign σ : ℤˣ) : ℤ), fun {A} _ M ↦ ?_⟩
  have hblock : ((Matrix.fromBlocks M 0 0 (1 : Matrix (Fin b) (Fin b) A)).submatrix id J).submatrix
      id σ = Matrix.fromBlocks (M.submatrix id K) 0 0 1 := by
    ext i j
    rcases j with a | y
    · have hJa : J (σ (Sum.inl a)) = Sum.inl (K a) := (Sum.inl_getLeft _ (hleft a)).symm
      rcases i with i | i <;> simp [hJa]
    · have hJy : J (σ (Sum.inr y)) = Sum.inr y := hg y
      rcases i with i | i <;> simp [hJy]
  have hdet := congrArg Matrix.det hblock
  rw [Matrix.det_permute', Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hdet
  rw [Finset.sum_eq_single K (fun K' _ hK' ↦ by simp [Pi.single_eq_of_ne hK'])
    (fun h ↦ absurd (Finset.mem_univ K) h), Pi.single_eq_same, ← hdet, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self]
  simp

variable (k ι d) (b : ℕ)

/-- The block matrix of the generic matrix and an identity. -/
noncomputable def extendedMatrix :
    Matrix (Fin (d + b)) (ι ⊕ Fin b) (MvPolynomial (Fin d × ι) k) :=
  (Matrix.fromBlocks (genericMatrix k ι d) 0 0 1).submatrix finSumFinEquiv.symm id

/-- The map of ambient rings sending the generic matrix to the block matrix. -/
noncomputable def ambientExtend : Ambient k (ι ⊕ Fin b) (d + b) →ₐ[k] Ambient k ι d :=
  Polynomial.mapAlgHom (aeval fun p ↦ extendedMatrix k ι d b p.1 p.2)

theorem extended_minor_mem [Fintype ι] (J : Fin (d + b) → ι ⊕ Fin b) :
    ∃ p : MvPolynomial (Fin d → ι) k, p.IsHomogeneous 1 ∧
      pluckerMap k ι d p = ambientExtend k ι d b (minorInAmbient k (ι ⊕ Fin b) (d + b) J) := by
  classical
  obtain ⟨c, hc⟩ := det_fromBlocks_one_submatrix (d := d) (J ∘ finSumFinEquiv)
  refine ⟨∑ K : Fin d → ι, MvPolynomial.C (c K : k) * X K,
    IsHomogeneous.sum _ _ _ fun K _ ↦ (isHomogeneous_X k K).C_mul _, ?_⟩
  have hlhs : ambientExtend k ι d b (minorInAmbient k (ι ⊕ Fin b) (d + b) J) =
      Polynomial.monomial 1
        ((Matrix.fromBlocks (genericMatrix k ι d) 0 0 1).submatrix id (J ∘ finSumFinEquiv)).det := by
    rw [ambientExtend, minorInAmbient, Polynomial.coe_mapAlgHom, Polynomial.map_monomial,
      RingHom.map_det, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    congr 2
    ext x y
    simp [extendedMatrix, genericMatrix]
  rw [hlhs, hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [map_mul, pluckerMap, aeval_C, aeval_X, minorInAmbient,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d × ι) k) (Ambient k ι d),
    Polynomial.algebraMap_eq, Polynomial.C_mul_monomial, MvPolynomial.algebraMap_eq, map_intCast]

variable [Fintype ι]

/-- The value of the extension on a coordinate, as a linear form in the coordinates. -/
noncomputable def extendedCoordinate (J : Fin (d + b) → ι ⊕ Fin b) : MvPolynomial (Fin d → ι) k :=
  (extended_minor_mem k ι d b J).choose

theorem ambientExtend_pluckerMap (p : MvPolynomial (Fin (d + b) → ι ⊕ Fin b) k) :
    ambientExtend k ι d b (pluckerMap k (ι ⊕ Fin b) (d + b) p) =
      pluckerMap k ι d (aeval (extendedCoordinate k ι d b) p) := by
  refine AlgHom.congr_fun (φ₁ := (ambientExtend k ι d b).comp (pluckerMap k (ι ⊕ Fin b) (d + b)))
    (φ₂ := (pluckerMap k ι d).comp (aeval (extendedCoordinate k ι d b)))
    (MvPolynomial.algHom_ext fun J ↦ ?_) p
  simp only [AlgHom.comp_apply, aeval_X]
  rw [show pluckerMap k (ι ⊕ Fin b) (d + b) (X J) = minorInAmbient k _ _ J from aeval_X _ J]
  exact (extended_minor_mem k ι d b J).choose_spec.2.symm

/-- The graded map of Plücker coordinate rings adding `b` coordinate lines. -/
noncomputable def extendHom : grading k (ι ⊕ Fin b) (d + b) →+*ᵍ grading k ι d where
  toRingHom := (((ambientExtend k ι d b).comp (pluckerMap k (ι ⊕ Fin b) (d + b)).range.val).codRestrict
    (pluckerMap k ι d).range fun s ↦ by
      obtain ⟨p, hp⟩ := s.2
      refine ⟨_, (ambientExtend_pluckerMap k ι d b p).symm.trans ?_⟩
      exact congrArg (ambientExtend k ι d b) hp).toRingHom
  map_mem {m s} hs := by
    obtain ⟨p, hp, rfl⟩ := mem_grading.1 hs
    refine mem_grading.2 ⟨aeval (extendedCoordinate k ι d b) p, ?_, ?_⟩
    · have h := hp.aeval (extendedCoordinate k ι d b)
        fun J ↦ (extended_minor_mem k ι d b J).choose_spec.1
      simpa using h
    · exact Subtype.ext (ambientExtend_pluckerMap k ι d b p).symm

omit [Fintype ι] in
theorem extendHom_coordinate [Fintype ι] (J : Fin (d + b) → ι ⊕ Fin b) :
    (extendHom k ι d b (coordinate J) : Ambient k ι d) =
      Polynomial.monomial 1 ((extendedMatrix k ι d b).submatrix id J).det := by
  change ambientExtend k ι d b
    ((coordinate (k := k) J : CoordinateRing k (ι ⊕ Fin b) (d + b)) : Ambient k _ _) = _
  rw [coe_coordinate, ambientExtend, minorInAmbient, Polynomial.coe_mapAlgHom,
    Polynomial.map_monomial, RingHom.map_det]
  congr 2
  ext x y
  simp [genericMatrix]

theorem irrelevant_le_map_extendHom :
    HomogeneousIdeal.irrelevant (grading k ι d) ≤
      (HomogeneousIdeal.irrelevant (grading k (ι ⊕ Fin b) (d + b))).map (extendHom k ι d b) := by
  classical
  refine toIdeal_le_toIdeal_iff.1 ((irrelevant_le_span_coordinate d).trans (Ideal.span_le.2 ?_))
  rintro _ ⟨K, rfl⟩
  have key : coordinate (k := k) K =
      extendHom k ι d b (coordinate (Sum.map K id ∘ finSumFinEquiv.symm)) := by
    apply Subtype.ext
    rw [extendHom_coordinate, coe_coordinate, minorInAmbient]
    congr 1
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv
      ((extendedMatrix k ι d b).submatrix id _)]
    have h : ((extendedMatrix k ι d b).submatrix id (Sum.map K id ∘ finSumFinEquiv.symm)).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks ((genericMatrix k ι d).submatrix id K) 0 0 1 := by
      ext x y
      rcases x with x | x <;> rcases y with y | y <;> simp [extendedMatrix]
    rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [key]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ one_pos (coordinate_mem_grading _))

/-- The map of Grassmannians adding `b` coordinate lines: on spans of rows, `M` goes to the block
matrix of `M` and the identity. -/
noncomputable def extend : scheme k ι d ⟶ scheme k (ι ⊕ Fin b) (d + b) :=
  Proj.map (extendHom k ι d b) (irrelevant_le_map_extendHom k ι d b)

/-- The extension lies over the base. -/
theorem extend_toBase : extend k ι d b ≫ toBase k (ι ⊕ Fin b) (d + b) = toBase k ι d := by
  rw [extend, toBase, toBase, ← Category.assoc, Proj.map_toSpecZero, Category.assoc,
    ← Spec.map_comp]
  congr 2
  ext c : 2
  apply Subtype.ext
  apply Subtype.ext
  change ambientExtend k ι d b (algebraMap k (Ambient k (ι ⊕ Fin b) (d + b)) c) = _
  rw [AlgHom.commutes]
  rfl

end Grassmannian
