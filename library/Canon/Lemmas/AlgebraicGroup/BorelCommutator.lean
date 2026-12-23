/-
Commutators in the group of invertible upper triangular matrices of rank two.
-/
import Canon.Lemmas.AlgebraicGroup.Borel
import Canon.Lemmas.AlgebraicGroup.ClosedSubgroup
import Canon.Lemmas.AlgebraicGroup.Trivial
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Commutators in the group `B` of upper triangular matrices

The commutators of the group functor `B` of invertible upper triangular `2 × 2` matrices are the
matrices `(1 x; 0 1)`, the image of the additive group.

* `AlgebraicGroup.Borel.commutator_mem_range_shear`: every commutator of upper triangular
  matrices is a matrix `(1 x; 0 1)`.
* `AlgebraicGroup.Borel.diag_mul_shear_mul_inv_mul_inv`: the commutator of `(u 0; 0 1)` and
  `(1 c; 0 1)` is `(1 (u - 1) c; 0 1)`.
* `AlgebraicGroup.Ga.isSmooth_functor`, `AlgebraicGroup.Borel.isSmooth_functor`: the additive
  group and `B` are smooth.
* `AlgebraicGroup.Borel.isClosedEmbedding_shearHom`: the additive group is a closed subgroup of
  `B`.
* `AlgebraicGroup.Borel.range_shearHom_le`: a closed subgroup of `B` that contains all
  commutators contains the additive group.
* `AlgebraicGroup.Borel.exists_commutator_ne_one`: over the field of rational functions, `B`
  has a commutator other than the identity.
* `AlgebraicGroup.Borel.series`, `seriesHom`: the groups `B, 𝔾_a, 1, 1, …` with their morphisms
  to `B`; `centralSeries`, `centralSeriesHom`: the groups `B, 𝔾_a, 𝔾_a, …`.
-/

open CategoryTheory AlgebraicGeometry.AffineGroupScheme
open AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme

noncomputable section

namespace AlgebraicGroup.Borel

section Group

variable (R : Type) [CommRing R]

/-- The diagonal matrix `(u 0; 0 1)` of a unit `u`, as an invertible upper triangular matrix. -/
def diag (u : Rˣ) : upperTriangular R :=
  ⟨⟨!![(u : R), 0; 0, 1], !![((u⁻¹ : Rˣ) : R), 0; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩, by simp [mem_upperTriangular]⟩

variable {R}

/-- Every commutator of invertible upper triangular matrices is a matrix `(1 x; 0 1)`: the
diagonal takes values in a commutative monoid. -/
theorem commutator_mem_range_shear (g h : upperTriangular R) :
    g * h * g⁻¹ * h⁻¹ ∈ (shear R).range := by
  rw [range_shear]
  change diagHom R (g * h * g⁻¹ * h⁻¹) = 1
  rw [map_mul, map_mul, map_mul, mul_right_comm (diagHom R g), ← map_mul, mul_inv_cancel, map_one,
    one_mul, ← map_mul, mul_inv_cancel, map_one]

/-- The commutator of the diagonal matrix `(u 0; 0 1)` and the matrix `(1 c; 0 1)` is the matrix
`(1 (u - 1) c; 0 1)`. -/
theorem diag_mul_shear_mul_inv_mul_inv (u : Rˣ) (c : R) :
    diag R u * shear R (Multiplicative.ofAdd c) * (diag R u)⁻¹ *
        (shear R (Multiplicative.ofAdd c))⁻¹ =
      shear R (Multiplicative.ofAdd (((u : R) - 1) * c)) := by
  rw [← map_inv, ← ofAdd_neg]
  apply Subtype.ext
  apply Units.ext
  change !![(u : R), 0; 0, 1] * !![1, c; 0, 1] * !![((u⁻¹ : Rˣ) : R), 0; 0, 1] * !![1, -c; 0, 1] =
    !![1, ((u : R) - 1) * c; 0, 1]
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu]; ring

/-- In the field of rational functions, `1 + T` is not zero. -/
theorem one_add_X_ne_zero (K : Type) [Field K] : (1 + RatFunc.X : RatFunc K) ≠ 0 := by
  intro h0
  have h1 : algebraMap (Polynomial K) (RatFunc K) (1 + Polynomial.X) = 0 := by
    rw [map_add, map_one, RatFunc.algebraMap_X]
    exact h0
  have h2 : (1 + Polynomial.X : Polynomial K) = 0 :=
    (map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp h1
  have h3 := congrArg (fun p : Polynomial K => p.coeff 1) h2
  simp [Polynomial.coeff_one] at h3

/-- Over the field of rational functions the commutator of `(1 + T 0; 0 1)` and `(1 1; 0 1)` is
the matrix `(1 T; 0 1)`. -/
theorem diag_mul_shear_mul_inv_mul_inv_ratFunc (K : Type) [Field K] :
    diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)) *
        shear (RatFunc K) (Multiplicative.ofAdd 1) *
        (diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)))⁻¹ *
        (shear (RatFunc K) (Multiplicative.ofAdd 1))⁻¹ =
      shear (RatFunc K) (Multiplicative.ofAdd RatFunc.X) := by
  rw [diag_mul_shear_mul_inv_mul_inv, Units.val_mk0, add_sub_cancel_left, mul_one]

/-- Over the field of rational functions the matrix `(1 T; 0 1)` is not the identity. -/
theorem shear_X_ne_one (K : Type) [Field K] :
    shear (RatFunc K) (Multiplicative.ofAdd RatFunc.X) ≠ 1 := by
  intro h
  have h' := congrArg (fun g : upperTriangular (RatFunc K) =>
    (g.1 : Matrix (Fin 2) (Fin 2) (RatFunc K)) 0 1) h
  simp [shear] at h'
  exact RatFunc.X_ne_zero h'

/-- Over the field of rational functions the diagonal matrix `(1 + T 0; 0 1)` is not a matrix
`(1 x; 0 1)`. -/
theorem diag_notMem_range_shear (K : Type) [Field K] :
    diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)) ∉ (shear (RatFunc K)).range := by
  rintro ⟨x, hx⟩
  have h' := congrArg (fun g : upperTriangular (RatFunc K) =>
    (g.1 : Matrix (Fin 2) (Fin 2) (RatFunc K)) 0 0) hx
  simp [shear, diag] at h'
  exact RatFunc.X_ne_zero h'

end Group

section Functor

variable (K : Type) [Field K]

/-- The additive group is smooth: its coordinate ring `K[T]` is finitely generated and
geometrically reduced. -/
theorem _root_.AlgebraicGroup.Ga.isSmooth_functor : IsSmooth (Ga.functor K) := by
  let e := CommAlgCat.algEquivOfIso (Ga.corep K).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (Polynomial K))) e, ?_⟩
  have := Ga.isGeometricallyReduced_polynomial K
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The group `B` of invertible upper triangular `2 × 2` matrices is smooth. -/
theorem isSmooth_functor : IsSmooth (functor K) :=
  ⟨finiteType_coreprX K, isGeometricallyReduced_coreprX K⟩

/-- Over the field of rational functions the group `B` has two points that do not commute. -/
theorem exists_commutator_ne_one :
    ∃ g h : (functor K).obj (CommAlgCat.of K (RatFunc K)), g * h * g⁻¹ * h⁻¹ ≠ 1 :=
  ⟨diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)),
    shear (RatFunc K) (Multiplicative.ofAdd 1), fun h =>
      shear_X_ne_one K ((diag_mul_shear_mul_inv_mul_inv_ratFunc K).symm.trans h)⟩

/-- Over the base field the additive group has a point other than the identity. -/
theorem _root_.AlgebraicGroup.Ga.exists_ne_one :
    ∃ x : (Ga.functor K).obj (CommAlgCat.of K K), x ≠ 1 :=
  ⟨(Multiplicative.ofAdd (1 : K) : Multiplicative K), fun h =>
    one_ne_zero (Multiplicative.ofAdd.injective (h : Multiplicative.ofAdd (1 : K) = 1))⟩

/-- The additive group is a closed subgroup of `B`: the map of coordinate rings of
`x ↦ (1 x; 0 1)` sends the entry `b` to the variable `T`, so it is surjective. -/
theorem isClosedEmbedding_shearHom : IsClosedEmbedding (shearHom K) := by
  refine (isClosedEmbedding_iff_surjective (shearHom K) (Ga.corep K) (corep K)).mpr ?_
  have h : (corep K).homEquiv.symm (((shearHom K).app _).hom ((Ga.corep K).homEquiv (𝟙 _))) =
      CommAlgCat.ofHom (shearComap K) := by
    change CommAlgCat.ofHom ((points K (Polynomial K)).symm
      (shear (Polynomial K) (Multiplicative.ofAdd Polynomial.X))) = _
    rw [points_symm_shear]
    congr 1
    ext x
    simp
  rw [h]
  intro p
  refine ⟨Polynomial.aeval (entry K 1) p, ?_⟩
  change shearComap K (Polynomial.aeval (entry K 1) p) = p
  rw [← Polynomial.aeval_algHom_apply, (shearComap_entry K).2.1, Polynomial.aeval_X_left_apply]

/-- A closed subgroup of `B` that contains the commutators of all points of `B` contains the
matrices `(1 x; 0 1)`. Over the field of rational functions the matrix `(1 T; 0 1)` is the
commutator of `(1 + T 0; 0 1)` and `(1 1; 0 1)`; it has entries in the polynomial ring, which
embeds in the rational functions, and every matrix `(1 x; 0 1)` is a specialisation of it. -/
theorem range_shearHom_le {D : CommAlgCat.{0} K ⥤ GrpCat.{0}}
    [(D ⋙ forget GrpCat).IsCorepresentable] (ι : D ⟶ functor K) (hι : IsClosedEmbedding ι)
    (hc : ∀ (R : CommAlgCat.{0} K) (g h : (functor K).obj R),
      g * h * g⁻¹ * h⁻¹ ∈ (ι.app R).hom.range) (R : CommAlgCat.{0} K) :
    ((shearHom K).app R).hom.range ≤ (ι.app R).hom.range := by
  have huniv : shear (Polynomial K) (Multiplicative.ofAdd Polynomial.X) ∈
      (ι.app (CommAlgCat.of K (Polynomial K))).hom.range := by
    obtain ⟨d, hd⟩ := hc (CommAlgCat.of K (RatFunc K))
      (diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)))
      (shear (RatFunc K) (Multiplicative.ofAdd 1))
    have e : mapHom (algebraMap (Polynomial K) (RatFunc K))
        (shear (Polynomial K) (Multiplicative.ofAdd Polynomial.X)) =
        diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)) *
          shear (RatFunc K) (Multiplicative.ofAdd 1) *
          (diag (RatFunc K) (Units.mk0 _ (one_add_X_ne_zero K)))⁻¹ *
          (shear (RatFunc K) (Multiplicative.ofAdd 1))⁻¹ := by
      rw [diag_mul_shear_mul_inv_mul_inv_ratFunc, mapHom_shear, RatFunc.algebraMap_X]
    exact hι.exists_app_eq
      (CommAlgCat.ofHom ((Algebra.ofId (Polynomial K) (RatFunc K)).restrictScalars K))
      (RatFunc.algebraMap_injective K) (shear (Polynomial K) (Multiplicative.ofAdd Polynomial.X))
      d (hd.trans e.symm)
  rintro _ ⟨x, rfl⟩
  have h := map_mem_range (ι := ι) (CommAlgCat.ofHom
    (Polynomial.aeval (R := K) (Multiplicative.toAdd (show Multiplicative R from x)))) huniv
  have e : mapHom (Polynomial.aeval (R := K)
        (Multiplicative.toAdd (show Multiplicative R from x))).toRingHom
      (shear (Polynomial K) (Multiplicative.ofAdd Polynomial.X)) = shear R x := by
    rw [mapHom_shear]
    change shear R (Multiplicative.ofAdd (Polynomial.aeval _ Polynomial.X)) = _
    rw [Polynomial.aeval_X]
    rfl
  exact e ▸ h

/-- Over the base field the additive group has a point `(1 1; 0 1)` of `B` other than the
identity. -/
theorem range_shearHom_ne_bot : ((shearHom K).app (CommAlgCat.of K K)).hom.range ≠ ⊥ := by
  intro h
  have hmem : shear K (Multiplicative.ofAdd 1) ∈ (shear K).range := ⟨_, rfl⟩
  have h1 : (shear K).range = ⊥ := h
  rw [h1, Subgroup.mem_bot] at hmem
  have h' := congrArg (fun g : upperTriangular K => (g.1 : Matrix (Fin 2) (Fin 2) K) 0 1) hmem
  simp [shear] at h'

/-- The groups `B, 𝔾_a, 1, 1, …`: the terms of the derived series of `B`. -/
def series : ℕ → CommAlgCat.{0} K ⥤ GrpCat.{0}
  | 0 => functor K
  | 1 => Ga.functor K
  | _ + 2 => trivialGroup K

/-- Each of the groups `B, 𝔾_a, 1, 1, …` is corepresentable as a functor to sets. -/
instance : ∀ n, (series K n ⋙ forget GrpCat).IsCorepresentable
  | 0 => inferInstanceAs (functor K ⋙ forget GrpCat).IsCorepresentable
  | 1 => inferInstanceAs (Ga.functor K ⋙ forget GrpCat).IsCorepresentable
  | _ + 2 => inferInstanceAs (trivialGroup K ⋙ forget GrpCat).IsCorepresentable

/-- The morphisms of `B, 𝔾_a, 1, 1, …` to `B`: the identity, the morphism `x ↦ (1 x; 0 1)`, and
then the unit morphism. -/
def seriesHom : ∀ n, series K n ⟶ functor K
  | 0 => 𝟙 (functor K)
  | 1 => shearHom K
  | _ + 2 => unitHom K (functor K)

/-- The groups `B, 𝔾_a, 𝔾_a, …`: the terms of the lower central series of `B`. -/
def centralSeries : ℕ → CommAlgCat.{0} K ⥤ GrpCat.{0}
  | 0 => functor K
  | _ + 1 => Ga.functor K

/-- Each of the groups `B, 𝔾_a, 𝔾_a, …` is corepresentable as a functor to sets. -/
instance : ∀ n, (centralSeries K n ⋙ forget GrpCat).IsCorepresentable
  | 0 => inferInstanceAs (functor K ⋙ forget GrpCat).IsCorepresentable
  | _ + 1 => inferInstanceAs (Ga.functor K ⋙ forget GrpCat).IsCorepresentable

/-- The morphisms of `B, 𝔾_a, 𝔾_a, …` to `B`: the identity, and then the morphism
`x ↦ (1 x; 0 1)`. -/
def centralSeriesHom : ∀ n, centralSeries K n ⟶ functor K
  | 0 => 𝟙 (functor K)
  | _ + 1 => shearHom K

end Functor

end AlgebraicGroup.Borel
