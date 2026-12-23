import Canon.ClassicalLanglands.GrassmannianScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Substitution
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.FurtherNotions.Grassmannian.RationalImage
import Canon.Lemmas.SatakeTheory.GrassmannianNotions.Dimension
import Canon.Lemmas.SatakeTheory.GrassmannianNotions.Quadric
import Canon.Lemmas.SatakeTheory.GrassmannianNotions.Subspaces
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs

/-!
# Tests of the Grassmannian scheme

Its points over a field `K` are the `d`-dimensional subspaces of `K^ι`, a frame giving the span of
its rows. It is smooth of relative dimension `d (n - d)` for `n` coordinates, has this dimension over
a field and is empty when `d` exceeds `n`. For planes in a space of dimension four its homogeneous
coordinate ring has six generators and one relation, the Plücker quadric. The Plücker charts cover
it and their points are the matrices with an identity block; the point of a frame lies on the charts
of its non-zero minors, separates different lines and moves under substitutions as the frames do.
-/

namespace AlgebraicGeometry.GrassmannianSchemeSanity

open CategoryTheory Grassmannian HomogeneousIdeal TopologicalSpace

universe u

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- The points of a chart with values in `A` are the `d × ι` matrices whose columns `J` form the
identity: the chart is an affine space of dimension `d (n - d)` for `n` coordinates. -/
noncomputable def chartPointsEquiv (J : Fin d → ι) (A : Type u) [CommRing A] [Algebra k A] :
    (HomogeneousLocalization.Away (Grassmannian.grading k ι d) (coordinate J) →ₐ[k] A) ≃
      {M : Matrix (Fin d) ι A // M.submatrix id J = 1} where
  toFun θ := ⟨(chartMatrix J).map θ, by
    rw [Matrix.submatrix_map, chartMatrix_submatrix, Matrix.map_one _ (map_zero θ) (map_one θ)]⟩
  invFun M := liftPoint M.1 (isUnit_eval_coordinate (by rw [M.2, Matrix.det_one]; exact isUnit_one))
  left_inv θ := liftPoint_map_chartMatrix θ
  right_inv M := Subtype.ext (by
    dsimp only
    rw [map_liftPoint_chartMatrix M.1 (by rw [M.2, Matrix.det_one]; exact isUnit_one), M.2,
      inv_one, Matrix.one_mul])

variable (k ι d) in
/-- The points over a field `K` above `k` are the subspaces of `K^ι` of dimension `d`: the point of a
frame is the span of its rows. -/
theorem exists_points_equiv_subspaces [Fintype ι] (K : Type u) [Field K] [Algebra k K] :
    ∃ e : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ grassmannianScheme k ι d) ≃
        {W : Submodule K (ι → K) // Module.finrank K W = d},
      ∀ (M : Matrix (Fin d) ι K) (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det),
        (e (Over.homMk (Grassmannian.chartPoint M J h) (Grassmannian.point_toBase M _ _ _))).1 =
          Submodule.span K (Set.range M.row) :=
  SatakeTheory.exists_equiv_subspaces k ι d K

variable (k ι d) in
/-- The Grassmannian is smooth of relative dimension `d (n - d)` over every ring. -/
theorem smoothOfRelativeDimension_hom [Fintype ι] :
    SmoothOfRelativeDimension (d * (Fintype.card ι - d)) (grassmannianScheme k ι d).hom :=
  SatakeTheory.smoothOfRelativeDimension_grassmannianScheme k ι d

/-- Over a field the Grassmannian has dimension `d (n - d)`. -/
theorem topologicalKrullDim_eq (K : Type u) [Field K] (ι : Type u) [Fintype ι] (d : ℕ)
    (h : d ≤ Fintype.card ι) :
    topologicalKrullDim (grassmannianScheme K ι d).left = (d * (Fintype.card ι - d) : ℕ) :=
  SatakeTheory.topologicalKrullDim_grassmannianScheme ι d K h

/-- The Grassmannian of planes in a space of dimension four is the projective spectrum of a ring
with six generators and a single relation, the quadric `p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂`. -/
theorem planes_eq_quadric (k : Type) [CommRing k] [IsDomain k] :
    (grassmannianScheme k (Fin 4) 2).left = Proj (Grassmannian.grading k (Fin 4) 2) ∧
      ∃ f : MvPolynomial (Fin 6) k →ₐ[k] CoordinateRing k (Fin 4) 2, Function.Surjective f ∧
        (∀ i, f (.X i) = coordinate (SatakeTheory.columnPairs i)) ∧
        RingHom.ker f = Ideal.span {.X 1 * .X 0 - .X 2 * .X 5 + .X 3 * .X 4} :=
  ⟨rfl, SatakeTheory.planeCoordinates k, SatakeTheory.planeCoordinates_surjective,
    fun i ↦ MvPolynomial.aeval_X _ i, SatakeTheory.ker_planeCoordinates⟩

variable (k ι d) in
/-- The Grassmannian is the closed image of the rational map that sends a matrix to the list of its
maximal minors. -/
theorem eq_rationalImage :
    grassmannianScheme k ι d = FurtherNotions.RationalImage.rationalImage k fun J : Fin d → ι ↦
      ((genericMatrix k ι d).submatrix id J).det :=
  rfl

/-- With fewer coordinates than `d` there is no subspace. -/
theorem isEmpty_of_card_lt [Fintype ι] (h : Fintype.card ι < d) :
    IsEmpty (grassmannianScheme k ι d).left := by
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ ⨆ J : Fin d → ι, Proj.basicOpen (Grassmannian.grading k ι d) (coordinate J) := by
    rw [Grassmannian.iSup_basicOpen_coordinate]
    trivial
  obtain ⟨J, hJ⟩ := Opens.mem_iSup.1 hx
  have h0 : coordinate (k := k) J = 0 := by
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt J (by simpa using h)
    refine Subtype.ext ?_
    rw [coe_coordinate, minorInAmbient,
      Matrix.det_zero_of_column_eq hab (fun i ↦ by simp [he]), map_zero]
    rfl
  rw [h0, Proj.basicOpen_zero] at hJ
  exact hJ

section Field

variable {K : Type u} [Field K] [Algebra k K] (M : Matrix (Fin d) ι K) (J : Fin d → ι)
  (hJ : IsUnit (M.submatrix id J).det)

/-- The image of the point of a frame. -/
noncomputable def frameImage : (grassmannianScheme k ι d).left :=
  (Grassmannian.chartPoint (k := k) M J hJ).base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)

/-- The point of a frame lies in the open of a homogeneous element exactly when the element does
not vanish on the frame. -/
theorem frameImage_mem_basicOpen {m : ℕ} (hm : 0 < m) {r : CoordinateRing k ι d}
    (hr : r ∈ Grassmannian.grading k ι d m) :
    frameImage M J hJ ∈ Proj.basicOpen (Grassmannian.grading k ι d) r ↔ eval M r ≠ 0 := by
  change (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈ Grassmannian.chartPoint (k := k) M J hJ ⁻¹ᵁ
    Proj.basicOpen (Grassmannian.grading k ι d) r ↔ _
  rw [chartPoint, point, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (Grassmannian.grading k ι d) (coordinate_mem_grading J) one_pos
      hr hm]
  show liftPoint M _ (HomogeneousLocalization.Away.isLocalizationElem (coordinate_mem_grading J)
    hr) ∉ (⊥ : Ideal K) ↔ _
  rw [liftPoint_mk, pow_one]
  rw [Ideal.mem_bot, mul_eq_zero, not_or]
  exact and_iff_left (pow_ne_zero _ (Units.ne_zero _))

/-- The point of a frame lies in the chart of a minor exactly when the minor does not vanish. -/
theorem frameImage_mem_chart (L : Fin d → ι) :
    frameImage M J hJ ∈ Proj.basicOpen (Grassmannian.grading k ι d) (coordinate L) ↔
      (M.submatrix id L).det ≠ 0 := by
  rw [frameImage_mem_basicOpen M J hJ one_pos (coordinate_mem_grading L), eval_coordinate]

/-- The point of a frame depends only on the span of the rows. -/
theorem frameImage_mul (g : Matrix (Fin d) (Fin d) K) (hg : IsUnit g.det)
    (hJ' : IsUnit ((g * M).submatrix id J).det) :
    frameImage (k := k) (g * M) J hJ' = frameImage M J hJ := by
  rw [frameImage, frameImage, chartPoint_mul M hg J hJ hJ']

/-- A substitution carries the point of a frame `M` to the point of `M * C`. -/
theorem substitution_frameImage_mem_chart [Fintype ι] {ι' : Type u} [Fintype ι'] [DecidableEq ι']
    (C : Matrix ι' ι k) (hC : ∃ D : Matrix ι ι' k, C * D = 1) (N : Matrix (Fin d) ι' K)
    (J' : Fin d → ι') (hN : IsUnit (N.submatrix id J').det) (L : Fin d → ι) :
    (Grassmannian.substitution d (RingHom.id k) C hC).base (frameImage N J' hN) ∈
        Proj.basicOpen (Grassmannian.grading k ι d) (coordinate L) ↔
      ((N * C.map (algebraMap k K)).submatrix id L).det ≠ 0 := by
  change frameImage N J' hN ∈ Grassmannian.substitution d (RingHom.id k) C hC ⁻¹ᵁ
    Proj.basicOpen (Grassmannian.grading k ι d) (coordinate L) ↔ _
  rw [Grassmannian.substitution]
  refine Iff.trans (Set.ext_iff.1 (congrArg SetLike.coe (Proj.map_preimage_basicOpen
    (substitutionHom d (RingHom.id k) C)
    (irrelevant_le_map_substitutionHom d (RingHom.id k) C hC) (coordinate L)))
    (frameImage N J' hN)) ?_
  refine (frameImage_mem_basicOpen N J' hN one_pos
      ((substitutionHom d (RingHom.id k) C).map_mem (coordinate_mem_grading L))).trans ?_
  refine not_congr (Eq.congr_left ?_)
  rw [Grassmannian.eval, AlgHom.comp_apply, AlgHom.coe_restrictScalars', Subalgebra.coe_val]
  erw [substitutionHom_coordinate]
  rw [← Polynomial.C_mul_X_eq_monomial, map_mul,
    Polynomial.aevalTower_C, Polynomial.aevalTower_X, mul_one, AlgHom.map_det]
  congr 1
  ext a b
  simp [substitutedMatrix, genericMatrix, Matrix.mul_apply]

end Field

section Lines

/-- The first coordinate line of the plane. -/
def firstLine : Matrix (Fin 1) (ULift.{0} (Fin 2)) ℚ := Matrix.of fun _ i ↦ ![1, 0] i.down

/-- The second coordinate line of the plane. -/
def secondLine : Matrix (Fin 1) (ULift.{0} (Fin 2)) ℚ := Matrix.of fun _ i ↦ ![0, 1] i.down

theorem firstLine_minor :
    IsUnit (firstLine.submatrix id fun _ : Fin 1 ↦ ULift.up (0 : Fin 2)).det := by
  simp [firstLine]

theorem secondLine_minor :
    IsUnit (secondLine.submatrix id fun _ : Fin 1 ↦ ULift.up (1 : Fin 2)).det := by
  simp [secondLine]

/-- The two coordinate lines give different points of the projective line. -/
theorem firstLine_ne_secondLine :
    frameImage (k := ℚ) firstLine _ firstLine_minor ≠
      frameImage (k := ℚ) secondLine _ secondLine_minor := by
  intro h
  have h1 := (frameImage_mem_chart (k := ℚ) firstLine _ firstLine_minor
    fun _ : Fin 1 ↦ ULift.up (0 : Fin 2)).2 firstLine_minor.ne_zero
  rw [h, frameImage_mem_chart] at h1
  exact h1 (by simp [secondLine])

end Lines

end AlgebraicGeometry.GrassmannianSchemeSanity
