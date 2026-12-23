/-
The flat torus of dimension two as the product of two circles.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.TorusFirstCohomology

/-!
# The flat torus as a product of two circles

The flat torus `ℝ² / ℤ²` is identified with the product `S¹ × S¹` of two unit circles by
`[x] ↦ (exp (2 π i x₀), exp (2 π i x₁))`.  This file proves that the identification is a
diffeomorphism which preserves orientation, and computes with it in the first cohomology: the
circle `S¹ × {1}` is the image of the lower side of the unit square, so that the restriction of
a class to it is its first period, and the classes that vanish on `S¹ × {1}` form the line of
the second winding class.

## Main definitions and results

* `IsLocalDiffeomorphAt.of_comp_right`: if `p` and `g ∘ p` are local diffeomorphisms at a point,
  so is `g` at its image.
* `Manifold.FlatTorus.circleProd`: the diffeomorphism from `ℝ² / ℤ²` onto `S¹ × S¹`, with its
  values `Manifold.FlatTorus.circleProd_proj` and `Manifold.FlatTorus.circleProd_symm_exp`.
* `Manifold.FlatTorus.preserves_proj`: the covering projection `ℝᵈ → ℝᵈ / ℤᵈ` preserves
  orientation.
* `Manifold.FlatTorus.preserves_circleProd`: the diffeomorphism preserves orientation, the
  product of the circles having the product of the counterclockwise orientations.
* `Manifold.FlatTorus.circleSlice`: the inclusion of the circle `S¹ × {1}`.
* `Manifold.FlatTorus.singularCohomologyOneCircle_map_circleSlice`: the restriction of the class
  of a `1`-cocycle to this circle is its value on the lower side of the unit square;
  `Manifold.FlatTorus.periodOne_eq`: it is the first period of the class.
* `Manifold.FlatTorus.ker_map_circleSlice_eq_ker_periodOne`,
  `Manifold.FlatTorus.ker_map_circleSlice_eq_span`, `Manifold.FlatTorus.ker_map_circleSlice`:
  the classes vanishing on `S¹ × {1}` form the line of the second winding class.
-/

open scoped Manifold ContDiff
open Real Set AlgebraicTopology

noncomputable section

section LocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- Cancellation on the right: if `p` and `g ∘ p` are local diffeomorphisms at `x`, then `g` is a
local diffeomorphism at `p x`. -/
theorem IsLocalDiffeomorphAt.of_comp_right {p : M → M'} {g : M' → N} {x : M}
    (hp : IsLocalDiffeomorphAt I I' n p x) (hgp : IsLocalDiffeomorphAt I J n (g ∘ p) x) :
    IsLocalDiffeomorphAt I' J n g (p x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hp
  obtain ⟨Ψ, hx', hΨ⟩ := hgp
  have hpx : p x = Φ x := hΦ hx
  refine ⟨Φ.symm.trans Ψ, ?_, ?_⟩
  · rw [hpx]
    refine ⟨Φ.map_source hx, ?_⟩
    change Φ.toPartialEquiv.symm (Φ x) ∈ Ψ.source
    rw [Φ.left_inv hx]
    exact hx'
  · rintro y ⟨hy, hy'⟩
    have h1 : Φ.toPartialEquiv.symm y ∈ Φ.source := Φ.toPartialEquiv.map_target hy
    have h2 : p (Φ.toPartialEquiv.symm y) = y := (hΦ h1).trans (Φ.right_inv hy)
    have h3 := hΨ hy'
    change g (p (Φ.toPartialEquiv.symm y)) = Ψ (Φ.toPartialEquiv.symm y) at h3
    rw [h2] at h3
    exact h3

end LocalDiffeomorph

namespace Manifold

namespace FlatTorus

/-- The plane `ℝ²` as the product of its two coordinate lines: `x ↦ (x₀, x₁)`. -/
def planeSplit : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The splitting of the plane into its coordinate lines is a local diffeomorphism onto the
product manifold `ℝ × ℝ`. -/
theorem isLocalDiffeomorph_planeSplit :
    IsLocalDiffeomorph (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ planeSplit := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact planeSplit.toDiffeomorph.isLocalDiffeomorph

/-- The covering of the torus `S¹ × S¹` by the plane `ℝ²`:
`x ↦ (exp (2 π i x₀), exp (2 π i x₁))`. -/
def circleCover (x : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (2 * π * x 0), Circle.exp (2 * π * x 1))

/-- The covering of `S¹ × S¹` by the plane `ℝ²` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleCover :
    IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ circleCover := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  intro x
  exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod (𝓡 1)) (Circle × Circle)
    (isLocalDiffeomorph_planeSplit x)
    ((isLocalDiffeomorph_circleExp_mul h2π).prodMap (isLocalDiffeomorph_circleExp_mul h2π)
      (planeSplit x))

/-- The map from the flat torus `ℝ² / ℤ²` to the product of two circles:
the class of `x` goes to `(exp (2 π i x₀), exp (2 π i x₁))`. -/
def toCircleProd (q : FlatTorus 2) : Circle × Circle :=
  (AddCircle.toCircle (q 0), AddCircle.toCircle (q 1))

/-- The map from the flat torus to `S¹ × S¹` on the class of a point of the plane. -/
theorem toCircleProd_proj (x : EuclideanSpace ℝ (Fin 2)) :
    toCircleProd (proj x) = circleCover x := by
  refine Prod.ext ?_ ?_
  · change AddCircle.toCircle ((x 0 : ℝ) : AddCircle (1 : ℝ)) = Circle.exp (2 * π * x 0)
    rw [AddCircle.toCircle_apply_mk, div_one]
  · change AddCircle.toCircle ((x 1 : ℝ) : AddCircle (1 : ℝ)) = Circle.exp (2 * π * x 1)
    rw [AddCircle.toCircle_apply_mk, div_one]

/-- The map from the flat torus to `S¹ × S¹` is a bijection. -/
theorem bijective_toCircleProd : Function.Bijective toCircleProd := by
  constructor
  · intro q q' h
    have h0 : q 0 = q' 0 := AddCircle.injective_toCircle one_ne_zero (congrArg Prod.fst h)
    have h1 : q 1 = q' 1 := AddCircle.injective_toCircle one_ne_zero (congrArg Prod.snd h)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨z, w⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    refine ⟨proj (!₂[s / (2 * π), t / (2 * π)]), ?_⟩
    rw [toCircleProd_proj]
    refine Prod.ext ?_ ?_
    · change Circle.exp (2 * π * (s / (2 * π))) = Circle.exp s
      rw [mul_div_cancel₀ s h2π]
    · change Circle.exp (2 * π * (t / (2 * π))) = Circle.exp t
      rw [mul_div_cancel₀ t h2π]

/-- The map from the flat torus to `S¹ × S¹` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toCircleProd :
    IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ toCircleProd := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_proj ∞ x) ?_
  have h : toCircleProd ∘ proj = circleCover := funext toCircleProd_proj
  rw [h]
  exact isLocalDiffeomorph_circleCover x

/-- The flat torus `ℝ² / ℤ²` is diffeomorphic to the product of two circles: the class of `x`
goes to `(exp (2 π i x₀), exp (2 π i x₁))`. -/
def circleProd : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle :=
  isLocalDiffeomorph_toCircleProd.diffeomorphOfBijective bijective_toCircleProd

/-- The diffeomorphism from the flat torus onto `S¹ × S¹` on the class of a point of the
plane. -/
theorem circleProd_proj (x : EuclideanSpace ℝ (Fin 2)) :
    circleProd (proj x) = (Circle.exp (2 * π * x 0), Circle.exp (2 * π * x 1)) :=
  toCircleProd_proj x

/-- The inverse of the diffeomorphism from the flat torus onto `S¹ × S¹`. -/
theorem circleProd_symm_exp (s t : ℝ) :
    circleProd.symm (Circle.exp (2 * π * s), Circle.exp (2 * π * t)) = proj !₂[s, t] := by
  rw [← circleProd.symm_apply_apply (proj !₂[s, t])]
  exact congrArg circleProd.symm (circleProd_proj !₂[s, t]).symm

/-! ### Orientation -/

/-- The covering projection `ℝᵈ → ℝᵈ / ℤᵈ` preserves orientation, from the standard orientation
of `ℝᵈ` to the standard orientation of the torus. -/
theorem preserves_proj (d : ℕ) :
    (Orientation.euclidean d).Preserves (orientation d)
      (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) := by
  intro x
  have ho : (Orientation.euclidean d).toFun x = (Orientation.euclidean d).toFun 0 := rfl
  have ho' : (orientation d).toFun (proj x) = (Orientation.euclidean d).toFun 0 := rfl
  refine Orientation.preservesAt_of_det_mfderiv_pos ho ho' (mfderiv_proj x) ?_
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact one_pos

/-- The linear map `x ↦ (2 π x₀, 2 π x₁)` from the plane `ℝ²` to the product `ℝ × ℝ`. -/
def planeScale : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (2 * π) • (planeSplit : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)

/-- The two components of the map `x ↦ (2 π x₀, 2 π x₁)`. -/
theorem planeScale_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeScale x = (2 * π * x 0, 2 * π * x 1) :=
  rfl

/-- The derivative of the linear map `x ↦ (2 π x₀, 2 π x₁)`, the target being the product
manifold `ℝ × ℝ`. -/
theorem hasMFDerivAt_planeScale (x : EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) planeScale x planeScale := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact planeScale.hasFDerivAt.hasMFDerivAt

/-- The linear map `x ↦ (2 π x₀, 2 π x₁)` preserves orientation, from the standard orientation
of the plane `ℝ²` to the product of the standard orientations of two lines. -/
theorem preserves_planeScale :
    (Orientation.euclidean 2).Preserves
      ((Orientation.ofModel 𝓘(ℝ, ℝ) ((Module.Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (Module.finrank_self ℝ).symm)).orientation).prod
        (Orientation.ofModel 𝓘(ℝ, ℝ) ((Module.Basis.singleton (Fin 1) ℝ).reindex
          (finCongr (Module.finrank_self ℝ).symm)).orientation)) planeScale := by
  intro x
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hn' : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine Orientation.preservesAt_of_basis_det_pos hn hn'
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Module.Basis.finTwoProd ℝ)
    (Module.Basis.orientation_reindex _ _).symm _root_.Orientation.prod_singleton_orientation ?_
  rw [(hasMFDerivAt_planeScale x).mfderiv]
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h : ((Module.Basis.finTwoProd ℝ).det fun i =>
      planeScale ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = 2 * π * (2 * π) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, Module.Basis.finTwoProd, planeScale_apply]
  exact (mul_pos h2π h2π).trans_eq h.symm

/-- The covering of `S¹ × S¹` by the plane `ℝ²` preserves orientation, from the standard
orientation of the plane to the product of the counterclockwise orientations of the circles. -/
theorem preserves_circleCover :
    (Orientation.euclidean 2).Preserves
      (Surface.circleOrientation.prod Surface.circleOrientation) circleCover := by
  intro x
  have h : circleCover = Prod.map Circle.exp Circle.exp ∘ planeScale := rfl
  rw [h]
  exact Orientation.PreservesAt.comp (Surface.preserves_torusCover (planeScale x))
    (preserves_planeScale x) (mdifferentiableAt_torusCover (planeScale x))
    (hasMFDerivAt_planeScale x).mdifferentiableAt

/-- The diffeomorphism from the flat torus `ℝ² / ℤ²` onto `S¹ × S¹` preserves orientation, from
the standard orientation of the torus to the product of the counterclockwise orientations of
the two circles. -/
theorem preserves_circleProd :
    (orientation 2).Preserves (Surface.circleOrientation.prod Surface.circleOrientation)
      circleProd := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h : (circleProd : FlatTorus 2 → Circle × Circle) ∘ proj = circleCover :=
    funext toCircleProd_proj
  refine Orientation.PreservesAt.of_comp_right (preserves_proj 2 x) ?_
    ((circleProd.mdifferentiable (by simp)) (proj x))
    ((contMDiff_proj 1 x).mdifferentiableAt one_ne_zero)
  rw [h]
  exact preserves_circleCover x

/-! ### The circle `S¹ × {1}` and the first cohomology -/

/-- The inclusion of the circle `S¹ × {1}` into the flat torus, through the identification of
the torus with `S¹ × S¹`: the image of the lower side of the unit square. -/
def circleSlice : C(Circle, FlatTorus 2) :=
  ⟨fun z => circleProd.symm (z, 1),
    circleProd.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The circle `S¹ × {1}` of the flat torus is the image of the horizontal axis. -/
theorem circleSlice_exp (s : ℝ) : circleSlice (Circle.exp (2 * π * s)) = proj (pt s 0) := by
  have h := circleProd_symm_exp s 0
  rw [mul_zero, Circle.exp_zero] at h
  exact h

/-- The lower side of the unit square, read in the flat torus, is the image of the loop that
runs once counterclockwise around the circle under the inclusion of `S¹ × {1}`. -/
theorem seg_pt_one_zero_eq_ofPath :
    SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0) =
      SingularSimplex.ofPath ((Circle.loop 0 1).map circleSlice.continuous) := by
  refine SingularSimplex.seg_eq_ofPath _ _ _ _ fun t => ?_
  have h1 : (1 - (t : ℝ)) • pt 0 0 + (t : ℝ) • pt 1 0 = pt t 0 := by
    ext i
    fin_cases i <;> simp [pt]
  have h2 : (0 : ℝ) + ((1 : ℤ) : ℝ) * (t : ℝ) * (2 * π) = 2 * π * (t : ℝ) := by
    push_cast
    ring
  rw [h1]
  change proj (pt t 0) = circleSlice (Circle.exp (0 + ((1 : ℤ) : ℝ) * (t : ℝ) * (2 * π)))
  rw [h2, circleSlice_exp]

section Cohomology

universe v w

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The restriction of the class of a `1`-cocycle `φ` of the flat torus to the circle
`S¹ × {1}` is, in `H¹(S¹; A) = A`, the value of `φ` on the lower side of the unit square. -/
theorem singularCohomologyOneCircle_map_circleSlice (φ : singularCocyclesB R (FlatTorus 2) A 1) :
    singularCohomologyOneCircle R A
        (singularCohomologyB.map R A 1 circleSlice (Submodule.Quotient.mk φ)) =
      φ.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) := by
  rw [singularCohomologyB.map_mk, singularCohomologyOneCircle_mk, coe_singularCocycleMap,
    singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath, ← seg_pt_one_zero_eq_ofPath]

end Cohomology

section Periods

variable (R : Type*) [CommRing R]

/-- The period of a class of the first cohomology of the flat torus along the lower side of the
unit square is its restriction to the circle `S¹ × {1}`, read in `H¹(S¹; R) = R`. -/
theorem periodOne_eq (c : singularCohomologyB R (FlatTorus 2) R 1) :
    periodOne R c =
      singularCohomologyOneCircle R R (singularCohomologyB.map R R 1 circleSlice c) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  exact (periodOne_mk R φ).trans (singularCohomologyOneCircle_map_circleSlice φ).symm

/-- The classes of the first cohomology of the flat torus that vanish on the circle `S¹ × {1}`
are those with period zero along the lower side of the unit square. -/
theorem ker_map_circleSlice_eq_ker_periodOne :
    LinearMap.ker (singularCohomologyB.map R R 1 circleSlice) = LinearMap.ker (periodOne R) := by
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_ker, periodOne_eq, LinearEquiv.map_eq_zero_iff]

variable {R}

/-- In the first cohomology of the flat torus, the classes that vanish on the circle `S¹ × {1}`
form the line spanned by any class `c` with the periods `0` along the lower side and `1` along
the left side of the unit square. -/
theorem ker_map_circleSlice_eq_span {c : singularCohomologyB R (FlatTorus 2) R 1}
    (h1 : periodOne R c = 0) (h2 : periodTwo R c = 1) :
    LinearMap.ker (singularCohomologyB.map R R 1 circleSlice) = Submodule.span R {c} := by
  rw [ker_map_circleSlice_eq_ker_periodOne]
  refine le_antisymm (fun d hd => ?_) ?_
  · have h : d = periodTwo R d • c := by
      refine eq_of_periodOne_eq_of_periodTwo_eq R ?_ ?_
      · rw [map_smul, h1, smul_zero]
        exact LinearMap.mem_ker.1 hd
      · rw [map_smul, h2, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact LinearMap.mem_ker.2 h1

variable (R)

/-- In the first cohomology of the flat torus, the classes that vanish on the circle `S¹ × {1}`
form the line of the second winding class. -/
theorem ker_map_circleSlice :
    LinearMap.ker (singularCohomologyB.map R R 1 circleSlice) =
      Submodule.span R {windingClassTwo R} :=
  ker_map_circleSlice_eq_span (periodOne_windingClassTwo R) (periodTwo_windingClassTwo R)

/-- The first winding class of the flat torus does not vanish on the circle `S¹ × {1}`. -/
theorem windingClassOne_notMem_ker_map_circleSlice [Nontrivial R] :
    windingClassOne R ∉ LinearMap.ker (singularCohomologyB.map R R 1 circleSlice) := by
  rw [ker_map_circleSlice_eq_ker_periodOne, LinearMap.mem_ker, periodOne_windingClassOne]
  exact one_ne_zero

end Periods

end FlatTorus

end Manifold
