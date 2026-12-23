/-
Adding a point to an unordered tuple of points of a Riemann surface is holomorphic and, off the
tuples that contain the point, a local biholomorphism.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.Stab.Splitting
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Adding a point to a tuple, in coordinates

In the coordinates of a chart of the surface a tuple is a monic polynomial `P`, and the tuple
with one more point `z` is the product `P (X - z)`.  So adding a point is holomorphic, and its
derivative is bijective where `P z ≠ 0`, that is, where the point is none of the others.  On
`Sym^d(U) × W` for disjoint open `U`, `W` it is therefore a biholomorphism onto an open set; this
is the piece of the symmetric product of a connected sum that is a product.

## Main results

* `FloerAnalysis.contMDiffAt_appendPoint`, `FloerAnalysis.contMDiffAt_appendPoint_real`: adding a
  point is holomorphic, and smooth over the reals.
* `FloerAnalysis.injective_fderiv_appendCoefficients`: in coordinates the derivative is
  injective where the added point is none of the others.
-/

open Polynomial Topology Set SymmetricProductSpace Filter

open scoped Manifold ContDiff

namespace FloerAnalysis

universe u

variable {d : ℕ}

/-! ### The product with a linear factor -/

/-- The lower coefficients of the product of the monic polynomial with the lower coefficients
`a.1` and of the factor `X - a.2`. -/
noncomputable def appendCoefficients (d : ℕ) (a : (Fin d → ℂ) × ℂ) : Fin (d + 1) → ℂ :=
  fun i => (monicPolynomial a.1 * (X - C a.2)).coeff i

/-- The product with a linear factor has coefficients that are polynomials in those of the two
factors. -/
theorem contDiff_appendCoefficients {n : ℕ∞ω} : ContDiff ℂ n (appendCoefficients d) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [appendCoefficients, coeff_mul]
  refine ContDiff.sum fun x _ => ?_
  simp only [monicPolynomial, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow,
    coeff_X_pow]
  refine (contDiff_const.add (ContDiff.sum fun j _ => ?_)).mul (contDiff_const.sub ?_)
  · split_ifs
    · exact (contDiff_apply ℂ ℂ j).comp contDiff_fst
    · exact contDiff_const
  · simp only [coeff_C]
    split_ifs
    · exact contDiff_snd
    · exact contDiff_const

/-- The product with a linear factor as a monic polynomial. -/
theorem monicPolynomial_appendCoefficients (a : (Fin d → ℂ) × ℂ) :
    monicPolynomial (appendCoefficients d a) = monicPolynomial a.1 * (X - C a.2) :=
  monicPolynomial_coeff ((monic_monicPolynomial a.1).mul (monic_X_sub_C a.2))
    (by rw [(monic_monicPolynomial a.1).natDegree_mul (monic_X_sub_C a.2),
      natDegree_monicPolynomial, natDegree_X_sub_C])

/-- The value of a monic polynomial with given lower coefficients. -/
theorem eval_monicPolynomial' (c : Fin d → ℂ) (x : ℂ) :
    (monicPolynomial c).eval x = x ^ d + ∑ i : Fin d, c i * x ^ (i : ℕ) := by
  simp [monicPolynomial, eval_finsetSum]

/-- The derivative of the product with a linear factor is injective where the root of the factor
is no root of the other factor. -/
theorem injective_fderiv_appendCoefficients {a : (Fin d → ℂ) × ℂ}
    (ha : (monicPolynomial a.1).eval a.2 ≠ 0) :
    Function.Injective (fderiv ℂ (appendCoefficients d) a) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c', z'⟩ h0
  have hline : HasDerivAt (fun t : ℂ => appendCoefficients d (a + t • (c', z'))) 0 0 := by
    have h1 : HasDerivAt (fun t : ℂ => a + t • (c', z')) (c', z') 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (c', z')).const_add a
    have h2 := (contDiff_appendCoefficients (n := 1)).differentiable (by simp) a
    have h3 : HasFDerivAt (appendCoefficients d) (fderiv ℂ (appendCoefficients d) a)
        (a + (0 : ℂ) • (c', z')) := by
      simpa using h2.hasFDerivAt
    have := h3.comp_hasDerivAt (0 : ℂ) h1
    rwa [h0] at this
  have hx : ∀ x : ℂ, (∑ i : Fin d, c' i * x ^ (i : ℕ)) * (x - a.2) =
      (monicPolynomial a.1).eval x * z' := by
    intro x
    have hl : HasDerivAt (fun t : ℂ =>
        (monicPolynomial (appendCoefficients d (a + t • (c', z')))).eval x) 0 0 := by
      have he : (fun t : ℂ =>
          (monicPolynomial (appendCoefficients d (a + t • (c', z')))).eval x) = fun t =>
          x ^ (d + 1) + ∑ i : Fin (d + 1),
            appendCoefficients d (a + t • (c', z')) i * x ^ (i : ℕ) :=
        funext fun t => eval_monicPolynomial' _ x
      rw [he]
      simpa using (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        ((hasDerivAt_pi.1 hline) i).mul_const (x ^ ((i : Fin (d + 1)) : ℕ))).const_add
          (x ^ (d + 1))
    have hp : HasDerivAt (fun t : ℂ =>
        (x ^ d + ∑ i : Fin d, (a.1 i + t * c' i) * x ^ (i : ℕ)))
        (∑ i : Fin d, c' i * x ^ (i : ℕ)) 0 := by
      simpa using (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (((hasDerivAt_id (0 : ℂ)).mul_const (c' i)).const_add (a.1 i)).mul_const
          (x ^ ((i : Fin d) : ℕ))).const_add (x ^ d)
    have hq : HasDerivAt (fun t : ℂ => x - (a.2 + t * z')) (-z') 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).mul_const z').const_add a.2).const_sub x
    have hr := hp.mul hq
    have he : (fun t : ℂ =>
        (monicPolynomial (appendCoefficients d (a + t • (c', z')))).eval x) = fun t : ℂ =>
        (x ^ d + ∑ i : Fin d, (a.1 i + t * c' i) * x ^ (i : ℕ)) * (x - (a.2 + t * z')) := by
      funext t
      rw [monicPolynomial_appendCoefficients, eval_mul, eval_monicPolynomial']
      simp
    rw [he] at hl
    have := hl.unique hr
    simp only [zero_mul, add_zero] at this
    rw [eval_monicPolynomial']
    linear_combination -this
  have hz : z' = 0 := by
    have := hx a.2
    rw [sub_self, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ha
  set Q : ℂ[X] := ∑ i : Fin d, C (c' i) * X ^ (i : ℕ) with hQ
  have hroot : Q * (X - C a.2) = 0 := Polynomial.funext fun x => by
    simpa [hQ, eval_finsetSum, hz] using hx x
  have hQ0 : Q = 0 := (mul_eq_zero.1 hroot).resolve_right (X_sub_C_ne_zero a.2)
  refine Prod.ext (funext fun i => ?_) hz
  have := congrArg (fun P : ℂ[X] => P.coeff i) hQ0
  simpa [hQ, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this

variable {S : Type u} [TopologicalSpace S]

/-- In coordinates, adding a point is multiplying by a linear factor. -/
theorem coefficients_appendPoint (f : S → ℂ) (p : SymmetricProductSpace S d × S) :
    coefficients f (appendPoint p) = appendCoefficients d (coefficients f p.1, f p.2) := by
  funext i
  rw [appendCoefficients, monicPolynomial_coefficients, coefficients, points_appendPoint,
    Multiset.map_cons, Multiset.prod_cons, mul_comm]

variable [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A chart of the maximal complex atlas of a Riemann surface is one of the maximal smooth
atlas. -/
theorem mem_maximalAtlas_real {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := by
  rw [IsManifold.mem_maximalAtlas_iff] at he ⊢
  intro e' he'
  obtain ⟨h1, h2⟩ := he e' he'
  refine ⟨?_, ?_⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h1 ⊢
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_def, id, preimage_id_eq, range_id, inter_univ] at h1 ⊢
    exact ⟨(h1.1.restrict_scalars ℝ).of_le le_top, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h2 ⊢
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_def, id, preimage_id_eq, range_id, inter_univ] at h2 ⊢
    exact ⟨(h2.1.restrict_scalars ℝ).of_le le_top, (h2.2.restrict_scalars ℝ).of_le le_top⟩

variable [Nonempty S]

/-- The chart of the symmetric product given by a chart of the maximal atlas of the surface is
one of its atlas. -/
theorem chart_mem_atlas_symmetricProduct {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    chart (d := d) φ ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d) :=
  ⟨φ, hφ, rfl⟩

/-- One chart of the surface containing the points of a tuple and an added point, with the
coordinates that it gives to the tuple and the point. -/
theorem exists_chart_appendPoint (p : SymmetricProductSpace S d × S) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, p.1 ∈ (chart φ).source ∧ p.2 ∈ φ.source ∧
      appendPoint p ∈ (chart φ).source := by
  obtain ⟨φ, hφ, h⟩ := exists_mem_maximalAtlas_forall_mem_source (appendPoint p)
  refine ⟨φ, hφ, fun x hx => h x ?_, h _ ?_, h⟩
  · rw [points_appendPoint]
    exact Multiset.mem_cons_of_mem hx
  · rw [points_appendPoint]
    exact Multiset.mem_cons_self _ _

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Adding a point, written in the charts given by one chart of the surface, is the product with
a linear factor. -/
theorem appendPoint_inChart (φ : OpenPartialHomeomorph S ℂ) {a : (Fin d → ℂ) × ℂ}
    (h₁ : a.1 ∈ (chart φ).target) (h₂ : a.2 ∈ φ.target) :
    chart φ (appendPoint ((chart φ).symm a.1, φ.symm a.2)) = appendCoefficients d a := by
  show coefficients φ (appendPoint ((chart φ).symm a.1, φ.symm a.2)) = _
  rw [coefficients_appendPoint, φ.right_inv h₂]
  exact congrArg (fun c => appendCoefficients d (c, a.2)) ((chart φ).right_inv h₁)

/-- Adding a point is holomorphic. -/
theorem contMDiffAt_appendPoint (p : SymmetricProductSpace S d × S) :
    ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω
      (appendPoint (S := S) (d := d)) p := by
  obtain ⟨φ, hφ, h₁, h₂, h₃⟩ := exists_chart_appendPoint p
  refine (contMDiffAt_iff_of_mem_maximalAtlas (n := ω)
    (IsManifold.mem_maximalAtlas_prod (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)) hφ)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)) ⟨h₁, h₂⟩ h₃).2
    ⟨continuous_appendPoint.continuousAt, ?_⟩
  refine (contDiff_appendCoefficients.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · have hT : ((chart φ).prod φ).target ∈ 𝓝 (((chart φ).prod φ).extend
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) p) :=
      ((chart φ).prod φ).open_target.mem_nhds (((chart φ).prod φ).map_source ⟨h₁, h₂⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hT] with a ha
    exact appendPoint_inChart φ ha.1 ha.2
  · exact appendPoint_inChart φ (a := (chart φ p.1, φ p.2)) ((chart φ).map_source h₁)
      (φ.map_source h₂)

/-- Adding a point is smooth over the reals. -/
theorem contMDiffAt_appendPoint_real (p : SymmetricProductSpace S d × S) :
    ContMDiffAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
      (appendPoint (S := S) (d := d)) p := by
  obtain ⟨φ, hφ, h₁, h₂, h₃⟩ := exists_chart_appendPoint p
  refine (contMDiffAt_iff_of_mem_maximalAtlas (n := ∞)
    (IsManifold.mem_maximalAtlas_prod (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, ℂ))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ))
      (mem_maximalAtlas_real hφ))
    (IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ)) ⟨h₁, h₂⟩ h₃).2
    ⟨continuous_appendPoint.continuousAt, ?_⟩
  refine ((contDiff_appendCoefficients.restrict_scalars
    ℝ).contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · have hT : ((chart φ).prod φ).target ∈ 𝓝 (((chart φ).prod φ).extend
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) p) :=
      ((chart φ).prod φ).open_target.mem_nhds (((chart φ).prod φ).map_source ⟨h₁, h₂⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hT] with a ha
    exact appendPoint_inChart φ ha.1 ha.2
  · exact appendPoint_inChart φ (a := (chart φ p.1, φ p.2)) ((chart φ).map_source h₁)
      (φ.map_source h₂)

end FloerAnalysis
