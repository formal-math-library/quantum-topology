import Canon.DerivedGeometry.DG.PolynomialForms
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Checks of the polynomial forms on the simplices

The forms on the point are the ground ring; on the interval the differential of the coordinate is
`dt`, that of `t²` is `2t dt`; the two vertices of the interval are `t = 0` and `t = 1`; the
exchange of the vertices sends `t` to `1 - t`; the degrees are minus the exterior degrees, and
`dt₁ dt₂ = -dt₂ dt₁` is not zero on the triangle.  In characteristic zero the interval has the
cohomology of a point.
-/

namespace DerivedGeometry.PolynomialFormsSanity

universe u

open CategoryTheory Opposite Simplicial
open PolynomialForm (dt)

variable (k : Type u) [CommRing k]

/-- The dg algebra of forms on the `m`-simplex. -/
noncomputable abbrev forms (m : ℕ) : DGAlgCat.{u} k :=
  ((polynomialForms k).obj (op ⦋m⦌)).obj

/-- The pullback of a form along a map of simplices. -/
noncomputable abbrev restrict {a b : SimplexCategory} (f : a ⟶ b)
    (x : PolynomialForm k b.len) : PolynomialForm k a.len :=
  ((polynomialForms k).map f.op).hom.toAlgHom x

/-- The differential of the forms on the `m`-simplex. -/
noncomputable abbrev deRham {m : ℕ} (x : PolynomialForm k m) : PolynomialForm k m :=
  (forms k m).d x

/-- The coordinate `tᵢ`, as a form of degree zero. -/
noncomputable abbrev t {m : ℕ} (i : Fin m) : PolynomialForm k m :=
  algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (MvPolynomial.X i)

/-- The forms on the point are the ground ring. -/
theorem forms_zero_bijective :
    Function.Bijective (algebraMap k (PolynomialForm k 0)) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k),
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (PolynomialForm k 0) b] at h
    exact MvPolynomial.C_injective (Fin 0) k ((ExteriorAlgebra.algebraMap_inj _ _ _).1 h)
  · induction x using PolynomialForm.induction' with
    | hmap p =>
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) (R := k) p
      exact ⟨c, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) _ c⟩
    | hdt i => exact i.elim0
    | hmul a b ha hb =>
      obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', map_mul _ _ _⟩
    | hadd a b ha hb =>
      obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩

/-- The differential of a coordinate is the coordinate one-form. -/
theorem deRham_t {m : ℕ} (i : Fin m) : deRham k (t k i) = dt i := by
  show PolynomialForm.d _ = _
  exact (PolynomialForm.dt_eq_d i).symm

/-- The coordinate one-form is not zero. -/
theorem dt_ne_zero [Nontrivial k] {m : ℕ} (i : Fin m) : (dt i : PolynomialForm k m) ≠ 0 := by
  rw [dt, Ne, ExteriorAlgebra.ι_eq_zero_iff]
  intro h
  have := congrFun h i
  simp at this

/-- `d(t²) = 2 t dt`. -/
theorem deRham_t_sq : deRham k (t k (0 : Fin 1) * t k 0) = 2 • (t k 0 * dt 0) := by
  show PolynomialForm.d _ = _
  rw [PolynomialForm.d_mul, ← PolynomialForm.dt_eq_d, PolynomialForm.parity, AlgHom.commutes,
    Algebra.commutes, two_smul]

/-- A one-form has degree `-1`. -/
theorem dt_mem_deg {m : ℕ} (i : Fin m) : (dt i : PolynomialForm k m) ∈ (forms k m).deg (-1) := by
  refine PolynomialForm.mem_deg_iff.2 (Or.inr ⟨1, rfl, ?_⟩)
  show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 1
  rw [pow_one]
  exact LinearMap.mem_range_self _ _

/-- A coordinate has degree `0`. -/
theorem t_mem_deg {m : ℕ} (i : Fin m) : t k i ∈ (forms k m).deg 0 := by
  refine PolynomialForm.mem_deg_iff.2 (Or.inr ⟨0, rfl, ?_⟩)
  show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 0
  rw [pow_zero]
  exact Submodule.algebraMap_mem _

/-- There are no forms of positive homological degree. -/
theorem deg_pos {m : ℕ} {a : ℤ} (h : 0 < a) : (forms k m).deg a = ⊥ :=
  PolynomialForm.deg_of_pos h

/-- On the interval there are no forms of degree below `-1`: every product `dt dt` vanishes. -/
theorem dt_mul_dt {m : ℕ} (i : Fin m) : (dt i * dt i : PolynomialForm k m) = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- On the triangle `dt₁ dt₂ = - dt₂ dt₁`. -/
theorem dt_anticomm : (dt 0 * dt 1 : PolynomialForm k 2) = - (dt 1 * dt 0) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- On the triangle the area form is not zero. -/
theorem area_ne_zero [Nontrivial k] : (dt 0 * dt 1 : PolynomialForm k 2) ≠ 0 := by
  classical
  let A := MvPolynomial (Fin 2) k
  let F : ∀ i, (Fin 2 → A) [⋀^Fin i]→ₗ[A] A := fun i =>
    if h : i = 2 then h ▸ (Matrix.detRowAlternating : (Fin 2 → A) [⋀^Fin 2]→ₗ[A] A) else 0
  intro h
  have h' := congrArg (ExteriorAlgebra.liftAlternating F) h
  have e : (dt 0 * dt 1 : PolynomialForm k 2) =
      ExteriorAlgebra.ιMulti A 2 ![Pi.single 0 1, Pi.single 1 1] := by
    simp [ExteriorAlgebra.ιMulti_apply, dt]
  rw [e, ExteriorAlgebra.liftAlternating_apply_ιMulti, map_zero] at h'
  rw [show F 2 = Matrix.detRowAlternating from dif_pos rfl] at h'
  change Matrix.det (Matrix.of ![Pi.single 0 1, Pi.single 1 1] : Matrix (Fin 2) (Fin 2) A) = 0 at h'
  rw [Matrix.det_fin_two] at h'
  simp at h'

/-- The vertex of the interval chosen by `δ 1` is `t = 0`. -/
theorem restrict_delta_one :
    restrict k (SimplexCategory.δ (1 : Fin 2)) (t k (0 : Fin 1)) = 0 := by
  show PolynomialForm.pullback _ _ = _
  rw [PolynomialForm.pullback_algebraMap]
  rw [PolynomialForm.coordinateMap, MvPolynomial.aeval_X]
  simp [SimplexCategory.δ]

/-- The vertex of the interval chosen by `δ 0` is `t = 1`. -/
theorem restrict_delta_zero :
    restrict k (SimplexCategory.δ (0 : Fin 2)) (t k (0 : Fin 1)) = 1 := by
  show PolynomialForm.pullback _ _ = _
  rw [PolynomialForm.pullback_algebraMap]
  rw [PolynomialForm.coordinateMap, MvPolynomial.aeval_X]
  simp [SimplexCategory.δ, PolynomialForm.vertexCoordinate, Fin.ext_iff]

/-- The pullback to a vertex kills every one-form. -/
theorem restrict_dt (j : Fin 2) :
    restrict k (SimplexCategory.δ j) (dt (0 : Fin 1)) = 0 := by
  rw [← deRham_t k (0 : Fin 1)]
  refine (((polynomialForms k).map (SimplexCategory.δ j).op).hom.map_d _).trans ?_
  fin_cases j
  · refine (congrArg (forms k 0).d (restrict_delta_zero k)).trans ?_
    show PolynomialForm.d (1 : PolynomialForm k 0) = 0
    rw [← map_one (algebraMap (MvPolynomial (Fin 0) k) (PolynomialForm k 0)),
      PolynomialForm.d_algebraMap, PolynomialForm.gradient_one, map_zero]
  · exact (congrArg (forms k 0).d (restrict_delta_one k)).trans (map_zero _)

/-- The degeneracy pulls the forms on the point back to constants. -/
theorem restrict_sigma (c : k) :
    PolynomialForm.pullback (k := k) (m := 0) (n := 1)
        (SimplexCategory.σ (0 : Fin 1)).toOrderHom (algebraMap k (PolynomialForm k 0) c) =
      algebraMap k (PolynomialForm k 1) c :=
  AlgHom.commutes (PolynomialForm.pullback _) c

/-- In characteristic zero every one-form `tⁿ dt` on the interval is exact. -/
theorem exact_interval [Algebra ℚ k] (n : ℕ) :
    ∃ x : PolynomialForm k 1, deRham k x = t k 0 ^ n * dt 0 := by
  refine ⟨algebraMap k _ (algebraMap ℚ k (1 / (n + 1))) * t k 0 ^ (n + 1), ?_⟩
  show PolynomialForm.d _ = _
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 1) k), t, ← map_pow, ← map_pow,
    ← map_mul, PolynomialForm.d_algebraMap, PolynomialForm.ι_eq_sum, Fin.sum_univ_one,
    PolynomialForm.gradient_apply]
  congr 2
  rw [MvPolynomial.algebraMap_eq, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
    Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
  rw [← mul_assoc, ← map_natCast (MvPolynomial.C (R := k) (σ := Fin 1)), ← map_mul,
    show algebraMap ℚ k (1 / (n + 1)) * ((n + 1 : ℕ) : k) = 1 from by
      rw [← map_natCast (algebraMap ℚ k) (n + 1), ← map_mul,
        show (1 : ℚ) / ((n : ℚ) + 1) * ((n + 1 : ℕ) : ℚ) = 1 from by
          push_cast
          exact one_div_mul_cancel (by positivity), map_one],
    map_one, one_mul]

/-- In characteristic zero a function on the interval with vanishing differential is constant. -/
theorem closed_function_constant [Algebra ℚ k] (p : MvPolynomial (Fin 1) k)
    (h : deRham k (algebraMap _ (PolynomialForm k 1) p) = 0) :
    ∃ c : k, p = MvPolynomial.C c := by
  refine ⟨MvPolynomial.coeff 0 p, MvPolynomial.ext _ _ fun e => ?_⟩
  have h' : PolynomialForm.d (algebraMap _ (PolynomialForm k 1) p) = 0 := h
  rw [PolynomialForm.d_algebraMap, ExteriorAlgebra.ι_eq_zero_iff] at h'
  have h0 : MvPolynomial.pderiv (0 : Fin 1) p = 0 := congrFun h' 0
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with he
  · rw [he]
  · obtain ⟨f, rfl⟩ : ∃ f : Fin 1 →₀ ℕ, e = f + Finsupp.single 0 1 := by
      refine ⟨e - Finsupp.single 0 1, (tsub_add_cancel_of_le ?_).symm⟩
      intro i
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      rw [Finsupp.single_eq_same, Nat.one_le_iff_ne_zero]
      intro h2
      exact he (Finsupp.ext fun j => by rw [Subsingleton.elim j 0]; exact h2.symm)
    have := congrArg (MvPolynomial.coeff f) h0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at this
    have u : IsUnit ((f 0 + 1 : ℕ) : k) := by
      rw [← map_natCast (algebraMap ℚ k)]
      exact (IsUnit.mk0 _ (by positivity)).map _
    push_cast at u
    exact u.mul_left_eq_zero.1 this

/-- The pairs behind the differential multiply by the signed product rule: on the interval the
product of `(dt, 0)` and `(t, dt)` is `(dt t, -dt dt)`, whose second component is zero. -/
theorem twist_mul :
    (PolynomialForm.Twist.mk (dt 0 : PolynomialForm k 1) 0 *
        PolynomialForm.Twist.mk (t k (0 : Fin 1)) (dt 0)).val = dt 0 * t k 0 ∧
      (PolynomialForm.Twist.mk (dt 0 : PolynomialForm k 1) 0 *
        PolynomialForm.Twist.mk (t k (0 : Fin 1)) (dt 0)).der = 0 ∧
      (PolynomialForm.Twist.mk (t k (0 : Fin 1)) (dt 0) *
        PolynomialForm.Twist.mk (t k (0 : Fin 1)) (dt 0)).der = 2 • (t k 0 * dt 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [PolynomialForm.Twist.mul_der]
    simp only [PolynomialForm.Twist.mk_val, PolynomialForm.Twist.mk_der]
    rw [PolynomialForm.parity, dt, CliffordAlgebra.involute_ι]
    simp
  · rw [PolynomialForm.Twist.mul_der]
    simp only [PolynomialForm.Twist.mk_val, PolynomialForm.Twist.mk_der]
    rw [PolynomialForm.parity, AlgHom.commutes, Algebra.commutes, two_smul]

end DerivedGeometry.PolynomialFormsSanity
