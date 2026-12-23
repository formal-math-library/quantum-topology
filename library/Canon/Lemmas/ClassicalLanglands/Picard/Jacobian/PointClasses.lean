import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.PointClass
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeLocal
import Canon.Lemmas.Unicity.Density

/-!
# Families of classes of degree zero given by points

A class over a reduced algebra of finite type has one degree as soon as it has it at all rational
points, the degree being locally constant. So the difference of the tautological point of a chart
and a fixed point has degree zero.

## Main results

* `TwoChartCurve.BundleClass.euler_baseChange_eq_of_forall_point`.
* `TwoChartCurve.BundleClass.euler_baseChange_ofPoint_div`.
-/

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.BundleClass

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

/-- A class which has degree `d` at every rational point has degree `d` at every point. -/
theorem euler_baseChange_eq_of_forall_point {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [IsReduced R] (a : C.BundleClass R) (d : ℤ)
    (h : ∀ [Algebra R k] [IsScalarTower k R k],
      (baseChange k a).euler = (1 : C.BundleClass k).euler + d)
    (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
    (baseChange K a).euler = (1 : C.BundleClass K).euler + d := by
  obtain ⟨r, hr, hr'⟩ := exists_euler_baseChange_eq_near a (K := K)
    ((baseChange K a).euler - (1 : C.BundleClass K).euler) (by omega)
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (c := r)
    fun h0 ↦ hr (by rw [h0, map_zero])
  let : Algebra R k := χ.toRingHom.toAlgebra
  have : IsScalarTower k R k := .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
  have h1 := hr' k hχ
  have h2 := h
  omega

/-- The class of a point over `k` has degree one. -/
theorem euler_ofPoint_div (p q : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)) :
    (ofPoint C p / ofPoint C q).euler = (1 : C.BundleClass k).euler := by
  have h1 := euler_mul_ofPoint (ofPoint C p / ofPoint C q) q
  have h2 := euler_mul_ofPoint (1 : C.BundleClass k) p
  rw [div_mul_cancel] at h1
  rw [one_mul] at h2
  omega

/-- The difference of a family of points and a fixed point has degree zero. -/
theorem euler_baseChange_ofPoint_div {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [IsReduced R] (p : (C.A₁ →ₐ[k] R) ⊕ (C.A₀ →ₐ[k] R))
    (q : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))
    (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
    (baseChange K (ofPoint C p / baseChange R (ofPoint C q))).euler =
      (1 : C.BundleClass K).euler + 0 := by
  refine euler_baseChange_eq_of_forall_point _ 0 ?_ K
  intro _ _
  rw [map_div, baseChange_ofPoint k p, baseChange_baseChange,
    baseChange_ofPoint k q, euler_ofPoint_div, add_zero]

end ClassicalLanglands.Picard.TwoChartCurve.BundleClass
