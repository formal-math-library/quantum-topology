/-
Sobolev spaces of singular connections and Sobolev gauge groups of orbifold bundles along a
surface of cone angle `π`.
-/
import Canon.InstantonFloer.ConeSobolev
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Singular connections and gauge transformations of class `Ľ²_k`

For `k ≥ 3` the orbifold Sobolev space `Ľ²_k` in dimension four consists of continuous sections,
so an element of the completion of the smooth orbifold forms is the field to which a sequence of
smooth forms that is Cauchy in the Sobolev norm converges locally uniformly in the orbifold
charts.  The singular connections of class `Ľ²_k` are the sums of the model connection and these
fields; the gauge transformations of class `Ľ²_k` are the limits, in the same sense, of the smooth
determinant-one gauge transformations.  Those of class `Ľ²_{k+1}` act on the singular connections of
class `Ľ²_k`.

A determinant-one gauge transformation is given in each orbifold chart by a function with values
in the unit quaternions, which are `SU(2)`.  A change of frames `R` in `SO(3)` fixes the real part
of a quaternion and turns its imaginary part by `R`; this is the adjoint action.

## Main definitions

* `InstantonFloer.ConeBundle.sobolevForms B p k`: the `p`-forms of class `Ľ²_k`.
* `InstantonFloer.ConeBundle.smoothGaugeGroup B`: the group `G(P̌)` of smooth gauge
  transformations.
* `InstantonFloer.singularConnectionSpace B k`: the space `C_k(X, Σ, P)`.
* `InstantonFloer.sobolevGaugeGroup B k`: the gauge group `G_k(X, Σ, P)`.
-/

open Matrix Filter Metric MeasureTheory
open scoped ContDiff Topology ENNReal Quaternion

noncomputable section

namespace InstantonFloer

/-- The imaginary part of a quaternion, as a vector of `ℝ³`. -/
def imVector (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- The imaginary part of a product is `a v + b u + u × v` for the real parts `a`, `b` and the
imaginary parts `u`, `v` of the two factors. -/
theorem imVector_mul (p q : ℍ[ℝ]) : imVector (p * q) =
    p.re • imVector q + q.re • imVector p + crossProduct (imVector p) (imVector q) := by
  funext s
  fin_cases s <;> simp [imVector, cross_apply] <;> ring

/-- The real part of a product is `a b - u ⬝ v`. -/
theorem re_mul_imVector (p q : ℍ[ℝ]) :
    (p * q).re = p.re * q.re - imVector p ⬝ᵥ imVector q := by
  simp [imVector, dotProduct, Fin.sum_univ_three]
  ring

/-- A rotation commutes with the cross product and keeps the scalar product. -/
theorem rotation_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (R *ᵥ u) (R *ᵥ v) = R *ᵥ crossProduct u v ∧
      (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have h1 : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ _).1 ho
  have hT : Rᵀ = R.adjugate := by
    calc Rᵀ = Rᵀ * (R * R.adjugate) := by rw [mul_adjugate, hd, one_smul, mul_one]
      _ = R.adjugate := by rw [← mul_assoc, h1, one_mul]
  refine ⟨?_, by rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, h1, vecMul_one]⟩
  have key : crossProduct (R *ᵥ u) (R *ᵥ v) = R.adjugateᵀ *ᵥ crossProduct u v := by
    rw [adjugate_fin_three]
    funext s
    fin_cases s <;> simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [key, ← hT, transpose_transpose]

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

/-- The fields that are limits of smooth orbifold `p`-forms, Cauchy in the norm `Ľ²_{k, Ǎ₁}` and
converging locally uniformly in every orbifold chart, and zero outside the charts.  For `k ≥ 3`
these are the continuous representatives of the elements of `Ľ²_k(X̌; Λ^p ⊗ g_P̌)`.  They form a
linear space; it is written as the span of these limits. -/
def sobolevForms (p k : ℕ) : Submodule ℝ (B.Index → TensorField p) :=
  Submodule.span ℝ {b | (∀ i, ∀ x ∉ B.coverDomain i, b i x = 0) ∧ ∃ a : ℕ → B.forms p,
    Tendsto (fun mn : ℕ × ℕ => B.sobolevNormSq k
      ((a mn.1 : B.Index → TensorField p) - (a mn.2 : B.Index → TensorField p))) atTop (𝓝 0) ∧
    ∀ i idx, TendstoLocallyUniformlyOn
      (fun n x => (a n : B.Index → TensorField p) i x idx) (fun x => b i x idx) atTop
      (B.coverDomain i)}

/-- A 1-form in a chart, read as the four components of a connection form. -/
def components : (B.Index → TensorField 1) →ₗ[ℝ] (B.Index → Coord → Fin 4 → Fin 3 → ℝ) where
  toFun a i x μ := a i x ![μ]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The group `G(P̌)` of smooth determinant-one gauge transformations of the orbifold bundle: in
each orbifold chart a smooth function with values in the unit quaternions, `1` outside the chart,
whose values at two points over one point of `X ∖ S` correspond by the adjoint action of the
change of frames. -/
def smoothGaugeGroup : Subgroup (B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) where
  carrier := {g | (∀ i, ContDiffOn ℝ ∞ (fun x => (g i x : ℍ[ℝ])) (B.coverDomain i)) ∧
    (∀ i, ∀ x ∉ B.coverDomain i, g i x = 1) ∧
    ∀ i j, ∀ x ∈ B.coverDomain i, ∀ y ∈ B.coverDomain j,
      B.coverChart i x = B.coverChart j y → B.coverChart i x ∉ S →
        (g j y : ℍ[ℝ]).re = (g i x : ℍ[ℝ]).re ∧
          imVector (g j y) = B.transition i j x y *ᵥ imVector (g i x)}
  one_mem' := by
    refine ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun i j x _ y _ _ _ => ⟨rfl, ?_⟩⟩
    have h : imVector ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 0 := by
      funext s; fin_cases s <;> simp [imVector]
    simp only [Pi.one_apply, h, mulVec_zero]
  mul_mem' := by
    rintro f g ⟨hf, hf1, hfc⟩ ⟨hg, hg1, hgc⟩
    refine ⟨fun i => (hf i).mul (hg i), fun i x hx => by simp [hf1 i x hx, hg1 i x hx],
      fun i j x hx y hy h hS => ?_⟩
    obtain ⟨a, b⟩ := hfc i j x hx y hy h hS
    obtain ⟨c, d⟩ := hgc i j x hx y hy h hS
    obtain ⟨e₁, e₂⟩ := rotation_mulVec (B.transition_mem i j x hx y hy h hS)
      (imVector (f i x)) (imVector (g i x))
    simp only [Pi.mul_apply, Metric.unitSphere.coe_mul, imVector_mul, re_mul_imVector, a, b, c,
      d, e₁, e₂, mulVec_add, mulVec_smul, and_self]
  inv_mem' := by
    rintro f ⟨hf, hf1, hfc⟩
    have hinv : ∀ u : sphere (0 : ℍ[ℝ]) 1, ((u⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = star (u : ℍ[ℝ]) :=
      fun u => by
        have hu : ‖(u : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
        rw [Metric.unitSphere.coe_inv, inv_eq_of_mul_eq_one_right]
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
        simp
    refine ⟨fun i => ?_, fun i x hx => by simp [hf1 i x hx], fun i j x hx y hy h hS => ?_⟩
    · simp only [Pi.inv_apply, hinv]
      let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
        { toFun := star, map_add' := star_add, map_smul' := fun c q => Quaternion.star_smul c q }
      exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (hf i)
    · obtain ⟨a, b⟩ := hfc i j x hx y hy h hS
      have hs : ∀ q : ℍ[ℝ], imVector (star q) = -imVector q := fun q => by
        funext s; fin_cases s <;> simp [imVector]
      simp only [Pi.inv_apply, hinv, Quaternion.re_star, a, hs, b, mulVec_neg, and_self]

/-- The energy density `|∇^l f|²` of a function on the orbifold, for the Levi-Civita
connection. -/
def scalarEnergyDensity (l : ℕ) (f : B.Index → Coord → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (i : B.Index) (r ∈ B.coverDomain i) (_ : B.coverChart i r = x),
    ENNReal.ofReal (tensorLengthSq (B.metric i r)
      (iterCovDeriv (B.metric i) 0 (fun y (_ : Fin 0 → Fin 4) => ![f i y, 0, 0]) l r))

/-- The square of the `Ľ²_k` distance of two gauge transformations, as sections of the bundle of
quaternions `ℝ ⊕ g_P̌`: the real parts are differentiated as functions and the imaginary parts
by `Ǎ₁`. -/
def gaugeDistSq (k : ℕ) (g h : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) : ℝ≥0∞ :=
  letI : MeasurableSpace X := borel X
  (∑ l ∈ Finset.Iic k, ∫⁻ x in Sᶜ,
    B.scalarEnergyDensity l (fun i r => (g i r : ℍ[ℝ]).re - (h i r : ℍ[ℝ]).re) x ∂B.volume) +
    B.sobolevNormSq k (fun i r (_ : Fin 0 → Fin 4) => imVector (g i r) - imVector (h i r))

end ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}

/-- The space `C_k(X, Σ, P) = {A₁ + a : a ∈ Ľ²_k(X̌; Λ¹ ⊗ g_P̌)}` of singular connections of
the closed pair with the orbifold bundle `B`, whose connection is the reference `Ǎ₁`: connection
forms in the orbifold frames, as an affine subspace.  An element of the completion is given by
its continuous representative, which exists for `k ≥ 3`.

See more: kronheimer-mrowka-unknot-detector p.21
See more: kronheimer-mrowka-unknot-detector p.20; kronheimer-mrowka-unknot-detector p.21
Convention: an element of the completion is given by its continuous representative, the locally uniform limit of a sequence of smooth forms that is Cauchy in `Ľ²_k`; the source fixes `k ≥ 3`, where each has one, and for smaller `k` only those that have one are taken; the connection is written in the orbifold frames of `P̌`, which determines it on `X ∖ Σ`. -/
def singularConnectionSpace (B : ConeBundle X S) (k : ℕ) :
    AffineSubspace ℝ (B.Index → Coord → Fin 4 → Fin 3 → ℝ) :=
  AffineSubspace.mk' B.connection ((B.sobolevForms 1 k).map B.components)

/-- The gauge group `G_k(X, Σ, P)`: the completion, for the `Ľ²_k` topology, of the group `G(P̌)` whose elements are the
smooth determinant-one gauge transformations of the orbifold bundle `B`.  It is the group of the
continuous fields to which sequences in `G(P̌)` that are Cauchy in `Ľ²_k` converge locally
uniformly in the orbifold charts.  The group `G_{k+1}` acts on the connections `C_k`.

See more: kronheimer-mrowka-unknot-detector p.21
See more: kronheimer-mrowka-unknot-detector p.17
See more: kronheimer-mrowka-unknot-detector p.20; kronheimer-mrowka-unknot-detector p.21
Convention: the index is that of the topology, so the source's group is this one for `k + 1`; `SU(2)` is the unit quaternions and `SO(3)` turns their imaginary parts; an element of the completion is given by its continuous representative, which exists for `k ≥ 3`; the limits form a group by the multiplication theorem of `Ľ²_k`, and it is written as the subgroup they generate. -/
def sobolevGaugeGroup (B : ConeBundle X S) (k : ℕ) :
    Subgroup (B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) :=
  Subgroup.closure {g | (∀ i, ∀ x ∉ B.coverDomain i, g i x = 1) ∧
    ∃ gs : ℕ → B.smoothGaugeGroup,
      Tendsto (fun mn : ℕ × ℕ => B.gaugeDistSq k
        (gs mn.1 : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) (gs mn.2)) atTop (𝓝 0) ∧
      ∀ i, TendstoLocallyUniformlyOn
        (fun n x => ((gs n : B.Index → Coord → sphere (0 : ℍ[ℝ]) 1) i x : ℍ[ℝ]))
        (fun x => (g i x : ℍ[ℝ])) atTop (B.coverDomain i)}

end InstantonFloer
