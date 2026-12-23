/-
Fibre products of a flat projection and a map of the plane.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Fibre products over the plane

Let `f : ℝ³ × ℝ² → ℝ²` be a piecewise-linear map that is the projection off a bounded set and a
coordinate near its zeros, and let `φ` be a map of the plane. The pairs of points with equal values
form a subset of `ℝ⁵ × ℝ²` that is flat far out. Where `φ` vanishes, its fibre is the set of zeros
of `f`.

## Main definitions

* `KirbySiebenmann.HasStraightSection f x`: the map `f` is a coordinate along straight directions
  near `x`.
* `KirbySiebenmann.IsFlatProjection f`: the hypotheses on `f`.
* `KirbySiebenmann.fibreProduct f φ`.
-/

open Set Filter Topology

namespace KirbySiebenmann

/-- Near `x` the map `f` is a **coordinate along straight directions**. -/
def HasStraightSection {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∃ s : F →ₗ[ℝ] E, ∀ᶠ y in 𝓝 (x, (0 : F)), f (y.1 + s y.2) = f y.1 + y.2

/-- A piecewise-linear map `ℝ³ × ℝ² → ℝ²` that is the **projection** off a bounded set, and a
coordinate near each of its zeros. -/
structure IsFlatProjection (f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop where
  continuous : Continuous f
  selection : ∀ x, PL.IsAffineSelectionAt id f x
  exists_eq : ∃ R : ℝ, ∀ a z, (∃ i, 1 ≤ |a i|) ∨ R ≤ ‖z‖ → f (a, z) = z
  hasStraightSection : ∀ x, f x = 0 → HasStraightSection f x

/-- The **fibre product** of `f` and `φ`. The point `(x, v)` stands for the points
`(x₀, x₁, x₄; φ (x₂, x₃) + v)` of `ℝ³ × ℝ²` and `(x₂, x₃)` of the plane, so that `v = 0` where `f`
is the projection. -/
def fibreProduct (f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    Set ((Fin 5 → ℝ) × (Fin 2 → ℝ)) :=
  {p | f (![p.1 0, p.1 1, p.1 4], φ ![p.1 2, p.1 3] + p.2) = φ ![p.1 2, p.1 3]}

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- The fibre product as the set of pairs with equal values. -/
def fibreProductHomeo (hφ : Continuous φ) :
    fibreProduct f φ ≃ₜ {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2} where
  toFun p := ⟨((![p.1.1 0, p.1.1 1, p.1.1 4], φ ![p.1.1 2, p.1.1 3] + p.1.2),
    ![p.1.1 2, p.1.1 3]), p.2⟩
  invFun q := ⟨(![q.1.1.1 0, q.1.1.1 1, q.1.2 0, q.1.2 1, q.1.1.1 2], q.1.1.2 - φ q.1.2), by
    have h2 (s : Fin 2 → ℝ) : ![s 0, s 1] = s := by ext i; fin_cases i <;> rfl
    have h3 (s : Fin 3 → ℝ) : ![s 0, s 1, s 2] = s := by ext i; fin_cases i <;> rfl
    have h : f q.1.1 = φ q.1.2 := q.2
    simpa [fibreProduct, h2, h3] using h⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext i
      fin_cases i <;> rfl
    · simp
  right_inv q := by
    have h2 (s : Fin 2 → ℝ) : ![s 0, s 1] = s := by ext i; fin_cases i <;> rfl
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
    · ext i
      fin_cases i <;> rfl
    · simp [h2]
    · simp [h2]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun p : fibreProduct f φ => ![p.1.1 2, p.1.1 3] := by fun_prop
    exact ((by fun_prop : Continuous fun p : fibreProduct f φ =>
      ![p.1.1 0, p.1.1 1, p.1.1 4]).prodMk ((hφ.comp h).add (by fun_prop))).prodMk h
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

end KirbySiebenmann
