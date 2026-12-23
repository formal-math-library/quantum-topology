/-
Additivity of the degeneration parity along triangles of index zero.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap

/-!
# The degeneration parity along a triangle

Let three families of circles have triangles of index zero, finitely many of each exponent, such
that the configurations over every class of index one are even in number.  Then where some
exponent has an odd number of triangles at `x`, `y`, `v` the parity at `v` is the sum of those at
`x` and `y`: the triangle identity is applied twice.

## Main definitions

* `FloerAnalysis.Degeneration.TriangleInputs`: finiteness, positivity and even configurations.

## Main results

* `FloerAnalysis.Degeneration.parity_add_eq_of_triangles`: additivity.
-/

open scoped Manifold ContDiff Kronecker
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Degeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (α β γ : Fin d → Circle → S) (w : Fin l → S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The triangles of index zero at three generators. -/
abbrev Triangle (x : Gen α β) (y : Gen β γ) (v : Gen α γ) : Type _ :=
  MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
    (x : SymmetricProductSpace S d) y v

/-- The exponent of a class of triangles at the points `w`. -/
def triangleExponent {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (x : SymmetricProductSpace S d) y v) : Fin l →₀ ℕ :=
  exponentOf fun i => IsTriangleMultiplicity (w i) ψ

/-- Finitely many triangles of each exponent, non-negative, and evenly many configurations over
every class of index one. -/
structure TriangleInputs : Prop where
  /-- Each exponent has finitely many triangles. -/
  finite : ∀ x y v (k : Fin l →₀ ℕ),
    Finite {t : Triangle α β γ K x y v // triangleExponent α β γ w t.1.1 = k}
  /-- The triangles are non-negative at the points. -/
  nonneg : ∀ x y v (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      ((x : Gen α β) : SymmetricProductSpace S d) ((y : Gen β γ) : SymmetricProductSpace S d)
      ((v : Gen α γ) : SymmetricProductSpace S d)),
    (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ).Nonempty →
    ∀ i n, IsTriangleMultiplicity (w i) ψ n → 0 ≤ n
  /-- The configurations over a class of index one are even in number. -/
  even : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (x : SymmetricProductSpace S d) y v),
    IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 →
    (Nat.card {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t
      = ψ} : ZMod 2) = 0

variable {α β γ w Jab Jbc Jac K} [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]

/-- **Additivity along triangles of index zero.** -/
theorem parity_add_eq_of_triangles (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hγ : CurveFamily.IsCurveFamily γ)
    (hαβ : CurveFamily.Crosses α β) (hβγ : CurveFamily.Crosses β γ)
    (hαγ : CurveFamily.Crosses α γ) (hab : SquareInputs α β w Jab)
    (hbc : SquareInputs β γ w Jbc) (hac : SquareInputs α γ w Jac)
    (h : TriangleInputs α β γ w Jab Jbc Jac K) {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (k : Fin l →₀ ℕ) (hk : (Nat.card
      {t : Triangle α β γ K x y v // triangleExponent α β γ w t.1.1 = k} : ZMod 2) ≠ 0) :
    parity α β Jab x + parity β γ Jbc y = parity α γ Jac v := by
  classical
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen α γ)
  set F : Matrix (Gen α β × Gen β γ) (Gen α γ) (MvPowerSeries (Fin l) (ZMod 2)) :=
    Matrix.of fun p v => series fun t : Triangle α β γ K p.1 p.2 v =>
      triangleExponent α β γ w t.1.1 with hF
  have hne : F (x, y) v ≠ 0 := fun h0 => hk <| by
    rw [← coeff_series (fun t : Triangle α β γ K x y v => triangleExponent α β γ w t.1.1) k]
    rw [hF, Matrix.of_apply] at h0
    rw [h0, map_zero]
  have hinj : Function.Injective fun r : ZMod 2 => MvPowerSeries.monomial (ones l) r :=
    fun r r' hr => by
      simpa using congrArg (MvPowerSeries.coeff (ones l)) hr
  refine hinj (((MvPowerSeries.monomial (ones l)).map_add _ _).trans (add_eq_of_intertwine
    (matrix_mul_self hα hβ hαβ hab) (matrix_mul_self hβ hγ hβγ hbc)
    (matrix_mul_self hα hγ hαγ hac) ?_ hne))
  refine Matrix.ext fun p c => ?_
  obtain ⟨a, b⟩ := p
  simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib,
    Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, hF, matrix, Matrix.of_apply]
  refine CharTwo.add_eq_zero.1 ?_
  have f₁ := finite_composite (fun a' => hab.finite a a') fun a' => h.finite a' b c
  have f₂ := finite_composite (fun b' => hbc.finite b b') fun b' => h.finite a b' c
  have f₃ := finite_composite (fun c' => h.finite a b c') fun c' => hac.finite c' c
  rw [sum_series_mul_series (fun a' => hab.finite a a') fun a' => h.finite a' b c,
    sum_series_mul_series (fun b' => hbc.finite b b') fun b' => h.finite a b' c,
    sum_series_mul_series (fun c' => h.finite a b c') fun c' => hac.finite c' c,
    series_add f₁ f₂, series_add (finite_elim f₁ f₂) f₃]
  have ua : ∀ i, (∀ k, w i ∉ (range ∘ α) k) ∧ ∀ k, w i ∉ (range ∘ β) k := fun i =>
    notMem_of_mem_offCurves (hab.off i)
  have uc : ∀ i, ∀ k, w i ∉ (range ∘ γ) k := fun i => (notMem_of_mem_offCurves (hac.off i)).2
  have uT : ∀ (a' : Gen α β) (b' : Gen β γ) (c' : Gen α γ)
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        (a' : SymmetricProductSpace S d) b' c') i, ∃! n, IsTriangleMultiplicity (w i) ψ n :=
    fun _ _ _ ψ i => existsUnique_isTriangleMultiplicity (ua i).1 (ua i).2 (uc i) ψ
  refine series_eq_zero_of_fibres
    (MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K a b c)
    (triangleExponent α β γ w) ?_ (finite_elim (finite_elim f₁ f₂) f₃) fun ψ => ?_
  · rintro ((t | t) | t)
    · exact (exponentOf_add (fun i => existsUnique_mult _ (hab.off i)) (uT _ _ _ _)
        (uT _ _ _ _) (hab.nonneg _ _ _ ⟨_, t.2.1.2.2⟩) (h.nonneg _ _ _ _ ⟨_, t.2.2.2.2⟩)
        fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ua i).1 (ua i).2 (uc i) hn hm).symm
    · exact (exponentOf_add (fun i => existsUnique_mult _ (hbc.off i)) (uT _ _ _ _)
        (uT _ _ _ _) (hbc.nonneg _ _ _ ⟨_, t.2.1.2.2⟩) (h.nonneg _ _ _ _ ⟨_, t.2.2.2.2⟩)
        fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ua i).1 (ua i).2 (uc i) hn hm).symm
    · exact (exponentOf_add (uT _ _ _ _) (fun i => existsUnique_mult _ (hac.off i))
        (uT _ _ _ _) (h.nonneg _ _ _ _ ⟨_, t.2.1.2.2⟩) (hac.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)
        fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ua i).1 (ua i).2 (uc i) hn hm).symm
  by_cases h1 : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1
  · exact h.even a b c ψ h1
  · refine Eq.trans (congrArg Nat.cast (Nat.card_eq_zero.2 (.inl ⟨?_⟩))) Nat.cast_zero
    rintro ⟨(t | t) | t, ht⟩
    · exact h1 (ht ▸ Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2)
    · exact h1 (ht ▸ Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2
        t.2.2.1.2)
    · exact h1 (ht ▸ Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2)

end FloerAnalysis.Degeneration
