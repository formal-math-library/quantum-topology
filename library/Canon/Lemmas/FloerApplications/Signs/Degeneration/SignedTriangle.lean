/-
Additivity of the signed degeneration count along triangles of index zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerApplications.Signs.Degeneration.TriangleConfigurations
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Triangle

/-!
# The signed degeneration count along a triangle

With signed ends in all classes the signed series of rigid triangles intertwine the sum of the
two signed matrices, the second with the sign of the degree of the first corner, with the third.
This degree changes along every signed disc of index one, so the cross terms of the square cancel
and the counts of the first two corners add up to that of the third.

## Main results

* `FarFloer.Signs.Degeneration.neg_one_pow_degree_add_eq_zero`: the degree along a signed disc.
* `FarFloer.Signs.Degeneration.finite_glue_fibre`: finitely many configurations over a class.
* `FarFloer.Signs.Degeneration.signedFull_add_eq_of_triangles`: additivity.
-/

open scoped Manifold ContDiff Kronecker
open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerAnalysis.Degeneration (Gen Cls Disc Triangle TriangleInputs SquareInputs exponent
  triangleExponent exponentOf_add existsUnique_mult finite_composite
  finite_elim ones)

noncomputable section

namespace FarFloer.Signs.Degeneration

/-- Where three matrices with diagonal squares are intertwined by a trilinear array and the sign
in front of the second changes along the entries of the first, the diagonal entries add along the
non-zero entries of the array. -/
theorem add_eq_of_signed_intertwine {R G G' G'' : Type*} [CommRing R] [NoZeroDivisors R]
    [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype G''] [DecidableEq G'']
    {A : Matrix G G R} {B : Matrix G' G' R} {C : Matrix G'' G'' R} {F : Matrix (G × G') G'' R}
    {κ u : G → R} {u' : G' → R} {u'' : G'' → R} (hκ : ∀ x, κ x * κ x = 1)
    (hflip : ∀ x x', A x x' ≠ 0 → κ x + κ x' = 0) (hA : A * A = Matrix.diagonal u)
    (hB : B * B = Matrix.diagonal u') (hC : C * C = Matrix.diagonal u'')
    (hF : (A ⊗ₖ (1 : Matrix G' G' R) + Matrix.diagonal κ ⊗ₖ B) * F = F * C)
    {x : G} {y : G'} {v : G''} (h : F (x, y) v ≠ 0) : u x + u' y = u'' v := by
  refine FloerAnalysis.Degeneration.eq_of_intertwine (u := fun p : G × G' => u p.1 + u' p.2) ?_ hC
    hF h
  have hAE : A * Matrix.diagonal κ + Matrix.diagonal κ * A = 0 := Matrix.ext fun i j => by
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply,
      mul_comm (κ i), ← mul_add, add_comm (κ j)]
    by_cases hij : A i j = 0
    · rw [hij, zero_mul]
    · rw [hflip i j hij, mul_zero]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hA, hB, Matrix.diagonal_mul_diagonal, hκ]
  rw [add_assoc, ← add_assoc ((A * Matrix.diagonal κ) ⊗ₖ B), ← Matrix.add_kronecker, hAE,
    Matrix.zero_kronecker, zero_add, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add]
  simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {α β γ : Fin d → Circle → S} {w : Fin l → S}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ α)) (torus (range ∘ β))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ β)) (torus (range ∘ γ))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ α)) (torus (range ∘ γ))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

variable (o) in
/-- **The degree changes along a signed disc of index one.** -/
theorem neg_one_pow_degree_add_eq_zero {x x' : Gen α β} {φ : Cls α β x x'}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (h : oab.diskSign (x := x) (y := x') Jab φ O ≠ 0) :
    (-1 : ℤ) ^ (o.degree x).val + (-1) ^ (o.degree x').val = 0 := by
  obtain ⟨ε, -, -, u, -, r, b, hr, -, -, hm, hn, hb, -⟩ : ∃ ε, oab.HasDiskSign Jab φ O ε := by
    by_contra hne
    push Not at hne
    exact h (by simp [CoherentOrientation.diskSign, hne])
  rw [o.isTriangleDegree.of_framing φ r b hr.1 hb, hm, hn, zero_add, Nat.cast_one]
  generalize o.degree x' = c
  fin_cases c <;> decide

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] in
/-- **The exponents of a configuration add** up to that of the class that it splices to. -/
theorem configurationExponent_eq (hab : SquareInputs α β w Jab) (hbc : SquareInputs β γ w Jbc)
    (hac : SquareInputs α γ w Jac) (h : TriangleInputs α β γ w Jab Jbc Jac K) {x : Gen α β}
    {y : Gen β γ} {v : Gen α γ}
    (t : MinusTriangle.Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v) :
    Sum.elim (Sum.elim
        (fun t => exponent α β w t.2.1.1.1 + triangleExponent α β γ w t.2.2.1.1)
        fun t => exponent β γ w t.2.1.1.1 + triangleExponent α β γ w t.2.2.1.1)
      (fun t => triangleExponent α β γ w t.2.1.1.1 + exponent α γ w t.2.2.1.1) t =
      triangleExponent α β γ w
        (MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t) := by
  have ua : ∀ i, (∀ k, w i ∉ (range ∘ α) k) ∧ ∀ k, w i ∉ (range ∘ β) k := fun i =>
    notMem_of_mem_offCurves (hab.off i)
  have uc : ∀ i, ∀ k, w i ∉ (range ∘ γ) k := fun i => (notMem_of_mem_offCurves (hac.off i)).2
  have uT : ∀ (a' : Gen α β) (b' : Gen β γ) (c' : Gen α γ)
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        (a' : SymmetricProductSpace S d) b' c') i, ∃! n, IsTriangleMultiplicity (w i) ψ n :=
    fun _ _ _ ψ i => existsUnique_isTriangleMultiplicity (ua i).1 (ua i).2 (uc i) ψ
  rcases t with (t | t) | t
  · exact (exponentOf_add (fun i => existsUnique_mult _ (hab.off i)) (uT _ _ _ _)
      (uT _ _ _ _) (hab.nonneg _ _ _ ⟨_, t.2.1.2.2⟩) (h.nonneg _ _ _ _ ⟨_, t.2.2.2.2⟩)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ua i).1 (ua i).2 (uc i) hn hm).symm
  · exact (exponentOf_add (fun i => existsUnique_mult _ (hbc.off i)) (uT _ _ _ _)
      (uT _ _ _ _) (hbc.nonneg _ _ _ ⟨_, t.2.1.2.2⟩) (h.nonneg _ _ _ _ ⟨_, t.2.2.2.2⟩)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ua i).1 (ua i).2 (uc i) hn hm).symm
  · exact (exponentOf_add (uT _ _ _ _) (fun i => existsUnique_mult _ (hac.off i))
      (uT _ _ _ _) (h.nonneg _ _ _ _ ⟨_, t.2.1.2.2⟩) (hac.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ua i).1 (ua i).2 (uc i) hn hm).symm

variable [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] in
/-- The configurations over one class are finitely many. -/
theorem finite_glue_fibre (hab : SquareInputs α β w Jab) (hbc : SquareInputs β γ w Jbc)
    (hac : SquareInputs α γ w Jac) (h : TriangleInputs α β γ w Jab Jbc Jac K) {x : Gen α β}
    {y : Gen β γ} {v : Gen α γ}
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (x : SymmetricProductSpace S d) y v) :
    Finite {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t
      = ψ} := by
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen α γ)
  have := finite_elim
    (finite_elim (finite_composite (fun a' => hab.finite x a') fun a' => h.finite a' y v)
      (finite_composite (fun b' => hbc.finite y b') fun b' => h.finite x b' v))
    (finite_composite (fun c' => h.finite x y c') fun c' => hac.finite c' v)
    (triangleExponent α β γ w ψ)
  exact Finite.of_injective (β := {t // _ = triangleExponent α β γ w ψ}) (fun t =>
    ⟨t.1, (configurationExponent_eq hab hbc hac h t.1).trans (congrArg _ t.2)⟩)
    fun t t' e => Subtype.ext (congrArg Subtype.val e :)

/-- **Additivity along triangles of index zero.**  Where some exponent has a non-zero signed number
of triangles at `x`, `y`, `v`, the signed count at `v` is the sum of those at `x` and `y`. -/
theorem signedFull_add_eq_of_triangles
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hγ : CurveFamily.IsCurveFamily γ) (hαβ : CurveFamily.Crosses α β)
    (hβγ : CurveFamily.Crosses β γ) (hαγ : CurveFamily.Crosses α γ)
    (hab : SquareInputs α β w Jab) (hbc : SquareInputs β γ w Jbc) (hac : SquareInputs α γ w Jac)
    (pab : HasSignedPairs α β oab Jab) (pbc : HasSignedPairs β γ obc Jbc)
    (pac : HasSignedPairs α γ oac Jac) (h : TriangleInputs α β γ w Jab Jbc Jac K)
    (hs : HasSignedClassBreakings o K) {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (k : Fin l →₀ ℕ)
    (hk : ∑ᶠ t : {t : Triangle α β γ K x y v // triangleExponent α β γ w t.1.1 = k},
      o.triangleSign (x := x) (y := y) (v := v) K t.1.1.1 t.1.2.1 ≠ 0) :
    signedFull α β oab Jab x + signedFull β γ obc Jbc y = signedFull α γ oac Jac v := by
  classical
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen α γ)
  set F : Matrix (Gen α β × Gen β γ) (Gen α γ) (MvPowerSeries (Fin l) ℤ) :=
    Matrix.of fun p v => signedSeries
      (fun t : Triangle α β γ K p.1 p.2 v => triangleExponent α β γ w t.1.1)
      fun t => o.triangleSign (x := p.1) (y := p.2) (v := v) K t.1.1 t.2.1 with hF
  have hne : F (x, y) v ≠ 0 := fun h0 => hk <| by
    rw [← coeff_signedSeries (fun t : Triangle α β γ K x y v => triangleExponent α β γ w t.1.1)
      (fun t => o.triangleSign (x := x) (y := y) (v := v) K t.1.1 t.2.1) k]
    rw [hF, Matrix.of_apply] at h0
    rw [h0, map_zero]
  set κ : Gen α β → MvPowerSeries (Fin l) ℤ := fun a => ((-1 : ℤ) ^ (o.degree a).val :) with hκ
  have hinj : Function.Injective fun r : ℤ => MvPowerSeries.monomial (ones l) r :=
    fun r r' hr => by simpa using congrArg (MvPowerSeries.coeff (ones l)) hr
  refine hinj (((MvPowerSeries.monomial (ones l)).map_add _ _).trans
    (add_eq_of_signed_intertwine (κ := κ) (fun a => ?_) (fun a a' ha => ?_)
      (signedMatrix_mul_self hα hβ hαβ hab pab) (signedMatrix_mul_self hβ hγ hβγ hbc pbc)
      (signedMatrix_mul_self hα hγ hαγ hac pac) ?_ hne))
  · simp only [hκ, ← Int.cast_mul, ← mul_pow, neg_mul_neg, mul_one, one_pow, Int.cast_one]
  · obtain ⟨k', hk'⟩ : ∃ k', MvPowerSeries.coeff k' (signedMatrix α β oab Jab w a a') ≠ 0 := by
      by_contra! h0
      exact ha (MvPowerSeries.ext fun k' => (h0 k').trans (map_zero _).symm)
    simp only [signedMatrix, Matrix.of_apply, coeff_signedSeries] at hk'
    obtain ⟨t, ht⟩ : ∃ t : {t : Disc α β Jab a a' // exponent α β w t.1.1 = k'},
        discSign oab Jab t.1 ≠ 0 := by
      by_contra! h0
      exact hk' (finsum_eq_zero_of_forall_eq_zero h0)
    simp only [hκ, ← Int.cast_add, neg_one_pow_degree_add_eq_zero o ht, Int.cast_zero]
  refine Matrix.ext fun p c => ?_
  obtain ⟨a, b⟩ := p
  simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, hκ, hF, signedMatrix, Matrix.of_apply,
    ← zsmul_eq_mul, smul_mul_assoc, ← Finset.smul_sum]
  have f₁ := finite_composite (fun a' => hab.finite a a') fun a' => h.finite a' b c
  have f₂ := finite_composite (fun b' => hbc.finite b b') fun b' => h.finite a b' c
  have f₃ := finite_composite (fun c' => h.finite a b c') fun c' => hac.finite c' c
  rw [sum_signedSeries_mul_signedSeries _ _ (fun a' => hab.finite a a') fun a' => h.finite a' b c,
    sum_signedSeries_mul_signedSeries _ _ (fun b' => hbc.finite b b') fun b' => h.finite a b' c,
    sum_signedSeries_mul_signedSeries _ _ (fun c' => h.finite a b c') fun c' => hac.finite c' c,
    ← signedSeries_smul f₂, ← sub_eq_zero, sub_eq_add_neg,
    ← neg_one_zsmul (signedSeries _ fun t : Σ c' : Gen α γ, _ × _ => _), ← signedSeries_smul f₃,
      signedSeries_add _ _ f₁ f₂,
    signedSeries_add _ _ (finite_elim f₁ f₂) f₃]
  refine signedSeries_eq_zero_of_fibres
    (MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K a b c)
    (triangleExponent α β γ w) (configurationExponent_eq hab hbc hac h)
    (finite_elim (finite_elim f₁ f₂) f₃) fun ψ => ?_
  by_cases h1 : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1
  · refine Eq.trans (finsum_congr fun t => ?_) (hs a b c ψ h1)
    obtain ⟨(t | t) | t, -⟩ := t <;>
      simp [classConfigurationSign, configurationSign, discSign]
  · refine @finsum_of_isEmpty _ _ _ ⟨?_⟩ _
    rintro ⟨(t | t) | t, ht⟩
    · exact h1 (ht ▸ Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2)
    · exact h1 (ht ▸ Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2
        t.2.2.1.2)
    · exact h1 (ht ▸ Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2)

end FarFloer.Signs.Degeneration

end
