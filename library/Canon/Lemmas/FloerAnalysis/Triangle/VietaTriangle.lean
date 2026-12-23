/-
The Maslov index of triangles in the symmetric square of the plane, from angle functions of the
three tori.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.Triangle.TriangleTurning
import Canon.Lemmas.HeegaardFloer.VietaDiagonal

/-!
# Triangles in the symmetric square of the plane

In the symmetric square `ℂ²` of the plane, given by the sum and the product of a pair, let each of
three tori have an angle function: twice an argument of its tangent planes, as a continuous
function on the torus.  Then the turns of the tori along the three edges of a Whitney triangle are
the differences of these functions at its vertices, and so is its index, up to the corner angles.

## Main result

* `FloerAnalysis.hasTriangleIndex_iff_of_isTorusAngle`: the index of a Whitney triangle.
-/

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
  HeegaardFloer.VietaModel
open scoped Real

namespace FloerAnalysis

/-- The three edges of a Whitney triangle, by the angles of the points of the circle. -/
theorem edges_of_isWhitneyTriangle {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    (∀ t ∈ Icc (-(π / 2)) (π / 2), u (circlePt t) ∈ Tα) ∧
      (∀ t ∈ Icc (π / 2) π, u (circlePt t) ∈ Tγ) ∧
      ∀ t ∈ Icc π (3 * π / 2), u (circlePt t) ∈ Tβ := by
  have hπ := Real.pi_pos
  obtain ⟨-, -, -, ha, hb, hc⟩ := h
  refine ⟨fun t ht => ha _ (norm_circlePt t) ?_, fun t ht => hc _ (norm_circlePt t) ?_ ?_,
    fun t ht => hb _ (norm_circlePt t) ?_ ?_⟩
  · rw [re_circlePt]; exact cos_nonneg_of_mem ht
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩
  · rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩
  · rw [im_circlePt, ← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])

/-- In the standard trivialisation an angle function of a torus measures its turn along an arc. -/
theorem isBoundaryAngle_of_isTorusAngle {c : Fin 2 → Set ℂ} {g : (Fin 2 → ℂ) → ℝ}
    (hc : IsTorusAngle c g) {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)} {t₀ t₁ : ℝ}
    (hU : ∀ t ∈ Icc t₀ t₁, U (circlePt t) ∈ torus.model vieta c) :
    IsBoundaryAngle vieta c U (fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) t₀ t₁
      fun t => g (U (circlePt t)) := by
  have hP : ∀ t ∈ Icc t₀ t₁, ∃ P : Fin 2 → ℂ, (∀ k, P k ∈ c k) ∧ vieta P = U (circlePt t) := hU
  choose! P hP using hP
  have hτ := fun t ht => (hc (P t) (hP t ht).1).2.2
  choose! τ hτ using hτ
  refine isBoundaryAngle_of (P := P) (τ := τ) (continuousOn_of_isTorusAngle hc hU) fun t ht =>
    ⟨(hP t ht).2, fun k => ⟨(hP t ht).1 k, (hτ t ht).1 k⟩, ?_⟩
  rw [← (hP t ht).2]
  exact (hτ t ht).2

/-- **The index of a triangle in the symmetric square.**  For three tori with angle functions `ga`,
`gb`, `gc` and vertices with only one corner angle each, `2π` times the index of a Whitney triangle
is the sum of the increases of the angle functions along its edges and of twice the corner angles,
those at the incoming vertices with the sign `-1`. -/
theorem hasTriangleIndex_iff_of_isTorusAngle {a b c : Fin 2 → Set ℂ} {x y v : Fin 2 → ℂ}
    {ga gb gc : (Fin 2 → ℂ) → ℝ} {Θx Θy Θv : ℝ} (ha : IsTorusAngle a ga) (hb : IsTorusAngle b gb)
    (hc : IsTorusAngle c gc) (hx : ∀ Θ, IsCornerAngle vieta a b x Θ ↔ Θ = Θx)
    (hy : ∀ Θ, IsCornerAngle vieta b c y Θ ↔ Θ = Θy)
    (hv : ∀ Θ, IsCornerAngle vieta a c v Θ ↔ Θ = Θv) {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyTriangle (torus.model vieta a) (torus.model vieta b) (torus.model vieta c)
      x y v U) {μ : ℤ} :
    HasTriangleIndex vieta a b c x y v U μ ↔
      2 * π * μ = (ga v - ga x) + (gc y - gc v) + (gb x - gb y) + 2 * (Θv - Θx - Θy) := by
  obtain ⟨hUa, hUc, hUb⟩ := edges_of_isWhitneyTriangle hU
  have e1 : U (circlePt (-(π / 2))) = x := hU.1 _ coe_circlePt_neg_pi_div_two
  have e2 : U (circlePt (π / 2)) = v := hU.2.2.1 _ coe_circlePt_pi_div_two
  have e3 : U (circlePt π) = y := hU.2.1 _ (by rw [coe_circlePt, Complex.exp_pi_mul_I])
  have e4 : U (circlePt (3 * π / 2)) = x := hU.1 _ coe_circlePt_three_pi_div_two
  have hexp : ∀ {c : Fin 2 → Set ℂ} {g : (Fin 2 → ℂ) → ℝ} (_ : IsTorusAngle c g)
      {Ψ : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
      (_ : IsBoundaryAngle vieta c U Ψ t₀ t₁ ϑ), ∀ t ∈ Icc t₀ t₁,
      Complex.exp ((ϑ t - g (U (circlePt t)) : ℝ) * I) =
        ((Ψ (Complex.exp (t * I))).det / ‖(Ψ (Complex.exp (t * I))).det‖) ^ 2 :=
    fun hc _ _ _ _ h t ht => exp_eq_of_isBoundaryAngle h ht fun P τ hP hτ =>
      hP ▸ (hc P fun k => (hτ k).1).2.1 τ fun k => (hτ k).2
  constructor
  · rintro ⟨Ψ, ϑa, ϑb, ϑc, Θx', Θy', Θv', hΨ, hϑa, hϑc, hϑb, hx', hy', hv', hμ⟩
    have key := TriangleTurning.sub_add_sub_add_sub_eq_zero (continuousOn_det hΨ)
      (fun z hz => det_ne_zero hΨ hz)
      (hϑa.1.sub (continuousOn_of_isTorusAngle ha hUa))
      (hϑc.1.sub (continuousOn_of_isTorusAngle hc hUc))
      (hϑb.1.sub (continuousOn_of_isTorusAngle hb hUb))
      (hexp ha hϑa) (hexp hc hϑc) (hexp hb hϑb)
    simp only [Pi.sub_apply, e1, e2, e3, e4] at key
    rw [hμ, (hx _).1 hx', (hy _).1 hy', (hv _).1 hv']
    linarith
  · intro hμ
    refine ⟨fun _ => ContinuousLinearMap.id ℂ _, _, _, _, Θx, Θy, Θv,
      (isTrivialization_iff _ _).2 fun z _ => ⟨⟨ContinuousLinearMap.id ℂ _, by simp⟩,
        continuousWithinAt_const⟩, isBoundaryAngle_of_isTorusAngle ha hUa,
      isBoundaryAngle_of_isTorusAngle hc hUc, isBoundaryAngle_of_isTorusAngle hb hUb,
      (hx _).2 rfl, (hy _).2 rfl, (hv _).2 rfl, ?_⟩
    rw [hμ, e1, e2, e3, e4]

end FloerAnalysis
