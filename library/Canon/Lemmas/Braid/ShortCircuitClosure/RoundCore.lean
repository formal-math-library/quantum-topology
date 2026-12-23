import Canon.Lemmas.Knot.CoordMove
import Canon.Lemmas.Kontsevich.Plat.RoundBraid

/-!
# A closed braid as a round closed braid along any homotopic loop of configurations

Let `K` be the closed braid of a word, a knot, and let `r`, `z` be a loop of configurations that is
homotopic to the loop of the strands of the closed braid.  Then `K` is isotopic to the knot that
runs around the first coordinate axis, at the angle `θ` from the upward vertical towards the
positive second coordinate, at the distance `R - z` from the axis and at the place `2 (n - r)`
along the axis (`Braid.exists_isotopicB_round_of_confHomotopic`).  So the strands go down behind
the axis and come up in front of it, and a strand of larger radius `r` lies further to the left.

This is `Kontsevich.Plat.exists_isotopicB_horizontal` followed by the half turn about the first
axis and by the dilation of the first coordinate by the factor `2`.
-/

open scoped ContDiff Manifold

namespace Braid

/-- **A closed braid is a round closed braid along any homotopic loop of configurations.**  Let
the knot `K` be the closed braid of the word `w` from the base slot `f 0`, and let `r`, `z` be a
loop of configurations homotopic to the loop of the strands of the closed braid, with `z < R`.
Then `K` is isotopic to the knot whose point of parameter `t` is
`(2 (n - r), (R - z) sin θ, (R - z) cos θ)`, where `θ = N t`, the number `N` is the length of the
cycle of the base slot, and `r`, `z` are taken for the strand of the base slot at the angle `θ`. -/
theorem exists_isotopicB_round_of_confHomotopic {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin 1 → Fin n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsClosedBraidFrom w f K) {r z : Fin n → ℝ → ℝ}
    (h : ConfHomotopic (strandPerm w) (fun a θ => (ClosedBraid.strandPos w a θ).1)
      (fun a θ => (ClosedBraid.strandPos w a θ).2) r z) {R : ℝ} (hR : ∀ a θ, z a θ < R) :
    ∃ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB C ∧ ∀ t, C 0 t =
        !₂[2 * ((n : ℝ) - r (f 0) (Function.minimalPeriod (strandPerm w) (f 0) * t)),
          (R - z (f 0) (Function.minimalPeriod (strandPerm w) (f 0) * t)) *
            Real.sin (Function.minimalPeriod (strandPerm w) (f 0) * t),
          (R - z (f 0) (Function.minimalPeriod (strandPerm w) (f 0) * t)) *
            Real.cos (Function.minimalPeriod (strandPerm w) (f 0) * t)] := by
  -- the round closed braid with horizontal axis
  obtain ⟨Λ, iso1, hΛ⟩ := Kontsevich.Plat.exists_isotopicB_horizontal hK h hR
  -- the half turn about the first axis
  have n1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have n2 : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have i12 : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  set L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Λ.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n1 n2 i12 Real.pi).injective 0
    with hL₂
  have iso2 : Λ.IsotopicB L₂ :=
    Knot.Link.isotopic_of_planeRotation_add n1 n2 i12 Real.pi 0 fun i t => rfl
  have e2 : ∀ t, L₂ 0 t = !₂[Λ 0 t 0, -(Λ 0 t 1), -(Λ 0 t 2)] := by
    intro t
    have e : L₂ 0 t = InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ)) Real.pi (Λ 0 t) := by
      show InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ)) Real.pi (Λ 0 t) + 0 = _
      rw [add_zero]
    rw [e, Knot.planeRotation_single_one_two, Real.cos_pi, Real.sin_pi]
    ext q
    fin_cases q <;> simp
  -- the dilation of the first coordinate
  have hx : ContDiff ℝ ∞ fun t => L₂ 0 t 0 := Knot.OneBridge.contDiff_coord L₂ 0
  have hd : ∀ (j : Fin 3) (t : ℝ), deriv (fun τ => L₂ 0 τ j) t = deriv (L₂ 0) t j := by
    intro j t
    have h1 : HasDerivAt (L₂ 0) (deriv (L₂ 0) t) t :=
      ((L₂.contDiff 0).differentiable (by simp) t).hasDerivAt
    exact ((EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t h1).deriv
  obtain ⟨C, iso3, hC⟩ := Knot.Link.exists_isotopic_update_coord L₂ 0
    (f := fun t => 2 * L₂ 0 t 0) (contDiff_const.mul hx)
    (fun t => by simp only [L₂.periodic 0 t])
    (fun s t hst hne => by
      have hne' : L₂ 0 s 0 ≠ L₂ 0 t 0 := by
        intro h0
        refine hne (L₂.injective (i := 0) (j := 0) ?_).2
        ext j
        by_cases hj : j = 0
        · rw [hj]
          exact h0
        · exact hst j hj
      have : (L₂ 0 s 0 - L₂ 0 t 0) * (2 * L₂ 0 s 0 - 2 * L₂ 0 t 0) =
          2 * (L₂ 0 s 0 - L₂ 0 t 0) ^ 2 := by ring
      rw [this]
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hne')
      linarith)
    (fun t ht => by
      have hne : deriv (fun τ => L₂ 0 τ 0) t ≠ 0 := by
        intro h0
        refine L₂.deriv_ne_zero 0 t ?_
        ext j
        by_cases hj : j = 0
        · rw [hj, ← hd, h0]
          rfl
        · rw [← hd, ht j hj]
          rfl
      have h2 : deriv (fun t => 2 * L₂ 0 t 0) t = 2 * deriv (fun τ => L₂ 0 τ 0) t :=
        ((hx.differentiable (by simp) t).hasDerivAt.const_mul 2).deriv
      rw [h2]
      have := sq_pos_of_ne_zero hne
      nlinarith)
  refine ⟨C, (iso1.trans iso2).trans iso3, fun t => ?_⟩
  rw [hC, e2, hΛ]
  ext q
  fin_cases q <;> simp

end Braid
