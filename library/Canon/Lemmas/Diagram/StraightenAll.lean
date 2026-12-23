/-
Straightening all crossings of a plane diagram by one isotopy of the plane.
-/
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Reidemeister.PlaneLines

/-!
# Straightening all crossings of a plane diagram

An isotopy of the plane makes the two branches through every crossing of a plane diagram straight
near the crossing, run at constant speed, all crossings at once.

Near a crossing `p` with branches `c₁`, `c₂` the map `p + a v₁ + b v₂ ↦ c₁ a + c₂ b - p`, with
`v₁`, `v₂` the velocities of the branches at `p`, fixes `p` and has the identity as derivative
there.  Its difference from the identity, cut off near `p`, has a small Lipschitz constant and
vanishes away from `p`; the sum of these differences over all crossings is a map `G` of Lipschitz
constant `1 / 2`, and the inverse of `x ↦ x + G x` is the end of a smooth family of
diffeomorphisms starting at the identity.  It carries each branch through a crossing, near the
crossing, to the straight line through the crossing run with the velocity of the branch.

## Main results

* `SmoothPerturbation.exists_lipschitzWith_eq_near_of_pos`: cutting off a map with vanishing first
  jet, with a prescribed Lipschitz constant and a prescribed support.
* `Diagram.PlaneDiagram.exists_numberedIsotopic_straight`: every plane diagram is carried by an
  isotopy of the plane to a diagram whose branches through the crossings are straight near them.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Metric

noncomputable section

namespace SmoothPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutting off a map with vanishing first jet, with control.** A smooth map `h` of a
finite-dimensional normed space that vanishes at `a` together with its derivative agrees on a
closed ball about `a`, of radius at most `R`, with a smooth map which has the prescribed
Lipschitz constant `c > 0` and vanishes at the points at distance at least `R` from `a`. -/
theorem exists_lipschitzWith_eq_near_of_pos {h : E → E} (hh : ContDiff ℝ ∞ h) {a : E}
    (ha : h a = 0) (hd : fderiv ℝ h a = 0) {c : ℝ≥0} (hc : 0 < c) {R : ℝ} (hR : 0 < R) :
    ∃ δ, 0 < δ ∧ δ ≤ R ∧ ∃ g : E → E, ContDiff ℝ ∞ g ∧ LipschitzWith c g ∧
      (∀ z, dist z a ≤ δ → g z = h z) ∧ ∀ z, R ≤ dist z a → g z = 0 := by
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ :=
    PlaneDiffeo.exists_lipschitz_cutoff (E := E) one_pos one_lt_two
  have hKpos : (0 : ℝ≥0) < 1 + 2 * K := by positivity
  have hcpos : 0 < c / (1 + 2 * K) := div_pos hc hKpos
  have hcont : ContinuousAt (fderiv ℝ h) a := (hh.continuous_fderiv (by simp)).continuousAt
  have hsmall : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ h z‖₊ ≤ c / (1 + 2 * K) := by
    have h' : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ h z‖₊ < c / (1 + 2 * K) := by
      refine hcont.nnnorm.eventually_lt continuousAt_const ?_
      rw [hd, nnnorm_zero]
      exact hcpos
    exact h'.mono fun z hz => hz.le
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  have hδ : 0 < min (r / 3) (R / 2) := lt_min (by positivity) (by positivity)
  have hδr : min (r / 3) (R / 2) ≤ r / 3 := min_le_left _ _
  have hδR : min (r / 3) (R / 2) ≤ R / 2 := min_le_right _ _
  have hsub : closedBall a (2 * min (r / 3) (R / 2)) ⊆ ball a r := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hLip : LipschitzOnWith (c / (1 + 2 * K)) h (closedBall a (2 * min (r / 3) (R / 2))) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hh.differentiable (by simp) z)
      (fun z hz => hball z (hsub hz)) (convex_closedBall a _)
  have hL := PlaneDiffeo.lipschitzWith_cutoff_smul_of_lipschitzOnWith (D := h) hδ hK h0 hb ha hLip
  rw [div_mul_cancel₀ c hKpos.ne'] at hL
  refine ⟨min (r / 3) (R / 2), hδ, hδR.trans (by linarith),
    fun z => χ ((min (r / 3) (R / 2))⁻¹ • (z - a)) • h z, ?_, hL, fun z hz => ?_, fun z hz => ?_⟩
  · exact (hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)).smul hh
  · have e : χ ((min (r / 3) (R / 2))⁻¹ • (z - a)) = 1 := by
      refine h1 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, inv_mul_le_iff₀ hδ]
      linarith
    simp only [e, one_smul]
  · have e : χ ((min (r / 3) (R / 2))⁻¹ • (z - a)) = 0 := by
      refine h0 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm,
        le_inv_mul_iff₀ hδ]
      linarith
    simp only [e, zero_smul]

end SmoothPerturbation

namespace Diagram

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ ρ > 0, ∀ i, ρ ≤ ε i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, h₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀, hε i₀, h₀⟩

/-- The determinant with a fixed second vector is a smooth function of the first vector. -/
theorem contDiff_planeDet_left (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => planeDet w v := by
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
    contDiff_euclidean.1 contDiff_id 1
  exact (h0.mul contDiff_const).sub (h1.mul contDiff_const)

/-- The determinant with a fixed first vector is a smooth function of the second vector. -/
theorem contDiff_planeDet_right (u : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => planeDet u w := by
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
    contDiff_euclidean.1 contDiff_id 1
  exact (contDiff_const.mul h1).sub (contDiff_const.mul h0)

/-- **The curving map at a crossing.**  Let `c₁`, `c₂` be smooth curves of the plane through one
point `p` at the parameter `0`, with linearly independent velocities `v₁`, `v₂` there.  There is
a smooth map `h` of the plane which vanishes at `p` together with its derivative such that
`z ↦ z + h z` carries the straight line `p + t v₁` to the curve `c₁` and the straight line
`p + t v₂` to the curve `c₂`, with their parameters. -/
theorem exists_curving_map {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)} (hc₁ : ContDiff ℝ ∞ c₁)
    (hc₂ : ContDiff ℝ ∞ c₂) (h0 : c₁ 0 = c₂ 0)
    (hdet : planeDet (deriv c₁ 0) (deriv c₂ 0) ≠ 0) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ h ∧ h (c₁ 0) = 0 ∧
      fderiv ℝ h (c₁ 0) = 0 ∧
      (∀ t : ℝ, c₁ 0 + t • deriv c₁ 0 + h (c₁ 0 + t • deriv c₁ 0) = c₁ t) ∧
      ∀ t : ℝ, c₁ 0 + t • deriv c₂ 0 + h (c₁ 0 + t • deriv c₂ 0) = c₂ t := by
  set p := c₁ 0 with hp
  set v₁ := deriv c₁ 0 with hv₁
  set v₂ := deriv c₂ 0 with hv₂
  -- the coordinates of `z - p` in the basis `v₁`, `v₂`
  let A : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => planeDet (z - p) v₂ / planeDet v₁ v₂
  let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => planeDet v₁ (z - p) / planeDet v₁ v₂
  have hA : ContDiff ℝ ∞ A :=
    ((contDiff_planeDet_left v₂).comp (contDiff_id.sub contDiff_const)).div_const _
  have hB : ContDiff ℝ ∞ B :=
    ((contDiff_planeDet_right v₁).comp (contDiff_id.sub contDiff_const)).div_const _
  have hA1 : ∀ t : ℝ, A (p + t • v₁) = t := fun t => by
    simp only [A, add_sub_cancel_left, Reidemeister.planeDet_smul_left]
    exact mul_div_cancel_right₀ t hdet
  have hA2 : ∀ t : ℝ, A (p + t • v₂) = 0 := fun t => by
    simp only [A, add_sub_cancel_left, Reidemeister.planeDet_smul_left,
      Reidemeister.planeDet_self, mul_zero, zero_div]
  have hB1 : ∀ t : ℝ, B (p + t • v₁) = 0 := fun t => by
    simp only [B, add_sub_cancel_left, Reidemeister.planeDet_smul_right,
      Reidemeister.planeDet_self, mul_zero, zero_div]
  have hB2 : ∀ t : ℝ, B (p + t • v₂) = t := fun t => by
    simp only [B, add_sub_cancel_left, Reidemeister.planeDet_smul_right]
    exact mul_div_cancel_right₀ t hdet
  have hAp : A p = 0 := by simpa using hA2 0
  have hBp : B p = 0 := by simpa using hB1 0
  -- the curves minus their tangent lines
  let r₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c₁ t - p - t • v₁
  let r₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c₂ t - p - t • v₂
  have hr₁ : ContDiff ℝ ∞ r₁ := (hc₁.sub contDiff_const).sub (contDiff_id.smul contDiff_const)
  have hr₂ : ContDiff ℝ ∞ r₂ := (hc₂.sub contDiff_const).sub (contDiff_id.smul contDiff_const)
  have hr₁0 : r₁ 0 = 0 := by simp [r₁, hp]
  have hr₂0 : r₂ 0 = 0 := by
    show c₂ 0 - p - (0 : ℝ) • v₂ = 0
    rw [← h0, sub_self, zero_smul, sub_zero]
  have hd₁ : HasDerivAt r₁ 0 0 := by
    have h : HasDerivAt r₁ (deriv c₁ 0 - (1 : ℝ) • v₁) 0 :=
      ((hc₁.differentiable (by simp) 0).hasDerivAt.sub_const p).sub
        ((hasDerivAt_id (0 : ℝ)).smul_const v₁)
    rw [one_smul, hv₁, sub_self] at h
    exact h
  have hd₂ : HasDerivAt r₂ 0 0 := by
    have h : HasDerivAt r₂ (deriv c₂ 0 - (1 : ℝ) • v₂) 0 :=
      ((hc₂.differentiable (by simp) 0).hasDerivAt.sub_const p).sub
        ((hasDerivAt_id (0 : ℝ)).smul_const v₂)
    rw [one_smul, hv₂, sub_self] at h
    exact h
  refine ⟨fun z => r₁ (A z) + r₂ (B z), (hr₁.comp hA).add (hr₂.comp hB), ?_, ?_, fun t => ?_,
    fun t => ?_⟩
  · simp only [hAp, hBp, hr₁0, hr₂0, add_zero]
  · have e₁ : HasFDerivAt (fun z => r₁ (A z))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin 2))).comp
          (fderiv ℝ A p)) p := by
      have hd : HasDerivAt r₁ 0 (A p) := by rw [hAp]; exact hd₁
      exact HasFDerivAt.comp p hd.hasFDerivAt (hA.differentiable (by simp) p).hasFDerivAt
    have e₂ : HasFDerivAt (fun z => r₂ (B z))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin 2))).comp
          (fderiv ℝ B p)) p := by
      have hd : HasDerivAt r₂ 0 (B p) := by rw [hBp]; exact hd₂
      exact HasFDerivAt.comp p hd.hasFDerivAt (hB.differentiable (by simp) p).hasFDerivAt
    have e : fderiv ℝ (fun z => r₁ (A z) + r₂ (B z)) p = _ := (e₁.add e₂).fderiv
    rw [e]
    ext w : 1
    simp
  · simp only [hA1, hB1, hr₂0, add_zero, r₁]
    abel
  · simp only [hA2, hB2, hr₁0, zero_add, r₂]
    abel

namespace PlaneDiagram

variable {n : ℕ}

/-- **Straightening all crossings.**  Every plane diagram `D` is carried by an isotopy of the
plane, which keeps the parameters and the overcrossings, to a diagram `D'` whose branches through
the crossings are straight near them and run at constant speed: there is `ρ > 0` such that at
every parameter point `(i, θ)` of a crossing of `D'` the curve is
`D' i (θ + ϑ) = D' i θ + ϑ • deriv (D' i) θ` for `|ϑ| ≤ ρ`. -/
theorem exists_numberedIsotopic_straight (D : PlaneDiagram n) :
    ∃ D' : PlaneDiagram n, D.NumberedIsotopic D' ∧ ∃ ρ > 0, ∀ i θ, D' i θ ∈ D'.crossings →
      ∀ ϑ : ℝ, |ϑ| ≤ ρ → D' i (θ + ϑ) = D' i θ + ϑ • deriv (D' i) θ := by
  classical
  have hfin : Finite D.crossings := D.finite_crossings.to_subtype
  -- the crossings are separated
  obtain ⟨R, hR, hsep⟩ : ∃ R > 0, ∀ p q : D.crossings, p ≠ q →
      2 * R ≤ dist (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) := by
    obtain ⟨R, hR, h⟩ := exists_pos_le_of_finite
      (fun x : {x : D.crossings × D.crossings // x.1 ≠ x.2} =>
        dist (x.1.1 : EuclideanSpace ℝ (Fin 2)) (x.1.2 : EuclideanSpace ℝ (Fin 2)) / 2)
      (fun x => half_pos (dist_pos.2 fun h => x.2 (Subtype.ext h)))
    exact ⟨R, hR, fun p q hpq => by linarith [h ⟨(p, q), hpq⟩]⟩
  -- the two branches through each crossing
  have hdata : ∀ p : D.crossings, ∃ (i j : Fin n) (s t : ℝ), D i s = p ∧ D j t = p ∧
      ¬ SameParam i j s t := fun p => p.2
  choose i₁ i₂ s₁ s₂ h1 h2 hne using hdata
  have hjet : ∀ p : D.crossings, ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ h ∧ h p = 0 ∧ fderiv ℝ h p = 0 ∧
      (∀ t : ℝ, (p : EuclideanSpace ℝ (Fin 2)) + t • deriv (D (i₁ p)) (s₁ p) +
        h (p + t • deriv (D (i₁ p)) (s₁ p)) = D (i₁ p) (s₁ p + t)) ∧
      ∀ t : ℝ, (p : EuclideanSpace ℝ (Fin 2)) + t • deriv (D (i₂ p)) (s₂ p) +
        h (p + t • deriv (D (i₂ p)) (s₂ p)) = D (i₂ p) (s₂ p + t) := by
    intro p
    have hdet : planeDet (deriv (fun t => D (i₁ p) (s₁ p + t)) 0)
        (deriv (fun t => D (i₂ p) (s₂ p + t)) 0) ≠ 0 := by
      rw [deriv_comp_const_add, deriv_comp_const_add, add_zero, add_zero]
      exact D.planeDet_deriv_ne_zero ((h1 p).trans (h2 p).symm) (hne p)
    obtain ⟨h, hh, ha, hd, hb1, hb2⟩ := exists_curving_map
      (c₁ := fun t => D (i₁ p) (s₁ p + t)) (c₂ := fun t => D (i₂ p) (s₂ p + t))
      ((D.contDiff (i₁ p)).comp (contDiff_const.add contDiff_id))
      ((D.contDiff (i₂ p)).comp (contDiff_const.add contDiff_id))
      (by simp only [add_zero]; exact (h1 p).trans (h2 p).symm) hdet
    simp only [deriv_comp_const_add, add_zero, h1 p] at ha hd hb1 hb2
    exact ⟨h, hh, ha, hd, hb1, hb2⟩
  choose h hh ha hd hb1 hb2 using hjet
  -- the cut-off differences
  set N : ℕ := Nat.card D.crossings with hN
  have hc : (0 : ℝ≥0) < 1 / (2 * (N + 1)) := by positivity
  have hcut := fun p : D.crossings =>
    SmoothPerturbation.exists_lipschitzWith_eq_near_of_pos (hh p) (ha p) (hd p) hc hR
  choose δ hδ hδR g hg hgL hgnear hgfar using hcut
  have : Fintype D.crossings := Fintype.ofFinite _
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => ∑ p, g p z
  have hG : ContDiff ℝ ∞ G := ContDiff.sum fun p _ => hg p
  have hGL : LipschitzWith (1 / 2) G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := dist_sum_sum_le_of_le (Finset.univ : Finset D.crossings)
      (f := fun p => g p x) (a := fun p => g p y)
      (d := fun _ => ((1 / (2 * (N + 1)) : ℝ≥0) : ℝ) * dist x y)
      (fun p _ => (hgL p).dist_le_mul x y)
    refine h.trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← hN, nsmul_eq_mul,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := SmoothPerturbation.exists_diffeomorph_family_symm hG hGL
  -- near a crossing only its own difference counts
  have hGp : ∀ (p : D.crossings) (z : EuclideanSpace ℝ (Fin 2)), dist z p ≤ δ p →
      G z = h p z := by
    intro p z hz
    have hsum : G z = g p z := by
      refine Finset.sum_eq_single p (fun q _ hq => hgfar q z ?_)
        (fun hp => absurd (Finset.mem_univ p) hp)
      have h3 := hsep p q (Ne.symm hq)
      have h4 := dist_triangle (p : EuclideanSpace ℝ (Fin 2)) z q
      rw [dist_comm (p : EuclideanSpace ℝ (Fin 2)) z] at h4
      linarith [hδR p]
    rw [hsum, hgnear p z hz]
  -- the inverse straightens the branches
  have key₁ : ∀ (p : D.crossings) (ϑ : ℝ), |ϑ| * ‖deriv (D (i₁ p)) (s₁ p)‖ ≤ δ p →
      ψ 1 (D (i₁ p) (s₁ p + ϑ)) = p + ϑ • deriv (D (i₁ p)) (s₁ p) := by
    intro p ϑ hϑ
    have hz : dist ((p : EuclideanSpace ℝ (Fin 2)) + ϑ • deriv (D (i₁ p)) (s₁ p)) p ≤ δ p := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact hϑ
    rw [← hb1 p ϑ, ← hGp p _ hz, hψ1]
  have key₂ : ∀ (p : D.crossings) (ϑ : ℝ), |ϑ| * ‖deriv (D (i₂ p)) (s₂ p)‖ ≤ δ p →
      ψ 1 (D (i₂ p) (s₂ p + ϑ)) = p + ϑ • deriv (D (i₂ p)) (s₂ p) := by
    intro p ϑ hϑ
    have hz : dist ((p : EuclideanSpace ℝ (Fin 2)) + ϑ • deriv (D (i₂ p)) (s₂ p)) p ≤ δ p := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact hϑ
    rw [← hb2 p ϑ, ← hGp p _ hz, hψ1]
  -- a uniform size
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_of_finite
    (fun p : D.crossings => δ p / (‖deriv (D (i₁ p)) (s₁ p)‖ + ‖deriv (D (i₂ p)) (s₂ p)‖ + 1))
    (fun p => div_pos (hδ p) (by positivity))
  have hρ₁ : ∀ (p : D.crossings) (ϑ : ℝ), |ϑ| ≤ ρ →
      |ϑ| * ‖deriv (D (i₁ p)) (s₁ p)‖ ≤ δ p := by
    intro p ϑ hϑ
    have h3 := (le_div_iff₀ (by positivity)).1 (hρle p)
    have h4 : |ϑ| * ‖deriv (D (i₁ p)) (s₁ p)‖ ≤ ρ * ‖deriv (D (i₁ p)) (s₁ p)‖ :=
      mul_le_mul_of_nonneg_right hϑ (norm_nonneg _)
    nlinarith [norm_nonneg (deriv (D (i₂ p)) (s₂ p)), norm_nonneg (deriv (D (i₁ p)) (s₁ p))]
  have hρ₂ : ∀ (p : D.crossings) (ϑ : ℝ), |ϑ| ≤ ρ →
      |ϑ| * ‖deriv (D (i₂ p)) (s₂ p)‖ ≤ δ p := by
    intro p ϑ hϑ
    have h3 := (le_div_iff₀ (by positivity)).1 (hρle p)
    have h4 : |ϑ| * ‖deriv (D (i₂ p)) (s₂ p)‖ ≤ ρ * ‖deriv (D (i₂ p)) (s₂ p)‖ :=
      mul_le_mul_of_nonneg_right hϑ (norm_nonneg _)
    nlinarith [norm_nonneg (deriv (D (i₂ p)) (s₂ p)), norm_nonneg (deriv (D (i₁ p)) (s₁ p))]
  -- straightness at a parameter point, given the formula near it
  have hline : ∀ (i : Fin n) (θ : ℝ) (p v : EuclideanSpace ℝ (Fin 2)),
      (∀ ϑ : ℝ, |ϑ| ≤ ρ → ψ 1 (D i (θ + ϑ)) = p + ϑ • v) →
      ∀ ϑ : ℝ, |ϑ| ≤ ρ → (D.mapDiffeo (ψ 1)) i (θ + ϑ) =
        (D.mapDiffeo (ψ 1)) i θ + ϑ • deriv ((D.mapDiffeo (ψ 1)) i) θ := by
    intro i θ p v hf ϑ hϑ
    have hθ : (D.mapDiffeo (ψ 1)) i θ = p := by
      have h3 := hf 0 (by rw [abs_zero]; exact hρ.le)
      rw [add_zero, zero_smul, add_zero] at h3
      exact h3
    have hder : deriv ((D.mapDiffeo (ψ 1)) i) θ = v := by
      have hev : (fun u => (D.mapDiffeo (ψ 1)) i u) =ᶠ[𝓝 θ] fun u => p + (u - θ) • v := by
        have hmem : Ioo (θ - ρ) (θ + ρ) ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hmem] with u hu
        have h3 := hf (u - θ) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        rw [add_sub_cancel] at h3
        exact h3
      have hd : HasDerivAt (fun u : ℝ => p + (u - θ) • v) ((1 : ℝ) • v) θ :=
        (((hasDerivAt_id θ).sub_const θ).smul_const v).const_add p
      rw [hev.deriv_eq, hd.deriv, one_smul]
    rw [hθ, hder]
    exact hf ϑ hϑ
  refine ⟨D.mapDiffeo (ψ 1), ⟨fun _ => id, fun _ => isCircleReparam_id,
    ⟨inferInstance, inferInstance, ψ, contMDiff_line_prod_of_contDiff hψ, hψ0, rfl⟩,
    fun i t => Iff.rfl⟩, ρ, hρ,
    fun i θ hcr => ?_⟩
  -- the parameter point is one of the two chosen at its crossing
  obtain ⟨i', j', s', t', e1, e2, hne'⟩ := (mem_crossings_iff _).1 hcr
  have hpc : D i θ ∈ D.crossings :=
    (mem_crossings_iff _).2 ⟨i', j', s', t', (ψ 1).injective e1, (ψ 1).injective e2, hne'⟩
  set p : D.crossings := ⟨D i θ, hpc⟩ with hpdef
  have hp1 : D i θ = D (i₁ p) (s₁ p) := (h1 p).symm
  rcases D.no_triple hp1 ((h1 p).trans (h2 p).symm) with hs | hs | hs
  · obtain ⟨hi, k, hk⟩ := hs
    refine hline i θ p (deriv (D (i₁ p)) (s₁ p)) fun ϑ hϑ => ?_
    have e : D i (θ + ϑ) = D (i₁ p) (s₁ p + ϑ) :=
      D.apply_eq_of_sameParam ⟨hi, k, by linarith⟩
    rw [e]
    exact key₁ p ϑ (hρ₁ p ϑ hϑ)
  · exact absurd hs (hne p)
  · obtain ⟨hi, k, hk⟩ := hs
    refine hline i θ p (deriv (D (i₂ p)) (s₂ p)) fun ϑ hϑ => ?_
    have e : D i (θ + ϑ) = D (i₂ p) (s₂ p + ϑ) :=
      D.apply_eq_of_sameParam ⟨hi, k, by linarith⟩
    rw [e]
    exact key₂ p ϑ (hρ₂ p ϑ hϑ)

end PlaneDiagram

end Diagram
