import Canon.Lemmas.FloerAnalysis.REG.Laplacian.Gradient
import Mathlib.Algebra.Order.Chebyshev

/-!
# Gradient bounds when the Laplacian is quadratic in the gradient

For a map with `‖Δy‖ ≤ C (1 + ‖Dy‖²)` whose values are small, the gradient at the centre of a
square is bounded by the supremum over the radius plus the radius.  If the map vanishes on the
side `s = 0` of a rectangle and is only continuous there, its gradient is bounded up to that side
and the map is at most linear in `s`.
-/

open Filter Set Metric
open scoped Topology

namespace FloerAnalysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The interior gradient bound for a map with small values whose Laplacian is at most quadratic in
the gradient. -/
theorem exists_norm_fderiv_le_of_planeLaplacian_le_quadratic {C R : ℝ} (hC : 0 ≤ C) :
    ∃ η > 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {y : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ} {r Y : ℝ}, 0 < r → r ≤ R → IsOpen U →
        closedBall z₀ r ⊆ U → ContDiffOn ℝ 2 y U →
        (∀ z ∈ closedBall z₀ r, ‖planeLaplacian y z‖ ≤ C * (1 + ‖fderiv ℝ y z‖ ^ 2)) →
        (∀ z ∈ closedBall z₀ r, ‖y z‖ ≤ Y) → Y ≤ η → ‖fderiv ℝ y z₀‖ ≤ K * (Y / r + r) := by
  obtain ⟨D, hD, hDC⟩ : ∃ D : ℝ, 1 ≤ D ∧ C ≤ D := ⟨C + 1, by linarith, by linarith⟩
  set M₀ : ℝ := max (1 / (8 * D)) R with hM₀
  have hM₀pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h8 : 1 ≤ 8 * D * M₀ := by
    have := mul_le_mul_of_nonneg_left (le_max_left (1 / (8 * D)) R) (by positivity : (0:ℝ) ≤ 8 * D)
    rwa [mul_one_div_cancel (by positivity)] at this
  refine ⟨1 / (256 * D), by positivity, 100 * D * M₀ + 1 / M₀, by positivity, ?_⟩
  intro y U z₀ r Y hr hrR hU hball hy hlap hY hYη
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY z₀ (mem_closedBall_self hr.le))
  set φ : ℝ × ℝ → ℝ := fun z => (r - dist z z₀) * ‖fderiv ℝ y z‖ with hφ
  have hcont : ContinuousOn φ (closedBall z₀ r) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (((hy.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hball).norm)
  obtain ⟨z₁, hz₁, hmax⟩ :=
    (isCompact_closedBall z₀ r).exists_isMaxOn ⟨z₀, mem_closedBall_self hr.le⟩ hcont
  set M : ℝ := φ z₁ with hM
  have hrM : r * ‖fderiv ℝ y z₀‖ ≤ M := by
    simpa [hφ] using hmax (mem_closedBall_self hr.le : z₀ ∈ closedBall z₀ r)
  set d : ℝ := r - dist z₁ z₀ with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hz₁
  have hdr : d ≤ r := by simp [hd, dist_nonneg]
  have hMd : M = d * ‖fderiv ℝ y z₁‖ := rfl
  -- the estimate on the square of radius `θ d` about the maximum
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
      M ≤ 4 * Y / θ + θ * D * d ^ 2 + 4 * θ * D * M ^ 2 := by
    intro θ hθ hθ2
    rcases hd0.lt_or_eq with hd1 | hd1
    · have hsub : closedBall z₁ (θ * d) ⊆ closedBall z₀ r := fun w hw => by
        have := dist_triangle w z₁ z₀
        simp only [mem_closedBall] at hw ⊢
        nlinarith
      have hgrad : ∀ w ∈ closedBall z₁ (θ * d),
          ‖planeLaplacian y w‖ ≤ D * (1 + (2 * M / d) ^ 2) := by
        intro w hw
        have h1 : d / 2 ≤ r - dist w z₀ := by
          have := dist_triangle w z₁ z₀
          simp only [mem_closedBall] at hw
          nlinarith
        have h2 : ‖fderiv ℝ y w‖ ≤ 2 * M / d := by
          rw [le_div_iff₀ hd1]
          have h3 : φ w ≤ M := hmax (hsub hw)
          nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (fderiv ℝ y w))]
        refine (hlap w (hsub hw)).trans ?_
        gcongr
      have := norm_fderiv_le_of_planeLaplacian_le (mul_pos hθ hd1) hU (hsub.trans hball) hy
        (fun w hw => hY w (hsub hw)) hgrad
      calc M = d * ‖fderiv ℝ y z₁‖ := hMd
        _ ≤ d * (4 * Y / (θ * d) + D * (1 + (2 * M / d) ^ 2) * (θ * d)) := by gcongr
        _ = 4 * Y / θ + θ * D * d ^ 2 + 4 * θ * D * M ^ 2 := by
          field_simp
          ring
    · have hM0 : M = 0 := by rw [hMd, ← hd1, zero_mul]
      rw [hM0, ← hd1]
      positivity
  have hM0 : 0 ≤ M := by rw [hMd]; positivity
  -- the weighted supremum is bounded
  have hMM₀ : M ≤ M₀ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : 1 < 8 * D * M :=
      h8.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))
    have hMpos : 0 < M := hM₀pos.trans hlt
    have h2 := key (1 / (16 * D * M)) (by positivity) (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    have e1 : 4 * Y / (1 / (16 * D * M)) = 64 * D * M * Y := by
      field_simp
      ring
    have e2 : 1 / (16 * D * M) * D * d ^ 2 = d ^ 2 / (16 * M) := by field_simp
    have e3 : 4 * (1 / (16 * D * M)) * D * M ^ 2 = M / 4 := by
      field_simp
      ring
    rw [e1, e2, e3] at h2
    have h3 : 64 * D * M * Y ≤ M / 4 := by
      calc 64 * D * M * Y ≤ 64 * D * M * (1 / (256 * D)) := by gcongr
        _ = M / 4 := by
          field_simp
          ring
    have h4 : M / 2 ≤ d ^ 2 / (16 * M) := by linarith
    rw [le_div_iff₀ (by positivity)] at h4
    have h5 : d ≤ M₀ := hdr.trans (hrR.trans (le_max_right _ _))
    nlinarith
  -- the linear bound
  have h2 := key (1 / (16 * D * M₀)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  have e1 : 4 * Y / (1 / (16 * D * M₀)) = 64 * D * M₀ * Y := by
    field_simp
    ring
  have e2 : 1 / (16 * D * M₀) * D * d ^ 2 = d ^ 2 / (16 * M₀) := by field_simp
  have e3 : 4 * (1 / (16 * D * M₀)) * D * M ^ 2 ≤ M / 4 := by
    calc 4 * (1 / (16 * D * M₀)) * D * M ^ 2 = M * (M / M₀) / 4 := by
          field_simp
          ring
      _ ≤ M * 1 / 4 := by gcongr; exact (div_le_one hM₀pos).2 hMM₀
      _ = M / 4 := by ring
  rw [e1, e2] at h2
  have h3 : d ^ 2 / (16 * M₀) ≤ r ^ 2 / (16 * M₀) := by gcongr
  have h4 : r ^ 2 / (16 * M₀) = r ^ 2 * (1 / M₀) / 16 := by ring
  have h5 : M ≤ (100 * D * M₀ + 1 / M₀) * (Y + r ^ 2) := by
    have a1 : 0 ≤ r ^ 2 * (1 / M₀) := by positivity
    have a2 : 0 ≤ D * M₀ * Y := by positivity
    have a3 : 0 ≤ D * M₀ * r ^ 2 := by positivity
    have a4 : 0 ≤ 1 / M₀ * Y := by positivity
    nlinarith
  calc ‖fderiv ℝ y z₀‖ ≤ M / r := by rw [le_div_iff₀ hr]; linarith
    _ ≤ (100 * D * M₀ + 1 / M₀) * (Y + r ^ 2) / r := by gcongr
    _ = (100 * D * M₀ + 1 / M₀) * (Y / r + r) := by field_simp

/-- The derivative of a map of the plane, read in coordinates of the values. -/
theorem norm_fderiv_sq_le_sum_sq {ι : Type*} [Fintype ι] (e : ι → F →L[ℝ] ℝ) (y : ℝ × ℝ → F)
    (z : ℝ × ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hbe : ∀ w : F, ‖w‖ ≤ κ * ∑ i, |e i w|) :
    ‖fderiv ℝ y z‖ ^ 2 ≤ 2 * Fintype.card ι * κ ^ 2 *
      ∑ j, (e j (dirDeriv (1, 0) y z) ^ 2 + e j (dirDeriv (0, 1) y z) ^ 2) := by
  set P₁ : ι → ℝ := fun j => e j (dirDeriv (1, 0) y z)
  set P₂ : ι → ℝ := fun j => e j (dirDeriv (0, 1) y z)
  have h1 : ‖fderiv ℝ y z‖ ≤ κ * ∑ j, (|P₁ j| + |P₂ j|) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    calc ‖fderiv ℝ y z v‖ = ‖v.1 • dirDeriv (1, 0) y z + v.2 • dirDeriv (0, 1) y z‖ := by
          conv_lhs => rw [hv]
          simp only [dirDeriv, map_add, map_smul]
      _ ≤ |v.1| * ‖dirDeriv (1, 0) y z‖ + |v.2| * ‖dirDeriv (0, 1) y z‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          simp [norm_smul]
      _ ≤ ‖v‖ * (κ * ∑ j, |P₁ j|) + ‖v‖ * (κ * ∑ j, |P₂ j|) :=
          add_le_add (mul_le_mul (norm_fst_le v) (hbe _) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (norm_snd_le v) (hbe _) (norm_nonneg _) (norm_nonneg _))
      _ = κ * (∑ j, (|P₁ j| + |P₂ j|)) * ‖v‖ := by rw [Finset.sum_add_distrib]; ring
  calc ‖fderiv ℝ y z‖ ^ 2 ≤ (κ * ∑ j, (|P₁ j| + |P₂ j|)) ^ 2 := by gcongr
    _ = κ ^ 2 * (∑ j, (|P₁ j| + |P₂ j|)) ^ 2 := by ring
    _ ≤ κ ^ 2 * (Fintype.card ι * ∑ j, (|P₁ j| + |P₂ j|) ^ 2) := by
      gcongr
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |P₁ j| + |P₂ j|)
    _ ≤ κ ^ 2 * (Fintype.card ι * ∑ j, 2 * (P₁ j ^ 2 + P₂ j ^ 2)) := by
      gcongr with j
      nlinarith [sq_abs (P₁ j), sq_abs (P₂ j), sq_nonneg (|P₁ j| - |P₂ j|)]
    _ = 2 * Fintype.card ι * κ ^ 2 * ∑ j, (P₁ j ^ 2 + P₂ j ^ 2) := by
      rw [← Finset.mul_sum]
      ring

/-- The differential inequality of the test function: a coordinate plus a multiple of the sum of
the squares of all coordinates has Laplacian bounded below when the values are small. -/
theorem neg_le_planeLaplacian_add_sum_sq {ι : Type*} [Fintype ι] (e : ι → F →L[ℝ] ℝ)
    {y : ℝ × ℝ → F} {z : ℝ × ℝ} (hy : ContDiffAt ℝ 2 y z) {κ E D G η σ : ℝ} (hκ : 0 ≤ κ)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hσ : |σ| = 1) (hbe : ∀ w : F, ‖w‖ ≤ κ * ∑ i, |e i w|)
    (heE : ∀ i w, |e i w| ≤ E * ‖w‖) (hG : E * D * (1 + 2 * Fintype.card ι * κ ^ 2) ≤ G)
    (hη : 2 * Fintype.card ι * E * G * η ≤ 1)
    (hlap : ‖planeLaplacian y z‖ ≤ D * (1 + ‖fderiv ℝ y z‖ ^ 2)) (hval : ‖y z‖ ≤ η) (i : ι) :
    -(E * D + G) ≤ planeLaplacian (fun w => σ * e i (y w) + G * ∑ j, e j (y w) ^ 2) z := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set S : ℝ := ∑ j, (e j (dirDeriv (1, 0) y z) ^ 2 + e j (dirDeriv (0, 1) y z) ^ 2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hval
  have hfd : ‖fderiv ℝ y z‖ ^ 2 ≤ 2 * n * κ ^ 2 * S := norm_fderiv_sq_le_sum_sq e y z hκ hbe
  have hΔ : ∀ j, |e j (planeLaplacian y z)| ≤ E * D + G * S := fun j => by
    refine (heE j _).trans ?_
    calc E * ‖planeLaplacian y z‖ ≤ E * (D * (1 + 2 * n * κ ^ 2 * S)) :=
          mul_le_mul_of_nonneg_left
            (hlap.trans (mul_le_mul_of_nonneg_left (by linarith) hD)) hE
      _ = E * D + E * D * (2 * n * κ ^ 2) * S := by ring
      _ ≤ E * D + G * S := by
        gcongr
        nlinarith [mul_nonneg hE hD]
  have hED : E * D + G * S ≤ G * (1 + S) := by
    have : 0 ≤ E * D * (2 * n * κ ^ 2) := by positivity
    nlinarith
  have hterm : ∀ j, -(2 * (E * η) * (G * (1 + S))) ≤
      2 * e j (y z) * e j (planeLaplacian y z) := fun j => by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((heE j _).trans (mul_le_mul_of_nonneg_left hval hE)) (by norm_num))
      ((hΔ j).trans hED) (abs_nonneg _) (by positivity)
  have hsum : S - 1 ≤ ∑ j, (2 * (e j (dirDeriv (1, 0) y z) ^ 2 +
      e j (dirDeriv (0, 1) y z) ^ 2) + 2 * e j (y z) * e j (planeLaplacian y z)) := by
    calc S - 1 ≤ 2 * S + n * -(2 * (E * η) * (G * (1 + S))) := by
          nlinarith [mul_le_mul_of_nonneg_right hη (by linarith : (0 : ℝ) ≤ 1 + S)]
      _ = ∑ j, (2 * (e j (dirDeriv (1, 0) y z) ^ 2 + e j (dirDeriv (0, 1) y z) ^ 2) +
            -(2 * (E * η) * (G * (1 + S)))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum,
            nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by linarith [hterm j]
  have hΔi : -(E * D + G * S) ≤ σ * e i (planeLaplacian y z) := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, hσ, one_mul]
    exact hΔ i
  have hei : ∀ j, ContDiffAt ℝ 2 (fun w => e j (y w)) z := fun j =>
    (e j).contDiff.contDiffAt.comp z hy
  have hd := hy.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hQ : ContDiffAt ℝ 2 (fun w => ∑ j, e j (y w) ^ 2) z :=
    ContDiffAt.sum fun j _ => (hei j).pow 2
  rw [planeLaplacian_add (contDiffAt_const.mul (hei i)) (contDiffAt_const.mul hQ),
    planeLaplacian_const_mul _ (hei i), planeLaplacian_const_mul _ hQ,
    planeLaplacian_sum _ (fun j _ => (hei j).pow 2)]
  simp only [planeLaplacian_sq (hei _), planeLaplacian_clm (e _) hy, dirDeriv_clm (e _) hd]
  nlinarith [mul_le_mul_of_nonneg_left hsum hG0]

/-- A map into a finite-dimensional space with small values, vanishing on the side `s = 0` of a
rectangle and continuous there, whose Laplacian is at most quadratic in the gradient, has bounded
gradient up to that side and is at most linear in `s`. -/
theorem exists_norm_fderiv_le_of_planeLaplacian_le_quadratic_edge (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (C a : ℝ) (ha : 0 < a) :
    ∃ η > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : ℝ × ℝ → W) (t₀ : ℝ),
      ContinuousOn y (Icc 0 (4 * a) ×ˢ Icc (t₀ - 4 * a) (t₀ + 4 * a)) →
      ContDiffOn ℝ 2 y (Ioo 0 (4 * a) ×ˢ Ioo (t₀ - 4 * a) (t₀ + 4 * a)) →
      (∀ t ∈ Icc (t₀ - 4 * a) (t₀ + 4 * a), y (0, t) = 0) →
      (∀ z ∈ Ioo 0 (4 * a) ×ˢ Ioo (t₀ - 4 * a) (t₀ + 4 * a),
        ‖planeLaplacian y z‖ ≤ C * (1 + ‖fderiv ℝ y z‖ ^ 2)) →
      (∀ z ∈ Icc 0 (4 * a) ×ˢ Icc (t₀ - 4 * a) (t₀ + 4 * a), ‖y z‖ ≤ η) →
      ∀ z ∈ Ioc 0 a ×ˢ Icc (t₀ - a) (t₀ + a), ‖fderiv ℝ y z‖ ≤ K ∧ ‖y z‖ ≤ K * z.1 := by
  set b := Module.finBasis ℝ W with hb
  set e : Fin (Module.finrank ℝ W) → W →L[ℝ] ℝ :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i) with he
  obtain ⟨κ, hκ, hbe⟩ : ∃ κ ≥ 0, ∀ w : W, ‖w‖ ≤ κ * ∑ i, |e i w| := by
    refine ⟨∑ i, ‖b i‖, by positivity, fun w => ?_⟩
    calc ‖w‖ = ‖∑ i, e i w • b i‖ := by simp [he, b.sum_repr]
      _ ≤ ∑ i, |e i w| * ‖b i‖ := (norm_sum_le _ _).trans_eq (by simp [norm_smul])
      _ ≤ ∑ i, |e i w| * ∑ j, ‖b j‖ := by
        gcongr with i
        exact Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
      _ = (∑ j, ‖b j‖) * ∑ i, |e i w| := by rw [← Finset.sum_mul, mul_comm]
  set n : ℝ := (Module.finrank ℝ W : ℝ) with hn
  obtain ⟨E, hE, heE⟩ : ∃ E ≥ 0, ∀ i w, |e i w| ≤ E * ‖w‖ :=
    ⟨∑ i, ‖e i‖, by positivity, fun i w => ((e i).le_opNorm w).trans (by
      gcongr
      exact Finset.single_le_sum (fun j _ => norm_nonneg (e j)) (Finset.mem_univ i))⟩
  set D : ℝ := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  set A : ℝ := E * D with hA
  set G : ℝ := A * (1 + 2 * n * κ ^ 2) with hG
  obtain ⟨η₁, hη₁, K₁, hK₁, hint⟩ :=
    exists_norm_fderiv_le_of_planeLaplacian_le_quadratic (F := W) (R := a) hD0
  set η : ℝ := min η₁ (1 / (1 + 2 * n * E * G)) with hη
  have hηpos : 0 < η := lt_min hη₁ (by positivity)
  have hηG : 2 * n * E * G * η ≤ 1 := by
    have h0 : η * (1 + 2 * n * E * G) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith
  set M₁ : ℝ := E * η + G * (n * (E * η) ^ 2) with hM₁
  set L : ℝ := 2 * M₁ / (2 * a) + (A + G) * (2 * a) / 2 with hL
  set H : ℝ := κ * n * L with hH
  refine ⟨η, hηpos, max (K₁ * (3 * H + a)) H, by positivity, ?_⟩
  intro y t₀ hcont hdiff hbot hlap hsmall
  have hopen : IsOpen (Ioo 0 (4 * a) ×ˢ Ioo (t₀ - 4 * a) (t₀ + 4 * a)) :=
    isOpen_Ioo.prod isOpen_Ioo
  -- the values are at most linear in `s`
  have hlin : ∀ s ∈ Icc 0 (2 * a), ∀ t ∈ Icc (t₀ - 2 * a) (t₀ + 2 * a), ‖y (s, t)‖ ≤ H * s := by
    intro s hs t ht
    have hsub : Icc 0 (2 * a) ×ˢ Icc (t - 2 * a) (t + 2 * a) ⊆
        Icc 0 (4 * a) ×ˢ Icc (t₀ - 4 * a) (t₀ + 4 * a) :=
      prod_mono (Icc_subset_Icc le_rfl (by linarith))
        (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2]))
    have hsubo : Ioo 0 (2 * a) ×ˢ Ioo (t - 2 * a) (t + 2 * a) ⊆
        Ioo 0 (4 * a) ×ˢ Ioo (t₀ - 4 * a) (t₀ + 4 * a) :=
      prod_mono (Ioo_subset_Ioo le_rfl (by linarith))
        (Ioo_subset_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
    have hcomp : ∀ σ : ℝ, |σ| = 1 → ∀ i, σ * e i (y (s, t)) ≤ L * s := by
      intro σ hσ i
      set Q : ℝ × ℝ → ℝ := fun z => ∑ j, e j (y z) ^ 2 with hQ
      have hQ0 : ∀ z, 0 ≤ Q z := fun z => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hcy : ∀ j, ContinuousOn (fun z => e j (y z))
          (Icc 0 (2 * a) ×ˢ Icc (t - 2 * a) (t + 2 * a)) := fun j =>
        (e j).continuous.comp_continuousOn (hcont.mono hsub)
      have hdy : ∀ j, ContDiffOn ℝ 2 (fun z => e j (y z))
          (Ioo 0 (2 * a) ×ˢ Ioo (t - 2 * a) (t + 2 * a)) := fun j =>
        (e j).contDiff.comp_contDiffOn (hdiff.mono hsubo)
      have := le_mul_of_planeLaplacian_ge (f := fun z => σ * e i (y z) + G * Q z)
        (a := 2 * a) (t₀ := t) (M := M₁) (N := A + G) (s := s) (by positivity) (by positivity)
        (by positivity)
        ((continuousOn_const.mul (hcy i)).add
          (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => (hcy j).pow 2)))
        ((contDiffOn_const.mul (hdy i)).add
          (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (hdy j).pow 2)))
        ?_ ?_ ?_ hs
      · rw [hL]
        nlinarith [hQ0 (s, t), show 0 ≤ G by positivity]
      · intro z hz
        exact neg_le_planeLaplacian_add_sum_sq e (hdiff.contDiffAt (hopen.mem_nhds (hsubo hz)))
          hκ hE hD0 hσ hbe heE (G := G) (by simp [hG, hA, hn]) (by simpa [hn] using hηG)
          ((hlap z (hsubo hz)).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
          (hsmall z (hsub ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)) i
      · intro t' ht'
        simp [hQ, hbot t' (hsub (show ((0 : ℝ), t') ∈ Icc 0 (2 * a) ×ˢ Icc (t - 2 * a) (t + 2 * a)
          from ⟨left_mem_Icc.2 (by positivity), ht'⟩)).2]
      · intro z hz
        have hval : ∀ j, |e j (y z)| ≤ E * η := fun j =>
          (heE j _).trans (mul_le_mul_of_nonneg_left (hsmall z (hsub hz)) hE)
        refine add_le_add ((le_abs_self _).trans ?_) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        · rw [abs_mul, hσ, one_mul]
          exact hval i
        · refine (Finset.sum_le_sum fun j _ => sq_le_sq.2 ((hval j).trans (le_abs_self _))).trans ?_
          simp [hn]
    calc ‖y (s, t)‖ ≤ κ * ∑ i, |e i (y (s, t))| := hbe _
      _ ≤ κ * ∑ _i : Fin (Module.finrank ℝ W), L * s := by
        gcongr with i
        exact abs_le.2 ⟨by linarith [hcomp (-1) (by simp) i], by linarith [hcomp 1 (by simp) i]⟩
      _ = H * s := by simp [hH, hn]; ring
  rintro ⟨s, t⟩ ⟨⟨hs0, hsa⟩, ht⟩
  have hH0 : 0 ≤ H := by positivity
  refine ⟨?_, (hlin s ⟨hs0.le, by linarith⟩ t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans (by
      gcongr
      exact le_max_right _ _)⟩
  have hmem : ∀ w ∈ closedBall ((s, t) : ℝ × ℝ) (s / 2),
      w.1 ∈ Icc (s / 2) (3 * s / 2) ∧ w.2 ∈ Icc (t₀ - 2 * a) (t₀ + 2 * a) := fun w hw => by
    simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at hw
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      by linarith [hw.2.1, ht.1], by linarith [hw.2.2, ht.2]⟩
  have hin : closedBall ((s, t) : ℝ × ℝ) (s / 2) ⊆
      Ioo 0 (4 * a) ×ˢ Ioo (t₀ - 4 * a) (t₀ + 4 * a) := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem w hw
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hgrad := hint (y := y) (z₀ := (s, t)) (r := s / 2) (Y := min (H * (3 * s / 2)) η)
    (by linarith) (by linarith) hopen hin hdiff
    (fun w hw => (hlap w (hin hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
    (fun w hw => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem w hw
      refine le_min ((hlin w.1 ⟨by linarith, by linarith⟩ w.2 ⟨h3, h4⟩).trans ?_)
        (hsmall w ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      gcongr)
    ((min_le_right _ _).trans (min_le_left _ _))
  refine hgrad.trans ((mul_le_mul_of_nonneg_left ?_ hK₁).trans (le_max_left _ _))
  refine add_le_add ?_ (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith [min_le_left (H * (3 * s / 2)) η]

end FloerAnalysis
