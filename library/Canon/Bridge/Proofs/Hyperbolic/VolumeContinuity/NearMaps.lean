import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.Discreteness
import Canon.Hyperbolic.GeometricLimit
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.ManifoldDistance

/-!
# The near maps of a geometric convergence and their test points

Geometric convergence gives, for each radius, surjective maps of balls that change the distances
by amounts tending to zero. At the midpoint between the limit of the images of the base points and
the base point of the limit, six points at a small distance are carried back to six points of the
manifolds of the sequence.

## Main results

* `Hyperbolic.CompleteStructure.exists_near_maps`: one sequence of maps for each radius.
* `Hyperbolic.CompleteStructure.continuous_manifoldDist_proj_proj`: continuity of the distance.
* `Hyperbolic.exists_six_points`: six points around a point.
-/

noncomputable section

open Filter Topology Metric Set

universe u v

namespace Hyperbolic

open UpperHalfSpace

/-- Around every point there are six points at distance `s`, opposite in pairs, on three
orthogonal geodesics. -/
theorem exists_six_points (p : UpperHalfSpace) {s : ℝ} (hs : 0 < s) :
    ∃ Q : Fin 3 → Bool → UpperHalfSpace, (∀ i a, dist p (Q i a) = s) ∧
      (∀ i, dist (Q i true) (Q i false) = 2 * s) ∧
      ∀ i j a b, i ≠ j → Real.cosh (dist (Q i a) (Q j b)) = Real.cosh s ^ 2 := by
  obtain ⟨c, hc, w, hτ⟩ := exists_similarity_apply_eq basePoint p
  set τ := similarity (LinearIsometryEquiv.refl ℝ ℂ) c hc w with hτdef
  let σ : Bool → ℝ := fun a => if a then s else -s
  let π : Fin 3 → Fin 3 := ![2, 0, 1]
  let P : Fin 3 → ℝ → UpperHalfSpace := fun i x =>
    ![mk 0 (Real.exp x) (Real.exp_pos x),
      mk (Real.tanh x : ℂ) (Real.cosh x)⁻¹ (inv_pos.2 (Real.cosh_pos x)),
      mk ((Real.tanh x : ℂ) * Complex.I) (Real.cosh x)⁻¹ (inv_pos.2 (Real.cosh_pos x))] i
  -- in hyperboloid coordinates these points lie on the axes
  have hP : ∀ i x, toHyperboloid (P i x) 0 = Real.cosh x ∧
      spatial (P i x) = Real.sinh x • EuclideanSpace.single (π i) (1 : ℝ) := fun i x => by
    have hc0 := (Real.cosh_pos x).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq x
    fin_cases i <;> refine ⟨?_, ?_⟩
    · simp [P, toHyperboloid, Real.cosh_eq, Real.exp_neg]
      field_simp
      ring
    · ext j
      fin_cases j <;> simp [P, π, spatial, toHyperboloid, Real.sinh_eq, Real.exp_neg]
      field_simp
    · simp [P, toHyperboloid, Real.tanh_eq_sinh_div_cosh,
        Complex.normSq_apply, -Complex.ofReal_tanh, -Complex.ofReal_div]
      field_simp
      linarith
    · ext j
      fin_cases j <;> simp [P, π, spatial, toHyperboloid, Real.tanh_eq_sinh_div_cosh,
        Complex.normSq_apply, -Complex.ofReal_tanh, -Complex.ofReal_div]
      · field_simp
      · left
        field_simp
        linarith
    · simp [P, toHyperboloid, Real.tanh_eq_sinh_div_cosh,
        Complex.normSq_apply, -Complex.ofReal_tanh, -Complex.ofReal_div]
      field_simp
      linarith
    · ext j
      fin_cases j <;> simp [P, π, spatial, toHyperboloid, Real.tanh_eq_sinh_div_cosh,
        Complex.normSq_apply, -Complex.ofReal_tanh, -Complex.ofReal_div]
      · field_simp
      · left
        field_simp
        linarith
  have hσ : ∀ a, Real.cosh (σ a) = Real.cosh s := fun a => by cases a <;> simp [σ]
  refine ⟨fun i a => τ (P i (σ a)), fun i a => ?_, fun i => ?_, fun i j a b hij => ?_⟩
  · rw [← hτ, τ.dist_eq]
    apply Real.cosh_strictMonoOn.injOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 hs.le)
    rw [← toHyperboloid_zero_eq_cosh_dist, (hP i (σ a)).1, hσ]
  · simp only [τ.dist_eq]
    apply Real.cosh_strictMonoOn.injOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 (by linarith))
    rw [cosh_dist_eq_sub_inner, (hP i (σ true)).1, (hP i (σ false)).1,
      (hP i (σ true)).2, (hP i (σ false)).2, hσ, hσ, Real.cosh_two_mul, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp [σ]
    ring
  · simp only [τ.dist_eq]
    have hne : π i ≠ π j := by revert hij; fin_cases i <;> fin_cases j <;> simp [π]
    rw [cosh_dist_eq_sub_inner, (hP i (σ a)).1, (hP j (σ b)).1, (hP i (σ a)).2,
      (hP j (σ b)).2, hσ, hσ, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg hne]
    ring

namespace CompleteStructure

/-- The distance of the images of two points depends continuously on the points. -/
theorem continuous_manifoldDist_proj_proj {X : Type u} [TopologicalSpace X]
    (S : CompleteStructure X) :
    Continuous fun p : UpperHalfSpace × UpperHalfSpace =>
      S.manifoldDist (S.proj p.1) (S.proj p.2) := by
  refine (LipschitzWith.of_le_add_mul 2 fun p q => ?_).continuous
  have h₁ : S.manifoldDist (S.proj p.1) (S.proj p.2) ≤
      S.manifoldDist (S.proj p.1) (S.proj q.1) + S.manifoldDist (S.proj q.1) (S.proj p.2) :=
    S.pseudoMetricSpace.dist_triangle _ _ _
  have h₂ : S.manifoldDist (S.proj q.1) (S.proj p.2) ≤
      S.manifoldDist (S.proj q.1) (S.proj q.2) + S.manifoldDist (S.proj q.2) (S.proj p.2) :=
    S.pseudoMetricSpace.dist_triangle _ _ _
  have h₃ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₄ : dist q.2 p.2 ≤ dist p q := (dist_comm _ _).trans_le (le_max_right _ _)
  rw [NNReal.coe_ofNat]
  linarith [S.manifoldDist_proj_le p.1 q.1, S.manifoldDist_proj_le q.2 p.2]

/-- **Near maps.** Geometric convergence gives, for each radius, maps between the balls that are
eventually surjective and change distances by amounts that tend to zero. -/
theorem exists_near_maps {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {Y : Type v}
    [TopologicalSpace Y] {S : ∀ n, CompleteStructure (X n)} {x : ∀ n, X n}
    {T : CompleteStructure Y} {y : Y} (h : ConvergesGeometrically S x T y) {r : ℝ} (hr : 0 < r) :
    ∃ (η : ℕ → ℝ) (f : ∀ n, X n → Y), Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (∀ a, (S n).manifoldDist a (x n) ≤ r → T.manifoldDist (f n a) y ≤ r) ∧
      (∀ b, T.manifoldDist b y ≤ r → ∃ a, (S n).manifoldDist a (x n) ≤ r ∧ f n a = b) ∧
      ∀ a a', (S n).manifoldDist a (x n) ≤ r → (S n).manifoldDist a' (x n) ≤ r →
        |T.manifoldDist (f n a) (f n a') - (S n).manifoldDist a a'| ≤ η n := by
  classical
  let P : ∀ n, (X n → Y) → ℝ → Prop := fun n f η =>
    (∀ a, (S n).manifoldDist a (x n) ≤ r → T.manifoldDist (f a) y ≤ r) ∧
      (∀ b, T.manifoldDist b y ≤ r → ∃ a, (S n).manifoldDist a (x n) ≤ r ∧ f a = b) ∧
      ∀ a a', (S n).manifoldDist a (x n) ≤ r → (S n).manifoldDist a' (x n) ≤ r →
        |T.manifoldDist (f a) (f a') - (S n).manifoldDist a a'| ≤ η
  -- for each bound there are such maps for all large indices
  have hex : ∀ ε > 0, ∀ᶠ n in atTop, ∃ f η, 0 ≤ η ∧ η ≤ ε ∧ P n f η := fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε) r hr
    filter_upwards [eventually_gt_atTop N, (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Iio_mem_nhds (show 0 < ε / (4 * r) by positivity)), eventually_gt_atTop 0] with n hn hn' hn0
    obtain ⟨F, ⟨⟨-, hsurj⟩, hd⟩, -⟩ := hN n hn
    let f : X n → Y := fun a => if ha : (S n).manifoldDist a (x n) ≤ r then (F ⟨a, ha⟩).1 else y
    have hf : ∀ a (ha : (S n).manifoldDist a (x n) ≤ r), f a = (F ⟨a, ha⟩).1 :=
      fun a ha => dif_pos ha
    refine ⟨f, ε, hε.le, le_rfl, fun a ha => ?_, fun b hb => ?_, fun a a' ha ha' => ?_⟩
    · rw [hf a ha]
      exact (F ⟨a, ha⟩).2
    · obtain ⟨a, ha⟩ := hsurj ⟨b, hb⟩
      exact ⟨a.1, a.2, by rw [hf a.1 a.2]; exact congrArg Subtype.val ha⟩
    · rw [hf a ha, hf a' ha']
      by_cases haa : a = a'
      · subst haa
        rw [T.manifoldDist_eq_zero.2 rfl, (S n).manifoldDist_eq_zero.2 rfl, sub_self, abs_zero]
        exact hε.le
      obtain ⟨h₁, h₂⟩ := hd ⟨a, ha⟩ ⟨a', ha'⟩ fun e => haa (congrArg Subtype.val e)
      replace h₁ : (1 + 1 / (n : ℝ))⁻¹ * (S n).manifoldDist a a' - ε / 2 ≤
          T.manifoldDist (F ⟨a, ha⟩).1 (F ⟨a', ha'⟩).1 := h₁
      replace h₂ : T.manifoldDist (F ⟨a, ha⟩).1 (F ⟨a', ha'⟩).1 ≤
          (1 + 1 / (n : ℝ)) * (S n).manifoldDist a a' + ε / 2 := h₂
      have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hn'' : 1 / (n : ℝ) < ε / (4 * r) := hn'
      have hd0 := (S n).manifoldDist_nonneg a a'
      have hd2 : (S n).manifoldDist a a' ≤ 2 * r := by
        have h₃ := (S n).pseudoMetricSpace.dist_triangle a (x n) a'
        have h₄ : (S n).manifoldDist (x n) a' ≤ r :=
          ((S n).pseudoMetricSpace.dist_comm (x n) a').trans_le ha'
        change (S n).manifoldDist a a' ≤ (S n).manifoldDist a (x n) + (S n).manifoldDist (x n) a'
          at h₃
        linarith
      have h5 : 1 / (n : ℝ) * (S n).manifoldDist a a' ≤ ε / 2 := by
        refine (mul_le_mul hn''.le hd2 hd0 (by positivity)).trans_eq ?_
        field_simp
        ring
      have h6 : (1 - 1 / (n : ℝ)) * (S n).manifoldDist a a' ≤
          (1 + 1 / (n : ℝ))⁻¹ * (S n).manifoldDist a a' :=
        mul_le_mul_of_nonneg_right (by
          rw [← one_div (1 + 1 / (n : ℝ)), le_div_iff₀ (by positivity)]
          nlinarith) hd0
      rw [abs_le]
      constructor <;> nlinarith
  -- take nearly best maps
  let E : ℕ → Set ℝ := fun n => {η | 0 ≤ η ∧ ∃ f, P n f η}
  have hkey : ∀ n, ∃ (f : X n → Y) (η : ℝ), (E n).Nonempty →
      0 ≤ η ∧ P n f η ∧ η < sInf (E n) + 1 / (n + 1) := fun n => by
    by_cases hne : (E n).Nonempty
    · obtain ⟨η, ⟨h0, f, hf⟩, hlt⟩ :=
        Real.lt_sInf_add_pos hne (show (0 : ℝ) < 1 / (n + 1) by positivity)
      exact ⟨f, η, fun _ => ⟨h0, hf, hlt⟩⟩
    · exact ⟨fun _ => y, 0, fun h' => absurd h' hne⟩
  choose f η hfη using hkey
  have hne : ∀ᶠ n in atTop, (E n).Nonempty :=
    (hex 1 one_pos).mono fun n ⟨f, η, h0, _, hf⟩ => ⟨η, h0, f, hf⟩
  refine ⟨η, f, ?_, hne.mono fun n hn => (hfη n hn).2.1⟩
  rw [tendsto_order]
  refine ⟨fun e he => hne.mono fun n hn => he.trans_le (hfη n hn).1, fun e he => ?_⟩
  filter_upwards [hne, hex (e / 2) (half_pos he), (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Iio_mem_nhds (half_pos he))] with n hn ⟨f', η', h0, hle, hf'⟩ hn'
  have h₁ : sInf (E n) ≤ η' := csInf_le ⟨0, fun _ h' => h'.1⟩ ⟨h0, f', hf'⟩
  have h₂ : 1 / ((n : ℝ) + 1) < e / 2 := hn'
  linarith [(hfη n hn).2.2]

end CompleteStructure

end Hyperbolic

end
