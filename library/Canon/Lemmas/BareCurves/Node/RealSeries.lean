/-
Lemmas only: the power series of discs and necks near the sheets of a node.
-/
import Canon.Lemmas.BareCurves.Node.SheetUnique
import Canon.Lemmas.BareCurves.Node.SheetedPart
import Canon.Lemmas.BareCurves.Node.TailedSheets

/-!
# The power series of discs and necks

Near a node the sheets of a curve are made of two real functions.  If the curve is a disc, then
these functions have power series near those of the node.  If it is a neck, then there are tails,
which are small.

## Main results

* `BareCurves.IsNodeKind.exists_isRealOn`: the two real functions.
* `BareCurves.exists_forall_discSeries`, `BareCurves.exists_forall_neckSeries`: the power series.
-/

open Filter Metric Set SkeinCount Topology
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

open Series

/-- The power series of a real function is bounded by its values on a larger circle. -/
theorem exists_forall_inner_eq : ∃ K > 0, ∀ (R δ : ℝ) (f : ℂ → ℂ), 5 / 4 < R → IsRealOn R f →
    (∀ s, ‖s‖ = 5 / 4 → ‖f s‖ ≤ δ) →
      ∃ a : Series, ‖a‖ ≤ K * δ ∧ ∀ s, ‖s‖ ≤ 1 → a.inner s = f s := by
  obtain ⟨T, hT⟩ := exists_series (ρ := 5 / 4) (by norm_num)
  refine ⟨‖T‖ + 1, by positivity, fun R δ f hR hf hδ => ?_⟩
  let g : C(Circle, ℂ) := ⟨fun z => f (foldPoint (5 / 4) z),
    hf.1.continuousOn.comp_continuous (continuous_foldPoint _) fun z =>
      mem_ball_zero_iff.2 ((norm_foldPoint (by norm_num) z).trans_lt hR)⟩
  have h1 (z : Circle) : ‖g z‖ ≤ δ := hδ _ (norm_foldPoint (by norm_num) z)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (h1 1)
  refine ⟨T g, (T.le_opNorm g).trans (mul_le_mul (by linarith) ((ContinuousMap.norm_le _ hδ0).2 h1)
    (norm_nonneg _) (by positivity)), fun s hs => ?_⟩
  exact (hT g s hs).unique (hasSum_coefficient (by norm_num) hR hf.1 hf.2 (fun _ => rfl)
    (hs.trans_lt (by norm_num)))

/-- **The root of a neck** is linear but for an outer series. -/
theorem exists_forall_outer_eq : ∃ K > 0, ∀ m ρ : ℝ, |m| ≤ 1 / 10 → |ρ| ≤ 1 / 100 →
    ∃ a : Series, ‖a‖ ≤ K * |ρ| ∧ ∀ s, 1 / 2 ≤ ‖s‖ → neckRoot m ρ s = s - m + a.outer s := by
  obtain ⟨K, hK, hKa⟩ := exists_forall_inner_eq
  refine ⟨K * 16, by positivity, fun m ρ hm hρ => ?_⟩
  -- the function at infinity
  let x (ζ : ℂ) : ℂ := 16 * ρ * ζ ^ 2 / (1 - 2 * m * ζ) ^ 2
  have h1 {ζ : ℂ} (hζ : ‖ζ‖ < 3 / 2) : 7 / 10 ≤ ‖1 - 2 * m * ζ‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (2 * m * ζ)
    rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs] at h2
    nlinarith [norm_nonneg ζ, abs_nonneg m]
  have h2 {ζ : ℂ} (hζ : ‖ζ‖ < 3 / 2) : 1 - 2 * m * ζ ≠ 0 := fun h0 => by
    have h3 := h1 hζ
    rw [h0, norm_zero] at h3
    norm_num at h3
  have hx {ζ : ℂ} (hζ : ‖ζ‖ < 3 / 2) : ‖x ζ‖ < 1 := by
    have h3 := h1 hζ
    have h4 : 0 < ‖1 - 2 * m * ζ‖ ^ 2 := pow_pos (by linarith) 2
    rw [norm_div, norm_pow, div_lt_one h4, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg ζ, abs_nonneg ρ, sq_nonneg ‖ζ‖]
  have hh {ζ : ℂ} (hζ : ‖ζ‖ < 3 / 2) : 1 ≤ ‖1 + halfPlaneRoot (x ζ)‖ := by
    have h3 := re_halfPlaneRoot_pos (hx hζ)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hh0 {ζ : ℂ} (hζ : ‖ζ‖ < 3 / 2) : 1 + halfPlaneRoot (x ζ) ≠ 0 :=
    norm_pos_iff.1 (one_pos.trans_le (hh hζ))
  let f (ζ : ℂ) : ℂ := 8 * ρ / (1 - 2 * m * ζ) / (1 + halfPlaneRoot (x ζ))
  have hf : IsRealOn (3 / 2) f := by
    refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have hζ := mem_ball_zero_iff.1 hζ
      have h3 : DifferentiableAt ℂ x ζ :=
        DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (h2 hζ))
      have h4 : DifferentiableAt ℂ (fun ζ => 1 + halfPlaneRoot (x ζ)) ζ :=
        (DifferentiableAt.comp ζ (differentiableAt_halfPlaneRoot (hx hζ)) h3).const_add 1
      have h5 : DifferentiableAt ℂ (fun ζ : ℂ => 8 * ρ / (1 - 2 * m * ζ)) ζ :=
        DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (h2 hζ)
      exact (h5.fun_div h4 (hh0 hζ)).differentiableWithinAt
    · have h3 : x (conj ζ) = conj (x ζ) := by
        simp [x, Complex.conj_ofNat]
      simp only [f, h3, halfPlaneRoot_conj (hx (mem_ball_zero_iff.1 hζ))]
      simp [Complex.conj_ofNat]
  have hfρ (ζ : ℂ) (hζ : ‖ζ‖ = 5 / 4) : ‖f ζ‖ ≤ 16 * |ρ| := by
    have h3 : ‖ζ‖ < 3 / 2 := by linarith
    have h4 := h1 h3
    have h5 : 7 / 10 ≤ ‖1 - 2 * m * ζ‖ * ‖1 + halfPlaneRoot (x ζ)‖ := by
      nlinarith [hh h3, norm_nonneg (1 - 2 * m * ζ)]
    change ‖8 * (ρ : ℂ) / (1 - 2 * m * ζ) / (1 + halfPlaneRoot (x ζ))‖ ≤ _
    rw [div_div, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg ρ]
  obtain ⟨a, ha, has⟩ := hKa _ _ f (by norm_num) hf hfρ
  refine ⟨a, by linarith, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
  have hζ : ‖(2 * s)⁻¹‖ ≤ 1 := norm_inv_le_one hs
  have hζ' : ‖(2 * s)⁻¹‖ < 3 / 2 := by linarith
  have h3 : 1 - 2 * m * (2 * s)⁻¹ = (s - m) / s := by
    field_simp
  have h4 : s - m ≠ 0 := fun h0 => h2 hζ' (by rw [h3, h0, zero_div])
  have h5 : x (2 * s)⁻¹ = 4 * ρ / (s - m) ^ 2 := by
    simp only [x, h3]
    field_simp
    ring
  have h6 := hh0 hζ'
  have h7 := sq_halfPlaneRoot (hx hζ')
  rw [h5] at h6 h7
  rw [outer_eq_mul_inner, has _ hζ]
  simp only [f, h3, h5, neckRoot]
  set q := halfPlaneRoot (4 * ρ / (s - m) ^ 2)
  field_simp at h7 ⊢
  linear_combination 2 * h7

variable {n : ℕ} {Ω : Set ℂ} {ε : Fin n → ℂ}

/-- At both kinds of nodes the two functions of which the sheets are made are bounded by them. -/
theorem IsNodeKind.norm_le (hε : IsNodeKind Ω ε) {A B : ℂ → ℂ} {c δ : ℝ} (hc : c < 2)
    (hA : ∀ s, ‖s‖ = c → A (conj s) = conj (A s)) (hB : ∀ s, ‖s‖ = c → B (conj s) = conj (B s))
    (h : ∀ k, ∀ s ∈ Ω, ‖s‖ = c → ‖A s + ε k * B s‖ ≤ δ) {s : ℂ} (hs : ‖s‖ = c) :
    ‖A s‖ ≤ δ ∧ ‖B s‖ ≤ δ := by
  have hsum {p q v : ℂ} (hp : ‖p‖ ≤ δ) (hq : ‖q‖ ≤ δ) (hv : 2 * ‖v‖ = ‖p + q‖ ∨ 2 * ‖v‖ = ‖p - q‖) :
      ‖v‖ ≤ δ := by
    have h1 := norm_add_le p q
    have h2 := norm_sub_le p q
    rcases hv with hv | hv <;> linarith
  have hnc (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  rcases hε with ⟨rfl, hε⟩ | ⟨rfl, hε⟩
  · obtain rfl : n = 2 := by simpa using congrArg List.length hε
    obtain ⟨h0, h1⟩ : ε 0 = 1 ∧ ε 1 = -1 := by simpa using hε
    have h2 {s : ℂ} (hi : 0 ≤ s.im) (hs : ‖s‖ = c) : ‖A s‖ ≤ δ ∧ ‖B s‖ ≤ δ := by
      have h3 := h 0 s ⟨hi, hs.trans_lt hc⟩ hs
      have h4 := h 1 s ⟨hi, hs.trans_lt hc⟩ hs
      rw [h0] at h3
      rw [h1] at h4
      constructor
      · refine hsum h3 h4 (.inl ?_)
        rw [← Complex.norm_two, ← norm_mul]
        ring_nf
      · refine hsum h3 h4 (.inr ?_)
        rw [← Complex.norm_two, ← norm_mul]
        ring_nf
    rcases le_total 0 s.im with hi | hi
    · exact h2 hi hs
    · have h3 := h2 (s := conj s) (by simpa using hi) (by rwa [hnc])
      rwa [hA s hs, hB s hs, hnc, hnc] at h3
  · obtain rfl : n = 1 := by simpa using congrArg List.length hε
    obtain h0 : ε 0 = Complex.I := by simpa using hε
    have h1 := h 0 s (mem_ball_zero_iff.2 (hs.trans_lt hc)) hs
    have hs' : ‖conj s‖ = c := by rwa [hnc]
    have h2 := h 0 (conj s) (mem_ball_zero_iff.2 (hs'.trans_lt hc)) hs'
    rw [← hnc, hA s hs, hB s hs, h0, map_add, map_mul, Complex.conj_conj, Complex.conj_conj,
      Complex.conj_I] at h2
    rw [h0] at h1
    constructor
    · refine hsum h1 h2 (.inl ?_)
      rw [← Complex.norm_two, ← norm_mul]
      ring_nf
    · refine hsum h1 h2 (.inr ?_)
      have h3 : A s + Complex.I * B s - (A s + -Complex.I * B s) = 2 * Complex.I * B s := by ring
      rw [h3, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]

/-- Functions on the sheets that are real along the boundary are made of two real functions. -/
theorem IsNodeKind.exists_isRealOn (hε : IsNodeKind Ω ε) {f : Fin n → ℂ → ℂ}
    (hf : ∀ k, ContinuousOn (f k) Ω) (hf' : ∀ k, DifferentiableOn ℂ (f k) (interior Ω))
    (hr : ∀ k, ∀ a ∈ Ω, a ∉ interior Ω → (f k a).im = 0) :
    ∃ A B, IsRealOn 2 A ∧ IsRealOn 2 B ∧ ∀ k, ∀ a ∈ Ω, f k a = A a + ε k * B a := by
  rcases hε with ⟨rfl, hε⟩ | ⟨rfl, hε⟩
  · obtain rfl : n = 2 := by simpa using congrArg List.length hε
    obtain ⟨h0, h1⟩ : ε 0 = 1 ∧ ε 1 = -1 := by simpa using hε
    have h2 (k : Fin 2) := RealLineReflection.exists_symmetric_extension (U := ball 0 2) isOpen_ball
      (fun z hz => by simpa using hz) ((hf k).mono (halfDisc_eq 2 ▸ (inter_comm _ _).subset))
        (fun z hz hz' => (hf' k).differentiableAt
          (isOpen_interior.mem_nhds (interior_halfDisc 2 ▸ ⟨hz', hz⟩)))
            (fun z hz hz' => hr k z ⟨hz'.ge, mem_ball_zero_iff.1 hz⟩ fun h => by
              rw [interior_halfDisc] at h
              exact h.1.ne' hz')
    choose F hF hFf hFc using h2
    refine ⟨fun z => (F 0 z + F 1 z) / 2, fun z => (F 0 z - F 1 z) / 2,
      ⟨((hF 0).fun_add (hF 1)).div_const 2, fun z hz => ?_⟩,
      ⟨((hF 0).fun_sub (hF 1)).div_const 2, fun z hz => ?_⟩, fun k a ha => ?_⟩
    · simp [hFc _ z hz, Complex.conj_ofNat]
    · simp [hFc _ z hz, Complex.conj_ofNat]
    · have h3 (k : Fin 2) : f k a = F k a := (hFf k ⟨mem_ball_zero_iff.2 ha.2, ha.1⟩).symm
      fin_cases k
      · rw [Fin.zero_eta, h0, h3]
        ring
      · rw [Fin.mk_one, h1, h3]
        ring
  · obtain rfl : n = 1 := by simpa using congrArg List.length hε
    obtain h0 : ε 0 = Complex.I := by simpa using hε
    have h1 := hf' 0
    rw [isOpen_ball.interior_eq] at h1
    have h2 := differentiableOn_conj_conj h1
    refine ⟨fun z => (f 0 z + conj (f 0 (conj z))) / 2,
      fun z => (f 0 z - conj (f 0 (conj z))) / (2 * Complex.I),
      ⟨(h1.fun_add h2).div_const 2, fun z _ => ?_⟩,
      ⟨(h1.fun_sub h2).div_const (2 * Complex.I), fun z _ => ?_⟩, fun k a _ => ?_⟩
    · simp [Complex.conj_ofNat, add_comm]
    · simp [Complex.conj_ofNat]
      ring
    · rw [Subsingleton.elim k 0, h0]
      field_simp
      ring

section Near

variable {R : ℝ} {f X Y : ℂ → ℂ} {x₀ y₀ : Series}

theorem IsRealOn.mono {r : ℝ} (h : IsRealOn R f) (hr : r ≤ R) : IsRealOn r f :=
  ⟨h.1.mono (ball_subset_ball hr), fun z hz => h.2 z (ball_subset_ball hr hz)⟩

theorem IsRealOn.sub (hf : IsRealOn R f) (hX : IsRealOn R X) : IsRealOn R fun s => f s - X s :=
  ⟨hf.1.fun_sub hX.1, fun z hz => by simp only [hf.2 z hz, hX.2 z hz, map_sub]⟩

/-- Near functions have near power series. -/
private theorem exists_forall_norm_sub_le : ∃ K > 0, ∀ (δ : ℝ) (f X : ℂ → ℂ) (x₀ : Series),
    IsRealOn (15 / 8) f → IsRealOn 2 X → (∀ s, ‖s‖ ≤ 1 → x₀.inner s = X s) →
      (∀ s, ‖s‖ = 5 / 4 → ‖f s - X s‖ ≤ δ) →
        ∃ x : Series, ‖x - x₀‖ ≤ K * δ ∧ ∀ s, ‖s‖ ≤ 1 → x.inner s = f s := by
  obtain ⟨K, hK, h⟩ := exists_forall_inner_eq
  refine ⟨K, hK, fun δ f X x₀ hf hX hx hδ => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h _ δ _ (by norm_num) (hf.sub (hX.mono (by norm_num))) hδ
  refine ⟨x₀ + a, by rwa [add_sub_cancel_left], fun s hs => ?_⟩
  rw [inner_eq_sum hs, map_add, ← inner_eq_sum hs, ← inner_eq_sum hs, ha' s hs, hx s hs,
    add_sub_cancel]

variable (hε : IsNodeKind Ω ε) (hX : IsRealOn 2 X) (hY : IsRealOn 2 Y)
  (hx : ∀ s, ‖s‖ ≤ 1 → x₀.inner s = X s) (hy : ∀ s, ‖s‖ ≤ 1 → y₀.inner s = Y s)
include hε hX hY hx hy

/-- **Discs near the sheets of a node** have near power series. -/
theorem exists_forall_discSeries {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ A B : ℂ → ℂ,
    IsRealOn (15 / 8) A → IsRealOn (15 / 8) B →
      (∀ k, ∀ a ∈ Ω, ‖a‖ = 5 / 4 → ‖A a + ε k * B a - (X a + ε k * Y a)‖ ≤ δ) →
        ∃ x y : Series, ‖x - x₀‖ ≤ η ∧ ‖y - y₀‖ ≤ η ∧
          ∀ s, ‖s‖ ≤ 1 → x.inner s = A s ∧ y.inner s = B s := by
  obtain ⟨K, hK, h⟩ := exists_forall_norm_sub_le
  refine ⟨η / K, by positivity, fun A B hA hB hAB => ?_⟩
  have h1 {s : ℂ} (hs : ‖s‖ = 5 / 4) : s ∈ ball (0 : ℂ) (15 / 8) ∧ s ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, hs]
    norm_num
  have h2 (s : ℂ) (hs : ‖s‖ = 5 / 4) := hε.norm_le (A := fun s => A s - X s)
    (B := fun s => B s - Y s) (by norm_num)
    (fun s hs => by rw [hA.2 s (h1 hs).1, hX.2 s (h1 hs).2, map_sub])
    (fun s hs => by rw [hB.2 s (h1 hs).1, hY.2 s (h1 hs).2, map_sub])
    (fun k s hs hs' => by
      have h3 := hAB k s hs hs'
      rwa [show A s + ε k * B s - (X s + ε k * Y s) = A s - X s + ε k * (B s - Y s) by ring]
        at h3) hs
  obtain ⟨x, hx1, hx2⟩ := h _ A X x₀ hA hX hx fun s hs => (h2 s hs).1
  obtain ⟨y, hy1, hy2⟩ := h _ B Y y₀ hB hY hy fun s hs => (h2 s hs).2
  rw [mul_div_cancel₀ _ hK.ne'] at hx1 hy1
  exact ⟨x, y, hx1, hy1, fun s hs => ⟨hx2 s hs, hy2 s hs⟩⟩

/-- **Necks near the sheets of a node** have near power series, and small tails. -/
theorem exists_forall_neckSeries {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ (m ρ : ℝ) (A V : ℂ → ℂ),
    |m| ≤ δ → |ρ| ≤ δ → IsRealOn (15 / 8) A → IsRealOn (15 / 8) V →
      (∀ k, ∀ a ∈ Ω, ‖a‖ = 5 / 4 →
        ‖A a + ε k * V a * neckRoot m ρ a - (X a + ε k * Y a)‖ ≤ δ) →
          ∃ x y T v : Series, ‖x - x₀‖ ≤ η ∧ ‖y - y₀‖ ≤ η ∧ ‖T‖ ≤ η ∧ ‖v - shift y₀‖ ≤ η ∧
            ∀ s, ‖s‖ ≤ 1 → x.inner s = A s ∧ v.inner s = V s ∧
              (1 / 2 ≤ ‖s‖ → y.inner s + T.outer s = V s * neckRoot m ρ s) := by
  obtain ⟨K, hK, h⟩ := exists_forall_norm_sub_le
  obtain ⟨_, _, h'⟩ := exists_forall_inner_eq
  obtain ⟨L, hL, hLa⟩ := exists_forall_outer_eq
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) (5 / 4)).exists_bound_of_continuousOn
    (hY.1.continuousOn.mono (sphere_subset_ball (by norm_num)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (5 / 4 : ℝ) (by simp))
  set M := 1 + (C + 1) * (1 + L)
  have hM : 0 < M := by positivity
  set D := K + K * M + (‖y₀‖ + 1) * (1 + L)
  have hD : 0 < D := by positivity
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ > 0, δ ≤ 1 / 100 ∧ (1 + L) * δ ≤ 1 / 4 ∧
      K * M * δ ≤ 1 ∧ D * δ ≤ η := by
    have h1 : Tendsto (fun δ : ℝ => ((1 + L) * δ, K * M * δ, D * δ)) (𝓝[>] 0) (𝓝 (0, 0, 0)) := by
      have h2 : Continuous fun δ : ℝ => ((1 + L) * δ, K * M * δ, D * δ) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually (prod_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      (prod_mem_nhds (Iic_mem_nhds one_pos) (Iic_mem_nhds hη)))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) (1 / 100) := Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨δ, hδ, h3, h4, h5⟩ := (h3.and h2).exists
    exact ⟨δ, hδ.1, hδ.2, h3, h4, h5⟩
  refine ⟨δ, hδ, fun m ρ A V hm hρ hA hV hAV => ?_⟩
  obtain ⟨w, hw, hws⟩ := hLa m ρ (by linarith) (by linarith)
  have hw' : ‖w‖ ≤ L * δ := hw.trans (mul_le_mul_of_nonneg_left hρ hL.le)
  have h1 {s : ℂ} (hs : ‖s‖ = 5 / 4) : s ∈ ball (0 : ℂ) (15 / 8) ∧ s ∈ ball (0 : ℂ) 2 ∧
      4 * |ρ| < ‖s - m‖ ^ 2 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, hs]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have h2 := norm_sub_norm_le s m
    rw [hs, Complex.norm_real, Real.norm_eq_abs] at h2
    nlinarith
  -- the functions on the circle
  have h2 (s : ℂ) (hs : ‖s‖ = 5 / 4) := hε.norm_le (A := fun s => A s - X s)
    (B := fun s => V s * neckRoot m ρ s - Y s) (by norm_num)
    (fun s hs => by rw [hA.2 s (h1 hs).1, hX.2 s (h1 hs).2.1, map_sub])
    (fun s hs => by
      rw [hV.2 s (h1 hs).1, hY.2 s (h1 hs).2.1, neckRoot_conj (h1 hs).2.2, map_sub, map_mul])
    (fun k s hs hs' => by
      refine (congrArg norm ?_).trans_le (hAV k s hs hs')
      ring) hs
  have h3 (s : ℂ) (hs : ‖s‖ = 5 / 4) : ‖neckRoot m ρ s - s‖ ≤ (1 + L) * δ := by
    rw [hws s (by linarith), show s - m + w.outer s - s = w.outer s - m by ring]
    have h4 := norm_sub_le (w.outer s) m
    have h5 := norm_outer_le (by linarith : 1 / 2 ≤ ‖s‖) w
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    linarith
  have h4 (s : ℂ) (hs : ‖s‖ = 5 / 4) : ‖V s‖ ≤ C + 1 := by
    have h5 := norm_sub_norm_le s (s - neckRoot m ρ s)
    rw [norm_sub_rev s, sub_sub_cancel] at h5
    have h6 := norm_sub_norm_le (V s * neckRoot m ρ s) (Y s)
    rw [norm_mul] at h6
    nlinarith [h3 s hs, (h2 s hs).2, hC s (by simpa using hs), norm_nonneg (V s)]
  have h5 (s : ℂ) (hs : ‖s‖ = 5 / 4) : ‖s * V s - Y s‖ ≤ M * δ := by
    rw [show s * V s - Y s = V s * neckRoot m ρ s - Y s - V s * (neckRoot m ρ s - s) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h6 := mul_le_mul (h4 s hs) (h3 s hs) (norm_nonneg _) (by linarith)
    have h7 := (h2 s hs).2
    simp only [M]
    linarith
  obtain ⟨x, hx1, hx2⟩ := h δ A X x₀ hA hX hx fun s hs => (h2 s hs).1
  obtain ⟨p, hp1, hp2⟩ := h (M * δ) (fun s => s * V s) Y y₀
    ⟨differentiableOn_id.fun_mul hV.1, fun z hz => by simp only [hV.2 z hz, map_mul]⟩ hY hy h5
  obtain ⟨v, -, hv⟩ := h' _ _ V (by norm_num) hV h4
  have h6 : mulInner (monomial 1) v = p := by
    refine (eq_of_inner_add_outer_eq (b := 0) (b' := 0) fun s _ hs => ?_).1
    rw [inner_mulInner hs, hv s hs, hp2 s hs, inner_eq_sum hs, sum_monomial, pow_one]
  have hsh (a : Series) : ‖shift a‖ ≤ ‖a‖ := (shift.le_of_opNorm_le norm_shift_le a).trans_eq
    (one_mul _)
  have h7 : ‖v - shift y₀‖ ≤ K * M * δ := by
    rw [← shift_mulInner v, h6, ← map_sub, mul_assoc]
    exact (hsh _).trans hp1
  have h8 : ‖v‖ ≤ ‖y₀‖ + 1 := by
    have h9 := norm_add_le (v - shift y₀) (shift y₀)
    rw [sub_add_cancel] at h9
    linarith [hsh y₀]
  have h9 : ‖v‖ * ‖w‖ ≤ (‖y₀‖ + 1) * (L * δ) :=
    mul_le_mul h8 hw' (norm_nonneg _) (by positivity)
  have h10 : K * δ + K * M * δ + ((‖y₀‖ + 1) * δ + (‖y₀‖ + 1) * (L * δ)) ≤ η := by
    refine le_trans (le_of_eq ?_) hδ4
    ring
  have h11 : 0 ≤ K * M * δ ∧ 0 ≤ K * δ ∧ 0 ≤ (‖y₀‖ + 1) * δ ∧ 0 ≤ (‖y₀‖ + 1) * (L * δ) :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨x, mulInner v (monomial 1 - m • monomial 0) + crossInner v w, crossOuter v w, v,
    by linarith, ?_, (norm_crossOuter_apply_le v w).trans (by linarith), by linarith,
    fun s hs => ⟨hx2 s hs, hv s hs, fun hs' => ?_⟩⟩
  · have h12 : mulInner v (monomial 1 - m • monomial 0) + crossInner v w - y₀ =
        p - y₀ - m • v + crossInner v w := by
      rw [map_sub, map_smul, mulInner_comm v (monomial 1), h6, mulInner_comm v,
        mulInner_monomial_zero]
      abel
    have h13 := norm_add_le (p - y₀ - m • v) (crossInner v w)
    have h14 := norm_sub_le (p - y₀) (m • v)
    have h15 := mul_le_mul hm h8 (norm_nonneg v) hδ.le
    rw [norm_smul, Real.norm_eq_abs] at h14
    rw [h12]
    linarith [norm_crossInner_apply_le v w]
  · rw [← inner_mul_inner_add_outer hs' hs, hv s hs, hws s hs']
    congr 2
    simp [inner_eq_sum hs, sum_monomial]

end Near

end BareCurves
