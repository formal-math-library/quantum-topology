/-
Moving the levels of a cobordism with the side wall fixed.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Rotation
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Wall

/-!
# Moving the levels of a cobordism with the side wall fixed

An increasing bijection of the unit interval moves the levels of the solid cylinder.  It carries a
cobordism to another one, but it moves the points of the side wall.  Near the wall the cobordism
consists of strips which are graphs, so the move can be corrected there by rotations: there is a
homeomorphism of the cylinder that fixes every point of its boundary and does the same to the
cobordism and to all points that are not close to the wall.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_bijOn_rescale_of_le`: the homeomorphism.
* `ComparisonTheorems.WehrliEmbedded.exists_bijOn_rescale`: the same for finitely many points.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- An increasing bijection of the unit interval extends to the line. -/
theorem exists_orderIso_extend {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hmono : StrictMonoOn g (Icc 0 1)) (g0 : g 0 = 0) (g1 : g 1 = 1) :
    ∃ e : ℝ ≃o ℝ, ∀ t ∈ Icc (0 : ℝ) 1, e t = g t := by
  let π : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hπ : ∀ t, π t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hπc : Continuous π := by fun_prop
  have hπm : Monotone π := fun s t h => max_le_max le_rfl (min_le_min le_rfl h)
  have hπe : ∀ t ∈ Icc (0 : ℝ) 1, π t = t := fun t ht => by
    simp only [π, min_eq_right ht.2, max_eq_right ht.1]
  have hπd : ∀ s t, s ≤ t → s - π s ≤ t - π t := fun s t h => by
    simp only [π]
    rcases le_total 1 s with h1 | h1 <;> rcases le_total 1 t with h2 | h2 <;>
      rcases le_total 0 s with h3 | h3 <;> rcases le_total 0 t with h4 | h4 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one, h1, h2, h3,
        h4] <;> linarith
  let G : ℝ → ℝ := fun t => g (π t) + (t - π t)
  have hGc : Continuous G := (hg.comp_continuous hπc hπ).add (continuous_id.sub hπc)
  have hGm : StrictMono G := fun s t h => by
    rcases (hπm h.le).eq_or_lt with h1 | h1
    · show g (π s) + (s - π s) < g (π t) + (t - π t)
      rw [h1]
      linarith
    · exact add_lt_add_of_lt_of_le (hmono (hπ s) (hπ t) h1) (hπd s t h.le)
  have hG1 : ∀ t, 1 ≤ t → G t = t := fun t ht => by
    have : π t = 1 := by simp only [π, min_eq_left ht, max_eq_right zero_le_one]
    show g (π t) + (t - π t) = t
    rw [this, g1]
    ring
  have hG0 : ∀ t, t ≤ 0 → G t = t := fun t ht => by
    have : π t = 0 := by simp only [π, min_eq_right (ht.trans zero_le_one), max_eq_left ht]
    show g (π t) + (t - π t) = t
    rw [this, g0]
    ring
  have hGs : Function.Surjective G := hGc.surjective
    (tendsto_id.congr' ((eventually_ge_atTop 1).mono fun t ht => (hG1 t ht).symm))
    (tendsto_id.congr' ((eventually_le_atBot 0).mono fun t ht => (hG0 t ht).symm))
  refine ⟨hGm.orderIsoOfSurjective G hGs, fun t ht => ?_⟩
  show g (π t) + (t - π t) = g t
  rw [hπe t ht]
  ring

/-- A plateau around the point `p`: the value is `1` up to the distance `η` and `0` from the
distance `2 η` on. -/
def plateau (η : ℝ) (p w : ℂ) : ℝ := max 0 (min 1 (2 - ‖w - p‖ / η))

/-- A plateau is continuous. -/
theorem continuous_plateau (η : ℝ) (p : ℂ) : Continuous (plateau η p) := by
  unfold plateau
  fun_prop

/-- A plateau is `1` on the closed disc of radius `η`. -/
theorem plateau_eq_one {η : ℝ} (hη : 0 < η) {p w : ℂ} (h : ‖w - p‖ ≤ η) : plateau η p w = 1 := by
  have h1 : ‖w - p‖ / η ≤ 1 := (div_le_one hη).2 h
  rw [plateau, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A plateau vanishes off the open disc of radius `2 * η`. -/
theorem plateau_eq_zero {η : ℝ} (hη : 0 < η) {p w : ℂ} (h : 2 * η ≤ ‖w - p‖) :
    plateau η p w = 0 := by
  have h1 : 2 ≤ ‖w - p‖ / η := (le_div_iff₀ hη).2 h
  rw [plateau, max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- A plateau changes slowly. -/
theorem abs_plateau_sub_le {η : ℝ} (hη : 0 < η) (p w z : ℂ) :
    |plateau η p w - plateau η p z| ≤ ‖w - z‖ / η := by
  have h1 : |(2 - ‖w - p‖ / η) - (2 - ‖z - p‖ / η)| ≤ ‖w - z‖ / η := by
    have h2 : (2 - ‖w - p‖ / η) - (2 - ‖z - p‖ / η) = (‖z - p‖ - ‖w - p‖) / η := by ring
    rw [h2, abs_div, abs_of_pos hη]
    refine div_le_div_of_nonneg_right ?_ hη.le
    have h3 := abs_norm_sub_norm_le (z - p) (w - p)
    rwa [sub_sub_sub_cancel_right, norm_sub_rev z w] at h3
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (by positivity) h1

/-- **Moving the levels of a cobordism with the side wall fixed.**  Let `g` be an increasing
bijection of the unit interval and `c < 1`.  There is a homeomorphism of the solid cylinder that
fixes every point of its boundary and carries the cobordism `C`, and every set `D` of points at a
distance of at most `c` from the axis, to their preimages under `(z, t) ↦ (z, g t)`. -/
theorem exists_bijOn_rescale_of_le {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C)
    {c : ℝ} (hc : c < 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hmono : StrictMonoOn g (Icc 0 1)) (g0 : g 0 = 0) (g1 : g 1 = 1) :
    ∃ h : ℂ × ℝ → ℂ × ℝ, ContinuousOn h solidCylinder ∧ BijOn h solidCylinder solidCylinder ∧
      (∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 → h q = q) ∧
      h '' C = {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1, g q.2) ∈ C} ∧
      ∀ D : Set (ℂ × ℝ), (∀ q ∈ D, ‖q.1‖ ≤ c ∧ q.2 ∈ Icc (0 : ℝ) 1) →
        h '' D = {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1, g q.2) ∈ D} := by
  obtain ⟨⟨hBf, -, -, -, hB⟩, -, -, hsub, -, -, -, -⟩ := id hC
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨e, he⟩ := exists_orderIso_extend hg hmono g0 g1
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ec : Continuous e := e.continuous
  have ec' : Continuous e.symm := e.symm.continuous
  have e0 : e.symm 0 = 0 := (OrderIso.symm_apply_eq e).2 ((he 0 hI0).trans g0).symm
  have e1 : e.symm 1 = 1 := (OrderIso.symm_apply_eq e).2 ((he 1 hI1).trans g1).symm
  have eI' : ∀ s ∈ Icc (0 : ℝ) 1, e.symm s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨e0 ▸ e.symm.monotone hs.1, e1 ▸ e.symm.monotone hs.2⟩
  have eI : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(e.symm_apply_le.1 (e0.trans_le hs.1)), e.le_symm_apply.1 (hs.2.trans_eq e1.symm)⟩
  -- the sectors and the collar
  set N : ℕ := hBf.toFinset.card with hN
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  obtain ⟨η, hηB, hη⟩ : ∃ η : ℝ, (∀ a ∈ B ×ˢ B, a.1 ≠ a.2 → η < ‖a.1 - a.2‖ / 3) ∧ 0 < η := by
    refine ((((hBf.prod hBf).eventually_all).2 fun a _ => ?_).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    by_cases h : a.1 = a.2
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (small (by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity)).mono fun _ h' _ => h'
  set ε : ℝ := η / (4 * (N + 1)) with hε
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hε0 : 0 < ε := by positivity
  have hεη : ε ≤ η := div_le_self hη.le (by linarith)
  obtain ⟨δ₀, f, hδ₀, hδ₀1, hf, hf1, hfb, hiff⟩ := exists_wall_graphs hC hε0
  obtain ⟨δ, hδc, hδδ, hδ⟩ : ∃ δ : ℝ, δ < 1 - c ∧ δ < δ₀ ∧ 0 < δ :=
    ((small (sub_pos.2 hc)).and ((small hδ₀).and self_mem_nhdsWithin)).exists
  have hδ1 : 0 < 1 - δ := by linarith
  have hr₀ : ∀ {r : ℝ}, r ∈ Icc (1 - δ) 1 → r ∈ Icc (1 - δ₀) 1 := fun {r} hr =>
    ⟨by linarith [hr.1], hr.2⟩
  -- the levels
  let β : ℝ → ℝ := fun r => min 1 ((1 - r) / δ)
  have hβ : ∀ r ∈ Icc (0 : ℝ) 1, β r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨le_min zero_le_one (div_nonneg (by linarith [hr.2]) hδ.le), min_le_left _ _⟩
  have hβ1 : ∀ r, r ≤ 1 - δ → β r = 1 := fun r hr =>
    min_eq_left ((one_le_div hδ).2 (by linarith))
  have hβ0 : β 1 = 0 := by simp [β]
  have hβc : Continuous β := by fun_prop
  let φ : ℝ → ℝ → ℝ := fun r s => (1 - β r) * s + β r * e.symm s
  have hφ1 : ∀ r s, r ≤ 1 - δ → φ r s = e.symm s := fun r s hr => by
    show (1 - β r) * s + β r * e.symm s = e.symm s
    rw [hβ1 r hr]
    ring
  have hφ0 : ∀ r, φ r 0 = 0 := fun r => by simp [φ, e0]
  have hφ1' : ∀ r, φ r 1 = 1 := fun r => by simp [φ, e1]
  have hφm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono (φ r) := fun r hr s t h => by
    have h1 : 0 < t - s := sub_pos.2 h
    have h2 : 0 < e.symm t - e.symm s := sub_pos.2 (e.symm.strictMono h)
    have h3 : 0 < (1 - β r) * (t - s) + β r * (e.symm t - e.symm s) := by
      rcases (hβ r hr).1.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hβ r hr).2) h1.le) (mul_pos h4 h2)
    show (1 - β r) * s + β r * e.symm s < (1 - β r) * t + β r * e.symm t
    linarith
  have hφc : Continuous fun x : ℝ × ℝ => φ x.1 x.2 := by fun_prop
  have hφI : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, φ r s ∈ Icc (0 : ℝ) 1 := fun r hr s hs =>
    ⟨(hφ0 r).symm.trans_le ((hφm r hr).monotone hs.1),
      ((hφm r hr).monotone hs.2).trans_eq (hφ1' r)⟩
  have hφb : ∀ r ∈ Icc (0 : ℝ) 1, BijOn (φ r) (Icc 0 1) (Icc 0 1) := fun r hr => by
    refine ⟨hφI r hr, (hφm r hr).injective.injOn, ?_⟩
    have h1 := intermediate_value_Icc zero_le_one
      (hφc.comp (Continuous.prodMk_right r)).continuousOn (f := φ r)
    rwa [hφ0, hφ1'] at h1
  -- the angles
  let ρ : ℂ × ℝ → ℝ := fun q => max ‖q.1‖ (1 - δ)
  have hρ0 : ∀ q, 0 < ρ q := fun q => hδ1.trans_le (le_max_right _ _)
  have hρc : Continuous ρ := by fun_prop
  let A : ℂ × ℝ → ℝ := fun q => ∑ p ∈ hBf.toFinset, plateau η p ((ρ q)⁻¹ • q.1) *
    (f p (ρ q, e (φ ‖q.1‖ q.2)) - f p (ρ q, q.2))
  have hAc : Continuous A := by
    refine continuous_finsetSum _ fun p hp => ?_
    have h1 := (hf p (hBf.mem_toFinset.1 hp)).continuous
    have h2 : Continuous fun q : ℂ × ℝ => φ ‖q.1‖ q.2 :=
      hφc.comp (continuous_fst.norm.prodMk continuous_snd)
    refine Continuous.mul ((continuous_plateau η p).comp
      ((hρc.inv₀ fun q => (hρ0 q).ne').smul continuous_fst)) (Continuous.sub ?_ ?_)
    · exact h1.comp (hρc.prodMk (ec.comp h2))
    · exact h1.comp (hρc.prodMk continuous_snd)
  have hAl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r,
      ∀ w ∈ sphere (0 : ℂ) r, r * |A (z, t) - A (w, t)| ≤ ‖z - w‖ / 2 := by
    intro r hr t ht z hz w hw
    rw [mem_sphere_zero_iff_norm] at hz hw
    set r' : ℝ := max r (1 - δ) with hr'
    have hr'0 : 0 < r' := hδ1.trans_le (le_max_right _ _)
    have hr'I : r' ∈ Icc (1 - δ₀) 1 := hr₀ ⟨le_max_right _ _, max_le hr.2 (by linarith)⟩
    have ez : ρ (z, t) = r' := by simp only [ρ, hz, hr']
    have ew : ρ (w, t) = r' := by simp only [ρ, hw, hr']
    have h1 : |A (z, t) - A (w, t)| ≤ ∑ p ∈ hBf.toFinset, ‖z - w‖ / r' / η * (2 * ε) := by
      simp only [A, ez, ew, hz, hw]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      have hpB := hBf.mem_toFinset.1 hp
      rw [← sub_mul, abs_mul]
      refine mul_le_mul ((abs_plateau_sub_le hη _ _ _).trans_eq ?_) ?_ (abs_nonneg _)
        (by positivity)
      · rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr'0.le, inv_mul_eq_div]
      · have h2 := hfb p hpB r' hr'I _ (eI _ (hφI r hr t ht))
        have h3 := hfb p hpB r' hr'I t ht
        exact (abs_sub _ _).trans (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul, ← hN] at h1
    have h2 : r * |A (z, t) - A (w, t)| ≤ r' * (N * (‖z - w‖ / r' / η * (2 * ε))) :=
      mul_le_mul (le_max_left _ _) h1 (abs_nonneg _) hr'0.le
    refine h2.trans ?_
    have h3 : r' * (N * (‖z - w‖ / r' / η * (2 * ε))) = ‖z - w‖ / 2 * (N / (N + 1)) := by
      rw [hε]
      field_simp
      ring
    rw [h3]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  -- the homeomorphism
  let h : ℂ × ℝ → ℂ × ℝ := fun q => (q.1 * Complex.exp (A q * Complex.I), φ ‖q.1‖ q.2)
  have hin : ∀ q : ℂ × ℝ, ‖q.1‖ ≤ 1 - δ → h q = (q.1, e.symm q.2) := fun q hq => by
    have h1 : A q = 0 := Finset.sum_eq_zero fun p _ => by
      rw [hφ1 _ _ hq, e.apply_symm_apply, sub_self, mul_zero]
    show (q.1 * Complex.exp (A q * Complex.I), φ ‖q.1‖ q.2) = _
    rw [h1, hφ1 _ _ hq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hout : ∀ r ∈ Icc (1 - δ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ B,
      h (r * (p * Complex.exp (f p (r, s) * Complex.I)), s) =
        (r * (p * Complex.exp (f p (r, e (φ r s)) * Complex.I)), φ r s) := by
    intro r hr s hs p hp
    have hr0 : 0 < r := hδ1.trans_le hr.1
    set w : ℂ := p * Complex.exp (f p (r, s) * Complex.I) with hw
    have hw1 : ‖w‖ = 1 := by rw [hw, norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrw : ‖(r : ℂ) * w‖ = r := by
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hwp : ‖w - p‖ ≤ η := by
      have h1 := norm_mul_exp_sub_le p (f p (r, s)) 0
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, hBn p hp,
        one_mul] at h1
      exact h1.trans ((hfb p hp r (hr₀ hr) s hs).le.trans hεη)
    have hρr : ρ ((r : ℂ) * w, s) = r := by simp only [ρ, hrw, max_eq_left hr.1]
    have hA : A ((r : ℂ) * w, s) = f p (r, e (φ r s)) - f p (r, s) := by
      have h1 : (r : ℝ)⁻¹ • ((r : ℂ) * w) = w := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne',
          Complex.ofReal_one, one_mul]
      simp only [A, hρr, h1, hrw]
      rw [Finset.sum_eq_single p, plateau_eq_one hη hwp, one_mul]
      · intro q hq hqp
        have h2 := hηB (p, q) ⟨hp, hBf.mem_toFinset.1 hq⟩ (Ne.symm hqp)
        have h3 : ‖p - q‖ ≤ ‖w - p‖ + ‖w - q‖ := by
          rw [norm_sub_rev w p]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [plateau_eq_zero hη (by dsimp only at h2; linarith), zero_mul]
      · exact fun h2 => absurd (hBf.mem_toFinset.2 hp) h2
    show ((r : ℂ) * w * Complex.exp (A ((r : ℂ) * w, s) * Complex.I), φ ‖(r : ℂ) * w‖ s) = _
    have h1 : Complex.exp (f p (r, s) * Complex.I) *
        Complex.exp ((f p (r, e (φ r s)) - f p (r, s) : ℝ) * Complex.I) =
          Complex.exp (f p (r, e (φ r s)) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
    rw [hA, hrw, hw, mul_assoc, mul_assoc, h1]
  have hnorm : ∀ q ∈ solidCylinder, ‖q.1‖ ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hq.1⟩
  have hpol : ∀ {z : ℂ} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖z‖ ∈ Icc (1 - δ) 1 → (z, t) ∈ C →
      ∃ p ∈ B, z = ‖z‖ * (p * Complex.exp (f p (‖z‖, t) * Complex.I)) := fun {z t} ht hz hzC => by
    have hz0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hδ1.trans_le hz.1).ne'
    have h1 : (‖z‖ : ℂ) * (z / ‖z‖) = z := mul_div_cancel₀ z hz0
    have h2 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (hδ1.trans_le hz.1).ne']
    obtain ⟨p, hp, h3⟩ := (hiff ‖z‖ (hr₀ hz) t ht _ h2).1 (by rwa [h1])
    exact ⟨p, hp, by rw [← h3, h1]⟩
  have hmemC : ∀ {r t : ℝ} {p : ℂ}, r ∈ Icc (1 - δ) 1 → t ∈ Icc (0 : ℝ) 1 → p ∈ B →
      ((r : ℂ) * (p * Complex.exp (f p (r, t) * Complex.I)), t) ∈ C := fun {r t p} hr ht hp =>
    (hiff r (hr₀ hr) t ht _ (by
      rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, mul_one])).2 ⟨p, hp, rfl⟩
  refine ⟨h, ?_, bijOn_solidCylinder_of_lipschitz hφb hAl, fun q hq hbd => ?_, ?_, ?_⟩
  · have h1 : Continuous h := by
      refine Continuous.prodMk (continuous_fst.mul ?_)
        (hφc.comp (continuous_fst.norm.prodMk continuous_snd))
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hAc).mul continuous_const)
    exact h1.continuousOn
  · have h1 : e (φ ‖q.1‖ q.2) = q.2 ∧ φ ‖q.1‖ q.2 = q.2 ∨ ‖q.1‖ = 1 := by
      rcases hbd with hbd | hbd | hbd
      · exact Or.inr hbd
      · exact Or.inl (by rw [hbd, hφ0, he 0 hI0, g0]; exact ⟨rfl, rfl⟩)
      · exact Or.inl (by rw [hbd, hφ1', he 1 hI1, g1]; exact ⟨rfl, rfl⟩)
    have h2 : A q = 0 ∧ φ ‖q.1‖ q.2 = q.2 := by
      rcases h1 with h1 | h1
      · exact ⟨Finset.sum_eq_zero fun p _ => by rw [h1.1, sub_self, mul_zero], h1.2⟩
      · have h3 : φ ‖q.1‖ q.2 = q.2 := by
          show (1 - β ‖q.1‖) * q.2 + β ‖q.1‖ * e.symm q.2 = q.2
          rw [h1, hβ0]
          ring
        refine ⟨Finset.sum_eq_zero fun p hp => ?_, h3⟩
        have hpB := hBf.mem_toFinset.1 hp
        have h4 : ρ q = 1 := by
          show max ‖q.1‖ (1 - δ) = 1
          rw [h1, max_eq_left (by linarith)]
        rw [h3, h4, hf1 p hpB _ (eI _ hq.2), hf1 p hpB _ hq.2, sub_self, mul_zero]
    show (q.1 * Complex.exp (A q * Complex.I), φ ‖q.1‖ q.2) = q
    rw [h2.1, h2.2, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  · ext ⟨w, t⟩
    constructor
    · rintro ⟨⟨z, s⟩, hzC, hzw⟩
      have hz := hsub hzC
      rcases le_total ‖z‖ (1 - δ) with h1 | h1
      · rw [hin _ h1] at hzw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzw
        refine ⟨eI' s hz.2, ?_⟩
        show (z, g (e.symm s)) ∈ C
        rwa [← he _ (eI' s hz.2), e.apply_symm_apply]
      · have hzI : ‖z‖ ∈ Icc (1 - δ) 1 := ⟨h1, (hnorm _ hz).2⟩
        obtain ⟨p, hp, h2⟩ := hpol hz.2 hzI hzC
        have h3 := hout _ hzI s hz.2 p hp
        rw [← h2, hzw] at h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        have h4 := hφI _ (hnorm _ hz) s hz.2
        refine ⟨h4, ?_⟩
        show (_, g (φ ‖z‖ s)) ∈ C
        rw [← he _ h4]
        exact hmemC hzI (eI _ h4) hp
    · rintro ⟨ht, hwC⟩
      dsimp only at ht hwC
      rw [← he t ht] at hwC
      have hw := hsub hwC
      rcases le_total ‖w‖ (1 - δ) with h1 | h1
      · exact ⟨(w, e t), hwC, (hin _ h1).trans (Prod.ext rfl (e.symm_apply_apply t))⟩
      · have hwI : ‖w‖ ∈ Icc (1 - δ) 1 := ⟨h1, (hnorm _ hw).2⟩
        obtain ⟨p, hp, h2⟩ := hpol hw.2 hwI hwC
        obtain ⟨s, hs, hst⟩ := (hφb _ (hnorm _ hw)).surjOn ht
        refine ⟨_, hmemC hwI hs hp, (hout _ hwI s hs p hp).trans ?_⟩
        rw [hst, ← h2]
  · intro D hD
    ext ⟨w, t⟩
    constructor
    · rintro ⟨q, hq, hqw⟩
      rw [hin q (by linarith [(hD q hq).1])] at hqw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqw
      have h1 := eI' _ (hD q hq).2
      refine ⟨h1, ?_⟩
      show (q.1, g (e.symm q.2)) ∈ D
      rwa [← he _ h1, e.apply_symm_apply]
    · rintro ⟨ht, hwD⟩
      dsimp only at ht hwD
      rw [← he t ht] at hwD
      exact ⟨(w, e t), hwD, (hin _ (by linarith [(hD _ hwD).1])).trans
        (Prod.ext rfl (e.symm_apply_apply t))⟩

/-- The homeomorphism of `exists_bijOn_rescale_of_le`, for a finite set `D` of points off the side
wall. -/
theorem exists_bijOn_rescale {B T₀ T₁ : Set ℂ} {C D : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C)
    (hD : D.Finite) (hD' : ∀ q ∈ D, ‖q.1‖ < 1 ∧ q.2 ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hmono : StrictMonoOn g (Icc 0 1)) (g0 : g 0 = 0)
    (g1 : g 1 = 1) :
    ∃ h : ℂ × ℝ → ℂ × ℝ, ContinuousOn h solidCylinder ∧ BijOn h solidCylinder solidCylinder ∧
      (∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 → h q = q) ∧
      h '' C = {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1, g q.2) ∈ C} ∧
      h '' D = {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1, g q.2) ∈ D} := by
  obtain ⟨c, hDc, hc⟩ : ∃ c : ℝ, (∀ q ∈ D, ‖q.1‖ < c) ∧ c < 1 :=
    (((hD.eventually_all).2 fun q hq => nhdsWithin_le_nhds (Ioi_mem_nhds (hD' q hq).1)).and
      (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1))).exists
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := exists_bijOn_rescale_of_le hC hc hg hmono g0 g1
  exact ⟨h, h1, h2, h3, h4, h5 D fun q hq => ⟨(hDc q hq).le, (hD' q hq).2⟩⟩

end ComparisonTheorems.WehrliEmbedded
