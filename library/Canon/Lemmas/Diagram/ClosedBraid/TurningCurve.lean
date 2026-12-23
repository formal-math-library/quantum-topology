/-
Closed plane curves that turn positively about the origin and the rays that they meet.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.Diagram.ClosedBraid.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curves that turn about the origin

A closed plane curve whose angular velocity about the origin is positive has an increasing angle,
which grows by `d ≥ 1` turns over a period, and it meets every ray from the origin at `d`
parameters of a period.  A second curve that makes an acute angle with it at every parameter turns
as often.  A family of such curves is, without its crossings, a closed braid diagram about the
origin whose number of strands is the total number of turns.

## Main results

* `Diagram.exists_turning_angle`: the increasing angle and the number of turns.
* `Diagram.exists_rayParams`: the parameters at which a ray is met.
* `Diagram.turns_eq_of_inner_pos`: nearby curves turn equally often.
* `Diagram.encard_rayPoints`: counting the points over a ray.
* `Diagram.PlaneDiagram.isClosedBraidDiagram_of_turning`: turning diagrams are closed braids.
-/

open Set

open scoped ContDiff RealInnerProductSpace

namespace Diagram

variable {c c' : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A point in polar coordinates about the origin has the coordinates `r cos φ`, `r sin φ`. -/
theorem polarPoint_zero_apply (r φ : ℝ) :
    polarPoint 0 r φ 0 = r * Real.cos φ ∧ polarPoint 0 r φ 1 = r * Real.sin φ := by
  simp [polarPoint]

/-- A point of a ray from the origin, in polar coordinates. -/
theorem polarPoint_zero_eq_rayPoint (r α : ℝ) : polarPoint 0 r α = AnnularPD.rayPoint α r := by
  ext j
  fin_cases j <;> simp [polarPoint, AnnularPD.rayPoint]

/-- **The angle of a curve that turns positively.**  It increases strictly, grows by `d ≥ 1`
turns over a period, and places the curve at its distance from the origin. -/
theorem exists_turning_angle (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c (2 * Real.pi))
    (hW : ∀ t, 0 < planeDet (c t) (deriv c t)) :
    ∃ (Θ : ℝ → ℝ) (d : ℕ), 0 < d ∧ Continuous Θ ∧ StrictMono Θ ∧
      (∀ t, Θ (t + 2 * Real.pi) = Θ t + d * (2 * Real.pi)) ∧
      ∀ t, 0 < ‖c t‖ ∧ c t = polarPoint 0 ‖c t‖ (Θ t) := by
  have hcoord : ∀ j, ContDiff ℝ ∞ fun t => c t j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hc
  have hperc : ∀ j, Function.Periodic (fun t => c t j) (2 * Real.pi) := fun j t =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v j) (hp t)
  have hd : ∀ j t, deriv (fun t => c t j) t = deriv c t j := fun j t =>
    (deriv_euclidean_apply (hc.differentiable (by simp) t) j).symm
  have hN : ∀ t, 0 < c t 0 ^ 2 + c t 1 ^ 2 := by
    intro t
    by_contra hcon
    have h0 : c t 0 = 0 := by nlinarith [sq_nonneg (c t 0), sq_nonneg (c t 1)]
    have h1 : c t 1 = 0 := by nlinarith [sq_nonneg (c t 0), sq_nonneg (c t 1)]
    have := hW t
    simp [planeDet, h0, h1] at this
  obtain ⟨Θ, k, hΘ, hstep, hxy⟩ :=
    Knot.Link.AngularForm.exists_polar_angle (hcoord 0) (hcoord 1) (hperc 0) (hperc 1) hN
  have hnorm : ∀ t, ‖c t‖ = √(c t 0 ^ 2 + c t 1 ^ 2) := fun t => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hpol : ∀ t, c t = polarPoint 0 ‖c t‖ (Θ t) := fun t => by
    ext j
    fin_cases j
    · exact (hxy t).1.trans (by rw [← hnorm]; exact (polarPoint_zero_apply _ _).1.symm)
    · exact (hxy t).2.trans (by rw [← hnorm]; exact (polarPoint_zero_apply _ _).2.symm)
  have hr0 : ∀ t, 0 < ‖c t‖ := fun t => by
    rw [hnorm]
    exact Real.sqrt_pos.2 (hN t)
  -- the derivative of the angle
  have hpos : ∀ t, 0 < deriv Θ t := by
    intro t
    have hΘd : HasDerivAt Θ (deriv Θ t) t := (hΘ.differentiable (by simp) t).hasDerivAt
    obtain ⟨r', hr⟩ : ∃ r', HasDerivAt (fun s => ‖c s‖) r' t :=
      ⟨_, ((hc.differentiable (by simp) t).norm ℝ (norm_pos_iff.1 (hr0 t))).hasDerivAt⟩
    have h0 : HasDerivAt (fun s => c s 0)
        (r' * Real.cos (Θ t) + ‖c t‖ * (-Real.sin (Θ t) * deriv Θ t)) t := by
      refine (hr.mul hΘd.cos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      exact ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hpol s)).trans
        (polarPoint_zero_apply _ _).1)
    have h1 : HasDerivAt (fun s => c s 1)
        (r' * Real.sin (Θ t) + ‖c t‖ * (Real.cos (Θ t) * deriv Θ t)) t := by
      refine (hr.mul hΘd.sin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      exact ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hpol s)).trans
        (polarPoint_zero_apply _ _).2)
    have hWt := hW t
    rw [planeDet, ← hd, ← hd, h0.deriv, h1.deriv,
      show c t 0 = ‖c t‖ * Real.cos (Θ t) from
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hpol t)).trans
          (polarPoint_zero_apply _ _).1,
      show c t 1 = ‖c t‖ * Real.sin (Θ t) from
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hpol t)).trans
          (polarPoint_zero_apply _ _).2] at hWt
    have he : ‖c t‖ * Real.cos (Θ t) * (r' * Real.sin (Θ t) +
          ‖c t‖ * (Real.cos (Θ t) * deriv Θ t)) -
        ‖c t‖ * Real.sin (Θ t) * (r' * Real.cos (Θ t) +
          ‖c t‖ * (-Real.sin (Θ t) * deriv Θ t)) = ‖c t‖ ^ 2 * deriv Θ t := by
      linear_combination ‖c t‖ ^ 2 * deriv Θ t * Real.sin_sq_add_cos_sq (Θ t)
    rw [he] at hWt
    exact pos_of_mul_pos_right hWt (sq_nonneg _)
  have hmono : StrictMono Θ := strictMono_of_deriv_pos hpos
  have hk : 0 < k := by
    have h := hmono (show (0 : ℝ) < 0 + 2 * Real.pi by linarith [Real.pi_pos])
    rw [hstep] at h
    have : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith) Real.two_pi_pos.le
    exact_mod_cast this
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  exact ⟨Θ, d, by exact_mod_cast hk, hΘ.continuous, hmono, fun t => by simpa using hstep t,
    fun t => ⟨hr0 t, hpol t⟩⟩

variable {Θ Θ' : ℝ → ℝ} {d d' : ℕ}

/-- **A ray is met at as many parameters of a period as the curve turns.** -/
theorem exists_rayParams (hΘc : Continuous Θ) (hΘ : StrictMono Θ)
    (hstep : ∀ t, Θ (t + 2 * Real.pi) = Θ t + d * (2 * Real.pi))
    (hpol : ∀ t, 0 < ‖c t‖ ∧ c t = polarPoint 0 ‖c t‖ (Θ t)) (α : ℝ) :
    ∃ T : Finset ℝ, T.card = d ∧ ∀ t, t ∈ T ↔
      t ∈ Ico 0 (2 * Real.pi) ∧ ∃ r > 0, c t = AnnularPD.rayPoint α r := by
  classical
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set z₀ : ℤ := ⌈(Θ 0 - α) / (2 * Real.pi)⌉ with hz₀
  have hlevel : ∀ z : ℤ, z ∈ Finset.Ico z₀ (z₀ + d) →
      ∃ t ∈ Ico 0 (2 * Real.pi), Θ t = α + z * (2 * Real.pi) := by
    intro z hz
    rw [Finset.mem_Ico] at hz
    have h1 : Θ 0 ≤ α + z * (2 * Real.pi) := by
      have h := Int.ceil_le.1 hz.1
      rw [div_le_iff₀ hπ] at h
      linarith
    have h2 : α + z * (2 * Real.pi) < Θ (2 * Real.pi) := by
      have hlt : (z - d : ℤ) < ⌈(Θ 0 - α) / (2 * Real.pi)⌉ := by omega
      have h := Int.lt_ceil.1 hlt
      rw [lt_div_iff₀ hπ] at h
      have hs := hstep 0
      rw [zero_add] at hs
      push_cast at h
      linarith
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hπ.le hΘc.continuousOn ⟨h1, h2.le⟩
    exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun he => h2.ne (by rw [← hte, he])⟩, hte⟩
  choose! τ hτmem hτ using hlevel
  refine ⟨(Finset.Ico z₀ (z₀ + d)).image τ, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    intro a ha b hb hab
    have := (hτ a ha).symm.trans ((congrArg Θ hab).trans (hτ b hb))
    simpa [hπ.ne'] using this
  · rintro ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨hτmem z hz, ‖c (τ z)‖, (hpol _).1, (hpol (τ z)).2.trans ?_⟩
    rw [hτ z hz, polarPoint_add_int_mul_two_pi, polarPoint_zero_eq_rayPoint]
  · rintro ⟨htI, r, hr, he⟩
    have he' : polarPoint 0 ‖c t‖ (Θ t) = polarPoint 0 r α := by
      rw [← (hpol t).2, he, polarPoint_zero_eq_rayPoint]
    obtain ⟨-, z, hz⟩ := (polarPoint_eq_iff (hpol t).1 hr).1 he'
    have h1 : Θ 0 ≤ Θ t := hΘ.monotone htI.1
    have h2 : Θ t < Θ 0 + d * (2 * Real.pi) := by
      have := hΘ htI.2
      have hs := hstep 0
      rw [zero_add] at hs
      linarith
    have hzmem : z ∈ Finset.Ico z₀ (z₀ + d) := by
      rw [Finset.mem_Ico]
      refine ⟨Int.ceil_le.2 (by rw [div_le_iff₀ hπ]; linarith), ?_⟩
      have : (z - d : ℤ) < z₀ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hπ]; push_cast; linarith)
      omega
    exact Finset.mem_image.2 ⟨z, hzmem, hΘ.injective ((hτ z hzmem).trans hz.symm)⟩

/-- **Curves at an acute angle turn equally often.** -/
theorem turns_eq_of_inner_pos (hΘ : Continuous Θ) (hΘ' : Continuous Θ')
    (hstep : ∀ t, Θ (t + 2 * Real.pi) = Θ t + d * (2 * Real.pi))
    (hstep' : ∀ t, Θ' (t + 2 * Real.pi) = Θ' t + d' * (2 * Real.pi))
    (hpol : ∀ t, 0 < ‖c t‖ ∧ c t = polarPoint 0 ‖c t‖ (Θ t))
    (hpol' : ∀ t, 0 < ‖c' t‖ ∧ c' t = polarPoint 0 ‖c' t‖ (Θ' t))
    (hacute : ∀ t, 0 < ⟪c t, c' t⟫) : d = d' := by
  set D : ℝ → ℝ := fun t => Θ' t - Θ t with hD
  have hcos : ∀ t, 0 < Real.cos (D t) := by
    intro t
    have h := hacute t
    rw [(hpol t).2, (hpol' t).2, polarPoint, polarPoint, zero_add, zero_add, real_inner_smul_left,
      real_inner_smul_right] at h
    have he : ⟪(!₂[Real.cos (Θ t), Real.sin (Θ t)] : EuclideanSpace ℝ (Fin 2)),
        !₂[Real.cos (Θ' t), Real.sin (Θ' t)]⟫ = Real.cos (D t) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, hD, Real.cos_sub]
    rw [he] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h (norm_nonneg _)) (norm_nonneg _)
  have hsmall : |D (0 + 2 * Real.pi) - D 0| < Real.pi := by
    by_contra hge
    rw [not_lt] at hge
    have hmem : D 0 + Real.pi ∈ uIcc (D 0) (D (0 + 2 * Real.pi)) ∨
        D 0 - Real.pi ∈ uIcc (D 0) (D (0 + 2 * Real.pi)) := by
      rcases le_abs.1 hge with h | h
      · exact Or.inl (mem_uIcc_of_le (by linarith [Real.pi_pos]) (by linarith))
      · exact Or.inr (mem_uIcc_of_ge (by linarith) (by linarith [Real.pi_pos]))
    have hDc : ContinuousOn D (uIcc 0 (0 + 2 * Real.pi)) := (hΘ'.sub hΘ).continuousOn
    rcases hmem with h | h <;> obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hDc h
    · have := hcos s
      rw [hs, Real.cos_add_pi] at this
      linarith [hcos 0]
    · have := hcos s
      rw [hs, Real.cos_sub_pi] at this
      linarith [hcos 0]
  simp only [hD, hstep, hstep'] at hsmall
  rw [show Θ' 0 + d' * (2 * Real.pi) - (Θ 0 + d * (2 * Real.pi)) - (Θ' 0 - Θ 0) =
    ((d' : ℝ) - d) * (2 * Real.pi) by ring, abs_mul, abs_of_pos Real.two_pi_pos] at hsmall
  have h1 : |((d' : ℤ) - d : ℤ)| < 1 := by
    have : |((d' : ℝ) - d)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg ((d' : ℝ) - d)]
    exact_mod_cast this
  rw [Int.abs_lt_one_iff] at h1
  omega

/-- **The points over a ray.**  If each component `c i` turns `d i` times and the points `f i t`
of different parameters of a period over the ray differ, there are `∑ i, d i` of them. -/
theorem encard_rayPoints {m : ℕ} {X : Type*} {f : Fin m → ℝ → X}
    {c : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)} {Θ : Fin m → ℝ → ℝ} {d : Fin m → ℕ}
    (hf : ∀ i, Function.Periodic (f i) (2 * Real.pi))
    (hc : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hΘc : ∀ i, Continuous (Θ i)) (hΘ : ∀ i, StrictMono (Θ i))
    (hstep : ∀ i t, Θ i (t + 2 * Real.pi) = Θ i t + d i * (2 * Real.pi))
    (hpol : ∀ i t, 0 < ‖c i t‖ ∧ c i t = polarPoint 0 ‖c i t‖ (Θ i t)) (α : ℝ)
    (hinj : ∀ i j s t, (∃ r > 0, c i s = AnnularPD.rayPoint α r) → f i s = f j t →
      SameParam i j s t) :
    {q | ∃ i t, f i t = q ∧ ∃ r > 0, c i t = AnnularPD.rayPoint α r}.encard =
      ((∑ i, d i : ℕ) : ℕ∞) := by
  classical
  choose T hTcard hT using fun i => exists_rayParams (hΘc i) (hΘ i) (hstep i) (hpol i) α
  have hset : {q | ∃ i t, f i t = q ∧ ∃ r > 0, c i t = AnnularPD.rayPoint α r} =
      ↑((Finset.univ.sigma T).image fun p => f p.1 p.2) := by
    ext q
    simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_univ, true_and, Sigma.exists]
    constructor
    · rintro ⟨i, t, rfl, hr⟩
      set t₀ := t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) with ht₀
      refine ⟨i, t₀, (hT i t₀).2 ⟨⟨?_, ?_⟩, ?_⟩, (hf i).sub_int_mul_eq _⟩
      · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi)))
          Real.two_pi_pos.le
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1
        simp only [ht₀]
        linarith
      · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi)))
          Real.two_pi_pos
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
        simp only [ht₀]
        linarith
      · rwa [(hc i).sub_int_mul_eq]
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨i, t, rfl, ((hT i t).1 ht).2⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn]
  · simp [Finset.card_sigma, hTcard]
  · rintro ⟨i, s⟩ hs ⟨j, t⟩ ht he
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and] at hs ht
    obtain ⟨⟨hs0, hs1⟩, hsr⟩ := (hT i s).1 hs
    obtain ⟨⟨ht0, ht1⟩, -⟩ := (hT j t).1 ht
    obtain ⟨rfl, z, hz⟩ := hinj i j s t hsr he
    have h1 : (-1 : ℝ) < z := by nlinarith [Real.pi_pos]
    have h2 : (z : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hz0 : z = 0 := by
      have : (-1 : ℤ) < z ∧ z < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
    obtain rfl : s = t := by rw [hz0] at hz; simpa [sub_eq_zero] using hz
    rfl

/-- **A diagram whose curves turn positively is a closed braid diagram** with as many strands as
its curves turn in all. -/
theorem PlaneDiagram.isClosedBraidDiagram_of_turning {m : ℕ} (D : PlaneDiagram m)
    {Θ : Fin m → ℝ → ℝ} {d : Fin m → ℕ} (hΘc : ∀ i, Continuous (Θ i))
    (hΘ : ∀ i, StrictMono (Θ i))
    (hstep : ∀ i t, Θ i (t + 2 * Real.pi) = Θ i t + d i * (2 * Real.pi))
    (hpol : ∀ i t, 0 < ‖D i t‖ ∧ D i t = polarPoint 0 ‖D i t‖ (Θ i t)) :
    D.IsClosedBraidDiagram 0 (∑ i, d i) := by
  refine ⟨fun i => ⟨fun t => ‖D i t‖, Θ i, hΘc i, hΘ i, hpol i⟩, fun φ hφ => ?_⟩
  have hray : ∀ r, polarPoint 0 r φ = AnnularPD.rayPoint φ r := fun r =>
    polarPoint_zero_eq_rayPoint r φ
  rw [← encard_rayPoints (f := fun i => D i) (fun i => D.periodic i) (fun i => D.periodic i)
    hΘc hΘ hstep hpol φ ?_]
  · congr 1
    ext q
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
      exact ⟨i, t, ht, r, hr, by rw [ht, hray]⟩
    · rintro ⟨i, t, rfl, r, hr, ht⟩
      exact ⟨⟨r, hr, by rw [ht, hray]⟩, i, t, rfl⟩
  · rintro i j s t ⟨r, hr, hs⟩ he
    by_contra hne
    exact hφ r hr (by rw [hray, ← hs]; exact ⟨i, j, s, t, rfl, he.symm, hne⟩)

end Diagram
