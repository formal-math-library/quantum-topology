/-
Weights on banded tori, read from the side on which the band lies.
-/
import Canon.Lemmas.DiscEmbedding.Good.LoopWeight.Band
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Circles

/-!
# Weights on banded tori of the copies

A torus of a move is a product of a line and the boundary of a square, less a band on the side of
its half; the circle of what hangs on the dual half runs through the opposite corner.  The loop
round the band has the sum of the weights of the square and of that circle, whatever the half.

## Main results

* `DiscEmbedding.LoopWeight.of_rotate`: weights do not see rotations of the circle.
* `DiscEmbedding.LoopWeight.of_band`: the weight of the loop round a band.
-/

open Set Complex Topology
open scoped unitInterval

namespace DiscEmbedding

/-- The reflection of the circle in the imaginary axis for the second half. -/
theorem sideFlip_squareCircle (h : Bool) (r : ℝ) (z : Circle) :
    sideFlip h (squareCircle r z) =
      squareCircle r (if h then Circle.exp Real.pi * z⁻¹ else z) := by
  cases h
  · rfl
  have hz : ((Circle.exp Real.pi * z⁻¹ : Circle) : ℂ) = -(starRingEnd ℂ) (z : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_inv_eq_conj, Complex.exp_pi_mul_I]
    ring
  change sideFlip true ((r / squareNorm (z : ℂ)) • (z : ℂ)) =
    (r / squareNorm ((Circle.exp Real.pi * z⁻¹ : Circle) : ℂ)) •
      ((Circle.exp Real.pi * z⁻¹ : Circle) : ℂ)
  rw [hz, show squareNorm (-(starRingEnd ℂ) (z : ℂ)) = squareNorm (z : ℂ) by simp [squareNorm]]
  apply Complex.ext <;> simp [sideFlip]

/-- The reflection of the circle in the real axis. -/
theorem sheetFlip_squareCircle (b : Bool) (r : ℝ) (z : Circle) :
    sheetFlip b (squareCircle r z) = squareCircle r (if b then z else z⁻¹) := by
  cases b
  · change sheetFlip false ((r / squareNorm (z : ℂ)) • (z : ℂ)) =
      (r / squareNorm ((z⁻¹ : Circle) : ℂ)) • ((z⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv_eq_conj,
      show squareNorm ((starRingEnd ℂ) (z : ℂ)) = squareNorm (z : ℂ) by simp [squareNorm]]
    apply Complex.ext <;> simp [sheetFlip]
  · rfl

namespace LoopWeight

variable {X : Type*} [TopologicalSpace X] {S : Set C(Circle, X)} {w : ℕ}

/-- Weights do not see rotations of the circle. -/
theorem of_rotate {γ γ' : C(Circle, X)} (hγ : LoopWeight S w γ) (θ : ℝ)
    (h : ∀ z, γ' z = γ (Circle.exp θ * z)) : LoopWeight S w γ' := by
  refine hγ.of_homotopic ⟨⟨⟨fun u => γ (Circle.exp (u.1 * θ) * u.2), by fun_prop⟩, fun z => ?_,
    fun z => ?_⟩⟩
  · simp
  · simp [h]

/-- Weights do not see the reflection of a side. -/
theorem of_sideFlip {γ γ' : C(Circle, X)} (hγ : LoopWeight S w γ) (h : Bool)
    (he : ∀ z, γ' z = γ (if h then Circle.exp Real.pi * z⁻¹ else z)) : LoopWeight S w γ' := by
  cases h
  · rwa [show γ' = γ from ContinuousMap.ext fun z => by simpa using he z]
  let γ₁ : C(Circle, X) := ⟨fun z => γ (Circle.exp Real.pi * z), by fun_prop⟩
  exact (hγ.of_rotate (γ' := γ₁) Real.pi fun _ => rfl).reverse fun z => by simpa [γ₁] using he z

/-- Weights do not see the reflection of a sheet. -/
theorem of_sheetFlip {γ γ' : C(Circle, X)} (hγ : LoopWeight S w γ) (b : Bool)
    (he : ∀ z, γ' z = γ (if b then z else z⁻¹)) : LoopWeight S w γ' := by
  cases b
  · exact hγ.reverse fun z => by simpa using he z
  · rwa [show γ' = γ from ContinuousMap.ext fun z => by simpa using he z]

end LoopWeight

variable {E : Type*} [TopologicalSpace E] {Q : Set E} {Φ : ℝ × ℂ → E} {h : Bool} {r p : ℝ}
  {μ u v : C(Circle, Q)}

/-- **The weight of the loop round a band.**  On a torus with the band of half width `r` on the
side of half `h` the loop round the band has the sum of the weights of the square at `1 / 4` and
of the circle through the corner of the other half. -/
theorem LoopWeight.of_band (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hrp : r ≤ p)
    (hΦ : ContinuousOn Φ {x | squareNorm x.2 = p})
    (hper : ∀ y w, Φ (y + 1, w) = Φ (y, w))
    (hQ : ∀ (y : ℝ) (w : ℂ), squareNorm w = p →
      ¬((sideFlip h w).re = p ∧ |w.im| < r ∧ ∃ n : ℤ, |y - n| < r) → Φ (y, w) ∈ Q)
    (hμ : ∀ z, (μ z : E) =
      Φ ((squareCircle r z).re, sideFlip h (⟨p, (squareCircle r z).im⟩ : ℂ)))
    (hu : ∀ z, (u z : E) = Φ (1 / 4, squareCircle p z))
    (hv : ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
      (v (Circle.exp (2 * Real.pi * y)) : E) = Φ (y, sideFlip (!h) (diagPoint p)))
    {S : Set C(Circle, Q)} {a b : ℕ} (ha : LoopWeight S a u) (hb : LoopWeight S b v) :
    LoopWeight S (a + b) μ := by
  classical
  have hp : 0 < p := hr.trans_le hrp
  set F : ℝ × ℂ → Q := fun x =>
    if hx : Φ (x.1, sideFlip h x.2) ∈ Q then ⟨_, hx⟩ else v 1 with hFdef
  have hF : ∀ x ∈ bandedSquare r p, (F x : E) = Φ (x.1, sideFlip h x.2) := fun x hx => by
    simp only [hFdef]
    rw [dif_pos (hQ _ _ ((squareNorm_sideFlip h x.2).trans hx.1) ?_)]
    rw [sideFlip_sideFlip, sideFlip_im]
    rintro ⟨h1, h2, n, h3⟩
    exact hx.2 n ⟨h1, h2, h3⟩
  have hside : Continuous (sideFlip h) := by
    cases h
    · exact continuous_id
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.neg.prodMk Complex.continuous_im)
  have hFc : ContinuousOn F (bandedSquare r p) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hΦ.comp (continuous_fst.prodMk (hside.comp continuous_snd)).continuousOn
      fun x hx => (squareNorm_sideFlip h x.2).trans hx.1).congr fun x hx => hF x hx
  have hFper : ∀ x ∈ bandedSquare r p, F (x.1 + 1, x.2) = F x := fun x _ => by
    simp only [hFdef, hper]
  -- the corner of the other half
  have hw₀ : squareNorm (⟨-p, p⟩ : ℂ) = p := by simp [squareNorm, abs_of_pos hp]
  have hw₁ : ¬((⟨-p, p⟩ : ℂ).re = p ∧ |(⟨-p, p⟩ : ℂ).im| < r) := fun hn => by
    have h1 : -p = p := hn.1
    linarith
  have hcorner : sideFlip h (⟨-p, p⟩ : ℂ) = sideFlip (!h) (diagPoint p) := by
    cases h <;> simp [sideFlip, diagPoint]
  have hmem₀ : ∀ y : ℝ, (y, (⟨-p, p⟩ : ℂ)) ∈ bandedSquare r p := fun y =>
    ⟨hw₀, fun _ hn => hw₁ ⟨hn.1, hn.2.1⟩⟩
  -- the square read from the side of the band
  let u₁ : C(Circle, Q) :=
    ⟨fun z => u (if h then Circle.exp Real.pi * z⁻¹ else z), by cases h <;> simp <;> fun_prop⟩
  have hq : (1 / 4 : ℝ) ∈ Icc r (1 - r) := ⟨hr4, by linarith⟩
  refine LoopWeight.of_bandedSquare hr hr4 hrp hFc hFper hq (μ := μ) (u := u₁) (v := v)
    (fun z => Subtype.ext ?_) (fun z => Subtype.ext ?_) hw₀ hw₁ (fun t => ?_)
    (ha.of_sideFlip h fun _ => rfl) hb
  · have hw := squareNorm_squareCircle hr.le z
    rw [hF _ ⟨?_, fun n hn => ?_⟩]
    · exact hμ z
    · exact (max_eq_left ((le_max_right |(squareCircle r z).re| _).trans
        (hw.le.trans (hrp.trans (le_abs_self p))))).trans (abs_of_pos hp)
    · obtain ⟨-, him, hn⟩ := hn
      change |(squareCircle r z).im| < r at him
      change |(squareCircle r z).re - n| < r at hn
      rw [squareNorm, max_def] at hw
      split_ifs at hw
      · linarith
      · rcases eq_or_ne n 0 with rfl | h0
        · rw [Int.cast_zero, sub_zero] at hn
          linarith
        · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          have h2 := abs_sub_abs_le_abs_sub (n : ℝ) (squareCircle r z).re
          rw [abs_sub_comm (n : ℝ) (squareCircle r z).re] at h2
          linarith
  · rw [hF _ ⟨squareNorm_squareCircle hp.le z, fun n hn => ?_⟩]
    · show (u _ : E) = Φ (1 / 4, sideFlip h (squareCircle p z))
      rw [hu, sideFlip_squareCircle]
    · exact absurd hn.2.2 (not_lt.2 (le_abs_sub_intCast hq.1 hq.2 n))
  · obtain ⟨y, hy, hyt⟩ := exists_angle (Circle.exp (2 * Real.pi * (t : ℝ)))
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (t : ℝ) = y + m := by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hyt.symm
      refine ⟨m, mul_left_cancel₀ (two_ne_zero' ℝ) ?_⟩
      exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    rw [← hyt, hm, apply_add_int_of_mem_bandedSquare hFper (hmem₀ y) m]
    refine Subtype.ext ?_
    rw [hF _ (hmem₀ y), hv y hy]
    rw [hcorner]

end DiscEmbedding
