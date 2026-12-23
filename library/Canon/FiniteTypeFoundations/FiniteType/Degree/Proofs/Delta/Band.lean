/-
Points, turning frames and velocities in a band of straight strands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Member
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Moved
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Straight

/-!
# A band of straight strands in window coordinates

In the coordinates of a window put into a band of equally spaced straight strands, a point of the
tangle is on a line or outside the closed window.  Angles along the lines give a field of frames
which is supported in the window, and a map with the germ of one carrying the lines onto strands
carries their velocities to those of the strands.

## Main results

* `FiniteTypeFoundations.band_cases`, `FiniteTypeFoundations.exists_windowTurn`.
* `FiniteTypeFoundations.fderiv_windowLine`: velocities and framings on the lines.
-/

open Set Metric Topology
open Canon.BraidWord (Layer strand)
open TangleB (IsIncrDiffeo)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The closed window of `m` lines. -/
def closedWindow (m : ℕ) : Set Space :=
  {x | x 0 ∈ Icc (0 : ℝ) ((m : ℝ) + 1) ∧ x 1 ∈ Icc (-1) 1 ∧ x 2 ∈ Icc (-1) 2}

theorem window_subset_closedWindow (m : ℕ) : window m ⊆ closedWindow m := fun _ h =>
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩

theorem isClosed_closedWindow (m : ℕ) : IsClosed (closedWindow m) :=
  ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2))))

theorem isCompact_closedWindow (m : ℕ) : IsCompact (closedWindow m) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedWindow m)
    (Metric.isBounded_closedBall (x := (0 : Space)) (r := (m : ℝ) + 5) |>.subset fun x hx => ?_)
  obtain ⟨h0, h1, h2⟩ := hx
  have hm := m.cast_nonneg (α := ℝ)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

variable {a ε ζ δ η : ℝ}

/-- **The points of a tangle with a band of straight strands**: on a line of the window, moving
vertically, or outside the closed window. -/
theorem band_cases {c k n : ℕ} {T : TangleB c k} {l mid r : List Bool}
    (hmid : mid.length = n) (hε : 0 < ε) (hη : 0 < η) (ha : a = ε * ((l.length : ℝ) + 1))
    (hδdef : δ = η / 4)
    (hlines : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
      (q ∈ T.orientedCarrier ↔ ∃ i : Fin (l ++ mid ++ r).length, ∃ c : ℝ, 0 < c ∧
        q = ((windowPlace ε l.length mid.length i, 0, q.1.2.2),
          (0, 0, if (l ++ mid ++ r)[i] then -c else c))))
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier) :
    (∃ (p : Fin n) (z c : ℝ), q.1 = chartPoint a ε ζ δ !₂[(p : ℝ) + 1, 0, z] ∧
      |q.1.2.2 - ζ| < η ∧ c ≠ 0 ∧ q.2 = (0, 0, c)) ∨
      chartCoord a ε ζ δ q.1 ∉ closedWindow n := by
  have hδ : 0 < δ := by rw [hδdef]; positivity
  by_cases hz : (q.1.2.2 - ζ) / δ ∈ Icc (-1 : ℝ) 2
  swap
  · exact Or.inr fun h => hz (by simpa [chartCoord] using h.2.2)
  rw [mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at hz
  have hb : |q.1.2.2 - ζ| < η := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨i, c, hc, e⟩ := (hlines q hb).1 hq
  have hx : q.1.1 = windowPlace ε l.length mid.length i := congrArg (fun q => q.1.1) e
  have hX : chartCoord a ε ζ δ q.1 0 = ((i : ℕ) : ℝ) + 1 + (if l.length ≤ i then 1 else 0) +
      (if l.length + mid.length ≤ i then 1 else 0) - ((l.length : ℝ) + 1) := by
    simp only [chartCoord, hx, windowPlace, ha]
    simp
    field_simp
  rcases lt_or_ge (i : ℕ) l.length with hi | hi
  · refine Or.inr fun h => ?_
    have hi' : ((i : ℕ) : ℝ) + 1 ≤ l.length := by exact_mod_cast hi
    rw [if_neg (by omega), if_neg (by omega)] at hX
    linarith [h.1.1]
  rcases lt_or_ge (i : ℕ) (l.length + mid.length) with hi' | hi'
  · refine Or.inl ⟨⟨i - l.length, by omega⟩, (q.1.2.2 - ζ) / δ,
      if (l ++ mid ++ r)[i] then -c else c, ?_, hb, ?_, congrArg Prod.snd e⟩
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [hx]
        simp [chartPoint, windowPlace, ha, if_pos hi, if_neg (not_le.2 hi'),
          Nat.cast_sub hi]
        ring
      · have := congrArg (fun q => q.1.2.1) e
        simp only at this
        simp [chartPoint, this]
      · simp [chartPoint]
        field_simp
        ring
    · split_ifs <;> linarith
  · refine Or.inr fun h => ?_
    have hi'' : ((l.length : ℝ) + mid.length) ≤ (i : ℕ) := by exact_mod_cast hi'
    rw [if_pos hi, if_pos hi'] at hX
    have hm' : (mid.length : ℝ) = (n : ℝ) := by exact_mod_cast hmid
    linarith [h.1.2]

variable {m : ℕ}

/-- **A field of turning frames**, supported in the window: on the line `p` the vector
`(0, -1, 0)` plus the field is turned by `s` times the angle `θ p`. -/
theorem exists_windowTurn (hε : 0 < ε) (hδ : 0 < δ) {θ : Fin m → ℝ → ℝ} {τ : Fin m → ℤ}
    (hθc : ∀ p, ContDiff ℝ ∞ (θ p)) (hθ0 : ∀ p, ∀ z ≤ -1, θ p z = 0)
    (hθ2 : ∀ p, ∀ z ≥ 2, θ p z = τ p * (2 * Real.pi)) :
    ∃ E : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (Function.uncurry E) ∧
      (∀ s, (s = 1 ∨ ∀ p, τ p = 0) → ∀ q, chartCoord a ε ζ δ q ∉ window m → E s q = 0) ∧
      ∀ s (p : Fin m) z, E s (chartPoint a ε ζ δ !₂[(p : ℝ) + 1, 0, z]) =
        (Real.sin (s * θ p z), 1 - Real.cos (s * θ p z), 0) := by
  obtain ⟨β, hβc, hβ1, hβ0, hβd⟩ := exists_lineBumps (m := m)
    (show (0 : ℝ) < 1 / 8 by norm_num) (show (1 / 8 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  refine ⟨fun s q => ∑ p, β p (chartCoord a ε ζ δ q) •
    ((Real.sin (s * θ p ((q.2.2 - ζ) / δ)), 1 - Real.cos (s * θ p ((q.2.2 - ζ) / δ)), 0) :
      ℝ × ℝ × ℝ),
    ContDiff.sum fun p _ => ?_, fun s hs q hq => ?_, fun s p z => ?_⟩
  · have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.1 * θ p ((x.2.2.2 - ζ) / δ) :=
      contDiff_fst.mul ((hθc p).comp (by fun_prop))
    exact ((hβc p).comp (contDiff_chartCoord.comp contDiff_snd)).smul
      ((Real.contDiff_sin.comp hz).prodMk
        ((contDiff_const.sub (Real.contDiff_cos.comp hz)).prodMk contDiff_const))
  · refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : (1 / 4 : ℝ) ≤ ‖lineCoord p (chartCoord a ε ζ δ q)‖
    · rw [hβ0 p _ hp, zero_smul]
    have hC2 : chartCoord a ε ζ δ q 2 = (q.2.2 - ζ) / δ := by simp [chartCoord]
    have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans (not_le.1 hp).le)
    have him := abs_le.1 ((Complex.abs_im_le_norm _).trans (not_le.1 hp).le)
    simp only [lineCoord] at hre him
    have hpm : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast p.isLt
    have hz : chartCoord a ε ζ δ q 2 ∉ Ioo (-1 : ℝ) 2 := fun hz => hq
      ⟨⟨by linarith [(p : ℕ).cast_nonneg (α := ℝ)], by linarith⟩,
        ⟨by linarith, by linarith⟩, hz⟩
    rw [hC2, mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · rw [hθ0 p _ hz, mul_zero, Real.sin_zero, Real.cos_zero, sub_self]
      simp
    · rcases hs with rfl | hs
      · have hs : Real.sin (τ p * (2 * Real.pi)) = 0 :=
          Real.sin_periodic.int_mul (τ p) |>.eq.trans Real.sin_zero
        simp [hθ2 p _ hz, hs, Real.cos_int_mul_two_pi]
      · simp [hθ2 p _ hz, hs p]
  · have h0 : lineCoord p (!₂[(p : ℝ) + 1, 0, z] : Space) = 0 := by
      apply Complex.ext <;> simp [lineCoord]
    have h1 : ‖lineCoord p (!₂[(p : ℝ) + 1, 0, z] : Space)‖ < 1 / 4 := by
      rw [h0, norm_zero]
      norm_num
    have e2 : ((chartPoint a ε ζ δ !₂[(p : ℝ) + 1, 0, z]).2.2 - ζ) / δ = z := by
      simp [chartPoint]
      field_simp
    simp only
    rw [chartCoord_chartPoint hε.ne' hδ.ne',
      Finset.sum_eq_single p (fun p' _ hp' => by rw [hβd p _ h1 p' hp', zero_smul]) (by simp),
      hβ1 p _ (by rw [h0, norm_zero]; norm_num), one_smul, e2]

/-- A strand of a braid word is smooth. -/
theorem contDiff_strand (w : Canon.BraidWord m) (p : Fin m) : ContDiff ℝ ∞ (strand w p) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hu : ContDiff ℝ ∞ fun z : ℝ => (w.length : ℝ) * (1 - z) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  fin_cases i
  · simp [strand, ← Layer.x_ofWord]
    exact (Layer.contDiff_x (Layer.ofWord w) p).comp hu
  · simp [strand, ← Layer.y_ofWord]
    exact (Layer.contDiff_y (Layer.ofWord w) p).comp hu
  · simp [strand]
    exact contDiff_id

/-- A strand of a braid word climbs with speed one. -/
theorem deriv_strand_two (w : Canon.BraidWord m) (p : Fin m) (s : ℝ) :
    deriv (strand w p) s 2 = 1 := by
  have h1 : HasDerivAt (fun y => strand w p y 2) ((deriv (strand w p) s) 2) s :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (strand w p s) (2 : Fin 3)).comp_hasDerivAt s
      ((contDiff_strand w p).differentiable (by simp) s).hasDerivAt
  rw [← h1.deriv]
  simp [strand]

/-- **Velocities and framings on a line.**  A map with the germ at a line of one which carries
the line onto a strand carries its velocity to that of the strand, and the framing `(0, -1, 0)`
to the turned one up to a positive factor and a tangent vector. -/
theorem fderiv_windowLine (hε : 0 < ε) (hδ : 0 < δ) {w : Canon.BraidWord m} {f₀ f' : Space → Space}
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦc : ContDiff ℝ ∞ Φ)
    (hΦ : ∀ x, Φ (chartPoint a ε ζ δ x) = chartPoint a ε ζ δ (f' x))
    {p : Fin m} {σ θ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {z : ℝ}
    (hline : ∀ z, f₀ !₂[(p : ℝ) + 1, 0, z] = strand w p (σ z))
    (hframe : ∃ A B : ℝ, 0 < A ∧ fderiv ℝ f₀ !₂[(p : ℝ) + 1, 0, z] !₂[0, -1, 0] =
      A • !₂[Real.sin (θ z), -Real.cos (θ z), 0] + B • deriv (strand w p) (σ z))
    (hd0 : DifferentiableAt ℝ f₀ !₂[(p : ℝ) + 1, 0, z])
    (hge : f' =ᶠ[𝓝 (!₂[(p : ℝ) + 1, 0, z] : Space)] f₀) :
    fderiv ℝ Φ (chartPoint a ε ζ δ !₂[(p : ℝ) + 1, 0, z]) (0, 0, 1) =
        (deriv σ z / δ) • chartVec ε δ (deriv (strand w p) (σ z)) ∧
      ∃ A B : ℝ, 0 < A ∧ fderiv ℝ Φ (chartPoint a ε ζ δ !₂[(p : ℝ) + 1, 0, z]) (0, -1, 0) =
        A • (Real.sin (θ z), -Real.cos (θ z), 0) +
          B • chartVec ε δ (deriv (strand w p) (σ z)) := by
  let ℓ : ℝ → Space := fun z => !₂[(p : ℝ) + 1, 0, z]
  let P : Space → ℝ × ℝ × ℝ := chartPoint a ε ζ δ
  have hchain : ∀ v, fderiv ℝ Φ (P (ℓ z)) (chartVec ε δ v) =
      chartVec ε δ (fderiv ℝ f₀ (ℓ z) v) := fun v => by
    have h1 : HasFDerivAt (fun x => Φ (P x)) ((fderiv ℝ Φ (P (ℓ z))).comp (chartVec ε δ))
        (ℓ z) :=
      (hΦc.differentiable (by simp) _).hasFDerivAt.comp _ (hasFDerivAt_chartPoint _)
    have h2 : HasFDerivAt (fun x => Φ (P x))
        ((chartVec ε δ).comp (fderiv ℝ f₀ (ℓ z))) (ℓ z) :=
      ((hasFDerivAt_chartPoint _).comp (ℓ z) hd0.hasFDerivAt).congr_of_eventuallyEq (by
        filter_upwards [hge] with x hx
        show Φ (P x) = P (f₀ x)
        rw [hΦ, hx])
    exact DFunLike.congr_fun (h1.unique h2) v
  have hez : fderiv ℝ f₀ (ℓ z) !₂[(0 : ℝ), 0, 1] =
      deriv σ z • deriv (strand w p) (σ z) := by
    have hdℓ : HasDerivAt ℓ !₂[(0 : ℝ), 0, 1] z := by
      refine (((hasDerivAt_id z).smul_const !₂[(0 : ℝ), 0, 1]).const_add
        !₂[(p : ℝ) + 1, 0, 0]).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
          |>.congr_deriv (one_smul _ _)
      ext i
      fin_cases i <;> simp [ℓ]
    have h1 : HasDerivAt (fun y => f₀ (ℓ y)) (fderiv ℝ f₀ (ℓ z) !₂[(0 : ℝ), 0, 1]) z :=
      hd0.hasFDerivAt.comp_hasDerivAt z hdℓ
    refine h1.unique ?_
    simp only [ℓ, hline]
    exact ((contDiff_strand w p).differentiable (by simp) _).hasDerivAt.scomp z
      (hσ.differentiable (by simp) z).hasDerivAt
  refine ⟨?_, ?_⟩
  · show fderiv ℝ Φ (P (ℓ z)) _ = _
    rw [show ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = δ⁻¹ • chartVec ε δ !₂[(0 : ℝ), 0, 1] by
      simp [hδ.ne'], map_smul, hchain, hez, map_smul, smul_smul]
    congr 1
    ring
  · obtain ⟨A, B, hA, e⟩ := hframe
    refine ⟨A, B / ε, hA, ?_⟩
    show fderiv ℝ Φ (P (ℓ z)) _ = _
    rw [show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = ε⁻¹ • chartVec ε δ !₂[(0 : ℝ), -1, 0] by
      simp [hε.ne'], map_smul, hchain, e, map_add, map_smul, map_smul, smul_add, smul_smul,
      smul_smul]
    congr 1
    · simp
      field_simp
      exact ⟨trivial, trivial⟩
    · congr 1
      ring

end FiniteTypeFoundations

end
