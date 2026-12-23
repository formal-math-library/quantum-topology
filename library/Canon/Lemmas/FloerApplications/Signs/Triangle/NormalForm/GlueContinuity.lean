/-
Glued potentials and borders that move with the time of gluing.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceGluing
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Nearby
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.ModelRealised

/-!
# Moving gluings at an outer end

The potential glued at an outer end depends continuously, uniformly after weighting, on the time
of gluing and on the two pieces, and a border of the strip read at that end moves continuously.
So an orientation of the normal forms is constant on a connected set of times on which the moving
borders frame the glued potentials.

## Main definitions

* `FarFloer.Signs.IsContinuousBorder`: borders of one shape that move continuously.

## Main results

* `FarFloer.Signs.exists_isContinuousBorder_sideBorder`: borders read at a moving end.
* `FarFloer.Signs.isTriangleSupContinuous_sideField`,
  `FarFloer.Signs.isSupContinuous_sideField`: glued potentials, on the triangle and on the strip.
* `FarFloer.Signs.IsTriangleModelSign.eq_of_continuous`: constancy along moving borders.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripShift stripForms StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleForms triangleTargets)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The moved right-hand side decays at the three ends at one rate, uniformly near one time. -/
theorem exists_movedTarget_majorant {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) (σ : ℤˣ)
    (T₀ : ℝ) : ∃ k > 0, ∃ K, ∀ T, |T - T₀| ≤ 1 / 2 → ∀ x ∈ triangleStrip,
      ‖movedTarget σ T f x - movedTarget σ T₀ f x‖ ≤
        |T - T₀| * (K * Real.exp (-k * endWeight x)) := by
  obtain ⟨k₁, hk₁, K₁, hK₁⟩ := exists_smoothTransition_le_endWeight
  obtain ⟨k₀, hk₀, K₀, hK₀⟩ := exists_norm_stripShift_sub_le hf (sideShift σ T₀)
  refine ⟨min k₁ (k₀ / 2), lt_min hk₁ (half_pos hk₀), 2 * |K₀| * max |K₁| (Real.exp (3 * k₀ / 2)),
    fun T hT x hx => ?_⟩
  have he : |sideShift σ T - sideShift σ T₀| = 2 * |T - T₀| := by
    rw [sideShift, sideShift, ← mul_sub, abs_mul, abs_coe_units, one_mul, ← mul_sub, abs_mul,
      abs_of_pos two_pos]
  have h := hK₀ (sideShift σ T) (by linarith) x hx.1
  rw [movedTarget, movedTarget, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  set u := Real.smoothTransition (((σ : ℤ) : ℝ) * x.2)
  set W := endWeight x
  have hW : 0 ≤ W := (abs_nonneg _).trans (le_endWeight x).1
  have key : u * Real.exp (-k₀ * |x.2|) ≤
      max |K₁| (Real.exp (3 * k₀ / 2)) * Real.exp (-min k₁ (k₀ / 2) * W) := by
    rcases le_or_gt (((σ : ℤ) : ℝ) * x.2) 6 with h6 | h6
    · calc u * Real.exp (-k₀ * |x.2|) ≤ u * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.2]))
              (Real.smoothTransition.nonneg _)
        _ ≤ |K₁| * Real.exp (-k₁ * W) := by
          rw [mul_one]
          exact (hK₁ x hx σ h6).trans
            (mul_le_mul_of_nonneg_right (le_abs_self K₁) (Real.exp_pos _).le)
        _ ≤ _ := mul_le_mul (le_max_left _ _)
            (Real.exp_le_exp.2 (by nlinarith [min_le_left k₁ (k₀ / 2)])) (Real.exp_pos _).le
            ((abs_nonneg _).trans (le_max_left _ _))
    · have h1 : 1 ≤ |x.2| := by
        have := le_abs_self (((σ : ℤ) : ℝ) * x.2)
        rw [abs_mul, abs_coe_units, one_mul] at this
        linarith
      calc u * Real.exp (-k₀ * |x.2|) ≤ 1 * Real.exp (-k₀ * |x.2|) :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.exp_pos _).le
        _ ≤ Real.exp (3 * k₀ / 2) * Real.exp (-(k₀ / 2) * W) := by
          rw [one_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [endWeight_le_of_time h1])
        _ ≤ _ := mul_le_mul (le_max_right _ _)
            (Real.exp_le_exp.2 (by nlinarith [min_le_right k₁ (k₀ / 2)])) (Real.exp_pos _).le
            ((abs_nonneg _).trans (le_max_left _ _))
  calc u * ‖stripShift (sideShift σ T) f x - stripShift (sideShift σ T₀) f x‖
      ≤ u * (2 * |T - T₀| * (|K₀| * Real.exp (-k₀ * |x.2|))) :=
        mul_le_mul_of_nonneg_left ((h.trans_eq (by rw [he])).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_abs_self K₀) (Real.exp_pos _).le) (by positivity)))
          (Real.smoothTransition.nonneg _)
    _ = 2 * |T - T₀| * |K₀| * (u * Real.exp (-k₀ * |x.2|)) := by ring
    _ ≤ 2 * |T - T₀| * |K₀| * (max |K₁| (Real.exp (3 * k₀ / 2)) *
          Real.exp (-min k₁ (k₀ / 2) * W)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- A moved right-hand side depends continuously on the time. -/
theorem eventually_norm_movedTarget_sub_le {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d)
    (σ : ℤˣ) (T₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in 𝓝 T₀,
      ‖(triangleSpaces d).tgt ⟨movedTarget σ T f, movedTarget_mem hf σ T⟩ -
        (triangleSpaces d).tgt ⟨movedTarget σ T₀ f, movedTarget_mem hf σ T₀⟩‖ ≤ ε := by
  obtain ⟨k, hk, K, hK⟩ := exists_movedTarget_majorant hf σ T₀
  obtain ⟨M, hM⟩ := exists_scaleRatio_le
  set G : Lp ℝ 4 (puncturedMeasure ({0} : Finset ℝ)) :=
    (memLp_exp_endWeight (p := 4) (by norm_num) four_ne_top hk K).toLp _
  have hlim : Tendsto (fun T => |T - T₀| * |M| * ‖G‖) (𝓝 T₀) (𝓝 0) := by
    have : Continuous fun T => |T - T₀| * |M| * ‖G‖ := by fun_prop
    simpa using this.tendsto T₀
  filter_upwards [hlim.eventually_le_const hε,
    Metric.closedBall_mem_nhds T₀ (one_half_pos (α := ℝ))] with T hT hT'
  replace hT' : |T - T₀| ≤ 1 / 2 := hT'
  refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (g := G) ?_) hT
  filter_upwards [Lp.coeFn_sub
      ((triangleSpaces d).tgt ⟨movedTarget σ T f, movedTarget_mem hf σ T⟩)
      ((triangleSpaces d).tgt ⟨movedTarget σ T₀ f, movedTarget_mem hf σ T₀⟩),
    triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨movedTarget σ T f, movedTarget_mem hf σ T⟩,
    triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨movedTarget σ T₀ f, movedTarget_mem hf σ T₀⟩,
    (memLp_exp_endWeight (p := 4) (by norm_num) four_ne_top hk K).coeFn_toLp,
    ae_mem_openStrip] with x e₁ e₂ e₃ e₄ hx
  have hx' := openStrip_subset_triangleStrip hx
  rw [e₁, Pi.sub_apply,
    show (((triangleSpaces d).tgt ⟨movedTarget σ T f, movedTarget_mem hf σ T⟩ : TriangleE d) :
      ℝ × ℝ → Fin d → ℂ) x = scaleRatio x • movedTarget σ T f x from e₂,
    show (((triangleSpaces d).tgt ⟨movedTarget σ T₀ f, movedTarget_mem hf σ T₀⟩ : TriangleE d) :
      ℝ × ℝ → Fin d → ℂ) x = scaleRatio x • movedTarget σ T₀ f x from e₃,
    e₄, ← smul_sub, norm_smul, Real.norm_of_nonneg (scaleRatio_pos hx').le, Real.norm_eq_abs]
  calc scaleRatio x * ‖movedTarget σ T f x - movedTarget σ T₀ f x‖
      ≤ |M| * (|T - T₀| * |K * Real.exp (-k * endWeight x)|) :=
        mul_le_mul ((hM x hx').trans (le_abs_self M)) ((hK T hT' x hx').trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _))) (norm_nonneg _) (abs_nonneg _)
    _ = _ := by ring

/-- Borders of one shape whose vectors move continuously in `L⁴` and whose equations move
continuously as forms on the sections of class `W^{1,4}`. -/
def IsContinuousBorder (K : Set ℝ) (b : ℝ → StripBorder d) : Prop :=
  ∃ (m n : ℕ) (ψ : ℝ → Fin m → ℝ × ℝ → Fin d → ℂ)
    (Q : ℝ → (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ),
    (∀ τ, b τ = ⟨m, n, ψ τ, Q τ, M⟩) ∧ ∀ τ₀ ∈ K, ∀ ε > 0, ∀ᶠ τ in 𝓝[K] τ₀,
      (∀ j (h : ψ τ j ∈ triangleTargetSubmodule d) (h₀ : ψ τ₀ j ∈ triangleTargetSubmodule d),
        ‖(triangleSpaces d).tgt ⟨ψ τ j, h⟩ - (triangleSpaces d).tgt ⟨ψ τ₀ j, h₀⟩‖ ≤ ε) ∧
      ∀ i (w : TriangleW d), |Q τ (rep w) i - Q τ₀ (rep w) i| ≤ ε * ‖w‖

/-- A border that stays moves continuously. -/
theorem isContinuousBorder_const (K : Set ℝ) (g : StripBorder d) :
    IsContinuousBorder K fun _ => g := by
  obtain ⟨m, n, ψ, Q, M⟩ := g
  exact ⟨m, n, fun _ => ψ, fun _ => Q, M, fun _ => rfl, fun τ₀ _ ε hε =>
    Eventually.of_forall fun τ => ⟨fun j h h₀ => by simpa using hε.le,
      fun i w => by simp; positivity⟩⟩

/-- Appended borders move continuously when the two do. -/
theorem IsContinuousBorder.append {K : Set ℝ} {b c : ℝ → StripBorder d}
    (hb : IsContinuousBorder K b) (hc : IsContinuousBorder K c) :
    IsContinuousBorder K fun τ => (b τ).append (c τ) := by
  obtain ⟨m, n, ψ, Q, M, hb, hb'⟩ := hb
  obtain ⟨m', n', ψ', Q', M', hc, hc'⟩ := hc
  refine ⟨m + m', n + n', fun τ => Fin.append (ψ τ) (ψ' τ),
    fun τ u => Fin.append (Q τ u) (Q' τ u), Matrix.of fun i j => Fin.addCases
      (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i,
    fun τ => (congrArg₂ Border.append (hb τ) (hc τ)).trans rfl, fun τ₀ hτ₀ ε hε => ?_⟩
  filter_upwards [hb' τ₀ hτ₀ ε hε, hc' τ₀ hτ₀ ε hε] with τ h₁ h₂
  refine ⟨fun j => ?_, fun i w => ?_⟩
  · induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact h₁.1 j
    | right j => simp only [Fin.append_right]; exact h₂.1 j
  · induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact h₁.2 i w
    | right i => simp only [Fin.append_right]; exact h₂.2 i w

/-- **A border read at a moving end** moves continuously once it stays away from the origin. -/
theorem exists_isContinuousBorder_sideBorder {f : StripBorder d}
    (hψ : ∀ j, f.ψ j ∈ stripTargets d) (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d) :
    ∃ L, ∀ (σ : ℤˣ) (K : Set ℝ) (T : ℝ → ℝ), ContinuousOn T K → (∀ τ ∈ K, L ≤ T τ) →
      IsContinuousBorder K fun τ => sideBorder σ f (T τ) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  choose x l hx hQl using hQ
  refine ⟨(1 + ∑ i, |(x i).2|) / 2, fun σ K T hT hL => ⟨m, n,
    fun τ j => movedTarget σ (T τ) (ψ j), fun τ u => Q (stripShift (-sideShift σ (T τ)) u), M,
    fun _ => rfl, fun τ₀ hτ₀ ε hε => ?_⟩⟩
  obtain ⟨C, hC, hH⟩ := exists_norm_triangleEval_sub_le (d := d) two_lt_four four_ne_top
  have hfar : ∀ τ ∈ K, ∀ i, 1 ≤ |(x i).2 + sideShift σ (T τ)| := fun τ hτ i => by
    have h1 : |(x i).2| ≤ ∑ k, |(x k).2| :=
      Finset.single_le_sum (f := fun k => |(x k).2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := hL τ hτ
    have h3 : |sideShift σ (T τ)| = |2 * T τ| := by
      rw [sideShift, abs_mul, abs_coe_units, one_mul]
    have h4 := abs_sub ((x i).2 + sideShift σ (T τ)) (x i).2
    rw [add_sub_cancel_left, h3] at h4
    linarith [le_abs_self (2 * T τ)]
  refine eventually_and.2 ⟨?_, ?_⟩
  · refine Eventually.mono (eventually_all.2 fun j => (hT τ₀ hτ₀).eventually
      (eventually_norm_movedTarget_sub_le (hψ j) σ (T τ₀) hε)) fun τ h j _ _ => h j
  · have hlim : ∀ i, Tendsto (fun τ => ‖l i‖ * (C * ‖((x i).1, (x i).2 + sideShift σ (T τ)) -
        ((x i).1, (x i).2 + sideShift σ (T τ₀))‖ ^ (1 - 2 / (4 : ℝ≥0∞).toReal))) (𝓝[K] τ₀)
        (𝓝 0) := fun i => by
      have h1 : Tendsto (fun τ => ‖((x i).1, (x i).2 + sideShift σ (T τ)) -
          ((x i).1, (x i).2 + sideShift σ (T τ₀))‖) (𝓝[K] τ₀) (𝓝 0) := by
        rw [← tendsto_iff_norm_sub_tendsto_zero]
        exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add
          ((((hT τ₀ hτ₀).tendsto).const_mul 2).const_mul _))
      have h2 := (Real.continuousAt_rpow_const 0 (1 - 2 / (4 : ℝ≥0∞).toReal)
        (Or.inr (by norm_num))).tendsto.comp h1
      rw [Real.zero_rpow (by norm_num)] at h2
      simpa using (h2.const_mul C).const_mul ‖l i‖
    filter_upwards [eventually_all.2 fun i => (hlim i).eventually_le_const hε,
      self_mem_nhdsWithin] with τ hτ hτK i w
    have e : ∀ τ', Q (stripShift (-sideShift σ (T τ')) (rep w)) i =
        l i (triangleEval two_lt_four four_ne_top ((x i).1, (x i).2 + sideShift σ (T τ')) w) :=
      fun τ' => (congrFun (hQl i) _).trans (by simp [stripShift])
    rw [e, e, ← map_sub, ← sub_apply]
    refine ((l i).le_opNorm _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (hτ i) (norm_nonneg w)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((triangleEval two_lt_four four_ne_top _ -
      triangleEval two_lt_four four_ne_top _ : TriangleW d →L[ℝ] Fin d → ℂ).le_of_opNorm_le
        (hH ((x i).1, (x i).2 + sideShift σ (T τ₀)) ⟨(hx i).1, mem_univ _⟩
          ((x i).1, (x i).2 + sideShift σ (T τ)) ⟨(hx i).1, mem_univ _⟩ (hfar τ₀ hτ₀ i)
          (hfar τ hτK i)) w) (norm_nonneg _)

variable {σ : ℤˣ} {R : ℝ} {V V₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The pieces meet at any time between the end of the triangle and the neck. -/
theorem IsJunction.sideField_eq {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsJunction σ R V S S') {T : ℝ} (hT : R ≤ T) (p : ℝ × ℝ) :
    sideField σ S S' T p =
      if R ≤ ((σ : ℤ) : ℝ) * p.2 then S' (moveTime (sideShift σ T) p) else S p := by
  have h0 := h.1
  rw [sideField]
  split_ifs with h₁ h₂ h₂
  · rfl
  · linarith
  · rw [show S p = V from h.2.1 p.1 p.2 h₂]
    exact (h.2.2 _ _ (by rw [mul_sub, mul_sideShift]; linarith)).symm
  · rfl

variable {S S₀ X X₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T T₀ ε η : ℝ}

/-- The glued potential varies as little as the pieces and the moves of the second one. -/
theorem norm_smul_sideField_sub_le (h : IsJunction σ R V S X) (h₀ : IsJunction σ R V₀ S₀ X₀)
    (hT : R ≤ T) (hT₀ : R ≤ T₀) (hTT : |T - T₀| < η / 2)
    (hmod : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |t - t'| < η → ‖X₀ (s, t) - X₀ (s, t')‖ ≤ ε)
    (hX : ∀ q ∈ strip, ‖X q - X₀ q‖ ≤ ε) {p : ℝ × ℝ} (hp : p ∈ strip) {w : ℝ} (hw : |w| ≤ 1)
    (hS : ‖w • (S p - S₀ p)‖ ≤ ε) :
    ‖w • (sideField σ S X T p - sideField σ S₀ X₀ T₀ p)‖ ≤ 2 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hS
  rw [h.sideField_eq hT, h₀.sideField_eq hT₀]
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (X₀ (moveTime (sideShift σ T) p)) _).trans ?_)
    have h₁ := hX (moveTime (sideShift σ T) p) ⟨hp.1, mem_univ _⟩
    have h₂ := hmod p.1 hp.1 (p.2 - sideShift σ T) (p.2 - sideShift σ T₀) (by
      rw [sub_sub_sub_cancel_left, sideShift, sideShift, ← mul_sub, abs_mul, abs_coe_units,
        one_mul, ← mul_sub, abs_mul, abs_of_pos two_pos, abs_sub_comm]
      linarith)
    have e : ∀ c : ℝ, moveTime c p = (p.1, p.2 - c) := fun _ => rfl
    rw [e, e] at *
    linarith
  · linarith

variable {K : Set ℝ} {A A' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {U : ℝ → ℝ}
  {W : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- What is needed to see the potentials glued at moving times vary little. -/
theorem eventually_sideField_near (hU : ContinuousOn U K) (hA' : IsSupContinuous A' K)
    (hstat : ∀ τ ∈ K, ∃ e e' r, IsPotential e e' (A' τ) ∧ IsStatic e e' r (A' τ)) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |t - t'| < η →
        ‖A' τ₀ (s, t) - A' τ₀ (s, t')‖ ≤ ε) ∧
      ∀ᶠ τ in 𝓝[K] τ₀, |U τ - U τ₀| < η / 2 ∧ ∀ q ∈ strip, ‖A' τ q - A' τ₀ q‖ ≤ ε := by
  obtain ⟨e, e', r, hpot, hst⟩ := hstat τ₀ hτ₀
  obtain ⟨η, hη, hmod⟩ := IsStatic.exists_modulus hpot hst hε
  exact ⟨η, hη, hmod,
    ((hU τ₀ hτ₀).eventually (Metric.ball_mem_nhds (U τ₀) (half_pos hη))).and (hA' τ₀ hτ₀ ε hε)⟩

/-- **Gluings at moving times** vary continuously on the triangle. -/
theorem isTriangleSupContinuous_sideField (hU : ContinuousOn U K)
    (hJ : ∀ τ ∈ K, IsJunction σ R (W τ) (A τ) (A' τ)) (hR : ∀ τ ∈ K, R ≤ U τ)
    (hA : IsTriangleSupContinuous A K) (hA' : IsSupContinuous A' K)
    (hstat : ∀ τ ∈ K, ∃ e e' r, IsPotential e e' (A' τ) ∧ IsStatic e e' r (A' τ)) :
    IsTriangleSupContinuous (fun τ => sideField σ (A τ) (A' τ) (U τ)) K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨η, hη, hmod, hev⟩ := eventually_sideField_near hU hA' hstat hτ₀ (half_pos hε)
  filter_upwards [hev, hA τ₀ hτ₀ _ (half_pos hε), self_mem_nhdsWithin] with τ h hS hτ p hp
  refine (norm_smul_sideField_sub_le (hJ τ hτ) (hJ τ₀ hτ₀) (hR τ hτ) (hR τ₀ hτ₀) h.1 hmod
    h.2 hp.1 ?_ (hS p hp)).trans_eq (by ring)
  rw [abs_of_nonneg (triangleWeight_le p).2.2]
  exact (triangleWeight_le p).2.1

/-- Gluings at moving times vary continuously on the strip. -/
theorem isSupContinuous_sideField (hU : ContinuousOn U K)
    (hJ : ∀ τ ∈ K, IsJunction σ R (W τ) (A τ) (A' τ)) (hR : ∀ τ ∈ K, R ≤ U τ)
    (hA : IsSupContinuous A K) (hA' : IsSupContinuous A' K)
    (hstat : ∀ τ ∈ K, ∃ e e' r, IsPotential e e' (A' τ) ∧ IsStatic e e' r (A' τ)) :
    IsSupContinuous (fun τ => sideField σ (A τ) (A' τ) (U τ)) K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨η, hη, hmod, hev⟩ := eventually_sideField_near hU hA' hstat hτ₀ (half_pos hε)
  filter_upwards [hev, hA τ₀ hτ₀ _ (half_pos hε), self_mem_nhdsWithin] with τ h hS hτ p hp
  simpa [mul_div_cancel₀] using norm_smul_sideField_sub_le (hJ τ hτ) (hJ τ₀ hτ₀) (hR τ hτ)
    (hR τ₀ hτ₀) h.1 hmod h.2 hp (w := 1) (by simp) (by simpa using hS p hp)

/-- **Constancy along moving borders.**  An orientation is constant on a connected set on which
continuously moving borders frame continuously moving potentials. -/
theorem IsTriangleModelSign.eq_of_continuous {a b c : Fin d → ℝ} (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsTriangleModelSign a b c sgn) (hK : IsPreconnected K)
    (hS : ∀ τ ∈ K, IsTrianglePotential a b c (A τ)) (hSc : IsTriangleSupContinuous A K)
    {β : ℝ → StripBorder d} (hβ : IsContinuousBorder K β)
    (hf : ∀ τ ∈ K, IsTriangleFraming (β τ) (A τ)) {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K) :
    sgn (A v) (β v) = sgn (A u) (β u) := by
  obtain ⟨m, n, ψ, Q, M, hβe, hβc⟩ := hβ
  refine hK.constant (f := fun τ => sgn (A τ) (β τ)) (fun τ₀ hτ₀ => ?_) hv hu
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => sgn (A τ₀) (β τ₀))
    continuousWithinAt_const ?_ rfl
  obtain ⟨C, hC⟩ := exists_hasInverse_triangle (K := ({()} : Set Unit)) isCompact_singleton
    ha hb hc (S := fun _ => A τ₀) (fun _ _ => hS τ₀ hτ₀)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => hf τ₀ hτ₀)
  obtain ⟨δ, hδ, hnear⟩ := h.exists_eq_of_near ha hb hc C m n
  filter_upwards [hSc τ₀ hτ₀ δ hδ, hβc τ₀ hτ₀ δ hδ, self_mem_nhdsWithin] with τ hτS hτβ hτ
  have h₀ := hC () rfl
  have hf₀ := hf τ₀ hτ₀
  have hfτ := hf τ hτ
  rw [hβe] at h₀ hf₀ hfτ
  rw [hβe, hβe]
  exact (hnear (A τ₀) (A τ) (hS τ₀ hτ₀) (hS τ hτ) hτS (ψ τ₀) (ψ τ) (Q τ₀) (Q τ) M hf₀.1 hfτ.1 h₀
    hfτ.2.1 (fun j => hτβ.1 j _ _) hτβ.2).2

end FarFloer.Signs
