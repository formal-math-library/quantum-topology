/-
Borders on the strip which are moved in the time, on pieces of square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingCuts
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripSizes
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadPieces

/-!
# Borders which are moved in the time

Square integrable paths are cut at a late time into two paths.  A border on the strip which is read
by an operator on one of the two pieces is moved to its place and controlled there.

## Main results

* `FloerAnalysis.Orientation.squareEmb_stripShift`: sections which are moved.
* `FloerAnalysis.Orientation.isPlacedBy_timePieces`,
  `FloerAnalysis.Orientation.isPlacedBy_swap_timePieces`: **borders on the two pieces.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (neckLeft_eq_one)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} (c : ℝ) {f : ℝ × ℝ → Fin d → ℂ}

/-- Paths of functions which are moved in the time. -/
theorem stripPath_stripShift (hf : f ∈ stripTargets d) :
    stripPath ⟨stripShift c f, stripShift_mem_stripTargets c hf⟩ =
      cutPath 1 (-c) (stripPath ⟨f, hf⟩) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stripPath ⟨stripShift c f, stripShift_mem_stripTargets c hf⟩,
    coeFn_cutPath 1 (-c) (stripPath ⟨f, hf⟩),
    (measurePreserving_add_right (volume : Measure ℝ) (-c)).quasiMeasurePreserving.ae
      (coeFn_stripPath ⟨f, hf⟩)] with t h1 h2 h3
  rw [h1, h2, h3]
  refine (Lp.ext ?_).trans (one_smul ℝ _).symm
  filter_upwards [coeFn_stripSlice ⟨stripShift c f, stripShift_mem_stripTargets c hf⟩ t,
    coeFn_stripSlice ⟨f, hf⟩ (t + -c)] with s h4 h5
  rw [h4, h5, ← sub_eq_add_neg]
  rfl

/-- Right-hand sides which are moved in the time. -/
theorem squareTarget_stripShift (hf : f ∈ stripTargets d) :
    squareTarget d ⟨stripShift c f, stripShift_mem_stripTargets c hf⟩ =
      cutPath 1 (-c) (squareTarget d ⟨f, hf⟩) :=
  stripPath_stripShift c (targetMul (hasBoundedDeriv_const (-Gauge.mulI d)) ⟨f, hf⟩).2

/-- **Sections which are moved in the time.** -/
theorem squareEmb_stripShift (hf : f ∈ stripSections d) :
    squareEmb d ⟨stripShift c f, stripShift_mem_stripSections c hf⟩ =
      cutPath 1 (-c) (squareEmb d ⟨f, hf⟩) := by
  have hD := (stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
    isGeneric_intervalMass (isPotential_diagI _)
  refine Eq.trans (congrArg (squareTarget d) (Subtype.ext ?_))
    (squareTarget_stripShift c (hD.toLinearMap ⟨f, hf⟩).2)
  exact fieldOperator_stripShift (fun _ => Gauge.mulI d) (squarePotential d) c f

theorem sectionSize_stripShift_le (hf : f ∈ stripSections d) :
    sectionSize d ⟨stripShift c f, stripShift_mem_stripSections c hf⟩ ≤ sectionSize d ⟨f, hf⟩ := by
  have h1 : (realisation d).emb ⟨stripShift c f, stripShift_mem_stripSections c hf⟩ =
      moveSection c ((realisation d).emb ⟨f, hf⟩) := sectionEmb_stripShift four_ne_top c ⟨f, hf⟩ _
  rw [sectionSize_apply, sectionSize_apply, squareEmb_stripShift, h1, LinearIsometryEquiv.norm_map]
  exact add_le_add_right (norm_cutPath_le (fun _ => abs_one.le) _) _

theorem targetSize_stripShift (hf : f ∈ stripTargets d) :
    targetSize d ⟨stripShift c f, stripShift_mem_stripTargets c hf⟩ = targetSize d ⟨f, hf⟩ :=
  (congrArg norm (targetEmb_stripShift four_ne_top c ⟨f, hf⟩ _)).trans ((moveTarget c).norm_map _)

/-- Slow cut-offs which are one near the time `0` hardly change a path. -/
private theorem tendsto_cutPath_sub {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ι} {θ : ι → ℝ →ᵇ ℝ} {c : ι → ℝ} (hθ : ∀ i t, |θ i t| ≤ 1)
    (h : ∀ ρ, ∀ᶠ i in l, ∀ t, |t + c i| < ρ → θ i t = 1) (f : SquarePaths H) :
    Tendsto (fun i => cutPath (θ i) (c i) f - cutPath 1 (c i) f) l (𝓝 0) := by
  have h1 (ρ : ℝ) : ∀ᶠ i in l, ‖cutPath (θ i) (c i) f - cutPath 1 (c i) f‖ ≤
      2 * ‖tailLp (s := fun t => |t|) (by fun_prop) ρ f‖ := by
    filter_upwards [h ρ] with i hi
    have hm := measurePreserving_add_right (volume : Measure ℝ) (c i)
    rw [← Lp.norm_compMeasurePreserving (tailLp _ ρ f) hm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (cutPath (θ i) (c i) f) (cutPath 1 (c i) f),
      coeFn_cutPath (θ i) (c i) f, coeFn_cutPath 1 (c i) f,
      Lp.coeFn_compMeasurePreserving (tailLp (s := fun t => |t|) (by fun_prop) ρ f) hm,
      hm.quasiMeasurePreserving.ae (coeFn_tailLp (s := fun t => |t|) (by fun_prop) ρ f)]
      with t h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, Function.comp_apply, h5, ← sub_smul, norm_smul]
    by_cases ht : t + c i ∈ {t | ρ ≤ |t|}
    · rw [indicator_of_mem ht]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      have h6 : ‖(1 : ℝ →ᵇ ℝ) t‖ = 1 := norm_one
      linarith [hθ i t, Real.norm_eq_abs (θ i t)]
    · have h6 : θ i t - (1 : ℝ →ᵇ ℝ) t = 0 := sub_eq_zero.2 (hi t (not_le.1 ht))
      rw [h6, norm_zero, zero_mul]
      positivity
  refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have h2 := (tendsto_tailLp (s := fun t : ℝ => |t|) (by fun_prop) f).const_mul 2
  rw [mul_zero] at h2
  obtain ⟨ρ, hρ⟩ := (h2.eventually_lt_const hε).exists
  filter_upwards [h1 ρ] with i hi
  rw [Real.dist_0_eq_abs, abs_norm]
  exact hi.trans_lt hρ

variable {ι W₂ E₂ : Type*} {l : Filter ι} [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {P : ι → Pieces (SquarePaths (IntervalFunctions d 0 1))
    (SquarePaths (IntervalFunctions d 0 1)) (SquarePaths (IntervalFunctions d 0 1) × W₂)
      (SquarePaths (IntervalFunctions d 0 1) × E₂)} {c : ι → ℝ}
  {L : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths (IntervalFunctions d 0 1)}
  {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {b : StripBorder d}
  {S : SquarePaths (IntervalFunctions d 0 1) × (Fin b.m → ℝ) →L[ℝ]
    SquarePaths (IntervalFunctions d 0 1) × (Fin b.n → ℝ)}

/-- **Borders on a piece of paths** which is moved by the time `c i`. -/
private theorem isPlacedBy_stripShift
    (hg : ∀ x, Tendsto (fun i => (P i).glue (x, 0) - cutPath 1 (-c i) x) l (𝓝 0))
    (hgF : ∀ x, Tendsto (fun i => (P i).glueF (x, 0) - cutPath 1 (-c i) x) l (𝓝 0))
    (hcut : ∀ ρ, ∀ η > 0, ∀ᶠ i in l, ∃ θ : ℝ →ᵇ ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, |θ t| ≤ 1) ∧
      (∀ t, |deriv θ t| ≤ η) ∧ (∀ t, |t| ≤ ρ → θ t = 1) ∧ ∀ x, ((P i).cut x).1 = cutPath θ (c i) x)
    (h : (squareRealisation d).Reads L b S) (hD : (squareRealisation d).Realises D L)
    (hb : ∀ k, (fun u => b.Q u k) ∈ stripForms d) :
    (squareRealisation d).IsPlacedBy (sectionSize d) (targetSize d) l P S 1
      (fun i j => stripShift (c i) (b.ψ j)) (fun i u => b.Q (stripShift (-c i) u)) b.M where
  pos _ := one_pos
  mem i j := stripShift_mem_stripTargets (c i) (h.mem j)
  tendsto_vector j := by
    have h1 : (S (0, Pi.single j 1)).1 = squareTarget d ⟨b.ψ j, h.mem j⟩ := by
      rw [h.fst_eq]
      simp [Pi.single_apply, squareRealisation]
    rw [h1]
    have h2 := (hgF (squareTarget d ⟨b.ψ j, h.mem j⟩)).neg
    rw [neg_zero] at h2
    refine h2.congr fun i => ?_
    rw [neg_sub, Pi.one_apply, one_smul]
    exact congrArg (· - _) (squareTarget_stripShift (c i) (h.mem j)).symm
  exists_vector_le j := ⟨targetSize d ⟨b.ψ j, h.mem j⟩, .of_forall fun i => by
    rw [Pi.one_apply, one_mul]
    exact (targetSize_stripShift (c i) (h.mem j)).le⟩
  isLinearMap i := by
    refine ⟨fun u v => funext fun k => ?_, fun a u => funext fun k => ?_⟩ <;>
      obtain ⟨p, ℓ, -, hk⟩ := hb k
    · exact (congrFun hk _).trans ((map_add ℓ _ _).trans (congrArg₂ (· + ·)
        (congrFun hk (stripShift (-c i) u)) (congrFun hk (stripShift (-c i) v))).symm)
    · exact (congrFun hk _).trans ((map_smul ℓ a _).trans
        (congrArg (a • ·) (congrFun hk (stripShift (-c i) u))).symm)
  exists_form_le k δ hδ := by
    obtain ⟨p, ℓ, hp, hk⟩ := hb k
    obtain ⟨ρ, hρ, C, hC, η, hη, h1⟩ := exists_norm_apply_le_cutPath (d := d) hp.1
      (δ := δ / (‖ℓ‖ + 1)) (by positivity)
    refine ⟨‖ℓ‖ * C, (hcut (|p.2| + ρ) η hη).mono fun i ⟨θ, h2, h3, h4, h5, h6⟩ u => ?_⟩
    have h7 := h1 θ (c i) p.2 h2 h3 h4 (fun t ht => h5 t (abs_le.2 ⟨?_, ?_⟩)) u
    · rw [Pi.one_apply, one_mul]
      refine (congrArg abs (congrFun hk (stripShift (-c i) u))).trans_le
        ((ℓ.le_opNorm_of_le (Eq.trans_le ?_ h7)).trans ?_)
      · rw [stripShift, sub_neg_eq_add]
      · rw [mul_add, ← mul_assoc, ← mul_assoc, h6]
        refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)) _
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    · linarith [neg_abs_le p.2, ht.1]
    · linarith [le_abs_self p.2, ht.2]
  exists_lastMap := by
    obtain ⟨A, hA, hAQ⟩ := h.exists_lastMap
    refine ⟨A, hA, fun y => ?_⟩
    have h1 := h.isInvertible.self_apply_inverse (0, y)
    obtain ⟨u, hu, -⟩ := h.exists_good hD (x := (S.inverse (0, y)).1) (p := (S.inverse (0, y)).2)
      (f := 0) ((congrArg Prod.fst h1).trans (map_zero _).symm)
    refine ⟨fun i => ⟨stripShift (c i) u, stripShift_mem_stripSections (c i) u.2⟩,
      ⟨sectionSize d u, .of_forall fun i => sectionSize_stripShift_le (c i) u.2⟩, ?_, ?_⟩
    · have h2 := (hg (S.inverse (0, y)).1).neg
      rw [neg_zero] at h2
      refine h2.congr fun i => ?_
      rw [neg_sub]
      exact congrArg (· - (P i).glue ((S.inverse (0, y)).1, 0)) ((congrArg (cutPath 1 (-c i))
        hu.symm).trans (squareEmb_stripShift (c i) u.2).symm)
    · refine tendsto_const_nhds.congr fun i => ?_
      have h2 : stripShift (-c i) (stripShift (c i) (u : ℝ × ℝ → Fin d → ℂ)) = u := by
        rw [stripShift_stripShift, neg_add_cancel, stripShift_zero]
      rw [Pi.one_apply, inv_one, one_smul, h2]
      exact (hAQ u (S.inverse (0, y)).2 y (hu ▸ h1)).symm

/-- The cut-offs at late times are one near the time `0` and slow. -/
private theorem eventually_neckPath {s : ℝ} (hs : |s| = 1) (x ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop, (∀ t, |deriv (neckPath (s / r) (x / r - 1)) t| ≤ η) ∧
      ∀ t, |t| ≤ ρ → neckPath (s / r) (x / r - 1) t = 1 := by
  have hv : Tendsto ((↑) : Ioi (0 : ℝ) → ℝ) atTop atTop := (map_val_Ioi_atTop 0).le
  filter_upwards [hv.eventually_ge_atTop (2 * (ρ + |x|)), hv.eventually_ge_atTop (neckSlope / η)]
    with r hr hr'
  have h0 : (0 : ℝ) < r := r.2
  refine ⟨fun t => (abs_deriv_neckPath_le _ _ t).trans ?_, fun t ht => ?_⟩
  · rw [abs_div, hs, abs_of_pos h0, one_div_mul_eq_div, div_le_iff₀ h0, mul_comm]
    exact (div_le_iff₀ hη).1 hr'
  · have h1 : s * t ≤ |t| := (le_abs_self _).trans_eq (by rw [abs_mul, hs, one_mul])
    have h2 : (s * t + x) / r ≤ 1 / 2 := by
      rw [div_le_iff₀ h0]
      linarith [le_abs_self x]
    rw [neckPath_apply]
    refine neckLeft_eq_one ?_
    have h3 : s / r * t + (x / r - 1) = (s * t + x) / r - 1 := by ring
    linarith

variable {σ : ℝ} (hσ : σ * σ = 1) (a : ℝ) (h : (squareRealisation d).Reads L b S)
  (hD : (squareRealisation d).Realises D L) (hb : ∀ k, (fun u => b.Q u k) ∈ stripForms d)
include h hD hb

/-- **Borders on the first piece** stay in place. -/
theorem isPlacedBy_timePieces : (squareRealisation d).IsPlacedBy (sectionSize d) (targetSize d)
    atTop (timePieces hσ a) S 1 (fun _ => b.ψ) (fun _ => b.Q) b.M := by
  have hs1 : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h2 (x : SquarePaths (IntervalFunctions d 0 1)) : Tendsto (fun r : Ioi (0 : ℝ) =>
      cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 x +
        cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a)))
          (0 : SquarePaths (IntervalFunctions d 0 1)) - cutPath 1 (-0) x) atTop (𝓝 0) := by
    simp only [map_zero, add_zero, neg_zero]
    exact tendsto_cutPath_sub (fun _ => abs_neckPath_le _ _)
      (fun ρ => (eventually_neckPath hs1 (2 * a) ρ one_pos).mono fun r hr t ht =>
        hr.2 t (by rw [add_zero] at ht; exact ht.le)) x
  have h3 := isPlacedBy_stripShift (l := atTop) (P := timePieces hσ a) (c := fun _ => 0) h2 h2
    (fun ρ η hη => (eventually_neckPath hs1 (2 * a) ρ hη).mono fun r hr =>
      ⟨_, contDiff_neckPath _ _, abs_neckPath_le _ _, hr.1, hr.2, fun x => rfl⟩) h hD hb
  simpa only [stripShift_zero, neg_zero] using h3

/-- **Borders on the second piece** are moved. -/
theorem isPlacedBy_swap_timePieces : (squareRealisation d).IsPlacedBy (sectionSize d) (targetSize d)
    atTop (fun r => (timePieces hσ a r).swap) S 1
      (fun r j => stripShift (σ * (2 * r - 2 * a)) (b.ψ j))
        (fun r u => b.Q (stripShift (-(σ * (2 * r - 2 * a))) u)) b.M := by
  have hs1 : |-σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h2 (x : SquarePaths (IntervalFunctions d 0 1)) : Tendsto (fun r : Ioi (0 : ℝ) =>
      cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 (0 : SquarePaths (IntervalFunctions d 0 1)) +
        cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))) x -
          cutPath 1 (-(σ * (2 * r - 2 * a))) x) atTop (𝓝 0) := by
    simp only [map_zero, zero_add]
    refine tendsto_cutPath_sub (fun _ => abs_neckPath_le _ _)
      (fun ρ => (eventually_neckPath hs1 0 ρ one_pos).mono fun r hr t ht => ?_) x
    have h0 : (r : ℝ) ≠ 0 := r.2.ne'
    refine Eq.trans ?_ (hr.2 _ ht.le)
    rw [neckPath_apply, neckPath_apply]
    congr 1
    field_simp
    linear_combination -(2 * r - 2 * a) * hσ
  have h3 (ρ : ℝ) {η : ℝ} (hη : 0 < η) := eventually_neckPath hs1 0 ρ hη
  simp only [zero_div, zero_sub] at h3
  exact isPlacedBy_stripShift (l := atTop) (P := fun r => (timePieces hσ a r).swap) h2 h2
    (fun ρ η hη => (h3 ρ hη).mono fun r hr =>
      ⟨_, contDiff_neckPath _ _, abs_neckPath_le _ _, hr.1, hr.2, fun x => rfl⟩) h hD hb

end FloerAnalysis.Orientation
