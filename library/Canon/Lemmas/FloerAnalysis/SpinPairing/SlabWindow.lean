/-
Windows, steps and angles in the slab coordinates.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabChart
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Windows in the slab

Functions of the slab coordinates that are constant on the fibres and vanish off a set with closed
image extend by zero to the manifold (`FloerAnalysis.SpinPairing.exists_slab_extension`); a step
in the time extends by its constant values
(`FloerAnalysis.SpinPairing.exists_depth_step`); the staircase raises the angle by one every turn
between a quarter and three quarters of it; a periodic loop without turns on a box has a smooth
periodic logarithm (`FloerAnalysis.SpinPairing.exists_periodic_log`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

/-- The step from `0` to `1` over the middle half of a turn. -/
def turnStep (x : ℝ) : ℝ := Real.smoothTransition ((x - π / 2) / π)

/-- The step repeated every turn, one higher each time. -/
def staircase (x : ℝ) : ℝ := turnStep (x - 2 * π * ⌊x / (2 * π)⌋) + ⌊x / (2 * π)⌋

/-- The step is smooth. -/
theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- It is `0` up to a quarter turn. -/
theorem turnStep_eq_zero {x : ℝ} (h : x ≤ π / 2) : turnStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le)

/-- It is `1` from three quarters of a turn. -/
theorem turnStep_eq_one {x : ℝ} (h : 3 * π / 2 ≤ x) : turnStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ Real.pi_pos]; linarith)

/-- Between the turns `n` and `n + 1` the staircase is the step raised by `n`. -/
theorem staircase_eq {x : ℝ} {n : ℤ} (h₁ : 2 * π * n - π / 2 ≤ x)
    (h₂ : x ≤ 2 * π * n + 5 * π / 2) : staircase x = turnStep (x - 2 * π * n) + n := by
  have hπ := Real.pi_pos
  set k := ⌊x / (2 * π)⌋ with hk
  have hk1 : (k : ℝ) * (2 * π) ≤ x := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
  have hk2 : x < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)
  have hlo : n - 1 ≤ k := by
    have : ((n : ℝ) - 2) * (2 * π) < (k : ℝ) * (2 * π) := by nlinarith
    have := lt_of_mul_lt_mul_right this Real.two_pi_pos.le
    have h' : ((n - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h'
    omega
  have hhi : k ≤ n + 1 := by
    have : (k : ℝ) * (2 * π) < ((n : ℝ) + 2) * (2 * π) := by nlinarith
    have := lt_of_mul_lt_mul_right this Real.two_pi_pos.le
    have h' : (k : ℝ) < ((n + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h'
    omega
  show turnStep (x - 2 * π * k) + k = _
  rcases (by omega : k = n - 1 ∨ k = n ∨ k = n + 1) with e | e | e <;> rw [e] <;> push_cast
  · rw [turnStep_eq_one (by rw [e] at hk2; push_cast at hk2; linarith),
      turnStep_eq_zero (by rw [e] at hk2; push_cast at hk2; linarith)]
    ring
  · rw [turnStep_eq_zero (by linarith),
      turnStep_eq_one (by rw [e] at hk1; push_cast at hk1; linarith)]
    ring

/-- The staircase is smooth. -/
theorem contDiff_staircase : ContDiff ℝ ∞ staircase := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set n := ⌊x / (2 * π)⌋
  have h1 : (n : ℝ) * (2 * π) ≤ x := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
  have h2 : x < ((n : ℝ) + 1) * (2 * π) := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)
  refine ((contDiff_turnStep.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
    |>.congr_of_eventuallyEq (?_ : staircase =ᶠ[𝓝 x] fun y => turnStep (y - 2 * π * n) + n)
  filter_upwards [Ioo_mem_nhds (show 2 * π * n - π / 2 < x by linarith [Real.pi_pos])
    (show x < 2 * π * n + 5 * π / 2 by linarith [Real.pi_pos])] with y hy
  exact staircase_eq hy.1.le hy.2.le

/-- A turn raises the staircase by one. -/
theorem staircase_add_int (x : ℝ) (k : ℤ) : staircase (x + k * (2 * π)) = staircase x + k := by
  simp only [staircase]
  rw [add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one, Int.floor_add_intCast]
  push_cast
  ring_nf

/-- A smooth cutoff, `1` on an interval and `0` off a closed interval inside a larger one. -/
theorem exists_cutoff {a a' b' b : ℝ} (h₁ : a < a') (h₂ : b' < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ Icc a' b', χ x = 1) ∧
      ∃ c d, a < c ∧ d < b ∧ ∀ x, x ∉ Icc c d → χ x = 0 := by
  set c := (a + a') / 2
  set d := (b' + b) / 2
  have hc : c < a' := by simp only [c]; linarith
  have hd : b' < d := by simp only [d]; linarith
  refine ⟨fun x => Real.smoothTransition ((x - c) / (a' - c)) *
      Real.smoothTransition ((d - x) / (d - b')),
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)),
    fun x hx => ?_, c, d, by simp only [c]; linarith, by simp only [d]; linarith, fun x hx => ?_⟩
  · simp only
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · rw [le_div_iff₀ (by linarith)]
      linarith [hx.2]
    · rw [le_div_iff₀ (by linarith)]
      linarith [hx.1]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    simp only
    rcases hx with h | h
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rw [mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- **A periodic logarithm.**  A smooth function without zeros on a box of the first two
coordinates, periodic in the third with no turns, has a smooth periodic logarithm there. -/
theorem exists_periodic_log {b₀ b₁ c₀ c₁ : ℝ} {f : R3 → ℂ}
    (hf : ∀ z : R3, z 0 ∈ Ioo b₀ b₁ → z 1 ∈ Ioo c₀ c₁ → ContDiffAt ℝ ∞ f z)
    (h0 : ∀ z : R3, z 0 ∈ Ioo b₀ b₁ → z 1 ∈ Ioo c₀ c₁ → f z ≠ 0)
    (hper : ∀ δ τ θ, δ ∈ Ioo b₀ b₁ → τ ∈ Ioo c₀ c₁ →
      f !₂[δ, τ, θ + 2 * π] = f !₂[δ, τ, θ])
    {δ' τ' : ℝ} (hδ' : δ' ∈ Ioo b₀ b₁) (hτ' : τ' ∈ Ioo c₀ c₁)
    (hw : Winds (fun θ => f !₂[δ', τ', θ]) 0) :
    ∃ l : R3 → ℂ, (∀ z : R3, z 0 ∈ Ioo b₀ b₁ → z 1 ∈ Ioo c₀ c₁ →
        ContDiffAt ℝ ∞ l z ∧ Complex.exp (l z) = f z) ∧
      ∀ δ τ θ, δ ∈ Ioo b₀ b₁ → τ ∈ Ioo c₀ c₁ →
        ∀ n : ℤ, l !₂[δ, τ, θ + n * (2 * π)] = l !₂[δ, τ, θ] := by
  set O : Set R3 := {z | z 0 ∈ Ioo b₀ b₁ ∧ z 1 ∈ Ioo c₀ c₁} with hO
  have hOo : IsOpen O := (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 1))
  have hOc : Convex ℝ O :=
    ((convex_Ioo b₀ b₁).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap).inter
      ((convex_Ioo c₀ c₁).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap)
  have hmem : ∀ θ, (!₂[δ', τ', θ] : R3) ∈ O := fun θ => ⟨hδ', hτ'⟩
  have : ContractibleSpace O := hOc.contractibleSpace ⟨_, hmem 0⟩
  have : LocallyPathConnectedSpace O := hOo.locallyPathConnectedSpace
  obtain ⟨l₀, hl₀, hle⟩ := CircleLog.exists_continuous_log (fun z : O => f z)
    (continuous_iff_continuousAt.2 fun z =>
      (hf z z.2.1 z.2.2).continuousAt.comp continuous_subtype_val.continuousAt)
    fun z => h0 z z.2.1 z.2.2
  classical
  set l : R3 → ℂ := fun z => if h : z ∈ O then l₀ ⟨z, h⟩ else 0
  have hlO : ∀ z (h : z ∈ O), l z = l₀ ⟨z, h⟩ := fun z h => dif_pos h
  have hlc : ContinuousOn l O := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hl₀.congr fun z => (hlO z z.2).symm
  have hexp : ∀ z ∈ O, Complex.exp (l z) = f z := fun z hz => by rw [hlO z hz]; exact hle _
  refine ⟨l, fun z h1 h2 => ⟨Lasagna.contDiffAt_of_exp_eq
    (hlc.continuousAt (hOo.mem_nhds ⟨h1, h2⟩)) (hf z h1 h2)
    (eventually_of_mem (hOo.mem_nhds ⟨h1, h2⟩) hexp), hexp z ⟨h1, h2⟩⟩, ?_⟩
  -- the turn over a period
  set e : R3 := EuclideanSpace.single 2 (2 * π)
  have he : ∀ δ τ θ : ℝ, (!₂[δ, τ, θ] : R3) + e = !₂[δ, τ, θ + 2 * π] := fun δ τ θ => by
    ext k
    fin_cases k <;> simp [e]
  have hcoord : ∀ z : R3, z = !₂[z 0, z 1, z 2] := fun z => by
    ext k
    fin_cases k <;> simp
  have hshift : ∀ z ∈ O, z + e ∈ O := fun z hz => by
    simpa [hO, e] using hz
  have hd : ContinuousOn (fun z => l (z + e) - l z) O :=
    (hlc.comp (continuous_add_const e).continuousOn hshift).sub hlc
  have hdc : ∀ z ∈ O, l (z + e) - l z = 0 := by
    have hmaps : MapsTo (fun z => l (z + e) - l z) O
        (AddSubgroup.zmultiples (2 * π * Complex.I) : Set ℂ) := fun z hz => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (l (z + e)) = Complex.exp (l z) by
          rw [hexp _ (hshift z hz), hexp z hz, hcoord z, he, hper _ _ _ hz.1 hz.2])
      exact ⟨n, by simp [hn]⟩
    intro z hz
    have hc := hOc.isPreconnected.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _)) hd hmaps hz
      (hmem 0)
    refine hc.trans ?_
    obtain ⟨ℓ, hℓ, hℓe, hn⟩ := hw
    have hline : Continuous fun θ : ℝ => (!₂[δ', τ', θ] : R3) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)
    have h := log_sub_eq (ℓ := fun θ => l !₂[δ', τ', θ]) (ℓ' := ℓ)
      (hlc.comp_continuous hline hmem) hℓ
      (fun θ => (hexp _ (hmem θ)).trans (hℓe θ).symm) (2 * π)
    simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hn
    show l (!₂[δ', τ', (0 : ℝ)] + e) - l !₂[δ', τ', (0 : ℝ)] = 0
    rw [he, zero_add]
    linear_combination h + hn
  intro δ τ θ hδ hτ n
  have hp : Periodic (fun x => l !₂[δ, τ, x]) (2 * π) := fun x => by
    show l !₂[δ, τ, x + 2 * π] = l !₂[δ, τ, x]
    rw [← he, ← sub_eq_zero]
    exact hdc _ ⟨hδ, hτ⟩
  exact hp.int_mul n θ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {B : F.Bands L} {i : Fin g}

/-- **Extension by zero.**  A smooth function of the coordinates on an open set of the strip,
constant on the fibres, zero off a set with closed image, gives a smooth function on the
manifold, zero off the image. -/
theorem exists_slab_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O C : Set R3}
    (hO : IsOpen O) (hOs : O ⊆ slabStrip B i) (hC : IsClosed (slabPoint B i '' C)) (hCO : C ⊆ O)
    {h : R3 → V} (hh : ∀ z ∈ O, ∀ z' ∈ O, slabPoint B i z = slabPoint B i z' → h z = h z')
    (h0 : ∀ z ∈ O, z ∉ C → h z = 0) (hsm : ∀ z ∈ O, ContDiffAt ℝ ∞ h z) :
    ∃ H : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ H ∧ (∀ z ∈ O, H (slabPoint B i z) = h z) ∧
      ∀ q ∉ slabPoint B i '' C, H q = 0 := by
  have hI := isOpen_image_slabPoint hO hOs
  set H := (slabPoint B i '' O).indicator (slabFactor B i O h) with hH
  have hval : ∀ z ∈ O, H (slabPoint B i z) = h z := fun z hz => by
    rw [hH, indicator_of_mem (mem_image_of_mem _ hz), slabFactor_slabPoint hh hz]
  have hzero : ∀ q ∉ slabPoint B i '' C, H q = 0 := fun q hq => by
    by_cases hqO : q ∈ slabPoint B i '' O
    · obtain ⟨z, hz, rfl⟩ := hqO
      rw [hval z hz]
      exact h0 z hz fun hc => hq (mem_image_of_mem _ hc)
    · exact indicator_of_notMem hqO _
  refine ⟨H, fun q => ?_, hval, hzero⟩
  by_cases hq : q ∈ slabPoint B i '' C
  · obtain ⟨z, hz, rfl⟩ := hq
    refine (contMDiffAt_slabFactor hO hOs hh (hCO hz) (hsm z (hCO hz))).congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds (mem_image_of_mem _ (hCO hz))] with y hy
    exact indicator_of_mem hy _
  · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem (hC.isOpen_compl.mem_nhds hq)
      fun y hy => hzero y hy)

/-- Closed boxes of the strip with bounded angles have compact images. -/
theorem isCompact_image_box {a b : Fin 3 → ℝ} (h₁ : -B.ε i < a 0) (h₂ : b 0 < B.ε i) :
    IsCompact (slabPoint B i '' {z : R3 | ∀ k, z k ∈ Icc (a k) (b k)}) := by
  have hc : IsCompact {z : R3 | ∀ k, z k ∈ Icc (a k) (b k)} := by
    have e : {z : R3 | ∀ k, z k ∈ Icc (a k) (b k)} =
        (fun v : Fin 3 → ℝ => (WithLp.toLp 2 v : R3)) '' Icc a b := by
      ext z
      refine ⟨fun h => ⟨fun k => z k, ⟨fun k => (h k).1, fun k => (h k).2⟩, rfl⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩ k
      exact ⟨hv.1 k, hv.2 k⟩
    rw [e]
    exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  refine hc.image_of_continuousOn fun z hz => (contMDiffAt_slabPoint ?_).continuousAt.continuousWithinAt
  exact abs_lt.2 ⟨h₁.trans_le (hz 0).1, (hz 0).2.trans_lt h₂⟩

variable (F)

omit [T2Space M] in
/-- A point below the level whose trajectory misses it stays strictly below. -/
theorem lt_flow_of_notMem_crossing {q : M} (hq : q ∈ F.below) (hc : q ∉ F.crossing) (t : ℝ) :
    F.f (F.Θ t q) < F.c := by
  by_contra hle
  have hcont : Continuous fun t => F.f (F.Θ t q) :=
    F.f_smooth.continuous.comp (F.continuous_flow.comp (continuous_id.prodMk continuous_const))
  have h0 : F.f (F.Θ 0 q) ≤ F.c := by rw [F.flow_zero]; exact hq
  obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h0⟩ ⟨t, not_lt.1 hle⟩
  exact hc ⟨t', ht'⟩

omit [T2Space M] in
/-- A point above the level whose trajectory misses it stays strictly above. -/
theorem gt_flow_of_notMem_crossing {q : M} (hq : q ∉ F.below) (hc : q ∉ F.crossing) (t : ℝ) :
    F.c < F.f (F.Θ t q) := by
  by_contra hle
  have hcont : Continuous fun t => F.f (F.Θ t q) :=
    F.f_smooth.continuous.comp (F.continuous_flow.comp (continuous_id.prodMk continuous_const))
  have h0 : F.c ≤ F.f (F.Θ 0 q) := by
    rw [F.flow_zero]
    exact (not_le.1 (show ¬F.f q ≤ F.c from hq)).le
  obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, not_lt.1 hle⟩ ⟨0, h0⟩
  exact hc ⟨t', ht'⟩

/-- For a point which crosses, the time compares with `t` as the level with the value at `t`. -/
theorem lt_time_iff {q : M} (hc : q ∈ F.crossing) (t : ℝ) :
    (t < F.time q ↔ F.f (F.Θ t q) < F.c) ∧ (F.time q < t ↔ F.c < F.f (F.Θ t q)) := by
  have hmono := F.strictMono_flow (F.ne_zero_of_crossing hc)
  have he : F.f (F.Θ (F.time q) q) = F.c := F.exit_mem_level hc
  exact ⟨⟨fun h => lt_of_lt_of_eq (hmono h) he, fun h => hmono.lt_iff_lt.1 (lt_of_lt_of_eq h he.symm)⟩,
    ⟨fun h => lt_of_eq_of_lt he.symm (hmono h), fun h => hmono.lt_iff_lt.1 (lt_of_eq_of_lt he h)⟩⟩

/-- **A step in the time.**  A smooth function of the time, `0` up to `t₁` and `1` from `t₂`,
extends by `1` below and by `0` above. -/
theorem exists_depth_step {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {t₁ t₂ : ℝ}
    (hp₁ : ∀ t ≤ t₁, p t = 0) (hp₂ : ∀ t, t₂ ≤ t → p t = 1) :
    ∃ P : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ P ∧ (∀ q ∈ F.crossing, P q = p (F.time q)) ∧
      (∀ q, F.f (F.Θ t₂ q) < F.c → P q = 1) ∧ ∀ q, F.c < F.f (F.Θ t₁ q) → P q = 0 := by
  classical
  set P : M → ℝ := fun q =>
    if q ∈ F.crossing then p (F.time q) else if q ∈ F.below then 1 else 0
  have hcr : ∀ q ∈ F.crossing, P q = p (F.time q) := fun q hq => if_pos hq
  have h1 : ∀ q, F.f (F.Θ t₂ q) < F.c → P q = 1 := fun q hq => by
    by_cases hc : q ∈ F.crossing
    · rw [hcr q hc]
      exact hp₂ _ ((lt_time_iff F hc t₂).1.2 hq).le
    · by_cases hb : q ∈ F.below
      · simp only [P, if_neg hc, if_pos hb]
      · exact absurd hq (gt_flow_of_notMem_crossing F hb hc t₂).asymm
  have h2 : ∀ q, F.c < F.f (F.Θ t₁ q) → P q = 0 := fun q hq => by
    by_cases hc : q ∈ F.crossing
    · rw [hcr q hc]
      exact hp₁ _ ((lt_time_iff F hc t₁).2.2 hq).le
    · by_cases hb : q ∈ F.below
      · exact absurd hq (lt_flow_of_notMem_crossing F hb hc t₁).asymm
      · simp only [P, if_neg hc, if_neg hb]
  refine ⟨P, fun q => ?_, hcr, h1, h2⟩
  by_cases hc : q ∈ F.crossing
  · exact (hp.contDiffAt.comp_contMDiffAt (F.contMDiffAt_time hc)).congr_of_eventuallyEq
      (eventually_of_mem (F.isOpen_crossing.mem_nhds hc) hcr)
  · have hcont : ∀ t, Continuous fun q => F.f (F.Θ t q) := fun t =>
      F.f_smooth.continuous.comp (F.continuous_flow_at t)
    by_cases hb : q ∈ F.below
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_lt (hcont t₂) continuous_const).mem_nhds (lt_flow_of_notMem_crossing F hb hc t₂)) h1)
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_lt continuous_const (hcont t₁)).mem_nhds (gt_flow_of_notMem_crossing F hb hc t₁)) h2)

end FloerAnalysis.SpinPairing
