/-
Gluing of two joined pieces: the unique zero near their splicing.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedDefect
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedLinear
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedZero

/-!
# Gluing two pieces

Two pieces with a common end, spliced at a long neck, have a linearisation which, completed by
their normalisations, is invertible with a bound independent of the neck, and a defect that tends
to zero.  So for every long neck exactly one zero of the spliced equation with the two
normalisations lies uniformly near the spliced section.

## Main result

* `FloerAnalysis.GLUA.exists_spliced_zero_of_pieces`.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.GLUA

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hμ : IsTimeInvariant μ}
  {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ} {hW : IsJetSpace W hμ K}

theorem leftCutoff_eq_one {t : ℝ} (ht : t ≤ -2) : leftCutoff t = 1 := by
  rw [leftCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem deriv_leftCutoff_eq_zero {t : ℝ} (ht : t < -2 ∨ -1 < t) : deriv leftCutoff t = 0 := by
  have he : ∃ c, leftCutoff =ᶠ[𝓝 t] fun _ => c := by
    rcases ht with ht | ht
    · exact ⟨1, by filter_upwards [Iio_mem_nhds ht] with u hu
                   exact leftCutoff_eq_one (le_of_lt (mem_Iio.1 hu))⟩
    · exact ⟨0, by filter_upwards [Ioi_mem_nhds ht] with u hu
                   exact leftCutoff_eq_zero (le_of_lt hu)⟩
  obtain ⟨c, hc⟩ := he
  rw [hc.deriv_eq, deriv_const]

theorem deriv_rightCutoff_eq_zero {t : ℝ} (ht : t < 1 ∨ 2 < t) : deriv rightCutoff t = 0 := by
  have he : ∃ c, rightCutoff =ᶠ[𝓝 t] fun _ => c := by
    rcases ht with ht | ht
    · exact ⟨0, by filter_upwards [Iio_mem_nhds ht] with u hu
                   exact rightCutoff_eq_zero (le_of_lt hu)⟩
    · exact ⟨1, by filter_upwards [Ioi_mem_nhds ht] with u hu
                   exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hu])⟩
  obtain ⟨c, hc⟩ := he
  rw [hc.deriv_eq, deriv_const]

theorem rightCutoff_eq_one {t : ℝ} (ht : 2 ≤ t) : rightCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- If `x` is small where its factor differs from one and `y` is small where its factor is not
zero, the combination of the two is near `x`. -/
theorem norm_cut_sum_sub_le {χ χ' : ℝ} {x y : V} {b : ℝ} (hχ : |χ| ≤ 1) (hχ' : |χ'| ≤ 1)
    (h₁ : χ ≠ 1 → ‖x‖ ≤ b) (h₂ : χ' ≠ 0 → ‖y‖ ≤ b) (hb : 0 ≤ b) :
    ‖χ • x + χ' • y - x‖ ≤ 3 * b := by
  have hx : ‖χ • x - x‖ ≤ 2 * b := by
    rcases eq_or_ne χ 1 with rfl | h
    · simp only [one_smul, sub_self, norm_zero]; positivity
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [h₁ h, norm_nonneg x, abs_nonneg χ]
  have hy : ‖χ' • y‖ ≤ b := by
    rcases eq_or_ne χ' 0 with rfl | h
    · simpa using hb
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg y) hχ').trans (h₂ h)
  calc ‖χ • x + χ' • y - x‖ = ‖(χ • x - x) + χ' • y‖ := by congr 1; abel
    _ ≤ 2 * b + b := norm_add_le_of_le hx hy
    _ = 3 * b := by ring

/-- The values and derivatives of the spliced section. -/
theorem coeFn_jets_splicedSection (P₁ P₂ : Piece hW) (T : ℝ) :
    ∀ᵐ q ∂μ, hW.jets.val (splicedSection P₁ P₂ T) q =
        preglue leftCutoff rightCutoff T (hW.jets.val P₁.sol) (hW.jets.val P₂.sol) q ∧
      hW.jets.ds (splicedSection P₁ P₂ T) q =
        preglue leftCutoff rightCutoff T (hW.jets.ds P₁.sol) (hW.jets.ds P₂.sol) q ∧
      hW.jets.dt (splicedSection P₁ P₂ T) q =
        preglue leftCutoff rightCutoff T (hW.jets.dt P₁.sol) (hW.jets.dt P₂.sol) q +
          preglue (deriv leftCutoff) (deriv rightCutoff) T (hW.jets.val P₁.sol)
            (hW.jets.val P₂.sol) q := by
  filter_upwards [hW.coeFn_jets (splicedSection P₁ P₂ T), coeFn_splicedSection P₁ P₂ T,
    (hμ T).quasiMeasurePreserving.ae (hW.coeFn_jets P₁.sol),
    (hμ (-T)).quasiMeasurePreserving.ae (hW.coeFn_jets P₂.sol)]
    with q ⟨h₁, h₂, h₃⟩ h ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩
  rw [h₁, h₂, h₃, h, cutField_apply, cutField_apply]
  simp only [preglue, a₁, a₂, a₃, b₁, b₂, b₃]
  refine ⟨rfl, rfl, ?_⟩
  simp only [Prod.snd_add]
  abel

/-- The cut-off of the pieces in patching: the first piece is seen up to half the neck length, the
second from minus that on. -/
def pieceCut (T : ℝ) (k : Bool) : ℝ → ℝ :=
  bif k then upperCut 2 T else lowerCut (-1) T

/-- The partition of the identity in patching. -/
def piecePartition (T : ℝ) (k : Bool) : ℝ → ℝ :=
  bif k then upperCut (1 / 2) T else lowerCut (1 / 2) T

theorem isCutoff_pieceCut (T : ℝ) (k : Bool) : IsCutoff (pieceCut T k) := by
  cases k <;> [exact isCutoff_lowerCut _ _; exact isCutoff_upperCut _ _]

theorem isCutoff_piecePartition (T : ℝ) (k : Bool) : IsCutoff (piecePartition T k) := by
  cases k <;> [exact isCutoff_lowerCut _ _; exact isCutoff_upperCut _ _]

theorem piecePartition_sum (T t : ℝ) : ∑ k, piecePartition T k t = 1 := by
  simp [piecePartition, lowerCut]

theorem abs_deriv_pieceCut_le {C : ℝ} (hC : ∀ a T t, |deriv (upperCut a T) t| ≤ C / |T|)
    (T t : ℝ) (k : Bool) :
    |deriv (pieceCut T k) t| ≤ C / |T| ∧ |deriv (piecePartition T k) t| ≤ C / |T| := by
  cases k <;> simp [pieceCut, piecePartition, deriv_lowerCut, hC]

/-- On the support of a partition function the cut-off of that piece is one near the point. -/
theorem pieceCut_mul (T : ℝ) (k : Bool) (t : ℝ) :
    pieceCut T k t * piecePartition T k t = piecePartition T k t ∧
      deriv (pieceCut T k) t * piecePartition T k t = 0 := by
  cases k <;> simp only [pieceCut, piecePartition, cond_true, cond_false]
  · by_cases h : 1 ≤ 4 * t / T + 1 / 2
    · rw [lowerCut_eq_zero h]
      simp
    · have h' : 4 * t / T + -1 < 0 := by linarith
      rw [lowerCut_eq_one h'.le, one_mul, deriv_lowerCut, deriv_upperCut_eq_zero (Or.inl h'),
        neg_zero, zero_mul]
      exact ⟨rfl, rfl⟩
  · by_cases h : 4 * t / T + 1 / 2 ≤ 0
    · rw [upperCut_eq_zero h]
      simp
    · have h' : 1 < 4 * t / T + 2 := by linarith
      rw [upperCut_eq_one h'.le, one_mul, deriv_upperCut_eq_zero (Or.inr h'), zero_mul]
      exact ⟨rfl, rfl⟩

theorem pieceCut_support {T t : ℝ} (hT : 0 < T) :
    (pieceCut T false t ≠ 0 → t ≤ T / 2) ∧ (pieceCut T true t ≠ 0 → -T / 2 ≤ t) := by
  constructor <;> intro h <;> by_contra hc <;> rw [not_le] at hc <;> apply h
  · refine lowerCut_eq_zero ?_
    have : 2 ≤ 4 * t / T := by rw [le_div_iff₀ hT]; linarith
    linarith
  · refine upperCut_eq_zero ?_
    have : 4 * t / T ≤ -2 := by rw [div_le_iff₀ hT]; linarith
    linarith

/-- The translation of the piece `k` in splicing. -/
def pieceShift (T : ℝ) (k : Bool) : ℝ :=
  bif k then -T else T

/-- Near the window of the piece `k` its cut-offs are one and those of the other piece zero. -/
theorem pieceCut_window {T t w : ℝ} (hT : 0 < T) (hw : 4 * w ≤ T) (k : Bool)
    (ht : |t| ≤ w) :
    (pieceCut T k (t - pieceShift T k) = 1 ∧ deriv (pieceCut T k) (t - pieceShift T k) = 0) ∧
    (piecePartition T k (t - pieceShift T k) = 1 ∧
      deriv (piecePartition T k) (t - pieceShift T k) = 0) ∧
    ∀ j, j ≠ k →
      pieceCut T j (t - pieceShift T k) = 0 ∧ deriv (pieceCut T j) (t - pieceShift T k) = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have key : ∀ s, 4 * (t + s) / T = 4 * t / T + 4 * s / T := fun s => by ring
  have ha : -1 ≤ 4 * t / T ∧ 4 * t / T ≤ 1 := by
    constructor
    · rw [le_div_iff₀ hT]; linarith
    · rw [div_le_iff₀ hT]; linarith
  have hTT : 4 * T / T = 4 := mul_div_cancel_right₀ _ hT.ne'
  cases k <;> simp only [pieceShift, pieceCut, piecePartition, cond_true, cond_false]
  · have e : 4 * (t - T) / T = 4 * t / T - 4 := by
      rw [sub_eq_add_neg, key, mul_neg, neg_div, hTT]; ring
    refine ⟨⟨lowerCut_eq_one (by linarith), ?_⟩, ⟨lowerCut_eq_one (by linarith), ?_⟩,
      fun j hj => ?_⟩
    · rw [deriv_lowerCut, deriv_upperCut_eq_zero (Or.inl (by linarith)), neg_zero]
    · rw [deriv_lowerCut, deriv_upperCut_eq_zero (Or.inl (by linarith)), neg_zero]
    · cases j
      · exact absurd rfl hj
      · exact ⟨upperCut_eq_zero (by linarith), deriv_upperCut_eq_zero (Or.inl (by linarith))⟩
  · have e : 4 * (t - -T) / T = 4 * t / T + 4 := by rw [sub_neg_eq_add, key, hTT]
    refine ⟨⟨upperCut_eq_one (by linarith), deriv_upperCut_eq_zero (Or.inr (by linarith))⟩,
      ⟨upperCut_eq_one (by linarith), deriv_upperCut_eq_zero (Or.inr (by linarith))⟩,
      fun j hj => ?_⟩
    cases j
    · refine ⟨lowerCut_eq_zero (by linarith), ?_⟩
      show deriv (lowerCut (-1) T) _ = 0
      rw [deriv_lowerCut, deriv_upperCut_eq_zero (Or.inr (by linarith)), neg_zero]
    · exact absurd rfl hj

/-- The partition patched with the cut-offs gives back every section. -/
theorem sum_cut_cut (hW : IsJetSpace W hμ K) (T : ℝ) (ξ : W) :
    ∑ k, hW.cut (isCutoff_pieceCut T k) (hW.cut (isCutoff_piecePartition T k) ξ) = ξ := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Fintype.sum_bool, Submodule.coe_add]
  filter_upwards [Lp.coeFn_add
      (hW.cut (isCutoff_pieceCut T true) (hW.cut (isCutoff_piecePartition T true) ξ) :
        Lp (V × V × V) p μ)
      (hW.cut (isCutoff_pieceCut T false) (hW.cut (isCutoff_piecePartition T false) ξ) :
        Lp (V × V × V) p μ),
    hW.coeFn_cut (isCutoff_pieceCut T true) (hW.cut (isCutoff_piecePartition T true) ξ),
    hW.coeFn_cut (isCutoff_pieceCut T false) (hW.cut (isCutoff_piecePartition T false) ξ),
    hW.coeFn_cut (isCutoff_piecePartition T true) ξ,
    hW.coeFn_cut (isCutoff_piecePartition T false) ξ] with q h h₁ h₂ k₁ k₂
  rw [h, Pi.add_apply, h₁, h₂, k₁, k₂]
  obtain ⟨a₁, a₂⟩ := pieceCut_mul T true q.2
  obtain ⟨b₁, b₂⟩ := pieceCut_mul T false q.2
  have hs := piecePartition_sum T q.2
  rw [Fintype.sum_bool] at hs
  have hd : deriv (piecePartition T true) q.2 + deriv (piecePartition T false) q.2 = 0 := by
    simp [piecePartition, deriv_lowerCut]
  have m₁ : pieceCut T true q.2 * deriv (piecePartition T true) q.2 =
      deriv (piecePartition T true) q.2 := by
    by_cases h : deriv (piecePartition T true) q.2 = 0
    · simp [h]
    · have := not_or.1 (mt (deriv_upperCut_eq_zero (a := 1 / 2)) h)
      rw [show pieceCut T true q.2 = 1 from upperCut_eq_one (by linarith [this.1]), one_mul]
  have m₂ : pieceCut T false q.2 * deriv (piecePartition T false) q.2 =
      deriv (piecePartition T false) q.2 := by
    by_cases h : deriv (piecePartition T false) q.2 = 0
    · simp [h]
    · have h' : deriv (upperCut (1 / 2) T) q.2 ≠ 0 := by
        simpa [piecePartition, deriv_lowerCut] using h
      have := not_or.1 (mt (deriv_upperCut_eq_zero (a := 1 / 2)) h')
      rw [show pieceCut T false q.2 = 1 from lowerCut_eq_one (by linarith [this.2]), one_mul]
  simp only [cutField_apply, Prod.mk_add_mk, smul_smul, smul_add, a₁, a₂, b₁, b₂, m₁, m₂,
    zero_smul, add_zero]
  ext <;> simp only
  · rw [← add_smul, hs, one_smul]
  · rw [← add_smul, hs, one_smul]
  · rw [add_add_add_comm, ← add_smul, ← add_smul, hs, hd, one_smul, zero_smul, add_zero]

/-- The piece `k` of two joined pieces. -/
def piece (P₁ P₂ : Piece hW) (k : Bool) : Piece hW :=
  bif k then P₂ else P₁

/-- The solution of the piece `k` moved to its place in the spliced equation. -/
def movedSection (P₁ P₂ : Piece hW) (T : ℝ) (k : Bool) : W :=
  hW.shift (pieceShift T k) (piece P₁ P₂ k).sol

/-- The times at which the piece `k` is seen in patching. -/
def pieceSide (T : ℝ) (k : Bool) : Set ℝ :=
  bif k then Ici (-T / 2) else Iic (T / 2)

theorem measurableSet_pieceSide (T : ℝ) (k : Bool) : MeasurableSet (pieceSide T k) := by
  cases k <;> [exact measurableSet_Iic; exact measurableSet_Ici]

theorem mem_pieceSide {T t : ℝ} (hT : 0 < T) {k : Bool} (h : pieceCut T k t ≠ 0) :
    t ∈ pieceSide T k := by
  cases k <;> [exact (pieceCut_support hT).1 h; exact (pieceCut_support hT).2 h]

omit [MeasurableSpace S] [Fact (1 ≤ p)] in
theorem norm_deriv_sum_le {d d' : ℝ} {x y : V} {b L L' : ℝ} (hd : |d| ≤ L) (hd' : |d'| ≤ L')
    (hb : 0 ≤ b) (h : d ≠ 0 → ‖x‖ ≤ b) (h' : d' ≠ 0 → ‖y‖ ≤ b) :
    ‖d • x + d' • y‖ ≤ L * b + L' * b := by
  have key : ∀ {c M : ℝ} {z : V}, |c| ≤ M → (c ≠ 0 → ‖z‖ ≤ b) → ‖c • z‖ ≤ M * b := by
    intro c M z hc hz
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne c 0 with rfl | h₀
    · simpa using mul_nonneg ((abs_nonneg _).trans hc) hb
    · exact mul_le_mul hc (hz h₀) (norm_nonneg _) ((abs_nonneg _).trans hc)
  exact norm_add_le_of_le (key hd h) (key hd' h')

/-- Two cut-off jets, one of them small and the other small where it is cut off, differ little
from the latter. -/
theorem norm_cut_jet_sub_le {l r d d' L L' b : ℝ} {j j' : V × V × V} (hl : |l| ≤ 1) (hr : |r| ≤ 1)
    (hd : |d| ≤ L) (hd' : |d'| ≤ L') (hb : 0 ≤ b) (h : l ≠ 1 ∨ d ≠ 0 → ‖j‖ ≤ b) (h' : ‖j'‖ ≤ b) :
    ‖l • j.1 + r • j'.1 - j.1‖ ≤ 3 * b ∧
      ‖l • j.2.2 + r • j'.2.2 + (d • j.1 + d' • j'.1) - j.2.2‖ ≤ (3 + L + L') * b := by
  have n₁ : ∀ j : V × V × V, ‖j.1‖ ≤ ‖j‖ ∧ ‖j.2.2‖ ≤ ‖j‖ := fun j =>
    ⟨norm_fst_le j, (norm_snd_le j.2).trans (norm_snd_le j)⟩
  refine ⟨norm_cut_sum_sub_le hl hr (fun e => (n₁ _).1.trans (h (Or.inl e)))
    (fun _ => (n₁ _).1.trans h') hb, ?_⟩
  rw [add_sub_right_comm, show (3 + L + L') * b = 3 * b + (L * b + L' * b) by ring]
  exact norm_add_le_of_le
    (norm_cut_sum_sub_le hl hr (fun e => (n₁ _).2.trans (h (Or.inl e)))
      (fun _ => (n₁ _).2.trans h') hb)
    (norm_deriv_sum_le hd hd' hb (fun e => (n₁ _).1.trans (h (Or.inr e)))
      fun _ => (n₁ _).1.trans h')

/-- Where a piece is seen, the spliced section differs from it by the tails of the two pieces. -/
theorem norm_jets_splicedSection_sub_le (P₁ P₂ : Piece hW) {L₁ L₂ : ℝ}
    (hL₁ : ∀ t, |deriv leftCutoff t| ≤ L₁) (hL₂ : ∀ t, |deriv rightCutoff t| ≤ L₂) {T : ℝ}
    (hT : 4 ≤ T) (k : Bool) :
    ∀ᵐ q ∂μ, q.2 ∈ pieceSide T k → ∀ b : ℝ, 0 ≤ b →
      (T / 2 ≤ (timeShift T q).2 → ‖(P₁.sol : Lp (V × V × V) p μ) (timeShift T q)‖ ≤ b) →
      ((timeShift (-T) q).2 ≤ -T / 2 →
        ‖(P₂.sol : Lp (V × V × V) p μ) (timeShift (-T) q)‖ ≤ b) →
      ‖hW.jets.val (splicedSection P₁ P₂ T) q - hW.jets.val (movedSection P₁ P₂ T k) q‖ ≤ 3 * b ∧
        ‖hW.jets.dt (splicedSection P₁ P₂ T) q - hW.jets.dt (movedSection P₁ P₂ T k) q‖ ≤
          (3 + L₁ + L₂) * b := by
  filter_upwards [coeFn_jets_splicedSection P₁ P₂ T,
    hW.coeFn_jets_shift (pieceShift T k) (piece P₁ P₂ k).sol,
    (hμ T).quasiMeasurePreserving.ae (hW.coeFn_jets P₁.sol),
    (hμ (-T)).quasiMeasurePreserving.ae (hW.coeFn_jets P₂.sol)]
    with q ⟨hv, _, hd⟩ ⟨kv, _, kd⟩ ⟨a₁, _, a₃⟩ ⟨c₁, _, c₃⟩ hq b hb g₁ g₂
  rw [preglue, a₁, c₁] at hv
  rw [preglue, preglue, a₁, a₃, c₁, c₃] at hd
  have hl := isCutoff_leftCutoff.abs_le_one q.2
  have hr := isCutoff_rightCutoff.abs_le_one q.2
  cases k
  · have hq' : q.2 ≤ T / 2 := hq
    have s₂ := g₂ (by show q.2 + -T ≤ -T / 2; linarith)
    have s₁ : leftCutoff q.2 ≠ 1 ∨ deriv leftCutoff q.2 ≠ 0 →
        ‖(P₁.sol : Lp (V × V × V) p μ) (timeShift T q)‖ ≤ b := fun h => g₁ <| by
      show T / 2 ≤ q.2 + T
      by_contra hc
      rcases h with h | h
      · exact h (leftCutoff_eq_one (by linarith))
      · exact h (deriv_leftCutoff_eq_zero (Or.inl (by linarith)))
    have kv' : hW.jets.val (movedSection P₁ P₂ T false) q = _ := kv.trans a₁
    have kd' : hW.jets.dt (movedSection P₁ P₂ T false) q = _ := kd.trans a₃
    rw [hv, kv', hd, kd']
    exact norm_cut_jet_sub_le hl hr (hL₁ _) (hL₂ _) hb s₁ s₂
  · have hq' : -T / 2 ≤ q.2 := hq
    have s₁ := g₁ (by show T / 2 ≤ q.2 + T; linarith)
    have s₂ : rightCutoff q.2 ≠ 1 ∨ deriv rightCutoff q.2 ≠ 0 →
        ‖(P₂.sol : Lp (V × V × V) p μ) (timeShift (-T) q)‖ ≤ b := fun h => g₂ <| by
      show q.2 + -T ≤ -T / 2
      by_contra hc
      rcases h with h | h
      · exact h (rightCutoff_eq_one (by linarith))
      · exact h (deriv_rightCutoff_eq_zero (Or.inr (by linarith)))
    have kv' : hW.jets.val (movedSection P₁ P₂ T true) q = _ := kv.trans c₁
    have kd' : hW.jets.dt (movedSection P₁ P₂ T true) q = _ := kd.trans c₃
    have h := norm_cut_jet_sub_le hr hl (hL₂ q.2) (hL₁ q.2) hb s₂ s₁
    rw [hv, kv', hd, kd']
    refine ⟨le_of_eq_of_le ?_ h.1, le_of_eq_of_le ?_ (h.2.trans_eq (by ring))⟩ <;>
      congr 1 <;> abel

theorem isBoundedField_indicator {s : Set ℝ} (hs : MeasurableSet s) :
    IsBoundedField μ
      fun q : S × ℝ => s.indicator (1 : ℝ → ℝ) q.2 • ContinuousLinearMap.id ℝ V := by
  refine IsBoundedField.of_bound (((measurable_one.indicator hs).comp
    measurable_snd).stronglyMeasurable.smul_const _).aestronglyMeasurable 1 fun q => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  by_cases hq : q.2 ∈ s <;> simp [hq]

/-- The difference of the time derivatives where the piece `k` is seen. -/
def sideDefect (P₁ P₂ : Piece hW) (T : ℝ) (k : Bool) : Lp V p μ :=
  pointwiseOperator _ (isBoundedField_indicator (measurableSet_pieceSide T k))
    (hW.jets.dt (splicedSection P₁ P₂ T) - hW.jets.dt (movedSection P₁ P₂ T k))

theorem tendsto_sideDefect (hp : p ≠ ∞) (P₁ P₂ : Piece hW) (k : Bool) :
    Tendsto (fun T => sideDefect P₁ P₂ T k) atTop (𝓝 0) := by
  obtain ⟨L₁, hL₁⟩ := isCutoff_leftCutoff.exists_slope
  obtain ⟨L₂, hL₂⟩ := isCutoff_rightCutoff.exists_slope
  have hL : 0 ≤ 3 + L₁ + L₂ := by
    linarith [(abs_nonneg _).trans (hL₁ 0), (abs_nonneg _).trans (hL₂ 0)]
  obtain ⟨u₁, hu₁, hu₁'⟩ := exists_tail hp (P₁.sol : Lp (V × V × V) p μ)
    (A := fun T => Ici (T / 2)) (fun T => measurableSet_Ici) fun t =>
      (eventually_gt_atTop (2 * t)).mono fun T hT h => by linarith [mem_Ici.1 h]
  obtain ⟨u₂, hu₂, hu₂'⟩ := exists_tail hp (P₂.sol : Lp (V × V × V) p μ)
    (A := fun T => Iic (-T / 2)) (fun T => measurableSet_Iic) fun t =>
      (eventually_gt_atTop (-2 * t)).mono fun T hT h => by linarith [mem_Iic.1 h]
  refine squeeze_zero_norm' (a := fun T => (3 + L₁ + L₂) * (‖u₁ T‖ + ‖u₂ T‖)) ?_
    (by simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 hu₁).add
      (tendsto_zero_iff_norm_tendsto_zero.1 hu₂)).const_mul (3 + L₁ + L₂))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  have hbd : ∀ᵐ q ∂μ, ‖sideDefect P₁ P₂ T k q‖ ≤ ∑ i, ![3 + L₁ + L₂, 3 + L₁ + L₂] i *
      ‖(![translation hμ T (u₁ T), translation hμ (-T) (u₂ T)] i) q‖ := by
    filter_upwards [norm_jets_splicedSection_sub_le P₁ P₂ hL₁ hL₂ hT k,
      coeFn_pointwiseOperator _ (isBoundedField_indicator (measurableSet_pieceSide T k))
        (hW.jets.dt (splicedSection P₁ P₂ T) - hW.jets.dt (movedSection P₁ P₂ T k)),
      Lp.coeFn_sub (hW.jets.dt (splicedSection P₁ P₂ T))
        (hW.jets.dt (movedSection P₁ P₂ T k)),
      coeFn_translation (hμ := hμ) T (u₁ T), coeFn_translation (hμ := hμ) (-T) (u₂ T),
      (hμ T).quasiMeasurePreserving.ae (hu₁' T),
      (hμ (-T)).quasiMeasurePreserving.ae (hu₂' T)] with q hq he hs t₁ t₂ v₁ v₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, t₁, t₂, sideDefect,
      he, hs, Pi.sub_apply]
    by_cases hm : q.2 ∈ pieceSide T k
    · simp only [hm, indicator_of_mem, Pi.one_apply, one_smul, ContinuousLinearMap.id_apply]
      refine ((hq hm _ (add_nonneg (norm_nonneg (u₁ T (timeShift T q)))
        (norm_nonneg (u₂ T (timeShift (-T) q)))) (fun h => ?_) fun h => ?_).2).trans_eq (by ring)
      · rw [v₁ h]; exact le_add_of_nonneg_right (norm_nonneg _)
      · rw [v₂ h]; exact le_add_of_nonneg_left (norm_nonneg _)
    · simp only [indicator_of_notMem hm, zero_smul, zero_apply, norm_zero]
      positivity
  refine (GLUB.Lp_norm_le_sum_of_ae_le (fun i => ?_) hbd).trans_eq ?_
  · fin_cases i <;> simpa using hL
  · simp [Fin.sum_univ_two]
    ring

/-- The tails of two joined pieces are uniformly small beyond half the neck. -/
theorem exists_tendsto_tail_bound {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R) :
    ∃ ε : ℝ → ℝ, (∀ T, 0 ≤ ε T) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ T in atTop, (∀ᵐ q ∂μ, T / 2 ≤ q.2 → ‖(P₁.sol : Lp (V × V × V) p μ) q‖ ≤ ε T) ∧
        ∀ᵐ q ∂μ, q.2 ≤ -T / 2 → ‖(P₂.sol : Lp (V × V × V) p μ) q‖ ≤ ε T := by
  have hsmall : ∀ b > 0, ∀ᶠ T in atTop, (∀ᵐ q ∂μ, T / 2 ≤ q.2 →
      ‖(P₁.sol : Lp (V × V × V) p μ) q‖ ≤ b) ∧
      ∀ᵐ q ∂μ, q.2 ≤ -T / 2 → ‖(P₂.sol : Lp (V × V × V) p μ) q‖ ≤ b := fun b hb => by
    obtain ⟨R₁, h₁⟩ := hJ.small₁ b hb
    obtain ⟨R₂, h₂⟩ := hJ.small₂ b hb
    filter_upwards [eventually_ge_atTop (2 * R₁), eventually_ge_atTop (2 * R₂)] with T t₁ t₂
    exact ⟨h₁.mono fun q hq hT => hq (by linarith), h₂.mono fun q hq hT => hq (by linarith)⟩
  let good : ℝ → Set ℝ := fun T => {b | 0 ≤ b ∧ (∀ᵐ q ∂μ, T / 2 ≤ q.2 →
    ‖(P₁.sol : Lp (V × V × V) p μ) q‖ ≤ b) ∧
    ∀ᵐ q ∂μ, q.2 ≤ -T / 2 → ‖(P₂.sol : Lp (V × V × V) p μ) q‖ ≤ b}
  refine ⟨fun T => sInf (good T) + 1 / |T|, fun T => ?_, ?_, ?_⟩
  · exact add_nonneg (Real.sInf_nonneg fun b hb => hb.1) (by positivity)
  · refine Metric.tendsto_nhds.2 fun b hb => ?_
    filter_upwards [hsmall (b / 2) (half_pos hb), eventually_gt_atTop (4 / b),
      eventually_gt_atTop (0 : ℝ)] with T hT hTb hT₀
    have h₁ : sInf (good T) ≤ b / 2 :=
      csInf_le ⟨0, fun x hx => hx.1⟩ ⟨(half_pos hb).le, hT.1, hT.2⟩
    have h₂ : 1 / |T| ≤ b / 4 := by
      rw [abs_of_pos hT₀, div_le_div_iff₀ hT₀ (by norm_num)]
      rw [div_lt_iff₀ hb] at hTb
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · linarith
    · exact add_nonneg (Real.sInf_nonneg fun x hx => hx.1) (by positivity)
  · filter_upwards [hsmall 1 one_pos, eventually_gt_atTop (0 : ℝ)] with T hT hT₀
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt (s := good T) ⟨1, zero_le_one, hT.1, hT.2⟩
      (lt_add_of_pos_right (sInf (good T)) (by positivity : (0 : ℝ) < 1 / |T|))
    exact ⟨hb.2.1.mono fun q hq h => (hq h).trans hlt.le,
      hb.2.2.mono fun q hq h => (hq h).trans hlt.le⟩

/-- A piece moved in time is again nondegenerate, with the same bound for the inverse. -/
theorem exists_shifted_equiv (P : Piece hW) (s : ℝ)
    {e₀ : W ≃L[ℝ] Lp V p μ × (Fin P.rank → ℝ)}
    (he₀ : ∀ w, e₀ w = (P.coeff.deriv hW.jets P.inBall w, P.functional w)) :
    ∃ (h : (shiftCoefficients hμ P.coeff s).InBall hW.jets (hW.shift s P.sol))
      (a : W ≃L[ℝ] Lp V p μ × (Fin P.rank → ℝ)),
      (∀ w, a w = ((shiftCoefficients hμ P.coeff s).deriv hW.jets h w,
        (P.functional.comp (hW.shift (-s))) w)) ∧
      ‖(a.symm : Lp V p μ × (Fin P.rank → ℝ) →L[ℝ] W)‖ ≤
        ‖(e₀.symm : Lp V p μ × (Fin P.rank → ℝ) →L[ℝ] W)‖ := by
  have hin : (shiftCoefficients hμ P.coeff s).InBall hW.jets (hW.shift s P.sol) := by
    filter_upwards [(hμ s).quasiMeasurePreserving.ae P.inBall, hW.coeFn_jets_shift s P.sol]
      with q hq h
    show hW.jets.val (hW.shift s P.sol) q ∈ _
    rw [h.1]
    exact hq
  refine ⟨hin, exists_augmented_equiv_conj (P.coeff.deriv hW.jets P.inBall)
    ((shiftCoefficients hμ P.coeff s).deriv hW.jets hin) P.functional
    (P.functional.comp (hW.shift (-s))) e₀ he₀ (hW.shiftEquiv s)
    (translationEquiv hμ s V) (fun w => ?_) (fun w => ?_) le_rfl⟩
  · refine Lp.ext ?_
    refine (deriv_comp_ae hW.jets P.coeff (shiftCoefficients hμ P.coeff s) P.inBall
      hin (hμ s) (.of_forall fun q => ⟨rfl, rfl, rfl⟩) ?_ ?_).trans
      (coeFn_translation (hμ := hμ) s (P.coeff.deriv hW.jets P.inBall w)).symm
    · exact (hW.coeFn_jets_shift s P.sol).mono fun q h => ⟨h.1, h.2.2⟩
    · exact hW.coeFn_jets_shift s w
  · show P.functional (hW.shift (-s) (hW.shift s w)) = _
    rw [hW.shift_shift, neg_add_cancel, hW.shift_zero]

/-- For long necks the spliced linearisation, completed by the functionals of the two pieces, is
invertible with a bound independent of the neck. -/
theorem eventually_exists_inverse_pieces [CompleteSpace V] [CompleteSpace W] (hp : p ≠ ∞)
    {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R) :
    ∃ M, ∀ᶠ T in atTop,
      ∃ (h : (spliceCoefficients hμ P₁.coeff P₂.coeff T).InBall hW.jets (splicedSection P₁ P₂ T))
        (E : W ≃L[ℝ] Lp V p μ × (∀ k, Fin (piece P₁ P₂ k).rank → ℝ)),
        (∀ w, E w = ((spliceCoefficients hμ P₁.coeff P₂.coeff T).deriv hW.jets h w,
          fun k => ((piece P₁ P₂ k).functional.comp (hW.shift (-pieceShift T k))) w)) ∧
        ‖(E.symm : Lp V p μ × (∀ k, Fin (piece P₁ P₂ k).rank → ℝ) →L[ℝ] W)‖ ≤ M := by
  obtain ⟨C, hC₀, hC⟩ := exists_slope_upperCut
  choose e₀ he₀ using fun k => (piece P₁ P₂ k).exists_equiv
  obtain ⟨L₁, hL₁⟩ := isCutoff_leftCutoff.exists_slope
  obtain ⟨L₂, hL₂⟩ := isCutoff_rightCutoff.exists_slope
  have hL : 0 ≤ L₁ ∧ 0 ≤ L₂ := ⟨(abs_nonneg _).trans (hL₁ 0), (abs_nonneg _).trans (hL₂ 0)⟩
  obtain ⟨ε, hε₀, hε, hεs⟩ := exists_tendsto_tail_bound hJ
  obtain ⟨M, hM⟩ : ∃ M, ∀ k,
      ‖((e₀ k).symm : Lp V p μ × (Fin (piece P₁ P₂ k).rank → ℝ) →L[ℝ] W)‖ ≤ M :=
    ⟨_, fun k => Finset.le_sup' (fun k =>
      ‖((e₀ k).symm : Lp V p μ × (Fin (piece P₁ P₂ k).rank → ℝ) →L[ℝ] W)‖) (Finset.mem_univ k)⟩
  -- patch
  have hr : ∀ k, (piece P₁ P₂ k).coeff.radius = min P₁.coeff.radius P₂.coeff.radius := fun k => by
    cases k <;> simp [piece, hJ.radius_eq]
  refine ⟨_, eventually_exists_inverse_spliced (κ := Bool) (l := atTop) hW.jets
    (fun T => spliceCoefficients hμ P₁.coeff P₂.coeff T) (splicedSection P₁ P₂)
    (fun T k => shiftCoefficients hμ (piece P₁ P₂ k).coeff (pieceShift T k)) (movedSection P₁ P₂)
    (fun T k => (piece P₁ P₂ k).functional.comp (hW.shift (-pieceShift T k)))
    (χ := fun T k q => pieceCut T k q.2) (χ' := fun T k q => deriv (pieceCut T k) q.2)
    (φ := fun T k q => piecePartition T k q.2) (φ' := fun T k q => deriv (piecePartition T k) q.2)
    (fun T k => ⟨((isCutoff_pieceCut T k).contDiff.continuous.measurable.comp
        measurable_snd).aestronglyMeasurable,
      ((isCutoff_piecePartition T k).contDiff.continuous.measurable.comp
        measurable_snd).aestronglyMeasurable⟩)
    (η := fun T => C / |T|) (ε := fun T => 3 * ε T)
    (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop) (by simpa using hε.const_mul 3)
    ?_ (fun T k => hW.cut (isCutoff_pieceCut T k)) (fun T k => hW.cut (isCutoff_piecePartition T k))
    (.of_forall fun T k x => ⟨hW.coeFn_jets_cut _ x, hW.coeFn_jets_cut _ x⟩)
    (.of_forall fun T w => sum_cut_cut hW T w)
    ?_ (tendsto_sideDefect hp P₁ P₂) ?_ ?_ (C := 1 + C) (M := M)
    (B := max P₁.coeff.bound P₂.coeff.bound)
    (A := ‖hW.jets.dt‖ * ((1 + L₁) * ‖P₁.sol‖ + (1 + L₂) * ‖P₂.sol‖))
    ?_ (.of_forall (inBall_splicedSection P₁ P₂ hJ)) (.of_forall fun T k =>
      (exists_shifted_equiv (piece P₁ P₂ k) (pieceShift T k) (he₀ k)).imp fun _ =>
        Exists.imp fun _ ha => ⟨ha.1, ha.2.trans (hM k)⟩)⟩
  · filter_upwards [eventually_gt_atTop 0] with T hT
    exact ⟨by positivity, by linarith [hε₀ T], .of_forall fun q => piecePartition_sum T q.2,
      fun k => ⟨.of_forall fun q =>
          ⟨(isCutoff_pieceCut T k).abs_le_one _, (abs_deriv_pieceCut_le hC T q.2 k).1⟩,
        .of_forall fun q => ⟨(isCutoff_piecePartition T k).abs_le_one _,
          (abs_deriv_pieceCut_le hC T q.2 k).2, (pieceCut_mul T k q.2).1⟩⟩⟩
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * R), eventually_ge_atTop (4 : ℝ),
      hεs] with T hT hTR hT₄ hεT k
    refine ⟨hr k, ?_⟩
    filter_upwards [norm_jets_splicedSection_sub_le P₁ P₂ hL₁ hL₂ hT₄ k,
      (hμ T).quasiMeasurePreserving.ae hεT.1,
      (hμ (-T)).quasiMeasurePreserving.ae hεT.2] with q hq g₁ g₂ hne
    have hside' : q.2 ∈ pieceSide T k := mem_pieceSide hT hne
    have hv := (hq hside' (ε T) (hε₀ T) g₁ g₂).1
    have hsame : R ≤ (timeShift T q).2 → (timeShift (-T) q).2 ≤ -R →
        P₁.coeff.a (timeShift T q) = P₂.coeff.a (timeShift (-T) q) ∧
          P₁.coeff.Da (timeShift T q) = P₂.coeff.Da (timeShift (-T) q) ∧
          P₁.coeff.Db (timeShift T q) = P₂.coeff.Db (timeShift (-T) q) := fun h h' =>
      have := hJ.agree (timeShift T q) (timeShift (-T) q) rfl h h'
      ⟨this.1, this.2.2.1, this.2.2.2⟩
    simp only [spliceCoefficients, shiftCoefficients, splicedField]
    cases k
    · have hq' : q.2 ≤ T / 2 := hside'
      by_cases h : q.2 ≤ 0
      · simp only [h, if_true, piece, pieceShift, cond_false, true_and]
        exact hv
      · obtain ⟨e₁, e₂, e₃⟩ := hsame (by show R ≤ q.2 + T; linarith [not_le.1 h])
          (by show q.2 + -T ≤ -R; linarith)
        simp only [h, if_false, piece, pieceShift, cond_false]
        exact ⟨e₁.symm, e₂.symm, e₃.symm, hv⟩
    · have hq' : -T / 2 ≤ q.2 := hside'
      by_cases h : q.2 ≤ 0
      · obtain ⟨e₁, e₂, e₃⟩ := hsame (by show R ≤ q.2 + T; linarith)
          (by show q.2 + -T ≤ -R; linarith)
        simp only [h, if_true, piece, pieceShift, cond_true]
        exact ⟨e₁, e₂, e₃, hv⟩
      · simp only [h, if_false, piece, pieceShift, cond_true, true_and]
        exact hv
  · filter_upwards [eventually_gt_atTop 0] with T hT k
    filter_upwards [coeFn_pointwiseOperator _
        (isBoundedField_indicator (measurableSet_pieceSide T k))
        (hW.jets.dt (splicedSection P₁ P₂ T) - hW.jets.dt (movedSection P₁ P₂ T k)),
      Lp.coeFn_sub (hW.jets.dt (splicedSection P₁ P₂ T)) (hW.jets.dt (movedSection P₁ P₂ T k))]
      with q he hs hne
    have hside' : q.2 ∈ pieceSide T k := mem_pieceSide hT hne
    simp only [sideDefect, he, hs, Pi.sub_apply, indicator_of_mem hside', Pi.one_apply, one_smul,
      ContinuousLinearMap.id_apply]
    exact le_rfl
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 * P₁.window),
      eventually_ge_atTop (4 * P₂.window)] with T hT hw₁ hw₂ k x
    have hw : 4 * (piece P₁ P₂ k).window ≤ T := by cases k <;> simpa [piece]
    set s := pieceShift T k with hs
    have key : ∀ (χ : ℝ → ℝ) (hχ : IsCutoff χ) (c : ℝ),
        (∀ t, |t| ≤ (piece P₁ P₂ k).window → χ (t - s) = c ∧ deriv χ (t - s) = 0) →
        (piece P₁ P₂ k).functional (hW.shift (-s) (hW.cut hχ x)) =
          (piece P₁ P₂ k).functional (c • hW.shift (-s) x) := fun χ hχ c hc => by
      refine (piece P₁ P₂ k).functional_congr ?_
      filter_upwards [coeFn_translation (hμ := hμ) (-s) (hW.cut hχ x : Lp (V × V × V) p μ),
        (hμ (-s)).quasiMeasurePreserving.ae (hW.coeFn_cut hχ x),
        coeFn_translation (hμ := hμ) (-s) (x : Lp (V × V × V) p μ),
        Lp.coeFn_smul c (hW.shift (-s) x : Lp (V × V × V) p μ)] with q t₁ h t₂ t₃ hq
      rw [hW.coe_shift, t₁, h, Submodule.coe_smul, t₃, Pi.smul_apply, hW.coe_shift, t₂,
        cutField_apply]
      obtain ⟨c₁, c₂⟩ := hc q.2 hq
      simp only [timeShift, ← sub_eq_add_neg, c₁, c₂, zero_smul, add_zero]
      ext <;> simp
    refine ⟨?_, ?_, fun j hj => ?_⟩ <;> simp only [ContinuousLinearMap.comp_apply]
    · rw [key _ _ 1 fun t ht => (pieceCut_window hT hw k ht).1, one_smul]
    · rw [key _ _ 1 fun t ht => (pieceCut_window hT hw k ht).2.1, one_smul]
    · rw [key _ _ 0 fun t ht => (pieceCut_window hT hw k ht).2.2 j hj, zero_smul, map_zero]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT' : C / |T| ≤ C := div_le_self hC₀ (hT.trans (le_abs_self T))
    have hdt : ∀ x : W, ‖x‖ ≤ (1 + L₁) * ‖P₁.sol‖ + (1 + L₂) * ‖P₂.sol‖ →
        ‖hW.jets.dt x‖ ≤ ‖hW.jets.dt‖ * ((1 + L₁) * ‖P₁.sol‖ + (1 + L₂) * ‖P₂.sol‖) :=
      fun x hx => (hW.jets.dt.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx
        (ContinuousLinearMap.opNorm_nonneg _))
    refine ⟨le_rfl, hdt _ (norm_add_le_of_le ?_ ?_), fun k => ⟨?_, hdt _ ?_, ?_⟩⟩
    · exact ((hW.cut isCutoff_leftCutoff).le_of_opNorm_le (hW.norm_cut_le _ hL₁) _).trans_eq
        (by rw [hW.norm_shift])
    · exact ((hW.cut isCutoff_rightCutoff).le_of_opNorm_le (hW.norm_cut_le _ hL₂) _).trans_eq
        (by rw [hW.norm_shift])
    · cases k <;> simp [piece, shiftCoefficients]
    · have := hL.1
      have := hL.2
      cases k <;> simp only [movedSection, hW.norm_shift, piece, cond_true, cond_false]
      · nlinarith [norm_nonneg P₁.sol, norm_nonneg P₂.sol]
      · nlinarith [norm_nonneg P₁.sol, norm_nonneg P₂.sol]
    · exact hW.norm_cut_le _ fun t => ((abs_deriv_pieceCut_le hC T t k).1).trans hT'

/-- A space of sections that carries a piece is complete. -/
theorem Piece.completeSpace [CompleteSpace V] (P : Piece hW) : CompleteSpace W := by
  obtain ⟨e, -⟩ := P.exists_equiv
  exact (completeSpace_iff_isComplete_range e.isUniformEmbedding.isUniformInducing).2
    (by rw [e.surjective.range_eq]; exact isComplete_univ)

/-- The spliced equation has a defect at the spliced section that tends to zero. -/
theorem tendsto_op_splicedSection {ν : Measure S} [SFinite ν] (hν : μ = ν.prod volume)
    (hp : p ≠ ∞) {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R) :
    Tendsto (fun T => (spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets
      (splicedSection P₁ P₂ T)) atTop (𝓝 0) := by
  subst hν
  obtain ⟨L₁, hL₁⟩ := isCutoff_leftCutoff.exists_slope
  obtain ⟨L₂, hL₂⟩ := isCutoff_rightCutoff.exists_slope
  refine tendsto_op_preglue (χ₁ := leftCutoff) (χ₂ := rightCutoff) (χ₁' := deriv leftCutoff)
    (χ₂' := deriv rightCutoff) (M := max L₁ L₂) (a := -2) (b := 2) (R := R) hp P₁.inBall
    P₂.inBall P₁.op_sol P₂.op_sol (.of_forall fun q hq => hJ.zero_end q hq)
    (.of_forall fun q hq => ?_) (fun T => ?_) (.of_forall fun T => .of_forall fun q => ?_)
    (fun t => ⟨isCutoff_leftCutoff.abs_le_one t, (hL₁ t).trans (le_max_left _ _)⟩)
    (fun t => ⟨isCutoff_rightCutoff.abs_le_one t, (hL₂ t).trans (le_max_right _ _)⟩)
    (fun t ht => ⟨leftCutoff_eq_one ht.le, deriv_leftCutoff_eq_zero (Or.inl ht)⟩)
    (fun t ht => ⟨rightCutoff_eq_one ht.le, deriv_rightCutoff_eq_zero (Or.inr ht)⟩)
    (fun t ht => ⟨leftCutoff_eq_zero (by linarith),
      deriv_leftCutoff_eq_zero (Or.inr (by linarith))⟩)
    (fun t ht => ⟨rightCutoff_eq_zero (by linarith),
      deriv_rightCutoff_eq_zero (Or.inl (by linarith))⟩)
    (.of_forall fun T => (coeFn_jets_splicedSection P₁ P₂ T).mono fun _ h => h.1)
    (.of_forall fun T => (coeFn_jets_splicedSection P₁ P₂ T).mono fun _ h => h.2.1)
    (.of_forall fun T => (coeFn_jets_splicedSection P₁ P₂ T).mono fun _ h => h.2.2)
  · rw [← (hJ.agree (q.1, R) q rfl le_rfl hq).2.1]
    exact hJ.zero_end _ le_rfl
  · simp [spliceCoefficients, hJ.radius_eq]
  · refine ⟨fun hq => ?_, fun hq => ?_⟩
    · simp [spliceCoefficients, splicedField, hq]
    · simp [spliceCoefficients, splicedField, not_le.2 hq]

/-- The values of the spliced section stay well inside the ball of the spliced coefficients. -/
theorem norm_val_splicedSection_add_le {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R) (T : ℝ) :
    ∀ᵐ q ∂μ, ‖hW.jets.val (splicedSection P₁ P₂ T) q‖ +
      P₁.coeff.radius / 2 ≤ (spliceCoefficients hμ P₁.coeff P₂.coeff T).radius := by
  filter_upwards [coeFn_jets_splicedSection P₁ P₂ T,
    (hμ T).quasiMeasurePreserving.ae P₁.ae_norm_sol_le,
    (hμ (-T)).quasiMeasurePreserving.ae P₂.ae_norm_sol_le,
    (hμ T).quasiMeasurePreserving.ae (hW.coeFn_jets P₁.sol),
    (hμ (-T)).quasiMeasurePreserving.ae (hW.coeFn_jets P₂.sol)] with q hv h₁ h₂ a₁ a₂
  show _ ≤ min P₁.coeff.radius P₂.coeff.radius
  rw [hv.1, ← hJ.radius_eq, min_self]
  simp only [preglue, a₁.1, a₂.1]
  rw [← hJ.radius_eq] at h₂
  rcases le_total q.2 0 with hq | hq
  · rw [rightCutoff_eq_zero (hq.trans zero_le_one), zero_smul, add_zero, norm_smul,
      Real.norm_eq_abs]
    have := (mul_le_of_le_one_left (norm_nonneg _)
      (isCutoff_leftCutoff.abs_le_one q.2)).trans h₁
    linarith
  · rw [leftCutoff_eq_zero (by linarith), zero_smul, zero_add, norm_smul, Real.norm_eq_abs]
    have := (mul_le_of_le_one_left (norm_nonneg _)
      (isCutoff_rightCutoff.abs_le_one q.2)).trans h₂
    linarith

/-- The time derivatives of the spliced sections are bounded. -/
theorem exists_norm_dt_splicedSection_le (P₁ P₂ : Piece hW) :
    ∃ A, ∀ T, ‖hW.jets.dt (splicedSection P₁ P₂ T)‖ ≤ A := by
  obtain ⟨L₁, hL₁⟩ := isCutoff_leftCutoff.exists_slope
  obtain ⟨L₂, hL₂⟩ := isCutoff_rightCutoff.exists_slope
  refine ⟨‖hW.jets.dt‖ * ((1 + L₁) * ‖P₁.sol‖ + (1 + L₂) * ‖P₂.sol‖), fun T => ?_⟩
  refine (hW.jets.dt.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_add_le_of_le ?_ ?_)
    (ContinuousLinearMap.opNorm_nonneg _))
  · exact ((hW.cut isCutoff_leftCutoff).le_of_opNorm_le (hW.norm_cut_le _ hL₁) _).trans_eq
      (by rw [hW.norm_shift])
  · exact ((hW.cut isCutoff_rightCutoff).le_of_opNorm_le (hW.norm_cut_le _ hL₂) _).trans_eq
      (by rw [hW.norm_shift])

/-- **Gluing of two pieces.**  For long necks exactly one section near the spliced one, in the
supremum of the values, solves the spliced equation and has the normalisations of both pieces;
it tends to the spliced section in the norm. -/
theorem exists_spliced_zero_of_pieces {ν : Measure S} [SFinite ν] (hν : μ = ν.prod volume)
    [CompleteSpace V] (hp : p ≠ ∞) {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R) :
    ∃ m > 0, ∃ η : ℝ → W, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
      ((spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets (splicedSection P₁ P₂ T + η T) = 0 ∧
        P₁.functional (hW.shift (-T) (η T)) = 0 ∧ P₂.functional (hW.shift T (η T)) = 0 ∧
        ∀ᵐ q ∂μ, ‖hW.jets.val (η T) q‖ ≤ m) ∧
      ∀ ζ, (spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets (splicedSection P₁ P₂ T + ζ) = 0 →
        P₁.functional (hW.shift (-T) ζ) = 0 → P₂.functional (hW.shift T ζ) = 0 →
        (∀ᵐ q ∂μ, ‖hW.jets.val ζ q‖ ≤ m) → ζ = η T := by
  have := P₁.completeSpace
  obtain ⟨M, hM⟩ := eventually_exists_inverse_pieces hp hJ
  obtain ⟨A, hA⟩ := exists_norm_dt_splicedSection_le P₁ P₂
  have hr := P₁.coeff.radius_pos
  have hball := fun T => norm_val_splicedSection_add_le hJ T
  have hdefect := tendsto_op_splicedSection hν hp hJ
  obtain ⟨m, hm, η, hη, h⟩ := exists_spliced_zero (K := ∀ k, Fin (piece P₁ P₂ k).rank → ℝ) hW.jets
    (fun T => spliceCoefficients hμ P₁.coeff P₂.coeff T) (splicedSection P₁ P₂)
    (fun T => ContinuousLinearMap.pi fun k =>
      (piece P₁ P₂ k).functional.comp (hW.shift (-pieceShift T k)))
    (half_pos hr) (C := max P₁.coeff.bound P₂.coeff.bound)
    (.of_forall fun T => le_rfl) (.of_forall hball) (.of_forall hA) (M := M)
    (hM.mono fun T ⟨h, E, hE, hEn⟩ => ⟨h, E, fun w => by rw [hE]; rfl, hEn⟩) hdefect
  refine ⟨m, hm, η, hη, h.mono fun T hT => ?_⟩
  have hcomp : ∀ w : W, (ContinuousLinearMap.pi fun k =>
      (piece P₁ P₂ k).functional.comp (hW.shift (-pieceShift T k))) w = 0 ↔
      P₁.functional (hW.shift (-T) w) = 0 ∧ P₂.functional (hW.shift T w) = 0 := fun w => by
    have h₂ : -pieceShift T true = T := neg_neg T
    constructor
    · exact fun h => ⟨congrFun h false, h₂ ▸ congrFun h true⟩
    · rintro ⟨a, b⟩
      funext k
      cases k
      · exact a
      · show P₂.functional (hW.shift (-pieceShift T true) w) = 0
        rw [h₂]
        exact b
  obtain ⟨⟨h₁, h₂, h₃⟩, huniq⟩ := hT
  obtain ⟨c₁, c₂⟩ := (hcomp _).1 h₂
  exact ⟨⟨h₁, c₁, c₂, h₃⟩, fun ζ a b c d => huniq ζ a ((hcomp ζ).2 ⟨b, c⟩) d⟩

end FloerAnalysis.GLUA
