import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Extension
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Gadget
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Geometry.Manifold.SmoothApprox
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.Fibrewise
import Canon.Lemmas.CobordismLow.SmoothSeparation

/-!
# The one-variable lemma

A compact family of labelled functions on an interval, non-zero at both ends and valid over a
closed set of parameters, is changed, only inside the interval and away from that set, into a
family valid on the whole interval.  The parameters contain one variable in which the family is
smooth jointly with the variable of the functions, and it stays so.

Where the family is negative at the left end it is first multiplied, in a short band there, by
the path to the hump, which creates a band of positive values.  From there the sweep is carried
to the right end where the family was not valid.

## Main results

* `CobordismLow.DimensionTwo.exists_isValidAt_family`: the lemma.
-/

open Set Filter Function Canon.Bordism Real
open scoped ContDiff Manifold Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The cut-off of the label in the band of the preparation. -/
def bandCutoff (m ρ s : ℝ) : ℝ :=
  gadgetCutoff ((s - m) / ρ / 2)

theorem bandCutoff_eq_zero {m ρ s : ℝ} (hρ : 0 < ρ) (hs : 8 * ρ ≤ |s - m|) :
    bandCutoff m ρ s = 0 :=
  gadgetCutoff_eq_zero (by
    rw [abs_div, abs_div, abs_of_pos hρ, abs_two, le_div_iff₀ two_pos, le_div_iff₀ hρ]
    linarith)

/-- The hump path is minus one outside its band. -/
theorem humpPath_band_eq_neg_one {m ρ θ s : ℝ} (hρ : 0 < ρ) (hs : 4 * ρ ≤ |s - m|) :
    humpPath θ ((s - m) / ρ) = -1 :=
  humpPath_of_outside θ (by rwa [abs_div, abs_of_pos hρ, le_div_iff₀ hρ])

/-- A function negative on a band stays valid when it is multiplied there by the negated hump
path, the label being minus one on the band where the path has begun. -/
theorem isValidAt_prepared {f g : ℝ → ℝ} {m ρ θ t s : ℝ} (hf : ContDiff ℝ 2 f) (hρ : 0 < ρ)
    (hneg : |s - m| < 8 * ρ → f s < 0) (ht : 0 < θ → t = 1) (h : IsValidAt f g s) :
    IsValidAt (fun x => -humpPath θ ((x - m) / ρ) * f x)
      (fun x => g x + bandCutoff m ρ x * t * (-1 - g x)) s := by
  rcases lt_or_ge (4 * ρ) |s - m| with hs | hs
  · have he : ∀ᶠ x in 𝓝 s, 4 * ρ < |x - m| :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto s |>.eventually
        (lt_mem_nhds hs)
    have he' : (fun x => -humpPath θ ((x - m) / ρ) * f x) =ᶠ[𝓝 s] f :=
      he.mono fun x hx => by simp [humpPath_band_eq_neg_one hρ hx.le]
    rcases le_or_gt (8 * ρ) |s - m| with hs' | hs'
    · exact h.congr he' (by simp [bandCutoff_eq_zero hρ hs'])
    · exact (isValidAt_of_ne_zero (f := f) (g := fun x => g x + bandCutoff m ρ x * t * (-1 - g x))
        (hneg hs').ne).congr he' rfl
  rcases le_or_gt θ 0 with hθ | hθ
  · refine isValidAt_of_ne_zero ?_
    simpa [humpPath_of_nonpos hθ] using (hneg (hs.trans_lt (by linarith))).ne
  have hlabel : g s + bandCutoff m ρ s * t * (-1 - g s) = -1 := by
    rw [ht hθ, bandCutoff, gadgetCutoff_eq_one]
    · ring
    · rw [abs_div, abs_div, abs_of_pos hρ, abs_two, div_le_iff₀ two_pos, div_le_iff₀ hρ]
      linarith
  have hh : ContDiff ℝ 2 (humpPath θ) :=
    contDiff_infty.1 (contDiff_humpPath.comp (contDiff_const.prodMk contDiff_id)) 2
  have hk : ContDiff ℝ 2 fun x => humpPath θ ((x - m) / ρ) :=
    hh.comp ((contDiff_id.sub contDiff_const).div_const ρ)
  have key : IsValidAt (fun x => humpPath θ ((x - m) / ρ)) (fun _ => -1) s := by
    have e : ∀ x, (x - m) / ρ = 1 / ρ * x + -m / ρ := fun x => by ring
    simp only [e]
    exact (isValidAt_humpPath θ (1 / ρ * s + -m / ρ)).comp_affine (one_div_pos.2 hρ) hh
  exact (key.mul hk hf.neg (neg_pos.2 (hneg (hs.trans_lt (by linarith))))).congr
    (.of_eq (funext fun x => by simp only [Pi.mul_apply]; ring)) hlabel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A continuous family non-zero at both ends of an interval keeps its sign on a band at the left
end and stays non-zero at the right one. -/
theorem exists_band {Z : Type*} [TopologicalSpace Z] {f : ℝ × Z → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) {Q : Set Z} (hQ : IsCompact Q)
    (hends : ∀ z ∈ Q, f (a, z) ≠ 0 ∧ f (b, z) ≠ 0) :
    ∃ ρ > 0, 18 * ρ ≤ b - a ∧ ∀ z ∈ Q,
      (∀ s ∈ Icc a (a + 17 * ρ), 0 < f (a, z) * f (s, z)) ∧
        ∀ s ∈ Icc (b - ρ) b, f (s, z) ≠ 0 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ Q,
      0 < f (a, z) * f (a + t, z) ∧ f (b + t, z) ≠ 0 := by
    refine hQ.eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨h₁, h₂⟩ := hends z hz
    have c₁ : Continuous fun w : ℝ × Z => f (a, w.2) * f (a + w.1, w.2) := by fun_prop
    have c₂ : Continuous fun w : ℝ × Z => f (b + w.1, w.2) := by fun_prop
    refine (continuous_const.continuousAt.eventually_lt c₁.continuousAt ?_).and
      (c₂.continuousAt.eventually_ne (by simpa using h₂))
    simpa using mul_self_pos.2 h₁
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (d / 18) ((b - a) / 18), lt_min (by linarith) (by linarith),
    by linarith [min_le_right (d / 18) ((b - a) / 18)], fun z hz => ⟨fun s hs => ?_,
      fun s hs => ?_⟩⟩
  · simpa using (hball (y := s - a) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (d / 18) ((b - a) / 18)]) z hz).1
  · simpa using (hball (y := s - b) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (d / 18) ((b - a) / 18)]) z hz).2

/-- The prepared family: in the band around `m` the values are multiplied by the negated hump
path at the stage `θ`. -/
def preparedFun {Z : Type*} (f : ℝ × Z → ℝ) (m ρ : ℝ) (θ : Z → ℝ) (q : ℝ × Z) : ℝ :=
  -humpPath (θ q.2) ((q.1 - m) / ρ) * f q

/-- The label of the prepared family. -/
def preparedLabel {Z : Type*} (e : ℝ × Z → ℝ) (m ρ : ℝ) (t : Z → ℝ) (q : ℝ × Z) : ℝ :=
  e q + bandCutoff m ρ q.1 * t q.2 * (-1 - e q)

/-- The stages of the preparation, of its label and of the sweep, read off the cut-off `σ` of the
change and the function `τ` telling a negative left end. -/
def stageFun {Z : Type*} (σ τ : Z → ℝ) (z : Z) : ℝ :=
  τ z * (3 * σ z - 1)

/-- The stage of the label of the preparation. -/
def stageLabel {Z : Type*} (σ τ : Z → ℝ) (z : Z) : ℝ :=
  τ z * smoothTransition (3 * σ z)

section Prepared

variable {Z : Type*} {f e : ℝ × Z → ℝ} {σ τ : Z → ℝ} {a ρ : ℝ} {z : Z} {s : ℝ}

/-- Where the family is valid the prepared one is. -/
theorem isValidAt_preparedFun (hρ : 0 < ρ) (hf : ContDiff ℝ 2 fun u => f (u, z))
    (hband : ∀ u ∈ Icc a (a + 17 * ρ), 0 < f (a, z) * f (u, z))
    (hτ : (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1))
    (h : IsValidAt (fun u => f (u, z)) (fun u => e (u, z)) s) :
    IsValidAt (fun u => preparedFun f (a + 9 * ρ) ρ (stageFun σ τ) (u, z))
      (fun u => preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ) (u, z)) s := by
  rcases hτ with ⟨-, hτ⟩ | ⟨hlt, hτ⟩
  · simpa [preparedFun, preparedLabel, stageFun, stageLabel, hτ, humpPath_of_nonpos le_rfl] using h
  · simp only [preparedFun, preparedLabel]
    refine isValidAt_prepared (f := fun u => f (u, z)) (g := fun u => e (u, z))
      (θ := stageFun σ τ z) (t := stageLabel σ τ z) hf hρ (fun hs => ?_) (fun hθ => ?_) h
    · rw [abs_lt] at hs
      exact neg_of_mul_pos_right (hband s ⟨by linarith, by linarith⟩) hlt.le
    · simp only [stageFun, hτ, one_mul] at hθ
      simp only [stageLabel, hτ, one_mul]
      exact smoothTransition.one_of_one_le (by linarith)

/-- A prepared family at the last stage is positive in the middle of the band. -/
theorem preparedFun_pos (hρ : 0 < ρ) (hband : ∀ u ∈ Icc a (a + 17 * ρ), 0 < f (a, z) * f (u, z))
    (hτ : (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1)) (hσ : 2 / 3 ≤ σ z)
    (hs : s ∈ Icc (a + 8 * ρ) (a + 11 * ρ)) :
    0 < preparedFun f (a + 9 * ρ) ρ (stageFun σ τ) (s, z) := by
  have hb := hband s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases hτ with ⟨hgt, hτ⟩ | ⟨hlt, hτ⟩
  · simpa [preparedFun, stageFun, hτ, humpPath_of_nonpos le_rfl] using
      pos_of_mul_pos_right hb hgt.le
  · have hθ : 1 ≤ stageFun σ τ z := by simp only [stageFun, hτ]; linarith
    simp only [preparedFun, humpPath_of_one_le hθ, neg_neg]
    rw [standardDip_of_inside (by rw [le_div_iff₀ hρ]; linarith [hs.1])
      (by rw [div_le_iff₀ hρ]; linarith [hs.2])]
    linarith [neg_of_mul_pos_right hb hlt.le]

/-- The preparation changes nothing outside the band, and nothing where the cut-off is zero. -/
theorem prepared_eq_self {m : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ z)
    (h : 8 * ρ ≤ |s - m| ∨ σ z = 0) :
    preparedFun f m ρ (stageFun σ τ) (s, z) = f (s, z) ∧
      preparedLabel e m ρ (stageLabel σ τ) (s, z) = e (s, z) := by
  rcases h with h | h
  · simp [preparedFun, preparedLabel, bandCutoff_eq_zero hρ h,
      humpPath_band_eq_neg_one hρ (show 4 * ρ ≤ |s - m| by linarith)]
  · have hθ : stageFun σ τ z ≤ 0 := by simp only [stageFun, h]; linarith
    simp [preparedFun, preparedLabel, humpPath_of_nonpos hθ, stageLabel, h]

end Prepared

variable [FiniteDimensional ℝ P]

/-- The prepared family has a swept one valid on the interval, given by smooth expressions in the
parameters. -/
theorem exists_isValidAt_prepared_swept {f e : ℝ × ℝ × P → ℝ} {σ τ : ℝ × P → ℝ} {a b ρ : ℝ}
    (hf : IsSmoothAlongFibres f univ) (he : Continuous e) (hσs : ContDiff ℝ ∞ σ)
    (hτs : ContDiff ℝ ∞ τ) (hρ : 0 < ρ) (hρab : 18 * ρ ≤ b - a) {Q : Set (ℝ × P)}
    (hQ : IsCompact Q)
    (hband : ∀ z ∈ Q, (∀ s ∈ Icc a (a + 17 * ρ), 0 < f (a, z) * f (s, z)) ∧
      ∀ s ∈ Icc (b - ρ) b, f (s, z) ≠ 0)
    (hτ : ∀ z ∈ Q, (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1))
    (hval : ∀ z ∈ Q, σ z ≠ 1 → ∀ s ∈ Icc a b,
      IsValidAt (fun u => f (u, z)) (fun u => e (u, z)) s)
    {c : ℝ × P → ℝ} (hcs : ContDiff ℝ ∞ c) (hcI : ∀ z, c z ∈ Icc (a + 9 * ρ) (b - ρ))
    (hc₁ : ∀ z, σ z = 1 → c z = b - ρ) :
    ∃ (δ M T L : ℝ) (w : ℝ × P → ℝ), 0 < δ ∧ ContDiff ℝ ∞ w ∧
      ∀ z ∈ Q, 2 / 3 ≤ σ z → ∀ s ∈ Icc (a + 8 * ρ) b, IsValidAt
        (fun u => sweptFun (preparedFun f (a + 9 * ρ) ρ (stageFun σ τ)) (a + 9 * ρ) ρ δ M T c w
          (u, z))
        (fun u => sweptLabel (preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ)) (a + 9 * ρ) ρ δ L c
          (u, z)) s := by
  let Q' : Set (ℝ × P) := Q ∩ {z | 2 / 3 ≤ σ z}
  have : CompactSpace Q' :=
    isCompact_iff_compactSpace.1 (hQ.inter_right (isClosed_le continuous_const hσs.continuous))
  have hθ : ContDiff ℝ ∞ (stageFun σ τ) := hτs.mul ((contDiff_const.mul hσs).sub contDiff_const)
  have hH : ContDiff ℝ ∞ fun v : ℝ × ℝ × P =>
      -humpPath (stageFun σ τ v.2) ((v.1 - (a + 9 * ρ)) / ρ) :=
    (contDiff_humpPath.comp ((hθ.comp contDiff_snd).prodMk
      ((contDiff_fst.sub contDiff_const).div_const ρ))).neg
  have hf₁ : IsSmoothAlongFibres (preparedFun f (a + 9 * ρ) ρ (stageFun σ τ)) univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun q => (-humpPath (stageFun σ τ q.2) ((q.1 - (a + 9 * ρ)) / ρ), f q))
      (g := fun v : ℝ × ℝ => v.1 * v.2) (contDiff_fst.mul contDiff_snd)
      ((IsSmoothAlongFibres.of_contDiff_param hH continuous_id univ).prodMk hf) isOpen_univ
  have ht : Continuous (stageLabel σ τ) :=
    hτs.continuous.mul (smoothTransition.continuous.comp (continuous_const.mul hσs.continuous))
  have he₁ : Continuous (preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ)) := by
    have hκ : Continuous (bandCutoff (a + 9 * ρ) ρ) :=
      contDiff_gadgetCutoff.continuous.comp (by fun_prop)
    unfold preparedLabel
    fun_prop
  have hQf : IsContDiffAlongFibres 2
      (fun q : ℝ × Q' => preparedFun f (a + 9 * ρ) ρ (stageFun σ τ) (q.1, q.2.1)) univ :=
    (hf₁.pullback continuous_subtype_val).contDiffAlongFibres 2
  obtain ⟨ε, hε, δ, hδ, M, T, L, hsweep⟩ := exists_isValidAt_swept (a := a + 8 * ρ) (b := b)
    (p := a + 9 * ρ) (r := ρ) (c := fun z : Q' => c z.1) hQf
    (U := fun q : ℝ × Q' => preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ) (q.1, q.2.1))
    (he₁.comp (by fun_prop)) (by linarith) hρ (hcs.continuous.comp continuous_subtype_val)
    (fun z => ⟨(hcI z.1).1, (hcI z.1).2.trans (by linarith)⟩)
    (fun z s hs => preparedFun_pos hρ (hband z.1 z.2.1).1 (hτ z.1 z.2.1) z.2.2
      ⟨hs.1, by linarith [hs.2]⟩)
    fun z s hs => by
      by_cases hσ : σ z.1 = 1
      · have hcb : b - ρ ≤ s := (hc₁ z.1 hσ).symm.trans_le hs.1
        refine isValidAt_of_ne_zero ?_
        have : 4 * ρ ≤ |s - (a + 9 * ρ)| := le_trans (by linarith) (le_abs_self _)
        simp only [preparedFun, humpPath_band_eq_neg_one hρ this, neg_neg, one_mul]
        exact (hband z.1 z.2.1).2 s ⟨hcb, hs.2⟩
      · show IsValidAt (fun u => preparedFun f (a + 9 * ρ) ρ (stageFun σ τ) (u, z.1))
          (fun u => preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ) (u, z.1)) s
        refine isValidAt_preparedFun (f := f) (e := e) (σ := σ) (τ := τ) (z := z.1) hρ
          (contDiff_iff_contDiffAt.2 fun u => (hf.contDiffAlongFibres 2).1 (u, z.1) trivial)
          (hband z.1 z.2.1).1 (hτ z.1 z.2.1) (hval z.1 z.2.1 hσ s ⟨?_, hs.2⟩)
        linarith [(hcI z.1).1, hs.1]
  obtain ⟨w, hws, hw, -⟩ := (show Continuous fun z =>
      preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ) (c z, z) - 2 * ε from
    (he₁.comp (hcs.continuous.prodMk continuous_id)).sub continuous_const).exists_contDiff_approx
      (⊤ : ℕ∞) (ε := fun _ => ε) continuous_const fun _ => hε
  exact ⟨δ, M, T, L, w, hδ, hws, fun z hz hσ s hs => hsweep (fun z => w z.1)
    (fun z => le_of_eq_of_le (Real.dist_eq ..).symm (hw z.1).le) ⟨z, hz, hσ⟩ s hs⟩

omit [FiniteDimensional ℝ P] in
/-- The position of the sweep: at the right end where `σ` is one, at the left one where it is at
most `2 / 3`. -/
theorem exists_sweep_position {σ : ℝ × P → ℝ} (hσs : ContDiff ℝ ∞ σ) {l r : ℝ} (hlr : l ≤ r) :
    ∃ c : ℝ × P → ℝ, ContDiff ℝ ∞ c ∧ (∀ z, c z ∈ Icc l r) ∧ (∀ z, σ z = 1 → c z = r) ∧
      ∀ z, σ z ≤ 2 / 3 → c z = l := by
  refine ⟨fun z => l + smoothTransition (3 * σ z - 2) * (r - l),
    contDiff_const.add ((smoothTransition.contDiff.comp
      ((contDiff_const.mul hσs).sub contDiff_const)).mul contDiff_const), fun z => ?_,
    fun z h => ?_,
    fun z h => by simp [smoothTransition.zero_of_nonpos (show 3 * σ z - 2 ≤ 0 by linarith)]⟩
  · have h₀ := smoothTransition.nonneg (3 * σ z - 2)
    have h₁ := smoothTransition.le_one (3 * σ z - 2)
    constructor <;> nlinarith
  · simp only [h]
    rw [show (3 : ℝ) * 1 - 2 = 1 by norm_num, smoothTransition.one]
    ring

omit [FiniteDimensional ℝ P] in
/-- The prepared and swept family is smooth along the fibres: it is an expression in the old one
and smooth functions. -/
theorem isSmoothAlongFibres_sweptFun {F : (ℝ × ℝ) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    {θ c w : ℝ × P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcs : ContDiff ℝ ∞ c) (hws : ContDiff ℝ ∞ w)
    (m ρ δ M T : ℝ) :
    IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P =>
      sweptFun (preparedFun (fun q : ℝ × ℝ × P => F ((q.1, q.2.1), q.2.2)) m ρ θ) m ρ δ M T c w
        (q.1.1, q.1.2, q.2)) univ := by
  have hH : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × P =>
      -humpPath (θ (v.1.2, v.2)) ((v.1.1 - m) / ρ) :=
    (contDiff_humpPath.comp ((hθ.comp (by fun_prop : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × P =>
      (v.1.2, v.2))).prodMk (by fun_prop : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × P =>
        (v.1.1 - m) / ρ))).neg
  have hS : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × P => sweepCutoff m ρ v.1.1 *
      sweepTerm δ M T (sweepCutoff (m + ρ + δ) δ (c (v.1.2, v.2)) * w (v.1.2, v.2))
        (c (v.1.2, v.2) - v.1.1) := by
    unfold sweepCutoff sweepTerm
    have hsT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    have hr : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
    fun_prop
  exact IsSmoothAlongFibres.comp_contDiff
    (f := fun q : (ℝ × ℝ) × P =>
      (-humpPath (θ (q.1.2, q.2)) ((q.1.1 - m) / ρ), F q,
        sweepCutoff m ρ q.1.1 * sweepTerm δ M T
          (sweepCutoff (m + ρ + δ) δ (c (q.1.2, q.2)) * w (q.1.2, q.2))
            (c (q.1.2, q.2) - q.1.1)))
    (g := fun v : ℝ × ℝ × ℝ => v.1 * v.2.1 + v.2.2) (by fun_prop)
    ((IsSmoothAlongFibres.of_contDiff_param hH continuous_id univ).prodMk
      (hF.prodMk (IsSmoothAlongFibres.of_contDiff_param hS continuous_id univ))) isOpen_univ

/-- **The one-variable lemma.** A family of labelled functions on `[a, b]` over a compact set `Q`
of parameters, non-zero at both ends and valid over the closed set `A`, can be changed, away from
`A` and from the two ends, into one valid on all of `[a, b]` over `Q`; the family stays smooth in
the variable and the first parameter jointly, continuously in the others. -/
theorem exists_isValidAt_family {F g : (ℝ × ℝ) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hg : Continuous g) {a b : ℝ} (hab : a < b) {Q A : Set (ℝ × P)} (hQ : IsCompact Q)
    (hA : IsClosed A) (hends : ∀ z ∈ Q, F ((a, z.1), z.2) ≠ 0 ∧ F ((b, z.1), z.2) ≠ 0)
    (hvalid : ∀ z ∈ A ∩ Q, ∀ s ∈ Icc a b,
      IsValidAt (fun u => F ((u, z.1), z.2)) (fun u => g ((u, z.1), z.2)) s) :
    ∃ F' g' : (ℝ × ℝ) × P → ℝ, IsSmoothAlongFibres F' univ ∧ Continuous g' ∧
      (∃ ε > 0, ∀ (s : ℝ) (z : ℝ × P), s ≤ a + ε ∨ b - ε ≤ s ∨ z ∈ A →
        F' ((s, z.1), z.2) = F ((s, z.1), z.2) ∧ g' ((s, z.1), z.2) = g ((s, z.1), z.2)) ∧
      ∀ z ∈ Q, ∀ s ∈ Icc a b,
        IsValidAt (fun u => F' ((u, z.1), z.2)) (fun u => g' ((u, z.1), z.2)) s := by
  let f : ℝ × ℝ × P → ℝ := fun q => F ((q.1, q.2.1), q.2.2)
  let e : ℝ × ℝ × P → ℝ := fun q => g ((q.1, q.2.1), q.2.2)
  have hf : IsSmoothAlongFibres f univ := hF.lines
  have hfc : Continuous f := continuousOn_univ.1 hf.continuousOn
  have he : Continuous e := hg.comp (by fun_prop)
  obtain ⟨ρ, hρ, hρab, hband⟩ := exists_band hfc hab hQ hends
  -- the cut-offs in the parameters
  let V : Set (ℝ × ℝ × P) := {q | IsValidAt (fun u => f (u, q.2)) (fun u => e (u, q.2)) q.1}
  have hV : IsOpen V := isOpen_setOf_isValidAt (hf.contDiffAlongFibres 2) he
  let K : Set (ℝ × P) := Prod.snd '' ((Icc a b ×ˢ Q) \ V)
  have hK : IsCompact K := ((isCompact_Icc.prod hQ).diff hV).image continuous_snd
  obtain ⟨σ, hσs, hσA, hσK, -⟩ := exists_smooth_separating hA hK.isClosed
    (disjoint_left.2 fun z hzA ⟨q, ⟨⟨hs, hzQ⟩, hq⟩, hqz⟩ => hq (by
      subst hqz
      exact hvalid q.2 ⟨hzA, hzQ⟩ q.1 hs))
  have hval : ∀ z ∈ Q, σ z ≠ 1 → ∀ s ∈ Icc a b,
      IsValidAt (fun u => f (u, z)) (fun u => e (u, z)) s := fun z hz hσ s hs =>
    by_contra fun h => hσ (hσK ⟨(s, z), ⟨⟨hs, hz⟩, h⟩, rfl⟩)
  obtain ⟨τ, hτs, hτp, hτn, hτI⟩ := exists_smooth_separating
    (s := Q ∩ {z | 0 ≤ f (a, z)}) (t := Q ∩ {z | f (a, z) ≤ 0})
    (hQ.inter_right (isClosed_le continuous_const (by fun_prop))).isClosed
    (hQ.inter_right (isClosed_le (by fun_prop) continuous_const)).isClosed
    (disjoint_left.2 fun z hz hz' => (hends z hz.1).1 (le_antisymm hz'.2 hz.2))
  have hτ : ∀ z ∈ Q, (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1) := fun z hz =>
    (hends z hz).1.lt_or_gt.symm.imp (fun h => ⟨h, hτp ⟨hz, h.le⟩⟩)
      fun h => ⟨h, hτn ⟨hz, h.le⟩⟩
  -- the position of the sweep
  obtain ⟨c, hcs, hcI, hc₁, hc₀⟩ := exists_sweep_position hσs
    (show a + 9 * ρ ≤ b - ρ by linarith)
  obtain ⟨δ, M, T, L, w, hδ, hws, hsweep⟩ :=
    exists_isValidAt_prepared_swept hf he hσs hτs hρ hρab hQ hband hτ hval hcs hcI hc₁
  have heq : ∀ z u, u ≤ a + 9 * ρ ∨ c z ≤ u →
      sweptFun (preparedFun f (a + 9 * ρ) ρ (stageFun σ τ)) (a + 9 * ρ) ρ δ M T c w (u, z) =
          preparedFun f (a + 9 * ρ) ρ (stageFun σ τ) (u, z) ∧
        sweptLabel (preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ)) (a + 9 * ρ) ρ δ L c (u, z) =
          preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ) (u, z) :=
    fun z u hu => swept_eq_self hρ hδ hu
  have hθ : ContDiff ℝ ∞ (stageFun σ τ) := hτs.mul ((contDiff_const.mul hσs).sub contDiff_const)
  have hκ : Continuous (bandCutoff (a + 9 * ρ) ρ) :=
    contDiff_gadgetCutoff.continuous.comp (by fun_prop)
  have ht : Continuous (stageLabel σ τ) :=
    hτs.continuous.mul (smoothTransition.continuous.comp (continuous_const.mul hσs.continuous))
  refine ⟨fun q => sweptFun (preparedFun f (a + 9 * ρ) ρ (stageFun σ τ)) (a + 9 * ρ) ρ δ M T c w
      (q.1.1, q.1.2, q.2),
    fun q => sweptLabel (preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ)) (a + 9 * ρ) ρ δ L c
      (q.1.1, q.1.2, q.2),
    ?_, (continuous_sweptLabel (by unfold preparedLabel; fun_prop) hcs.continuous).comp
      (by fun_prop), ⟨ρ, hρ, fun s z h => ?_⟩, fun z hz s hs => ?_⟩
  · exact isSmoothAlongFibres_sweptFun hF hθ hcs hws _ ρ δ M T
  · obtain ⟨e₁, e₂⟩ := heq z s (by
      rcases h with h | h | h
      · exact .inl (by linarith)
      · exact .inr ((hcI z).2.trans h)
      · exact (le_total s (a + 9 * ρ)).imp id ((hc₀ z (by rw [hσA h]; norm_num)).trans_le ·))
    obtain ⟨e₃, e₄⟩ := prepared_eq_self (f := f) (e := e) (σ := σ) (m := a + 9 * ρ) (s := s) hρ
      (hτI z).1 (by
      rcases h with h | h | h
      · exact .inl (le_trans (by linarith) (neg_le_abs _))
      · exact .inl (le_trans (by linarith) (le_abs_self _))
      · exact .inr (hσA h))
    exact ⟨e₁.trans e₃, e₂.trans e₄⟩
  show IsValidAt (fun u => sweptFun (preparedFun f (a + 9 * ρ) ρ (stageFun σ τ)) (a + 9 * ρ) ρ δ
    M T c w (u, z)) (fun u => sweptLabel (preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ))
      (a + 9 * ρ) ρ δ L c (u, z)) s
  have hprep : IsValidAt (fun u => f (u, z)) (fun u => e (u, z)) s →
      IsValidAt (fun u => preparedFun f (a + 9 * ρ) ρ (stageFun σ τ) (u, z))
        (fun u => preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ) (u, z)) s :=
    isValidAt_preparedFun hρ
      (contDiff_iff_contDiffAt.2 fun u => (hf.contDiffAlongFibres 2).1 (u, z) trivial)
      (hband z hz).1 (hτ z hz)
  rcases le_or_gt (2 / 3) (σ z) with hσ | hσ
  · rcases le_or_gt (a + 8 * ρ) s with hsm | hsm
    · exact hsweep z hz hσ s ⟨hsm, hs.2⟩
    · refine (hprep (isValidAt_of_ne_zero (right_ne_zero_of_mul
        ((hband z hz).1 s ⟨hs.1, by linarith⟩).ne'))).congr ?_ (heq z s (.inl (by linarith))).2
      exact (gt_mem_nhds (show s < a + 9 * ρ by linarith)).mono fun u hu =>
        (heq z u (.inl hu.le)).1
  · have hall : ∀ u, u ≤ a + 9 * ρ ∨ c z ≤ u := fun u =>
      (le_total u (a + 9 * ρ)).imp id ((hc₀ z hσ.le).trans_le ·)
    exact (hprep (hval z hz (by linarith) s hs)).congr
      (.of_eq (funext fun u => (heq z u (hall u)).1)) (heq z s (hall s)).2

end CobordismLow.DimensionTwo
