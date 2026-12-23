/-
The border of an insertion frames the operator after the insertion.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramingIndex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Framings after an insertion

A field `M` that carries one operator to another and is invertible off `n` interior points, with
coordinates on its cokernels there, carries a framing of the one to one of the other when the
index grows by `2 n`: the equations are those of the framing read through `M`, with the `2 n` real
coordinates.  The range of the extended operator is closed and contains what `M` carries, which is
dense, and every value of the coordinates; and its index is `0`.  An insertion of zeros is such a
field for the normal forms.

## Main definitions

* `FloerAnalysis.Orientation.IsZeroMap`: a field that carries one operator to another.

## Main results

* `FloerAnalysis.Orientation.IsZeroMap.isFraming_sphereSumBorder`: the framing after such a
  field.
* `FloerAnalysis.Orientation.IsInsertion.isFraming_sphereSumBorder`: the framing after an
  insertion.
-/

open Set Filter Topology MeasureTheory HeegaardFloer SingularInstanton
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A surjection of index zero is a bijection. -/
theorem bijective_of_index_eq_zero {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : W →L[ℝ] E} (hL : L.IsFredholm)
    (hs : Function.Surjective L) (hi : L.toLinearMap.index = 0) : Function.Bijective L := by
  have : FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := hL.finite_ker
  have h : (L.toLinearMap).index = Module.finrank ℝ (LinearMap.ker L.toLinearMap) :=
    LinearMap.index_of_surjective hs
  refine ⟨?_, hs⟩
  have h0 : LinearMap.ker L.toLinearMap = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 h0

/-- A smooth cut-off that vanishes near finitely many points and is one off a set on which a
constant is small in `L⁴`. -/
theorem exists_cutoff {P : Set (ℝ × ℝ)} (hP : P.Finite) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∈ P, ∀ᶠ y in 𝓝 x, φ y = 0) ∧
      (∀ y, |1 - φ y| ≤ 1) ∧ ∃ K, IsClosed K ∧ (∀ y ∉ K, φ y = 1) ∧
        eLpNorm (K.indicator fun _ => C) 4 stripVolume ≤ ENNReal.ofReal ε := by
  have hp : (0 : ℝ) < 1 / (4 : ℝ≥0∞).toReal := by simp
  have hμ : Tendsto (fun r => ‖C‖ₑ *
      (stripVolume (Metric.cthickening r P)) ^ (1 / (4 : ℝ≥0∞).toReal)) (𝓝 0) (𝓝 0) := by
    have h := tendsto_measure_cthickening_of_isCompact (μ := stripVolume) hP.isCompact
    rw [hP.measure_zero stripVolume] at h
    have h' := ENNReal.Tendsto.const_mul ((h.ennrpow_const (1 / (4 : ℝ≥0∞).toReal)))
      (a := ‖C‖ₑ) (Or.inr enorm_ne_top)
    rwa [ENNReal.zero_rpow_of_pos hp, mul_zero] at h'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hμ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
  have hr : 0 < δ / 2 := half_pos hδ
  let χ : (x : ℝ × ℝ) → ContDiffBump x := fun x => ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  refine ⟨fun y => ∏ x ∈ hP.toFinset, (1 - χ x y),
    contDiff_prod fun x _ => contDiff_const.sub (χ x).contDiff, fun x hx => ?_, fun y => ?_,
    Metric.cthickening (δ / 2) P, Metric.isClosed_cthickening, fun y hy => ?_, ?_⟩
  · filter_upwards [(χ x).eventuallyEq_one] with y hy
    exact Finset.prod_eq_zero (hP.mem_toFinset.2 hx) (by simp [hy])
  · have h0 : 0 ≤ ∏ x ∈ hP.toFinset, (1 - χ x y) :=
      Finset.prod_nonneg fun x _ => sub_nonneg.2 (χ x).le_one
    have h1 : ∏ x ∈ hP.toFinset, (1 - χ x y) ≤ 1 := Finset.prod_le_one
      (fun x _ => sub_nonneg.2 (χ x).le_one) (fun x _ => sub_le_self _ (χ x).nonneg)
    rw [abs_le]
    constructor <;> linarith
  · refine Finset.prod_eq_one fun x hx => ?_
    rw [(χ x).zero_of_le_dist, sub_zero]
    exact le_of_not_gt fun h => hy
      (Metric.mem_cthickening_of_dist_le y x _ P (hP.mem_toFinset.1 hx) h.le)
  · refine (eLpNorm_indicator_const_le C 4).trans (hball (y := δ / 2) ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact half_lt_self hδ

/-- The distance to the class of a right-hand side, from an almost everywhere bound. -/
theorem dist_tgt_le (F : StripE d) (f : targetSubmodule d) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm (fun y => F y - (f : ℝ × ℝ → Fin d → ℂ) y) 4 stripVolume ≤ ENNReal.ofReal ε) :
    dist F ((realisation d).tgt f) ≤ ε := by
  change dist F (targetEmb four_ne_top f) ≤ ε
  rw [Lp.dist_def]
  refine ENNReal.toReal_le_of_le_ofReal hε ((eLpNorm_congr_ae ?_).trans_le h)
  filter_upwards [targetEmb_ae_eq (p := 4) four_ne_top f] with y hy
  rw [Pi.sub_apply, hy]

/-- A decaying section that vanishes near finitely many points and beyond a time is as near as
wanted to any right-hand side. -/
theorem exists_target_vanishing_near {P : Set (ℝ × ℝ)} (hP : P.Finite) (F : StripE d) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : targetSubmodule d,
      (∀ x ∈ P, ∀ᶠ y in 𝓝 x, (f : ℝ × ℝ → Fin d → ℂ) y = 0) ∧
      (∃ R, ∀ y : ℝ × ℝ, R ≤ |y.2| → (f : ℝ × ℝ → Fin d → ℂ) y = 0) ∧
      dist F ((realisation d).tgt f) < ε := by
  obtain ⟨g, hgc, hg, hd⟩ := (Lp.memLp F).exist_eLpNorm_sub_le four_ne_top Fact.out
    (show 0 < ε / 3 by positivity)
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨φ, hφ, hφ0, hφb, K, hK, hfar, hKμ⟩ := exists_cutoff hP C (half_pos hε)
  set g' : ℝ × ℝ → Fin d → ℂ := fun y => φ y • g y
  have hg'c : HasCompactSupport g' :=
    hgc.mono fun y hy h0 => hy (by simp [g', h0])
  let f : targetSubmodule d :=
    ⟨indicator strip g', indicator_mem_stripTargets hg'c (hφ.smul hg)⟩
  refine ⟨f, fun x hx => ?_, ?_, ?_⟩
  · filter_upwards [hφ0 x hx] with y hy
    show indicator strip g' y = 0
    exact indicator_apply_eq_zero.2 fun _ => by simp [g', hy]
  · obtain ⟨R, hR⟩ := hg'c.isCompact.isBounded.subset_ball 0
    refine ⟨R, fun y hy => show indicator strip g' y = 0 from indicator_apply_eq_zero.2 fun _ => ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := mem_ball_zero_iff.1 (hR h)
    have h2 : |y.2| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.trans_le (norm_snd_le y)
    linarith
  · refine lt_of_le_of_lt (dist_tgt_le F f (ε := ε / 3 + ε / 2) (by positivity) ?_) (by linarith)
    rw [eLpNorm_congr_ae (g := (⇑F - g) + (g - g')) ?_]
    · refine (eLpNorm_add_le ((Lp.aestronglyMeasurable F).sub hg.continuous.aestronglyMeasurable)
        (hg.continuous.aestronglyMeasurable.sub (hφ.smul hg).continuous.aestronglyMeasurable)
          Fact.out).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add hd (le_trans (eLpNorm_mono (g := K.indicator fun _ => C) fun y => ?_) hKμ)
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy, Real.norm_of_nonneg hC0, Pi.sub_apply]
        refine le_of_eq_of_le (congrArg norm (show g y - φ y • g y = (1 - φ y) • g y by
          simp [sub_smul])) ?_
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hφb y)).trans (hC y)
      · simp [hfar y hy, indicator_of_notMem hy]
    · filter_upwards [CR.ae_mem_strip] with y hys
      rw [show (f : ℝ × ℝ → Fin d → ℂ) y = g' y from indicator_of_mem hys g']
      simp

/-- The field `M` carries `D` to `D'` on decaying sections and is invertible off the distinct
interior points `p k`, where `v k` are coordinates on its cokernels. -/
structure IsZeroMap {n : ℕ} (D D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M strip
  mapsTo_targets : ∀ f ∈ stripTargets d, fieldMul M f ∈ stripTargets d
  mapsTo_sections : ∀ u ∈ stripSections d, fieldMul M u ∈ stripSections d
  injective : Function.Injective p
  interior : ∀ k, p k ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  bijective : ∀ q ∈ strip, q ∉ range p → Function.Bijective (M q)
  surjective : ∀ k, Function.Surjective (v k)
  eq_zero_iff : ∀ k w, v k w = 0 ↔ w ∈ range (M (p k))
  operator_comp : ∀ ξ ∈ stripSections d, D' (fieldMul M ξ) = fieldMul M (D ξ)

namespace IsZeroMap

variable {n : ℕ} {D D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The field is invertible off its zeros. -/
theorem isUnit (h : IsZeroMap D D' M p v) {q : ℝ × ℝ} (hq : q ∈ strip) (hp : q ∉ range p) :
    IsUnit (M q) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq hp)

/-- A right-hand side that vanishes near the zeros and beyond a time comes through the
field. -/
theorem exists_fieldMul_eq (h : IsZeroMap D D' M p v) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) (hnear : ∀ k, ∀ᶠ y in 𝓝 (p k), f y = 0)
    (hfar : ∃ R, ∀ y : ℝ × ℝ, R ≤ |y.2| → f y = 0) :
    ∃ g ∈ stripTargets d, fieldMul M g = f := by
  set g : ℝ × ℝ → Fin d → ℂ := indicator strip fun q => Ring.inverse (M q) (f q)
  have hg0 : ∀ q, f q = 0 → g q = 0 := fun q hq => by
    by_cases hqs : q ∈ strip <;> simp [g, hqs, hq]
  refine ⟨g, mem_stripTargets_of_ends (fun q hq => indicator_of_notMem hq _) (fun q hq => ?_)
    (fun σ => ?_), funext fun q => ?_⟩
  · by_cases hp : q ∈ range p
    · obtain ⟨k, rfl⟩ := hp
      refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq
        (((hnear k).mono fun y hy => hg0 y hy).filter_mono nhdsWithin_le_nhds)
        (hg0 _ (hnear k).self_of_nhds)
    · obtain ⟨u, hu⟩ := h.isUnit hq hp
      have hi : ContDiffWithinAt ℝ ∞ (fun x => Ring.inverse (M x)) strip q :=
        (hu ▸ u.contDiffAt_ringInverse).comp_contDiffWithinAt q (h.contDiffOn q hq)
      exact (hi.clm_apply (hf.2.1 q hq)).congr (fun x hx => indicator_of_mem hx _)
        (indicator_of_mem hq _)
  · obtain ⟨R, hR⟩ := hfar
    refine ((EndLimit.const (0 : Fin d → ℂ) σ).congr (T₀ := R) fun q _ hqR => hg0 q (hR q
      (hqR.trans ?_))).convergesAtEnd
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  · rw [fieldMul_apply]
    by_cases hq : q ∈ strip
    · by_cases hp : q ∈ range p
      · obtain ⟨k, rfl⟩ := hp
        rw [hg0 _ (hnear k).self_of_nhds, map_zero, (hnear k).self_of_nhds]
      · rw [show g q = _ from indicator_of_mem hq _]
        exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit hq hp)) (f q)
    · rw [hg0 q (hf.1 q hq), map_zero, hf.1 q hq]

set_option maxHeartbeats 1600000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Framings go to framings** when the index grows by twice the number of points. -/
theorem isFraming_sphereSumBorder (h : IsZeroMap D D' M p v) {L L' : StripW d →L[ℝ] StripE d}
    (hR : (realisation d).Realises D L) (hL : L.IsFredholm)
    (hR' : (realisation d).Realises D' L') (hL' : L'.IsFredholm)
    (hidx : L'.toLinearMap.index = L.toLinearMap.index + 2 * n) {f : StripBorder d}
    (hf : f.IsFraming D (stripSections d) (stripTargets d) (stripForms d))
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hQ : ∀ i, (fun u => Q u i) ∈ stripForms d)
    (hQM : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) :
    (StripRep.sphereSumBorder f M Q p v).IsFraming D' (stripSections d) (stripTargets d)
      (stripForms d) := by
  obtain ⟨m₀, n₀, ψ, Qf, Mf⟩ := f
  set R := realisation d
  have hps : ∀ k, p k ∈ strip := fun k => ⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩
  set c : StripBorder d :=
    Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 with hc
  set g : StripBorder d :=
    StripRep.sphereSumBorder (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d) M Q p v with hg
  -- the data of the border
  have hgψ : ∀ j : Fin m₀, g.ψ (Fin.castAdd (0 * 2) j) = fieldMul M (ψ j) := fun j => by
    exact Fin.append_left (fun j => fieldMul M (ψ j)) c.ψ j
  have hgQl : ∀ (u : ℝ × ℝ → Fin d → ℂ) (i : Fin n₀),
      g.Q u (Fin.castAdd (n * 2) i) = Q u i := fun u i => by
    exact Fin.append_left (Q u) (c.Q u) i
  have hgQr : ∀ (u : ℝ × ℝ → Fin d → ℂ) (i : Fin (n * 2)), g.Q u (Fin.natAdd n₀ i) =
      if (i.modNat : ℕ) = 0 then (v i.divNat (u (p i.divNat))).re
      else (v i.divNat (u (p i.divNat))).im := fun u i => by
    exact Fin.append_right (Q u) (c.Q u) i
  have hgMl : ∀ (i : Fin n₀) (j : Fin m₀),
      g.M (Fin.castAdd (n * 2) i) (Fin.castAdd (0 * 2) j) = Mf i j := fun i j => by
    show Fin.addCases (motive := fun _ => ℝ)
      (fun i₁ : Fin n₀ => Fin.addCases (motive := fun _ => ℝ) (Mf i₁)
        (0 : Fin (0 * 2) → ℝ) (Fin.castAdd (0 * 2) j))
      (fun i₂ : Fin (n * 2) => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m₀ → ℝ) (c.M i₂)
        (Fin.castAdd (0 * 2) j)) (Fin.castAdd (n * 2) i) = _
    rw [Fin.addCases_left, Fin.addCases_left]
  have hgMr : ∀ (i : Fin (n * 2)) (j : Fin m₀),
      g.M (Fin.natAdd n₀ i) (Fin.castAdd (0 * 2) j) = 0 := fun i j => by
    show Fin.addCases (motive := fun _ => ℝ)
      (fun i₁ : Fin n₀ => Fin.addCases (motive := fun _ => ℝ) (Mf i₁)
        (0 : Fin (0 * 2) → ℝ) (Fin.castAdd (0 * 2) j))
      (fun i₂ : Fin (n * 2) => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m₀ → ℝ) (c.M i₂)
        (Fin.castAdd (0 * 2) j)) (Fin.natAdd n₀ i) = _
    rw [Fin.addCases_right]
    exact Fin.addCases_left j
  have hempty : IsEmpty (Fin (0 * 2)) := ⟨fun j => absurd j.2 (by simp)⟩
  have hψ : ∀ j, g.ψ j ∈ targetSubmodule d := by
    intro (j : Fin (m₀ + 0 * 2))
    induction j using Fin.addCases with
    | left j =>
      rw [hgψ]
      exact h.mapsTo_targets _ (hf.1 j)
    | right j => exact hempty.elim j
  have hQg : ∀ i, (fun u => g.Q u i) ∈ stripForms d := by
    intro (i : Fin (n₀ + n * 2))
    induction i using Fin.addCases with
    | left i =>
      simp only [hgQl]
      exact hQ i
    | right i =>
      simp only [hgQr]
      by_cases hi : (i.modNat : ℕ) = 0
      · simp only [if_pos hi]
        exact ⟨p i.divNat, Complex.reCLM.comp ((v i.divNat)), hps _, rfl⟩
      · simp only [if_neg hi]
        exact ⟨p i.divNat, Complex.imCLM.comp ((v i.divNat)), hps _, rfl⟩
  choose ℓ hℓ using fun i => R.exists_form _ (hQg i)
  obtain ⟨ℓf, hℓf⟩ := R.exists_borderForms hf.2.1
  have hbij := (R.isFraming_iff hR hL (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d) hf.1 hf.2.1 ℓf
    hℓf).1 hf
  refine (R.isFraming_iff hR' hL' g hψ hQg ℓ hℓ).2 ?_
  set e : Fin g.m → StripE d := fun j => R.tgt ⟨g.ψ j, hψ j⟩
  set B := bordered L' e ℓ g.M
  have hB : B.IsFredholm := isFredholm_bordered hL' e ℓ g.M
  -- what the bordered extension does to good unknowns
  have hval : ∀ (u : sectionSubmodule d) (x : Fin (m₀ + 0 * 2) → ℝ),
      B (R.emb u, x) = (R.tgt (⟨D' u, hR'.mapsTo u⟩ + ∑ j, x j • ⟨g.ψ j, hψ j⟩),
        g.Q u + g.M.mulVec x) := fun u x => by
    simp only [B, bordered_apply, map_add, map_sum, map_smul]
    refine Prod.ext (congrArg (· + _) (hR'.comm u)) (funext fun i => ?_)
    exact congrArg (· + _) (hℓ i u).symm
  have hclosed : IsClosed (range B) := by
    simpa [LinearMap.coe_range] using hB.isClosed_range
  have hMz : ∀ (x : Fin (m₀ + 0 * 2) → ℝ) (i : Fin n₀),
      g.M.mulVec x (Fin.castAdd (n * 2) i) =
        Mf.mulVec (fun j => x (Fin.castAdd (0 * 2) j)) i := fun x i => by
    refine (Fin.sum_univ_add _).trans ?_
    simp only [hgMl, Fintype.sum_empty, add_zero]
    rfl
  have hMz' : ∀ (x : Fin (m₀ + 0 * 2) → ℝ) (i : Fin (n * 2)),
      g.M.mulVec x (Fin.natAdd n₀ i) = 0 := fun x i => by
    refine (Fin.sum_univ_add _).trans ?_
    simp only [hgMr, Fintype.sum_empty, add_zero, zero_mul, Finset.sum_const_zero]
  -- every value of the first component, and of the equations of the framing, with no new values
  have hrange : ∀ (F : StripE d) (y : Fin n₀ → ℝ),
      (F, Fin.append y 0) ∈ range B := by
    intro F y
    refine hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨f', hnear, hfar, hd⟩ := exists_target_vanishing_near (finite_range p) F hε
    obtain ⟨w, hw, hwe⟩ := h.exists_fieldMul_eq f'.2 (fun k => hnear _ ⟨k, rfl⟩) hfar
    obtain ⟨⟨u, x⟩, ⟨hu, hux⟩, -⟩ := hf.2.2.2.2 w hw y
    obtain ⟨hux1, hux2⟩ := Prod.mk.inj hux
    set u' : sectionSubmodule d := ⟨fieldMul M u, h.mapsTo_sections _ hu⟩
    set x' : Fin (m₀ + 0 * 2) → ℝ := Fin.append x 0
    refine ⟨(R.tgt f', Fin.append y 0), ⟨(R.emb u', x'), ?_⟩, ?_⟩
    swap
    · exact (Prod.dist_eq (x := (F, Fin.append y 0))).trans_lt (max_lt hd (by simpa using hε))
    have hx' : ∀ j, x' (Fin.castAdd (0 * 2) j) = x j := fun j => Fin.append_left _ _ _
    rw [hval]
    refine Prod.ext (congrArg R.tgt (Subtype.ext ?_)) (funext fun i => ?_)
    · rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
      show D' (fieldMul M u) + _ = (f' : ℝ × ℝ → Fin d → ℂ)
      rw [h.operator_comp u hu, ← hwe, ← hux1,
        map_add, map_sum]
      congr 1
      refine (Fin.sum_univ_add _).trans ?_
      simp only [Fintype.sum_empty, add_zero, Submodule.coe_smul, hgψ, hx', map_smul]
      rfl
    · change Fin (n₀ + n * 2) at i
      show g.Q (fieldMul M u) i + g.M.mulVec x' i = Fin.append y 0 i
      induction i using Fin.addCases with
      | left i =>
        rw [hgQl, hMz, Fin.append_left, show Q (fieldMul M u) = Qf u from hQM u hu,
          show (fun j => x' (Fin.castAdd (0 * 2) j)) = x from funext hx']
        exact congrFun hux2 i
      | right i =>
        have h0 : v i.divNat (fieldMul M u (p i.divNat)) = 0 :=
          (h.eq_zero_iff _ _).2 ⟨_, rfl⟩
        rw [hgQr, hMz', Fin.append_right, add_zero, h0]
        simp only [Complex.zero_re, Complex.zero_im, ite_self, Pi.zero_apply]
  -- every value of the new equations
  have hsurj : Function.Surjective B := by
    rintro ⟨F, y⟩
    have hz : ∀ k, ∃ w, v k w =
        ⟨y (Fin.natAdd n₀ (finProdFinEquiv (k, (0 : Fin 2)))),
          y (Fin.natAdd n₀ (finProdFinEquiv (k, (1 : Fin 2))))⟩ := fun k => h.surjective k _
    choose w hw using hz
    have hsep : ∀ k, {x : ℝ × ℝ | ∀ l, l ≠ k → x ≠ p l} ∈ 𝓝 (p k) := fun k => by
      have hc : IsClosed ((range p) \ {p k}) := ((finite_range p).sdiff).isClosed
      refine mem_of_superset (hc.isOpen_compl.mem_nhds fun hx => hx.2 rfl)
        fun x hx l hl hxl => hx ⟨⟨l, hxl.symm⟩, fun hxk => hl (h.injective ?_)⟩
      exact hxl.symm.trans hxk
    choose ξ hξ hξ1 hξ0 using fun k => exists_bumpSection (h.interior k) (hsep k) (w k)
    set u : sectionSubmodule d := ∑ k, ⟨ξ k, hξ k⟩
    have hu : ∀ k, (u : ℝ × ℝ → Fin d → ℂ) (p k) = w k := fun k => by
      simp only [u, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single k (fun l _ hl => hξ0 l (p k) fun hx => hx k (Ne.symm hl) rfl)
        (fun hk => absurd (Finset.mem_univ k) hk), (hξ1 k).self_of_nhds]
    set z := B (R.emb u, 0)
    obtain ⟨x, hx⟩ := hrange (F - z.1) (fun i => y (Fin.castAdd _ i) - z.2 (Fin.castAdd _ i))
    refine ⟨(R.emb u, 0) + x, ?_⟩
    rw [map_add, hx]
    refine Prod.ext (add_sub_cancel z.1 F) (funext fun i => ?_)
    change Fin (n₀ + n * 2) at i
    show z.2 i + Fin.append (fun i => y (Fin.castAdd _ i) - z.2 (Fin.castAdd _ i)) 0 i = y i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, add_sub_cancel]
    | right i =>
      have hz2 : z.2 (Fin.natAdd n₀ i) = g.Q u (Fin.natAdd n₀ i) :=
        (congrFun (congrArg Prod.snd (hval u 0)) _).trans
          ((congrArg (g.Q u (Fin.natAdd n₀ i) + ·) (hMz' 0 i)).trans (add_zero _))
      rw [Fin.append_right, Pi.zero_apply, add_zero, hz2, hgQr, hu, hw]
      obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
      have e1 : (finProdFinEquiv (k, j)).divNat = k ∧ (finProdFinEquiv (k, j)).modNat = j := by
        rw [← Prod.mk.injEq]
        exact finProdFinEquiv.symm_apply_apply (k, j)
      rw [e1.1, e1.2]
      fin_cases j <;> simp
  refine bijective_of_index_eq_zero hB hsurj ?_
  have h1 := index_bordered hL (fun j => R.tgt ⟨ψ j, hf.1 j⟩) ℓf Mf
  rw [show (bordered L (fun j => R.tgt ⟨ψ j, hf.1 j⟩) ℓf Mf).toLinearMap.index = 0
    from LinearEquiv.index_eq_zero (e := LinearEquiv.ofBijective _ hbij)] at h1
  rw [index_bordered hL' e ℓ g.M, hidx]
  show L.toLinearMap.index + 2 * (n : ℤ) + ((m₀ + 0 * 2 : ℕ) : ℤ) -
    ((n₀ + n * 2 : ℕ) : ℤ) = 0
  push_cast
  linarith

end IsZeroMap

namespace IsInsertion

variable {n : ℕ} {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- An insertion carries the one normal form to the other. -/
theorem isZeroMap (h : IsInsertion a b S S' M p v) :
    IsZeroMap (modelOperator S) (modelOperator S') M p v :=
  ⟨h.contDiffOn, fun _ hf => h.fieldMul_mem_targets hf, fun _ hu => h.fieldMul_mem_sections hu,
    h.injective, h.interior, h.bijective, h.surjective, h.eq_zero_iff, h.operator_comp⟩

/-- An insertion is invertible off its zeros. -/
theorem isUnit (h : IsInsertion a b S S' M p v) {q : ℝ × ℝ} (hq : q ∈ strip) (hp : q ∉ range p) :
    IsUnit (M q) :=
  h.isZeroMap.isUnit hq hp

/-- No zeros in dimension zero. -/
theorem eq_zero_or (h : IsInsertion a b S S' M p v) : n = 0 ∨ d ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inl hn
  refine Or.inr fun hd => ?_
  obtain ⟨w, hw⟩ := h.surjective ⟨0, hn⟩ 1
  subst hd
  rw [Subsingleton.elim w 0, map_zero] at hw
  exact zero_ne_one hw

/-- The index after an insertion. -/
theorem index_modelMap (h : IsInsertion a b S S' M p v) (ha : IsGeneric a) (hb : IsGeneric b) :
    (modelMap d S').toLinearMap.index = (modelMap d S).toLinearMap.index + 2 * n := by
  rw [modelMap, modelMap,
    (isFredholm_index_modelOperator two_lt_four four_ne_top ha (isGeneric_shiftEnd _ hb)
      h.potential').2,
    (isFredholm_index_modelOperator two_lt_four four_ne_top ha hb h.potential).2]
  rcases h.eq_zero_or with hn | hd
  · subst hn
    simp [shiftEnd_zero]
  · have := NeZero.mk hd
    rw [sum_floor_shiftEnd]
    ring

/-- **An insertion carries framings to framings.** -/
theorem isFraming_sphereSumBorder (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b) {f : StripBorder d} (hf : IsModelFraming f S)
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hQ : ∀ i, (fun u => Q u i) ∈ stripForms d)
    (hQM : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) :
    IsModelFraming (StripRep.sphereSumBorder f M Q p v) S' :=
  h.isZeroMap.isFraming_sphereSumBorder ((stripModel d).realises a b S ha hb h.potential)
    ((stripModel d).isFredholm a b S ha hb h.potential)
    ((stripModel d).realises a _ S' ha (isGeneric_shiftEnd _ hb) h.potential')
    ((stripModel d).isFredholm a _ S' ha (isGeneric_shiftEnd _ hb) h.potential')
    (h.index_modelMap ha hb) hf hQ hQM

end IsInsertion

end FloerAnalysis.Orientation
