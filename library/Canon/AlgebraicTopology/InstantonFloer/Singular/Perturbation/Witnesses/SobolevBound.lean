/-
Bounds of weak derivatives along a frame and the covariant Sobolev energy.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation
import Canon.Lemmas.FurtherTheory.EmptyLink.CovariantSobolev
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.BoundedLimit

/-!
# Functions with bounded weak derivatives

On a closed manifold with a frame the functions whose weak derivatives up to the order `k` have
norms at most `K` in square mean are kept, up to a factor of the bound, by smooth fields of linear
maps.  So the covariant derivatives of a tensor field for a smooth connection are bounded if and
only if its components are.  Weak limits of smooth functions have the bounds of these.

* `InstantonFloer.HasSobolevBound`: the functions.
* `InstantonFloer.exists_sobolevEnergy_le`, `InstantonFloer.exists_hasSobolevBound_of_energy`: the
  comparison with the covariant energy.
* `InstantonFloer.hasSobolevBound_of_weak`: weak limits.
* `InstantonFloer.HasSobolevBound.eLpNorm_le_of_isApproximation`: smooth approximations.
-/

open MeasureTheory Set Manifold Filter
open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

namespace InstantonFloer

/-- Limits in square mean are unique almost everywhere. -/
theorem ae_eq_of_tendsto_eLpNorm {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {ν : Measure X} {a : ℕ → X → F} {p q : X → F} (ha : ∀ n, MemLp (a n) 2 ν) (hp : MemLp p 2 ν)
    (hq : MemLp q 2 ν) (h1 : Tendsto (fun n => eLpNorm (a n - p) 2 ν) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (a n - q) 2 ν) atTop (𝓝 0)) : p =ᵐ[ν] q :=
  (MemLp.toLp_eq_toLp_iff hp hq).1 (tendsto_nhds_unique
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha p hp).2 h1)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha q hq).2 h2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The weak derivatives of `f` along the frame up to the order `k` have `L²` norms at most
`K`. -/
def HasSobolevBound (he : IsLocalFrameOn I E ∞ e univ) (K : ℝ≥0) : ℕ → (M → V) → Prop
  | 0, f => MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K
  | k + 1, f => (MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K) ∧
      ∃ g : ι → M → V, ∀ i, IsWeakFrameDeriv he i f (g i) ∧ HasSobolevBound he K k (g i)

namespace HasSobolevBound

variable {he : IsLocalFrameOn I E ∞ e univ} {K K' : ℝ≥0} {k : ℕ} {f f' : M → V}

theorem memLp_and_le (h : HasSobolevBound he K k f) :
    MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem memFrameL2Sobolev (h : HasSobolevBound he K k f) : MemFrameL2Sobolev he k f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1.1, h.2.imp fun g hg i => ⟨(hg i).1, ih (hg i).2⟩⟩

theorem mono (h : HasSobolevBound he K k f) (hK : K ≤ K') : HasSobolevBound he K' k f := by
  induction k generalizing f with
  | zero => exact ⟨h.1, h.2.trans (by exact_mod_cast hK)⟩
  | succ k ih => exact ⟨⟨h.1.1, h.1.2.trans (by exact_mod_cast hK)⟩,
      h.2.imp fun g hg i => ⟨(hg i).1, ih (hg i).2⟩⟩

theorem of_succ (h : HasSobolevBound he K (k + 1) f) : HasSobolevBound he K k f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, h.2.imp fun g hg i => ⟨(hg i).1, ih (hg i).2⟩⟩

theorem congr_ae (h : HasSobolevBound he K k f) (hf : f =ᵐ[frameVolume e] f') :
    HasSobolevBound he K k f' := by
  have h0 : MemLp f' 2 (frameVolume e) ∧ eLpNorm f' 2 (frameVolume e) ≤ K :=
    ⟨h.memLp_and_le.1.ae_eq hf, (eLpNorm_congr_ae hf).symm.trans_le h.memLp_and_le.2⟩
  cases k with
  | zero => exact h0
  | succ k => exact ⟨h0, h.2.imp fun g hg i => ⟨(hg i).1.congr hf (ae_eq_refl _), (hg i).2⟩⟩

theorem add (h : HasSobolevBound he K k f) (h' : HasSobolevBound he K' k f') :
    HasSobolevBound he (K + K') k fun x => f x + f' x := by
  have key : ∀ {f f' : M → V},
      MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K →
      MemLp f' 2 (frameVolume e) ∧ eLpNorm f' 2 (frameVolume e) ≤ K' →
      MemLp (fun x => f x + f' x) 2 (frameVolume e) ∧
        eLpNorm (fun x => f x + f' x) 2 (frameVolume e) ≤ (K + K' : ℝ≥0) := fun h h' =>
    ⟨h.1.add h'.1, (eLpNorm_add_le h.1.1 h'.1.1 one_le_two).trans (by
      push_cast
      exact add_le_add h.2 h'.2)⟩
  induction k generalizing f f' with
  | zero => exact key h h'
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    obtain ⟨h0', g', hg'⟩ := h'
    exact ⟨key h0 h0', fun i x => g i x + g' i x,
      fun i => ⟨(hg i).1.add (hg' i).1, ih (hg i).2 (hg' i).2⟩⟩

theorem sum {κ : Type*} (s : Finset κ) {K : κ → ℝ≥0} {f : κ → M → V}
    (h : ∀ c ∈ s, HasSobolevBound he (K c) k (f c)) :
    HasSobolevBound he (∑ c ∈ s, K c) k fun x => ∑ c ∈ s, f c x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction k with
    | zero => exact ⟨MemLp.zero, by simp⟩
    | succ k ih => exact ⟨⟨MemLp.zero, by simp⟩, fun _ _ => 0,
        fun i => ⟨isWeakFrameDeriv_zero he i, ih (by simp)⟩⟩
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact (h c (Finset.mem_insert_self c s)).add (ih fun d hd => h d (Finset.mem_insert_of_mem hd))

/-- Multiplication with a smooth field of linear maps on a closed manifold. -/
theorem clm_field [T2Space M] [CompactSpace M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {A : M → V →L[ℝ] W}
    (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : M → V), HasSobolevBound he K k f →
      HasSobolevBound he (C * K) k fun x => A x (f x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have h0 : ∀ {A : M → V →L[ℝ] W}, Continuous A → ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : M → V),
      MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K →
      MemLp (fun x => A x (f x)) 2 (frameVolume e) ∧
        eLpNorm (fun x => A x (f x)) 2 (frameVolume e) ≤ (C * K : ℝ≥0) := fun {A} hA => by
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
    refine ⟨R.toNNReal, fun K f hf => ⟨memLp_clm_field hA hf.1, ?_⟩⟩
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := R.toNNReal) (g := f)
      (ae_of_all _ fun x => ?_) 2).trans ?_
    · rw [← NNReal.coe_le_coe]
      push_cast
      exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hR x (mem_univ x)).trans (Real.le_coe_toNNReal R)) (norm_nonneg _))
    · rw [ENNReal.coe_mul]
      exact mul_le_mul' le_rfl hf.2
  induction k generalizing A with
  | zero => exact h0 hA.continuous
  | succ k ih =>
    obtain ⟨C₀, hC₀⟩ := h0 hA.continuous
    obtain ⟨C₁, hC₁⟩ := ih hA
    choose C hC using fun i =>
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hA)
    refine ⟨C₀ + (C₁ + ∑ i, C i), fun K f hf => ?_⟩
    obtain ⟨g, hg⟩ := hf.2
    have h1 := hC₀ K f hf.1
    refine ⟨⟨h1.1, h1.2.trans ?_⟩, fun i x => A x (g i x) + frameDeriv e i A x (f x), fun i =>
      ⟨(hg i).1.clm_field hA (hf.1.1.locallyIntegrable one_le_two), ?_⟩⟩
    · exact_mod_cast mul_le_mul' le_self_add le_rfl
    · refine ((hC₁ K _ (hg i).2).add (hC i K f hf.of_succ)).mono ?_
      rw [← add_mul]
      exact mul_le_mul' ((add_le_add le_rfl (Finset.single_le_sum (f := C) (fun _ _ => zero_le)
        (Finset.mem_univ i))).trans le_add_self) le_rfl

theorem of_le {l : ℕ} (h : HasSobolevBound he K k f) (hl : l ≤ k) : HasSobolevBound he K l f := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

theorem const_smul {c : ℝ} (hc : |c| ≤ 1) (h : HasSobolevBound he K k f) :
    HasSobolevBound he K k fun x => c • f x := by
  have key : ∀ {f : M → V}, MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K →
      MemLp (fun x => c • f x) 2 (frameVolume e) ∧
        eLpNorm (fun x => c • f x) 2 (frameVolume e) ≤ K := fun {f} h =>
    ⟨h.1.const_smul c, (eLpNorm_mono fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hc).trans h.2⟩
  induction k generalizing f with
  | zero => exact key h
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    exact ⟨key h0, fun i x => c • g i x, fun i => ⟨(hg i).1.const_smul c, ih (hg i).2⟩⟩

theorem neg (h : HasSobolevBound he K k f) : HasSobolevBound he K k fun x => -f x := by
  simpa using h.const_smul (c := -1) (by simp)

theorem exists_of_memFrameL2Sobolev (h : MemFrameL2Sobolev he k f) :
    ∃ K : ℝ≥0, HasSobolevBound he K k f := by
  have key : ∀ {f : M → V}, MemLp f 2 (frameVolume e) → eLpNorm f 2 (frameVolume e) ≤
      (eLpNorm f 2 (frameVolume e)).toNNReal := fun h => (ENNReal.coe_toNNReal h.eLpNorm_ne_top).ge
  induction k generalizing f with
  | zero => exact ⟨_, h, key h⟩
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    choose K hK using fun i => ih (hg i).2
    exact ⟨(eLpNorm f 2 (frameVolume e)).toNNReal ⊔ Finset.univ.sup K,
      ⟨h0, (key h0).trans (by exact_mod_cast le_sup_left)⟩, g, fun i => ⟨(hg i).1,
        (hK i).mono ((Finset.le_sup (Finset.mem_univ i)).trans le_sup_right)⟩⟩

end HasSobolevBound

section Limits

open FurtherProofs.PropertyP (IsApproximation)

variable [T2Space M] [CompactSpace M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Bounds in square mean pass to weak limits. -/
theorem eLpNorm_le_of_weak (he : IsLocalFrameOn I E ∞ e univ) {K : ℝ≥0} {v : ℕ → M → V} {f : M → V}
    (hv : ∀ n, MemLp (v n) 2 (frameVolume e)) (hK : ∀ n, eLpNorm (v n) 2 (frameVolume e) ≤ K)
    (hf : MemLp f 2 (frameVolume e))
    (hlim : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → Tendsto (fun n => ∫ x, φ x • v n x ∂frameVolume e)
      atTop (𝓝 (∫ x, φ x • f x ∂frameVolume e))) : eLpNorm f 2 (frameVolume e) ≤ K := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨u, hu⟩ := FurtherProofs.PropertyP.exists_isApproximation (he := he) (k := 0)
    (isCompact_univ (X := M)) hf (by simp)
  have hum : ∀ m, MemLp (u m) 2 (frameVolume e) := fun m =>
    (hu.contMDiff m).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hinner : ∀ {g h : M → V} (hg : MemLp g 2 (frameVolume e)) (hh : MemLp h 2 (frameVolume e)),
      ⟪hg.toLp g, hh.toLp h⟫ = ∫ x, ⟪g x, h x⟫ ∂frameVolume e := fun {g h} hg hh => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  set b := stdOrthonormalBasis ℝ V
  have hsum : ∀ (m : ℕ) {h : M → V}, MemLp h 2 (frameVolume e) →
      ∫ x, ⟪u m x, h x⟫ ∂frameVolume e =
        ∑ c, ⟪b c, ∫ x, ⟪u m x, b c⟫ • h x ∂frameVolume e⟫ := fun m h hh => by
    have hi : ∀ c, Integrable (fun x => ⟪u m x, b c⟫ • h x) (frameVolume e) := fun c =>
      (hh.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        ((hu.contMDiff m).continuous.inner continuous_const) (.of_compactSpace _)
    simp only [← integral_inner (hi _)]
    rw [← integral_finsetSum _ fun c _ => (hi c).const_inner (b c)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_smul_right, b.sum_inner_mul_inner]
  have h1 : ∀ m, |⟪(hum m).toLp (u m), hf.toLp f⟫| ≤ ‖(hum m).toLp (u m)‖ * K := fun m => by
    refine le_of_tendsto (x := atTop) (f := fun n => |⟪(hum m).toLp (u m), (hv n).toLp (v n)⟫|)
      (Tendsto.abs ?_) (.of_forall fun n => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    · simp only [hinner, hsum m hf, hsum m (hv _)]
      exact tendsto_finsetSum _ fun c _ => tendsto_const_nhds.inner (hlim _
        ((innerSL ℝ).flip (b c) |>.contMDiff.comp (hu.contMDiff m)))
    · rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_coe_of_le_coe (hK n)
  have h2 : Tendsto (fun m => (hum m).toLp (u m)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hum _ hf).2 hu.tendsto
  have h3 := le_of_tendsto_of_tendsto' (h2.inner (𝕜 := ℝ) tendsto_const_nhds).abs
    (h2.norm.mul_const (K : ℝ)) h1
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity), sq] at h3
  have h4 : ‖hf.toLp f‖ ≤ K := by
    rcases eq_or_ne ‖hf.toLp f‖ 0 with h | h
    · rw [h]; exact K.2
    · exact le_of_mul_le_mul_left h3 (lt_of_le_of_ne (norm_nonneg _) h.symm)
  rw [Lp.norm_toLp] at h4
  exact (ENNReal.toReal_le_toReal hf.eLpNorm_ne_top ENNReal.coe_ne_top).1 h4

/-- Bounds of all derivatives pass to weak limits. -/
theorem hasSobolevBound_of_weak (he : IsLocalFrameOn I E ∞ e univ) {K : ℝ≥0} {k : ℕ}
    {v : ℕ → M → V} {f : M → V} (hv : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (v n))
    (hK : ∀ l : List ι, l.length ≤ k → ∀ n,
      eLpNorm (l.foldr (frameDeriv e) (v n)) 2 (frameVolume e) ≤ K)
    (hf : MemFrameL2Sobolev he k f)
    (hlim : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → Tendsto (fun n => ∫ x, φ x • v n x ∂frameVolume e)
      atTop (𝓝 (∫ x, φ x • f x ∂frameVolume e))) : HasSobolevBound he K k f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 : MemLp f 2 (frameVolume e) ∧ eLpNorm f 2 (frameVolume e) ≤ K :=
    ⟨hf.memLp, eLpNorm_le_of_weak he (fun n =>
      (hv n).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) (hK [] (Nat.zero_le k))
        hf.memLp hlim⟩
  induction k generalizing v f with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨-, g, hg⟩ := hf
    have hd := fun i n => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hv n)
    refine ⟨h0, g, fun i => ⟨(hg i).1, ?_⟩⟩
    have hK' : ∀ l : List ι, l.length ≤ k → ∀ n,
        eLpNorm (l.foldr (frameDeriv e) (frameDeriv e i (v n))) 2 (frameVolume e) ≤ K :=
      fun l hl n => by simpa using hK (l ++ [i]) (by simpa using hl) n
    have hlim' : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ →
        Tendsto (fun n => ∫ x, φ x • frameDeriv e i (v n) x ∂frameVolume e) atTop
          (𝓝 (∫ x, φ x • g i x ∂frameVolume e)) := fun φ hφ => by
      rw [((hg i).1 φ hφ (.of_compactSpace _)).2.2]
      refine (hlim _ ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hφ).add
        ((contMDiff_finsetSum fun j _ => contMDiff_structureFunction he j i j).mul
          hφ))).neg.congr fun n => ?_
      exact ((isWeakFrameDeriv_frameDeriv he i ((hv n).of_le (by simp))) φ hφ
        (.of_compactSpace _)).2.2.symm
    exact ih (hd i) hK' (hg i).2 hlim' ⟨(hg i).2.memLp, eLpNorm_le_of_weak he (fun n =>
      (hd i n).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) (hK' [] (Nat.zero_le k))
        (hg i).2.memLp hlim'⟩

/-- The limits of the derivatives of an approximation have the bounds of the function. -/
theorem HasSobolevBound.eLpNorm_le_of_isApproximation {he : IsLocalFrameOn I E ∞ e univ} {K : ℝ≥0}
    {k : ℕ} {w : ℕ → M → V} {f g : M → V} (hf : HasSobolevBound he K k f)
    (hw : IsApproximation e k f w) {l : List ι} (hl : l.length ≤ k) (hg : MemLp g 2 (frameVolume e))
    (hlim : Tendsto (fun n => eLpNorm (l.foldr (frameDeriv e) (w n) - g) 2 (frameVolume e)) atTop
      (𝓝 0)) : eLpNorm g 2 (frameVolume e) ≤ K := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hm : ∀ {u : M → V}, ContMDiff I 𝓘(ℝ, V) ∞ u → MemLp u 2 (frameVolume e) := fun hu =>
    hu.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  induction k generalizing f w l with
  | zero =>
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact (eLpNorm_congr_ae (ae_eq_of_tendsto_eLpNorm (fun n => hm (hw.contMDiff n)) hg hf.1 hlim
      hw.tendsto)).trans_le hf.2
  | succ k ih =>
    obtain ⟨h0, d, hd⟩ := hf
    induction l using List.reverseRecOn with
    | nil => exact (eLpNorm_congr_ae (ae_eq_of_tendsto_eLpNorm (fun n => hm (hw.contMDiff n)) hg
        h0.1 hlim hw.tendsto)).trans_le h0.2
    | append_singleton l i _ =>
      have hs : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i (w n)) := fun n =>
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hw.contMDiff n)
      obtain ⟨d', hd', hlim'⟩ := hw.exists_tendsto [i] (by simp)
      have hdd : d' =ᵐ[frameVolume e] d i := (isWeakFrameDeriv_of_tendsto he
        (fun n => hm (hw.contMDiff n)) (fun n => hm (hs n)) h0.1 hd'
        (fun n => isWeakFrameDeriv_frameDeriv he i ((hw.contMDiff n).of_le (by simp))) hw.tendsto
        hlim').ae_eq (hd i).1
      refine ih (w := fun n => frameDeriv e i (w n)) (l := l) (hd i).2 ⟨hs, ⟨univ, isCompact_univ,
        fun _ => subset_univ _⟩, hlim'.congr fun n => eLpNorm_congr_ae ?_, fun l' hl' => ?_⟩
          (by simpa using hl) (by simpa using hlim)
      · filter_upwards [hdd] with x hx
        simp [hx]
      · simpa using hw.exists_tendsto (l' ++ [i]) (by simpa using hl')

end Limits

section Covariant

attribute [local instance] LieRing.ofAssociativeRing

variable [T2Space M] [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 3 → M → ℍ[ℝ]}

/-- The difference of the covariant derivative and the derivative of a tensor field. -/
def covariantTerm (A : Fin 3 → M → ℍ[ℝ]) {j : ℕ} (T : (Fin j → Fin 3) → M → ℍ[ℝ]) (a : Fin 3)
    (J : Fin j → Fin 3) (x : M) : ℍ[ℝ] :=
  ⁅A a x, T J x⁆ - ∑ r, ∑ l, frameLeviCivitaCoeff he a (J r) l x • T (Function.update J r l) x

theorem exists_hasSobolevBound_covariantTerm (hA : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A a))
    (k j : ℕ) : ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (T : (Fin j → Fin 3) → M → ℍ[ℝ]),
      (∀ J, HasSobolevBound he K k (T J)) →
        ∀ a J, HasSobolevBound he (C * K) k (covariantTerm he A T a J) := by
  have hΓ : ∀ a b c, ContMDiff I 𝓘(ℝ) ∞ (frameLeviCivitaCoeff he a b c) := fun a b c =>
    ((((contMDiff_structureFunction he a b c).sub (contMDiff_structureFunction he b c a)).add
      (contMDiff_structureFunction he c a b)).div_const 2)
  have key : ∀ p : Fin 3 × (Fin j → Fin 3), ∃ C : ℝ≥0, ∀ (K : ℝ≥0)
      (T : (Fin j → Fin 3) → M → ℍ[ℝ]), (∀ J, HasSobolevBound he K k (T J)) →
        HasSobolevBound he (C * K) k (covariantTerm he A T p.1 p.2) := fun p => by
    obtain ⟨C, hC⟩ := HasSobolevBound.clm_field (V := ℍ[ℝ]) (W := ℍ[ℝ]) he k
      (A := fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip)
        (A p.1 x))
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip).contMDiff.comp
        (hA p.1))
    choose C' hC' using fun (r : Fin j) (l : Fin 3) =>
      HasSobolevBound.clm_field (V := ℍ[ℝ]) (W := ℍ[ℝ]) he k
        (A := fun x => frameLeviCivitaCoeff he p.1 (p.2 r) l x • ContinuousLinearMap.id ℝ ℍ[ℝ])
        ((hΓ _ _ _).smul contMDiff_const)
    refine ⟨C + ∑ r, ∑ l, C' r l, fun K T hT => ?_⟩
    refine (((hC K _ (hT p.2)).add (HasSobolevBound.sum Finset.univ fun r _ =>
      HasSobolevBound.sum Finset.univ fun l _ =>
        hC' r l K _ (hT (Function.update p.2 r l))).neg).mono (le_of_eq ?_)).congr_ae
      (ae_of_all _ fun x => ?_)
    · simp only [add_mul, Finset.sum_mul]
    · simp [covariantTerm, Ring.lie_def, sub_eq_add_neg]
  choose C hC using key
  exact ⟨Finset.univ.sup C, fun K T hT a J => (hC (a, J) K T hT).mono
    (mul_le_mul' (Finset.le_sup (f := C) (Finset.mem_univ (a, J))) le_rfl)⟩

omit [T2Space M] [CompactSpace M] in
theorem isWeakCovariantDeriv_iff {j : ℕ} {T : (Fin j → Fin 3) → M → ℍ[ℝ]}
    {S : (Fin (j + 1) → Fin 3) → M → ℍ[ℝ]} : IsWeakCovariantDeriv he A T S ↔
      ∀ a J, IsWeakFrameDeriv he a (T J) fun x =>
        S (Fin.cons a J) x - covariantTerm he A T a J x := by
  simp only [IsWeakCovariantDeriv, covariantTerm, sub_sub_eq_add_sub, add_sub_right_comm]

theorem exists_sobolevEnergy_le (hA : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) (k j : ℕ) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (T : (Fin j → Fin 3) → M → ℍ[ℝ]),
      (∀ J, HasSobolevBound he K k (T J)) → sobolevEnergy he A k T ≤ (C * K : ℝ≥0) ^ 2 := by
  have h0 : ∀ j, ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (T : (Fin j → Fin 3) → M → ℍ[ℝ]),
      (∀ J, MemLp (T J) 2 (frameVolume e) ∧ eLpNorm (T J) 2 (frameVolume e) ≤ K) →
        ∑ J, eLpNorm (T J) 2 (frameVolume e) ^ 2 ≤ (C * K : ℝ≥0) ^ 2 := fun j => by
    refine ⟨Fintype.card (Fin j → Fin 3), fun K T hT => ?_⟩
    refine (Finset.sum_le_card_nsmul Finset.univ _ ((K : ℝ≥0∞) ^ 2) fun J _ =>
      pow_le_pow_left' (hT J).2 2).trans ?_
    rw [nsmul_eq_mul, ENNReal.coe_mul, mul_pow, Finset.card_univ, ENNReal.coe_natCast]
    exact mul_le_mul' (le_self_pow₀ (by exact_mod_cast Fintype.card_pos) two_ne_zero) le_rfl
  induction k generalizing j with
  | zero => exact h0 j
  | succ k ih =>
    obtain ⟨C₀, hC₀⟩ := h0 j
    obtain ⟨C₁, hC₁⟩ := ih (j + 1)
    obtain ⟨C₂, hC₂⟩ := exists_hasSobolevBound_covariantTerm he hA k j
    refine ⟨C₀ + C₁ * (1 + C₂), fun K T hT => ?_⟩
    choose g hg using fun J => (hT J).2
    have hS : ∃ S, IsWeakCovariantDeriv he A T S :=
      ⟨fun J x => g (Fin.tail J) (J 0) x + covariantTerm he A T (J 0) (Fin.tail J) x,
        (isWeakCovariantDeriv_iff he).2 fun a J => by simpa using (hg J a).1⟩
    have hb : ∀ J, HasSobolevBound he ((1 + C₂) * K) k (hS.choose J) := fun J => by
      have h1 := (isWeakCovariantDeriv_iff he).1 hS.choose_spec (J 0) (Fin.tail J)
      rw [Fin.cons_self_tail] at h1
      refine (((hg (Fin.tail J) (J 0)).2.add (hC₂ K T (fun J => (hT J).of_succ) (J 0)
        (Fin.tail J))).mono (one_add_mul C₂ K).ge).congr_ae ?_
      filter_upwards [(hg (Fin.tail J) (J 0)).1.ae_eq h1] with x hx
      rw [hx, sub_add_cancel]
    simp only [sobolevEnergy]
    rw [dif_pos hS]
    refine (add_le_add (hC₀ K T fun J => (hT J).1) (hC₁ _ _ hb)).trans ?_
    rw [← mul_assoc, add_mul, ENNReal.coe_add, add_sq']
    exact le_self_add

theorem exists_hasSobolevBound_of_energy (hA : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) (k j : ℕ) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (T : (Fin j → Fin 3) → M → ℍ[ℝ]), MemCovariantL2Sobolev he A k T →
      sobolevEnergy he A k T ≤ (K : ℝ≥0∞) ^ 2 → ∀ J, HasSobolevBound he (C * K) k (T J) := by
  have h0 : ∀ {j : ℕ} {K : ℝ≥0} {T : (Fin j → Fin 3) → M → ℍ[ℝ]},
      ∑ J, eLpNorm (T J) 2 (frameVolume e) ^ 2 ≤ (K : ℝ≥0∞) ^ 2 →
        ∀ J, eLpNorm (T J) 2 (frameVolume e) ≤ K := fun {j K T} h J =>
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((Finset.single_le_sum
      (f := fun J => eLpNorm (T J) 2 (frameVolume e) ^ 2) (fun _ _ => zero_le)
        (Finset.mem_univ J)).trans h)
  induction k generalizing j with
  | zero => exact ⟨1, fun K T hT h J => ⟨hT J, by simpa using h0 h J⟩⟩
  | succ k ih =>
    obtain ⟨C₁, hC₁⟩ := ih (j + 1)
    suffices h : ∀ l ≤ k + 1, ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (T : (Fin j → Fin 3) → M → ℍ[ℝ]),
        MemCovariantL2Sobolev he A (k + 1) T → sobolevEnergy he A (k + 1) T ≤ (K : ℝ≥0∞) ^ 2 →
          ∀ J, HasSobolevBound he (C * K) l (T J) from h _ le_rfl
    intro l
    induction l with
    | zero => exact fun _ => ⟨1, fun K T hT h J =>
        ⟨hT.1 J, by simpa using h0 (le_self_add.trans h) J⟩⟩
    | succ l ihl =>
      intro hl
      obtain ⟨C, hC⟩ := ihl (by omega)
      obtain ⟨C₂, hC₂⟩ := exists_hasSobolevBound_covariantTerm he hA l j
      refine ⟨1 + (C₁ + C₂ * C), fun K T hT h J => ?_⟩
      have hTl := hC K T hT h
      obtain ⟨h1, S, hS, hSk⟩ := hT
      have hex : ∃ S, IsWeakCovariantDeriv he A T S := ⟨S, hS⟩
      simp only [sobolevEnergy] at h
      rw [dif_pos hex] at h
      have hS' := (isWeakCovariantDeriv_iff he).1 hex.choose_spec
      have hb := hC₁ K _ ((FurtherTheory.EmptyLink.memCovariantL2Sobolev_iff hA k).2 fun J =>
        ((FurtherTheory.EmptyLink.memCovariantL2Sobolev_iff hA k).1 hSk J).congr_ae (by
          filter_upwards [((isWeakCovariantDeriv_iff he).1 hS (J 0) (Fin.tail J)).ae_eq
            (hS' (J 0) (Fin.tail J))] with x hx
          simpa using hx)) (le_add_self.trans h)
      refine ⟨⟨h1 J, (h0 (le_self_add.trans h) J).trans ?_⟩, _, fun a => ⟨hS' a J,
        ((((hb (Fin.cons a J)).of_le (by omega)).add (hC₂ _ T hTl a J).neg).mono ?_).congr_ae
          (ae_of_all _ fun x => (sub_eq_add_neg _ _).symm)⟩⟩
      · exact_mod_cast le_mul_of_one_le_left' le_self_add
      · rw [← mul_assoc, ← add_mul]
        exact mul_le_mul' le_add_self le_rfl

end Covariant

end InstantonFloer
