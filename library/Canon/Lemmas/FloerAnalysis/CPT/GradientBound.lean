/-
A gradient bound from small energy, by Hofer's lemma.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Hofer
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Small energy bounds the gradient

The blow-up argument for the gradient of holomorphic curves needs neither limits nor charts once
the following consequence of interior and boundary elliptic estimates is known: where the
gradient density `ρ` is at most `2 / r` on a disc of radius `r` of the domain, it is Lipschitz
with constant `L / r ^ 2` on the disc of half the radius.  Hofer's lemma then finds, if `ρ` is
large at a point, a disc of radius comparable with `1 / ρ` on which `ρ` is comparable with its
maximum, and such a disc carries a definite amount of the energy `∫ ρ ^ 2`.

The domain is any closed subset `S` of the plane that contains, near each of its points and at
every small scale, a disc of half the size, for example a strip of width one.  The density need
only be given on a part `D` of it: all discs that are used lie in `D`.

For a family of maps of parts of the strip, with second derivatives bounded on the scale of the
gradient and with small energy on small discs, this bounds the gradient uniformly in the family.

## Main definitions

* `FloerAnalysis.HasInnerDiscs S`: every small disc about a point of `S` contains a disc of half
  the radius inside `S`.
* `FloerAnalysis.IsScaleLipschitz S D L r₀ ρ`: the scale invariant Lipschitz estimate.

## Main results

* `FloerAnalysis.IsScaleLipschitz.le_four_div`: energy below `gradientQuantum L` on a disc of
  radius `r` bounds `ρ` at the centre by `4 / r`.
* `FloerAnalysis.IsScaleLipschitz.bound_of_small_local_energy`: if all discs of a radius carry
  small energy, `ρ` is bounded and Lipschitz.
* `FloerAnalysis.isScaleLipschitz_of_norm_iteratedFDerivWithin_two_le`: the estimate for the
  norm of the derivative follows from a bound on the second derivative on the scale of the first.
* `FloerAnalysis.exists_gradient_bound`: the uniform bound for a family of maps of the strip.
* `FloerAnalysis.pow_four_le_energy`: for bounded Lipschitz `ρ` the energy of a disc of radius one
  bounds `ρ ^ 4` at its centre.
-/

open MeasureTheory Set Metric

namespace FloerAnalysis

/-- Every disc of radius at most one about a point of `S` contains a disc of half the radius that
lies in `S`. -/
def HasInnerDiscs (S : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ p, closedBall p (r / 2) ⊆ S ∩ closedBall z r

/-- The plane contains all discs. -/
theorem hasInnerDiscs_univ : HasInnerDiscs univ := fun z _ r hr _ =>
  ⟨z, fun _ hw => ⟨trivial, closedBall_subset_closedBall (by linarith) hw⟩⟩

/-- A half plane has inner discs. -/
theorem hasInnerDiscs_halfPlane : HasInnerDiscs (Ici (0 : ℝ) ×ˢ univ) := by
  intro z hz r hr _
  refine ⟨(max z.1 (r / 2), z.2), fun w hw => ?_⟩
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hw
  simp only at hw
  have hz1 : 0 ≤ z.1 := hz.1
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · simp only [mem_Ici]
    linarith [le_max_right z.1 (r / 2)]
  · rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    have h1 := max_le (a := z.1) (b := r / 2) (c := z.1 + r / 2) (by linarith) (by linarith)
    have h2 := le_max_left z.1 (r / 2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The strip of width one has inner discs. -/
theorem hasInnerDiscs_strip : HasInnerDiscs (Icc (0 : ℝ) 1 ×ˢ univ) := by
  intro z hz r hr hr1
  obtain ⟨hz0, hz1⟩ := hz.1
  refine ⟨(max (r / 2) (min z.1 (1 - r / 2)), z.2), fun w hw => ?_⟩
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hw
  simp only at hw
  have h1 := le_max_left (r / 2) (min z.1 (1 - r / 2))
  have h2 : max (r / 2) (min z.1 (1 - r / 2)) ≤ 1 - r / 2 :=
    max_le (by linarith) (min_le_right _ _)
  have h3 : z.1 - r / 2 ≤ max (r / 2) (min z.1 (1 - r / 2)) :=
    le_max_of_le_right (le_min (by linarith) (by linarith))
  have h4 : max (r / 2) (min z.1 (1 - r / 2)) ≤ z.1 + r / 2 :=
    max_le (by linarith) (min_le_of_left_le (by linarith))
  refine ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Where `ρ` is at most `2 / r` on a disc of radius `r` of `S` that lies in `D`, it is Lipschitz
with constant `L / r ^ 2` on the disc of half the radius, towards the centre. -/
def IsScaleLipschitz (S D : Set (ℝ × ℝ)) (L r₀ : ℝ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ r₀ → closedBall z r ⊆ D →
    (∀ w ∈ S ∩ closedBall z r, ρ w ≤ 2 / r) →
    ∀ w ∈ S ∩ closedBall z (r / 2), |ρ w - ρ z| ≤ L / r ^ 2 * dist w z

/-- The least energy of a disc about a point with large gradient, for the constant `L`. -/
noncomputable def gradientQuantum (L : ℝ) : ℝ :=
  (min (1 / 2) (1 / (2 * |L| + 1))) ^ 2 / 4

/-- The energy quantum is positive. -/
theorem gradientQuantum_pos (L : ℝ) : 0 < gradientQuantum L := by
  have : (0 : ℝ) < min (1 / 2) (1 / (2 * |L| + 1)) := lt_min one_half_pos (by positivity)
  unfold gradientQuantum
  positivity

/-- The area of a square of half side `r`. -/
theorem measureReal_closedBall_plane (p : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (ℝ × ℝ)).real (closedBall p r) = 4 * r ^ 2 := by
  rw [← Prod.mk.eta (p := p), ← closedBall_prod_same, measureReal_def,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

variable {S D : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {L r₀ : ℝ}

/-- A lower bound `c` for `ρ` near a point bounds the energy from below. -/
theorem sq_mul_sq_le_energy (hS : HasInnerDiscs S) (hScl : IsClosed S)
    {z z' : ℝ × ℝ} (hz' : z' ∈ S) {r s c : ℝ} (hρ : ContinuousOn ρ (S ∩ closedBall z r))
    (hs : 0 < s) (hs1 : s ≤ 1) (hc : 0 ≤ c)
    (hsub : closedBall z' s ⊆ closedBall z r) (hlow : ∀ w ∈ S ∩ closedBall z' s, c ≤ ρ w) :
    c ^ 2 * s ^ 2 ≤ ∫ w in S ∩ closedBall z r, ρ w ^ 2 := by
  obtain ⟨p, hp⟩ := hS z' hz' s hs hs1
  have hint : IntegrableOn (fun w => ρ w ^ 2) (S ∩ closedBall z r) :=
    (hρ.pow 2).integrableOn_compact
      ((isCompact_closedBall z r).inter_left hScl)
  have hsub' : closedBall p (s / 2) ⊆ S ∩ closedBall z r :=
    hp.trans (inter_subset_inter_right _ hsub)
  calc c ^ 2 * s ^ 2 = ∫ _ in closedBall p (s / 2), c ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_closedBall_plane p (by positivity)]
        ring
    _ ≤ ∫ w in closedBall p (s / 2), ρ w ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
          (hint.mono_set hsub') measurableSet_closedBall fun w hw => ?_
        exact pow_le_pow_left₀ hc (hlow w (hp hw)) 2
    _ ≤ _ := setIntegral_mono_set hint (Filter.Eventually.of_forall fun w => sq_nonneg _)
        hsub'.eventuallyLE

/-- **Small energy bounds the gradient.**  If the energy in the disc of radius `r` about a point of
`S` is below `gradientQuantum L`, then `ρ` is at most `4 / r` at the point. -/
theorem IsScaleLipschitz.le_four_div (h : IsScaleLipschitz S D L r₀ ρ) (hS : HasInnerDiscs S)
    (hScl : IsClosed S) (h0 : ∀ w ∈ S, 0 ≤ ρ w) {z : ℝ × ℝ} (hz : z ∈ S) {r : ℝ}
    (hρ : ContinuousOn ρ (S ∩ closedBall z r)) (hD : closedBall z r ⊆ D)
    (hr : 0 < r) (hrr : r ≤ r₀) (hr1 : r ≤ 1)
    (hE : ∫ w in S ∩ closedBall z r, ρ w ^ 2 < gradientQuantum L) : ρ z ≤ 4 / r := by
  by_contra hbig
  rw [not_le, div_lt_iff₀ hr] at hbig
  have hK : IsClosed (S ∩ closedBall z r) := hScl.inter isClosed_closedBall
  have : CompleteSpace ↥(S ∩ closedBall z r) := hK.isComplete.completeSpace_coe
  obtain ⟨ε, hεpos, ⟨z', hz'⟩, hεle, hdist, hprod, hmax⟩ :=
    hofer (X := ↥(S ∩ closedBall z r)) ⟨z, hz, mem_closedBall_self hr.le⟩ (r / 4) (by positivity)
      (ϕ := fun w => ρ (w : ℝ × ℝ)) hρ.domRestrict
      (fun w => h0 w w.2.1)
  simp only [Subtype.dist_eq] at hdist hprod hmax
  set M := ρ z' with hM
  have hεM : 1 < ε * M := by linarith
  have hMpos : 0 < M := by
    by_contra hle
    nlinarith [not_lt.1 hle]
  set κ := min (1 / 2) (1 / (2 * |L| + 1)) with hκ
  have hκpos : 0 < κ := lt_min one_half_pos (by positivity)
  have hs : 1 / M ≤ ε := by
    rw [div_le_iff₀ hMpos]
    exact hεM.le
  have hin : ∀ w ∈ closedBall z' ε, w ∈ closedBall z r := fun w hw => by
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w z' z]
  have hbound : ∀ w ∈ S ∩ closedBall z' (1 / M), ρ w ≤ 2 / (1 / M) := by
    intro w hw
    have hwε : w ∈ closedBall z' ε := closedBall_subset_closedBall hs hw.2
    have := hmax ⟨w, hw.1, hin w hwε⟩ (by rw [dist_comm]; exact mem_closedBall.1 hwε)
    rw [div_div_eq_mul_div, div_one]
    exact this
  have hlip := h z' hz'.1 (1 / M) (by positivity) (by linarith)
    (fun w hw => hD (hin w (closedBall_subset_closedBall hs hw))) hbound
  have hlow : ∀ w ∈ S ∩ closedBall z' (κ / M), M / 2 ≤ ρ w := by
    intro w hw
    have hd : dist w z' ≤ κ / M := hw.2
    have hwhalf : w ∈ S ∩ closedBall z' (1 / M / 2) := by
      refine ⟨hw.1, hd.trans ?_⟩
      rw [div_div, div_le_div_iff₀ hMpos (by positivity)]
      nlinarith [min_le_left (1 / 2 : ℝ) (1 / (2 * |L| + 1))]
    have h1 := (abs_le.1 (hlip w hwhalf)).1
    have h2 : L / (1 / M) ^ 2 * dist w z' ≤ M / 2 := by
      calc L / (1 / M) ^ 2 * dist w z' ≤ |L| * M ^ 2 * (κ / M) := by
            rw [show L / (1 / M) ^ 2 = L * M ^ 2 by field_simp]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self L) (sq_nonneg M)) hd
              dist_nonneg (by positivity)
        _ = |L| * κ * M := by field_simp
        _ ≤ 1 / 2 * M := by
            refine mul_le_mul_of_nonneg_right ?_ hMpos.le
            calc |L| * κ ≤ |L| * (1 / (2 * |L| + 1)) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg L)
              _ ≤ 1 / 2 := by
                  rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
                  linarith
        _ = M / 2 := by ring
    linarith
  have hκM : κ / M ≤ ε :=
    (div_le_div_of_nonneg_right ((min_le_left _ _).trans (by norm_num)) hMpos.le).trans hs
  have hkey := sq_mul_sq_le_energy hS hScl hz'.1 hρ (by positivity)
    (hκM.trans (by linarith)) (by positivity)
    (fun w hw => hin w (closedBall_subset_closedBall hκM hw)) hlow
  have hval : (M / 2) ^ 2 * (κ / M) ^ 2 = gradientQuantum L := by
    unfold gradientQuantum
    rw [← hκ]
    field_simp
    ring
  linarith

/-- If the discs of radius `r` about points of `S` that lie in `D` carry energy below the quantum,
then `ρ` is bounded by `4 / r` at their centres, and it is Lipschitz at the scale `r / 4` about
the centres of the discs of twice this radius in `D`, uniformly. -/
theorem IsScaleLipschitz.bound_of_small_local_energy (h : IsScaleLipschitz S D L r₀ ρ)
    (hS : HasInnerDiscs S) (hScl : IsClosed S) (hρ : ContinuousOn ρ (S ∩ D))
    (h0 : ∀ w ∈ S, 0 ≤ ρ w) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) (hr1 : r ≤ 1)
    (hE : ∀ z ∈ S, closedBall z r ⊆ D →
      ∫ w in S ∩ closedBall z r, ρ w ^ 2 < gradientQuantum L) :
    (∀ z ∈ S, closedBall z r ⊆ D → ρ z ≤ 4 / r) ∧
      ∀ z ∈ S, closedBall z (2 * r) ⊆ D → ∀ w ∈ S ∩ closedBall z (r / 4),
        |ρ w - ρ z| ≤ 4 * L / r ^ 2 * dist w z := by
  have hb : ∀ z ∈ S, closedBall z r ⊆ D → ρ z ≤ 4 / r := fun z hz hD =>
    h.le_four_div hS hScl h0 hz (hρ.mono (inter_subset_inter_right S hD)) hD hr hrr hr1
      (hE z hz hD)
  refine ⟨hb, fun z hz hD w hw => ?_⟩
  have hball : ∀ v ∈ closedBall z (r / 2), closedBall v r ⊆ D := fun v hv =>
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hv])).trans hD
  have := h z hz (r / 2) (by positivity) (by linarith)
    ((closedBall_subset_closedBall (by linarith)).trans hD)
    (fun v hv => (hb v hv.1 (hball v hv.2)).trans_eq (by field_simp; ring)) w
    ⟨hw.1, by rw [show r / 2 / 2 = r / 4 by ring]; exact hw.2⟩
  refine this.trans_eq ?_
  congr 1
  field_simp
  ring

/-- For `ρ` bounded by `G` and Lipschitz with constant `K` at the scale `δ`, small energy in the
unit disc makes the value at the centre small. -/
theorem pow_four_le_energy (hS : HasInnerDiscs S) (hScl : IsClosed S)
    (h0 : ∀ w ∈ S, 0 ≤ ρ w) {G K δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 ≤ K) (hG : 0 ≤ G)
    {z : ℝ × ℝ} (hz : z ∈ S) (hρ : ContinuousOn ρ (S ∩ closedBall z 1)) (hb : ρ z ≤ G)
    (hl : ∀ w ∈ S ∩ closedBall z δ, |ρ w - ρ z| ≤ K * dist w z) :
    ρ z ^ 4 * δ ^ 2 ≤ 4 * (2 * K + G + 1) ^ 2 * ∫ w in S ∩ closedBall z 1, ρ w ^ 2 := by
  rcases eq_or_lt_of_le (h0 z hz) with h00 | hpos
  · rw [← h00, zero_pow (by norm_num), zero_mul]
    have : 0 ≤ ∫ w in S ∩ closedBall z 1, ρ w ^ 2 := integral_nonneg fun w => sq_nonneg _
    positivity
  set s : ℝ := δ * ρ z / (2 * K + G + 1) with hs
  have hspos : 0 < s := by positivity
  have hsδ : s ≤ δ := by
    rw [hs, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hKs : K * s ≤ ρ z / 2 := by
    rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hK hpos.le]
  have hlow : ∀ w ∈ S ∩ closedBall z s, ρ z / 2 ≤ ρ w := fun w hw => by
    have h1 := (abs_le.1 (hl w ⟨hw.1, closedBall_subset_closedBall hsδ hw.2⟩)).1
    have h2 : K * dist w z ≤ K * s := mul_le_mul_of_nonneg_left hw.2 hK
    linarith
  have hkey := sq_mul_sq_le_energy hS hScl hz hρ hspos (hsδ.trans hδ1)
    (by positivity) (closedBall_subset_closedBall (hsδ.trans hδ1)) hlow
  calc ρ z ^ 4 * δ ^ 2 = 4 * (2 * K + G + 1) ^ 2 * ((ρ z / 2) ^ 2 * s ^ 2) := by
        rw [hs]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkey (by positivity)

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative within `S` of a map that is `C¹` on the part of `S` in the open set `D` is
continuous there. -/
theorem continuousOn_norm_fderivWithin_inter (hSu : UniqueDiffOn ℝ S) (hDo : IsOpen D)
    {f : ℝ × ℝ → W} (hf : ContDiffOn ℝ 1 f (S ∩ D)) :
    ContinuousOn (fun w => ‖fderivWithin ℝ f S w‖) (S ∩ D) :=
  ((hf.continuousOn_fderivWithin (hSu.inter hDo) le_rfl).congr fun _ hw =>
    (fderivWithin_inter (hDo.mem_nhds hw.2)).symm).norm

/-- A bound on the second derivative on the scale of the first makes the norm of the first
derivative Lipschitz on that scale. -/
theorem isScaleLipschitz_of_norm_iteratedFDerivWithin_two_le (hSc : Convex ℝ S)
    (hSu : UniqueDiffOn ℝ S) (hDo : IsOpen D) {f : ℝ × ℝ → W} (hf : ContDiffOn ℝ 2 f (S ∩ D))
    {r₁ C : ℝ} (hr₁ : r₁ ≤ 1)
    (hC : ∀ z ∈ S, ∀ M : ℝ, 1 ≤ M → closedBall z (r₁ / M) ⊆ D →
      (∀ w ∈ S ∩ closedBall z (r₁ / M), ‖fderivWithin ℝ f S w‖ ≤ 2 * M) →
      ‖iteratedFDerivWithin ℝ 2 f S z‖ ≤ C * M ^ 2) :
    IsScaleLipschitz S D (4 * C) 1 fun w => ‖fderivWithin ℝ f S w‖ := by
  intro z hz r hr hr1 hD hρ w hw
  have hK : Convex ℝ (S ∩ closedBall z (r / 2)) := hSc.inter (convex_closedBall _ _)
  have hdiff : ∀ y ∈ S ∩ D, DifferentiableWithinAt ℝ (fderivWithin ℝ f S) S y := by
    intro y hy
    have h := ((hf.fderivWithin (hSu.inter hDo) (m := 1) (by norm_num)).differentiableOn
      one_ne_zero y hy).congr (fun v hv => (fderivWithin_inter (hDo.mem_nhds hv.2)).symm)
      (fderivWithin_inter (hDo.mem_nhds hy.2)).symm
    exact (differentiableWithinAt_inter (hDo.mem_nhds hy.2)).1 h
  have hhalf : closedBall z (r / 2) ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hD
  have hbound : ∀ y ∈ S ∩ closedBall z (r / 2),
      ‖fderivWithin ℝ (fderivWithin ℝ f S) S y‖ ≤ 4 * C / r ^ 2 := by
    intro y hy
    have hM : (1 : ℝ) ≤ 2 / r := by rw [one_le_div hr]; linarith
    have hsub : closedBall y (r₁ / (2 / r)) ⊆ closedBall z r := by
      refine closedBall_subset_closedBall' ?_
      have h1 : r₁ / (2 / r) ≤ r / 2 := by
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hr.le hr₁) two_pos.le
      linarith [mem_closedBall.1 hy.2]
    have h := hC y hy.1 (2 / r) hM (hsub.trans hD) fun v hv => by
      have := hρ v ⟨hv.1, hsub hv.2⟩
      linarith [div_nonneg two_pos.le hr.le]
    rw [← norm_iteratedFDerivWithin_one _ (hSu y hy.1),
      norm_iteratedFDerivWithin_fderivWithin hSu hy.1]
    refine h.trans_eq ?_
    field_simp
    ring
  have h := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hdiff y ⟨hy.1, hhalf hy.2⟩).hasFDerivWithinAt.mono inter_subset_left) hbound
    ⟨hz, mem_closedBall_self (by linarith)⟩ hw
  rw [← dist_eq_norm w z] at h
  exact (abs_norm_sub_norm_le _ _).trans h

/-- On the closed strip, the integral of a square over a disc is its lower integral over the part
of the open strip in the disc. -/
theorem setIntegral_sq_norm_fderivWithin_strip (f : ℝ × ℝ → W) {z : ℝ × ℝ} {r : ℝ}
    (hρ : ContinuousOn (fun w => ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) w‖)
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r)) :
    ∫ w in Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r,
        ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ^ 2 =
      (∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r,
        ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)).toReal := by
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z r) :=
    (measurableSet_Icc.prod MeasurableSet.univ).inter measurableSet_closedBall
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => sq_nonneg _)
    ((hρ.pow 2).aestronglyMeasurable hmeas)]
  congr 1
  have hae : (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z r : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z r : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Filter.EventuallyEq.rfl).inter
      Filter.EventuallyEq.rfl
  rw [setLIntegral_congr hae]
  refine setLIntegral_congr_fun
    ((measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall) fun w hw => ?_
  rw [fderivWithin_of_mem_nhds (mem_nhds_prod_iff.2
    ⟨Icc 0 1, Icc_mem_nhds hw.1.1.1 hw.1.1.2, univ, Filter.univ_mem, Subset.rfl⟩)]

/-- **Gradient bound for a family.**  Maps of parts of the strip whose gradients are Lipschitz on
their own scale, uniformly, and whose energies on small discs are uniformly small, have uniformly
bounded and uniformly Lipschitz gradient at a given distance from the ends of their domains. -/
theorem exists_gradient_bound {ι : Type*} {D : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → W}
    (hDo : ∀ i, IsOpen (D i))
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (Icc (0 : ℝ) 1 ×ˢ univ ∩ D i)) {L r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlip : ∀ i, IsScaleLipschitz (Icc (0 : ℝ) 1 ×ˢ univ) (D i) L r₀
      fun w => ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖)
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, closedBall z s ⊆ D i → ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (f i) w‖ ^ 2) ≤ ENNReal.ofReal η)
    {r : ℝ} (hr : 0 < r) :
    ∃ M K δ : ℝ, 0 < δ ∧ ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D i →
      ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M ∧
        ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z δ,
          |‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ -
            ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖| ≤ K * dist w z := by
  have hq := gradientQuantum_pos L
  obtain ⟨r', hr', hE⟩ := hsmall (gradientQuantum L / 2) (by positivity)
  set s := min (r / 2) (min r' (min r₀ 1)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (lt_min hr' (lt_min hr₀ one_pos))
  have hsr : 2 * s ≤ r := by linarith [min_le_left (r / 2) (min r' (min r₀ 1))]
  have hsr' : s ≤ r' := (min_le_right _ _).trans (min_le_left _ _)
  have hsr₀ : s ≤ r₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs1 : s ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨4 / s, 4 * L / s ^ 2, s / 4, by positivity, fun i z hz hD => ?_⟩
  have hρ := continuousOn_norm_fderivWithin_inter
    (uniqueDiffOn_convex ((convex_Icc (0 : ℝ) 1).prod convex_univ) (by simp [interior_prod_eq]))
    (hDo i) (hf i)
  have hb := (hlip i).bound_of_small_local_energy hasInnerDiscs_strip
    (isClosed_Icc.prod isClosed_univ) hρ (fun w _ => norm_nonneg _) hs0 hsr₀ hs1
    fun z' hz' hD' => by
      rw [setIntegral_sq_norm_fderivWithin_strip (f i)
        (hρ.mono (inter_subset_inter_right _ hD'))]
      have h1 := hE i z' hz' s hsr' hD'
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (by positivity)] at h2
      linarith
  exact ⟨hb.1 z hz ((closedBall_subset_closedBall (by linarith)).trans hD),
    hb.2 z hz ((closedBall_subset_closedBall hsr).trans hD)⟩

end Family

/-- An arc of small diameter that meets two compact sets lies near their intersection. -/
theorem exists_near_inter {X : Type*} [MetricSpace X] {A B : Set X} (hA : IsCompact A)
    (hB : IsClosed B) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ C : Set X, ∀ a ∈ A, ∀ b ∈ B, a ∈ C → b ∈ C →
      (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε) → ∃ g ∈ A ∩ B, ∀ x ∈ C, dist x g < η := by
  by_contra! hcon
  choose C a ha b hb haC hbC hC hfar using fun n : ℕ => hcon (1 / (n + 1)) (by positivity)
  obtain ⟨g, hgA, φ, hφ, hlim⟩ := hA.tendsto_subseq ha
  have hzero : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (φ n + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hblim : Filter.Tendsto (b ∘ φ) Filter.atTop (nhds g) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    have hsum := hzero.add hlim
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hsum
    exact (dist_triangle _ (a (φ n)) g).trans
      (add_le_add (hC (φ n) _ (hbC _) _ (haC _)) le_rfl)
  have hgB : g ∈ B := hB.mem_of_tendsto hblim (Filter.Eventually.of_forall fun n => hb (φ n))
  obtain ⟨n, hn⟩ := ((hlim.eventually (ball_mem_nhds g (half_pos hη))).and
    (hzero.eventually (eventually_lt_nhds (half_pos hη)))).exists
  obtain ⟨x, hx, hxd⟩ := hfar (φ n) g ⟨hgA, hgB⟩
  have h1 := hC (φ n) x hx _ (haC (φ n))
  have h2 : dist (a (φ n)) g < η / 2 := hn.1
  linarith [dist_triangle x (a (φ n)) g, hn.2]

end FloerAnalysis
