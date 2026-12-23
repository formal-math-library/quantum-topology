/-
Equations on a punctured surface that are near an equation with exactly one small solution.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoundedZero
import Canon.Lemmas.EmbeddedContact.Nearby.SolutionExists

/-!
# Exactly one small solution

On a punctured surface let `df(Y) + i df(i Y) = R (z, f, df)` have exactly one small solution, and
let the linearised equation be regular there.  Then the same holds for the equations that converge
to it off small sets, and the linearised equations are joined by a segment of regular ones.

## Main results

* `EmbeddedContact.exists_forall_eventually_isOnlySolution`: there is exactly one small solution.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

/-- The values and derivatives of a difference. -/
theorem fieldJet_sub {f g : v.Domain → ℂ} {z : v.Domain}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) :
    fieldJet Y (f - g) z = fieldJet Y f z - fieldJet Y g z := by
  have h := mfderiv_sub hf hg
  exact Prod.ext rfl (Prod.ext (DFunLike.congr_fun h (Y z)) (DFunLike.congr_fun h (I * Y z)))

/-- Vectors near `B z q` in a weaker sense. -/
theorem IsNearTerm.mono {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    {N : v.Domain → Set v.Domain} {Q Q' Z : Set v.Domain} {K μ μ' η η' : ℝ} {z : v.Domain} {a : ℂ}
    {q : ℂ × ℂ × ℂ} (h : IsNearTerm v σ l B S N Q Z K μ η z a q) (hQ : Q' ⊆ Q) (hμ : μ ≤ μ')
    (hη : η ≤ η') : IsNearTerm v σ l B S N Q' Z K μ' η' z a q :=
  ⟨fun hz => (h.1 (hQ hz)).trans (add_le_add
    (mul_le_mul_of_nonneg_right hμ (norm_nonneg q)) le_rfl),
    fun p hp hz => (h.2 p hp hz).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg q))⟩

/-- The distance of the linearised equations from the given one near a puncture. -/
theorem IsThinLimit.slope_nonneg [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    {hY : IsSurfaceField v σ l Y} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {K ε r η : ℝ}
    {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ} {f : v.Domain → ℂ}
    (h : IsThinLimit hY S K ε r η R R' f) {p : v.Domain} (hp : p ∈ v.punctures) : 0 ≤ η := by
  by_contra hη
  rw [not_le] at hη
  obtain ⟨κ, hκ, n, h⟩ := h.exists_end_bound p (-η / 2) hp (by linarith)
  obtain ⟨R₀, hR₀⟩ := exists_endMap (σ p) h
  have h1 : (σ p : ℝ) * (σ p * (R₀ + 1) : ℝ) = R₀ + 1 := by
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  have h2 := (hR₀ ((σ p * (R₀ + 1) : ℝ) : ℂ) (by rw [ofReal_re, h1]; linarith)).2.2 0 (by simpa)
    _ (mem_insert _ _) (1, 0)
  have h3 := (norm_nonneg _).trans h2
  rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one] at h3
  linarith

variable [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y)
  {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
  {θ : v.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)

include hY hS hθ hθs

/-- **Nearby equations have exactly one small solution.** -/
theorem exists_forall_eventually_isOnlySolution : ∃ η₀ ε₀ : ℝ, 0 < η₀ ∧ 0 < ε₀ ∧
    ∀ {K ε η η₁ r r₁ : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ}
      {f : v.Domain → ℂ} {s : v.Domain → ℝ}, ε ≤ ε₀ → η < η₁ → η₁ ≤ η₀ → 0 < r → r < r₁ →
      (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) →
      IsThinLimit hY (fun p => S p (s p)) K ε r₁ η R R' f → IsOnlySolution hY θ r R f →
      (∃ η' < η₁, ∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
        IsNearlyLinear v σ l (S p) p N r₁ η' ε κ R) →
      ∀ᶠ n in atTop, ∃ f', IsOnlySolution hY θ r (R' n) f' ∧
        (∃ η' < η₁, ∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
          IsNearlyLinear v σ l (S p) p N r₁ η' ε κ (R' n)) ∧
        IsRegularSegment hY θ (fun p => S p (s p)) η₁
          (fun z => fderiv ℝ (R z) (fieldJet Y f z))
          fun z => fderiv ℝ (R' n z) (fieldJet Y f' z) := by
  obtain ⟨η₂, hη₂, H₂⟩ := exists_forall_exists_eq hY hS hθ hθs
  obtain ⟨η₃, hη₃, H₃⟩ := exists_forall_eq_zero hY hS hθ hθs
  obtain ⟨η₄, ε₄, hη₄, hε₄, H₄⟩ := exists_forall_eventually_norm_sub_le hY hS hθ hθs
  obtain ⟨η₅, ε₅, hη₅, hε₅, H₅⟩ := exists_forall_eventually_exists hY hS hθ hθs
  obtain ⟨η₆, ε₆, hη₆, hε₆, H₆⟩ := exists_forall_tendsto_fieldJet hY hS
  refine ⟨min (min η₂ η₃) (min η₄ (min η₅ η₆)), min ε₄ (min ε₅ (min ε₆ (1 / 4))), by positivity,
    by positivity,
    fun {K ε η η₁ r r₁ R R' f s} hε hη hη₁ hr hr₁ hs hR hf hend => ?_⟩
  obtain ⟨⟨h2, h3⟩, h4, h5, h6⟩ : (η₁ ≤ η₂ ∧ η₁ ≤ η₃) ∧ η₁ ≤ η₄ ∧ η₁ ≤ η₅ ∧ η₁ ≤ η₆ := by
    simpa only [le_min_iff] using hη₁
  obtain ⟨k4, k5, k6, k7⟩ : ε ≤ ε₄ ∧ ε ≤ ε₅ ∧ ε ≤ ε₆ ∧ ε ≤ 1 / 4 := by
    simpa only [le_min_iff] using hε
  obtain ⟨r', hr', hfr'⟩ := hf.exists_lt
  have hfr (z : v.Domain) (hz : z ∈ v.interior) : ‖fieldJet Y f z‖ ≤ r := (hfr' z hz).trans hr'.le
  have hq := contMDiffOn_fieldJet hY hf.contMDiffOn
  have hq0 := H₆ hr hr₁ (hR.isTameTerm.mono k6) (fun p hp κ hκ => by
    obtain ⟨η', hη', hend⟩ := hend
    obtain ⟨N, hN, h⟩ := hend p hp κ hκ
    exact ⟨N, hN, h.mono (hη'.le.trans h6) k6 le_rfl⟩) hf.toIsTermSolution hfr
  obtain ⟨η', h0', hη', hη'', hηp⟩ : ∃ η' > 0, η < η' ∧ η' ≤ min η₂ η₃ ∧
      ∀ p ∈ v.punctures, η' ≤ η₁ := by
    obtain h0 | h0 := lt_or_ge 0 η₁
    · obtain ⟨η', h7, h8⟩ := exists_between (max_lt hη h0)
      exact ⟨η', (le_max_right _ _).trans_lt h7, (le_max_left _ _).trans_lt h7,
        h8.le.trans (le_min h2 h3), fun _ _ => h8.le⟩
    · exact ⟨min η₂ η₃, by positivity, (hη.trans_le h0).trans (by positivity), le_rfl,
        fun p hp => absurd (hR.slope_nonneg hp) (hη.trans_le h0).not_ge⟩
  obtain ⟨N, hN, HN⟩ := hR.exists_forall_isNearTerm hη' h0' hf.contMDiffOn hr₁ hfr hq0
  set B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := fun z => fderiv ℝ (R z) (fieldJet Y f z)
  have hBN (z : v.Domain) (hz : z ∈ v.interior) (q : ℂ × ℂ × ℂ) :
      IsNearTerm v σ l B (fun p => S p (s p)) N ∅ ∅ 0 0 η' z (B z q) q := by
    obtain ⟨κ, hκ, n, hn⟩ := HN ∅ (empty_subset _) isCompact_empty 1 one_pos
    obtain ⟨Z, -, h⟩ := hn n le_rfl
    exact ⟨fun h => h.elim, ((h z hz (fieldJet Y f z) (by simpa using hκ)).2 (R z)
      (mem_insert _ _) q).2⟩
  have hcont {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {g : v.Domain → ℂ} (hR : IsTameTerm v Y K ε r₁ R)
      (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior)
      (hgr : ∀ z ∈ v.interior, ‖fieldJet Y g z‖ ≤ r) :
      ContinuousOn (fun z => fderiv ℝ (R z) (fieldJet Y g z)) v.interior ∧
        ∀ z ∈ v.interior, ‖fderiv ℝ (R z) (fieldJet Y g z)‖ ≤ K :=
    ⟨(hR.contMDiffOn_fderiv.comp (contMDiffOn_id.prodMk (contMDiffOn_fieldJet hY hg)) fun z hz =>
      ⟨hz, mem_ball_zero_iff.2 ((hgr z hz).trans_lt hr₁)⟩).continuousOn, fun z hz =>
        hR.norm_fderiv_le z _ hz ((hgr z hz).trans_lt hr₁)⟩
  obtain ⟨hBc, hBK⟩ := hcont hR.isTameTerm hf.contMDiffOn hfr
  obtain ⟨μ₂, C, Q₂, hμ₂, hQ₂, hQv₂, -, H₂⟩ := H₂ B hBc ⟨K, hBK⟩ hf.isRegularTerm s hs N hN
    (fun z hz q => (hBN z hz q).mono le_rfl le_rfl (hη''.trans (min_le_left _ _))) (2 * K)
  obtain ⟨μ₃, Q₃, hμ₃, hQ₃, hQv₃, H₃⟩ := H₃ B hBc ⟨K, hBK⟩ hf.isRegularTerm s hs N hN (2 * K)
  obtain ⟨κ, hκ, n₀, HN⟩ := HN (Q₂ ∪ Q₃) (union_subset hQv₂ hQv₃) (hQ₂.union hQ₃) (min μ₂ μ₃)
    (lt_min hμ₂ hμ₃)
  obtain ⟨κ', hκ', h7⟩ := exists_between (lt_min hκ (sub_pos.2 hr'))
  obtain ⟨h7, h8⟩ := lt_min_iff.1 h7
  obtain ⟨η₇, hη₇, n₁, hn₁⟩ := hR.exists_isNearlyLinear hs hη hend
  obtain ⟨η₈, hη₈, hend⟩ := hend
  filter_upwards [H₄ k4 (hη.trans_le h4) hr hr₁ hs hR hf ⟨η₈, hη₈.trans_le h4, hend⟩ κ' hκ',
    H₅ k5 (hη.trans_le h5) hr hr₁ hs hR hf ⟨η₈, hη₈.trans_le h5, hend⟩ κ' hκ',
    eventually_ge_atTop n₀, eventually_ge_atTop n₁] with n hn ⟨f', k, hf', hk, hθ', hc⟩ hn₀ hn₁'
  obtain ⟨Z, hZ, HN⟩ := HN n hn₀
  have hr₂ (z : v.Domain) (hz : z ∈ v.interior) : ‖fieldJet Y f' z‖ ≤ r' + κ' := by
    linarith [norm_le_norm_add_norm_sub' (fieldJet Y f' z) (fieldJet Y f z), hfr' z hz, hc z hz]
  have hr₃ : r' + κ' < r := by linarith
  have hfr'' (z : v.Domain) (hz : z ∈ v.interior) : ‖fieldJet Y f' z‖ ≤ r := (hr₂ z hz).trans hr₃.le
  obtain ⟨hBc', hBK'⟩ := hcont (hR.isTameTerm_of_nat n) hf'.contMDiffOn hfr''
  set B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := fun z => fderiv ℝ (R' n z) (fieldJet Y f' z)
  have hB' (z : v.Domain) (hz : z ∈ v.interior) (q : ℂ × ℂ × ℂ) :
      IsNearTerm v σ l B (fun p => S p (s p)) N (Q₂ ∪ Q₃) Z (2 * K) (min μ₂ μ₃) η' z (B' z q) q :=
    (HN z hz _ ((hc z hz).trans_lt h7)).2 _ (mem_insert_of_mem _ rfl) q
  -- regular equations
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsRegularTerm hY θ fun z => (1 - t) • B z + t • B' z := by
    intro g c
    obtain ⟨k, -, hk⟩ := H₂ (fun z q => ((1 - t) • B z + t • B' z) q) Z
      ((((hBc.const_smul (1 - t)).add (hBc'.const_smul t)).comp continuousOn_fst fun x hx =>
        hx.1).clm_apply continuousOn_snd) (fun z _ => map_zero _)
      (hZ.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) (fun z hz q q' => by
        rw [← map_sub]
        exact ((hB' z hz (q - q')).segment (hBN z hz (q - q')) ht).mono subset_union_left
          (min_le_left _ _) (hη''.trans (min_le_left _ _))) g c
    exact ⟨k, (hk k).2 rfl, fun k' h => (hk k').1 h⟩
  refine ⟨f', ⟨hf', ⟨r' + κ', hr₃, hr₂⟩, ⟨k, hk⟩, hθ', fun f'' hf'' hfr₂ hθ'' z hz => ?_, ?_⟩,
    ⟨η₇, hη₇, fun p hp κ hκ => ?_⟩, ⟨hBc, hBc'⟩, ⟨K, fun z hz => ⟨hBK z hz, hBK' z hz⟩⟩, hreg,
    fun p hp => ?_, fun z P hz => ⟨(hR.isTameTerm.norm_fderiv_snd_le z _ P hz
      ((hfr z hz).trans_lt hr₁)).trans (mul_le_mul_of_nonneg_right k7 (norm_nonneg P)),
      ((hR.isTameTerm_of_nat n).norm_fderiv_snd_le z _ P hz ((hfr'' z hz).trans_lt hr₁)).trans
        (mul_le_mul_of_nonneg_right k7 (norm_nonneg P))⟩⟩
  · have hi {g : v.Domain → ℂ} (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior)
        (hgr : ∀ z ∈ v.interior, ‖fieldJet Y g z‖ ≤ r) :
        Integrable (fun z : surface v => (θ z * g z).re) (surfaceMetric hY).volume := by
      refine ((memLp_one_iff_integrable.1 (memLp_of_tsupport_subset hY hθ hθs 1)).norm.mul_const
        r).mono' ?_ (.of_forall fun z => ?_)
      · have hc : Continuous fun z : surface v => g z :=
          hg.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
        exact (continuous_re.comp ((hθ.comp continuous_subtype_val).mul hc)).aestronglyMeasurable
      · refine (abs_re_le_norm _).trans ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hgr z z.2)) (norm_nonneg _)
    have hd {g : v.Domain → ℂ} (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior) {z : v.Domain}
        (hz : z ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z :=
      (hg.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
    have hj (z : v.Domain) (hz : z ∈ v.interior) :
        fieldJet Y (f'' - f') z = fieldJet Y f'' z - fieldJet Y f' z :=
      fieldJet_sub (hd hf''.contMDiffOn hz) (hd hf'.contMDiffOn hz)
    refine sub_eq_zero.1 (H₃ (f'' - f') Z (hf''.contMDiffOn.sub hf'.contMDiffOn) ⟨r + r, fun z hz =>
      ?_⟩ ?_ (hZ.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) (fun z hz => ?_) z hz)
    · rw [hj z hz]
      exact norm_sub_le_of_le (hfr₂ z hz) (hfr'' z hz)
    · have h9 := integral_sub (hi hf''.contMDiffOn hfr₂) (hi hf'.contMDiffOn hfr'')
      rw [hθ'', hθ', sub_zero] at h9
      rw [← h9]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp [mul_sub]
    · have h9 : surfaceOperator v Y 0 (f'' - f') z =
          R' n z (fieldJet Y f'' z) - R' n z (fieldJet Y f' z) := by
        rw [← hf''.operator_eq z hz, ← hf'.operator_eq z hz, surfaceOperator_zero_eq Y _ hz,
          surfaceOperator_zero_eq Y _ hz, surfaceOperator_zero_eq Y _ hz, hj z hz, Prod.snd_sub,
          Prod.fst_sub, Prod.snd_sub]
        ring
      rw [h9, hj z hz]
      refine (IsNearTerm.of_fderiv (convex_ball (fieldJet Y f z) κ) (fun q hq => ?_)
        (fun q hq q' => (HN z hz q (mem_ball_iff_norm.1 hq)).2 (R' n z)
          (mem_insert_of_mem _ rfl) q')
        (mem_ball_iff_norm.2 ((hn f'' hf'' hfr₂ hθ'' z hz).trans_lt h7))
        (mem_ball_iff_norm.2 ((hc z hz).trans_lt h7))).mono subset_union_right
          (min_le_right _ _) (hη''.trans (min_le_right _ _))
      exact (((hR.isTameTerm_of_nat n).contDiffOn hz).contDiffAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (HN z hz q (mem_ball_iff_norm.1 hq)).1))).differentiableAt (by simp)
  · have h9 : (fun z => (1 - (1 : ℝ)) • B z + (1 : ℝ) • B' z) = B' :=
      funext fun z => ContinuousLinearMap.ext fun q => by simp
    have h10 := hreg 1 (right_mem_Icc.2 zero_le_one)
    rwa [h9] at h10
  · obtain ⟨N, hN, h⟩ := hn₁ p hp κ hκ
    exact ⟨N, hN, h n hn₁'⟩
  · filter_upwards [hN p hp, eventually_mem_interior p] with z hz hzv q
    have h9 := mul_le_mul_of_nonneg_right (hηp p hp) (norm_nonneg q)
    exact ⟨((hBN z hzv q).2 p hp hz).trans h9, ((hB' z hzv q).2 p hp hz).trans h9⟩

end EmbeddedContact
