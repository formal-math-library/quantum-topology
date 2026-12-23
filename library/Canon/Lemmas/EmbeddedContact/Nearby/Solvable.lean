/-
Equations on a punctured surface that are near a regular linear one off a small set.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Continuity
import Canon.Lemmas.EmbeddedContact.Nearby.LinearEstimate
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJet

/-!
# Equations near a regular linear one

On a punctured surface with a vector field `Y` without zeros let `df(Y) + i df(i Y) = B (f, df)` be
a regular linear equation.  Then the equations `df(Y) + i df(i Y) = G (z, f, df) + g` can be solved
in `L²_1` if the differences of the values of `G` are near those of `B` off a small set.

## Main results

* `EmbeddedContact.exists_forall_exists_eq`: there is exactly one solution.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}

section Near

variable {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {N : v.Domain → Set v.Domain} {Q Z : Set v.Domain} {K μ η : ℝ} {z : v.Domain} {a : ℂ}
  {q : ℂ × ℂ × ℂ}

/-- The vectors between `B z q` and a vector near it are near it. -/
theorem IsNearTerm.segment (h : IsNearTerm v σ l B S N Q Z K μ η z a q)
    (hB : IsNearTerm v σ l B S N ∅ ∅ 0 0 η z (B z q) q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsNearTerm v σ l B S N Q Z K μ η z ((1 - t) • B z q + t • a) q := by
  refine ⟨fun hz => ?_, fun p hp hz => ?_⟩
  · have e : (1 - t) • B z q + t • a - B z q = t • (a - B z q) := by
      rw [sub_smul, smul_sub, one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h.1 hz)
  · set w := endTurn v p (σ p) (l p) z
    set s := S p (endCoordinate v p (σ p) z).im q.1
    have e : w * ((1 - t) • B z q + t • a) + s = (1 - t) • (w * B z q + s) + t • (w * a + s) := by
      simp only [real_smul]
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    calc (1 - t) * ‖w * B z q + s‖ + t * ‖w * a + s‖
        ≤ (1 - t) * (η * ‖q‖) + t * (η * ‖q‖) := add_le_add
          (mul_le_mul_of_nonneg_left (hB.2 p hp hz) (sub_nonneg.2 ht.2))
          (mul_le_mul_of_nonneg_left (h.2 p hp hz) ht.1)
      _ = η * ‖q‖ := by ring

/-- A vector near `B z q` is bounded by `q`. -/
theorem IsNearTerm.norm_le (h : IsNearTerm v σ l B S N Q Z K μ η z a q)
    (hB : IsNearTerm v σ l B S N ∅ ∅ 0 0 η z (B z q) q)
    (hz : z ∈ Q ∨ ∃ p ∈ v.punctures, z ∈ N p) {C : ℝ} (hC : ‖B z‖ ≤ C) :
    ‖a‖ ≤ (C + |μ| + |K| + 2 * |η|) * ‖q‖ := by
  have h1 : ‖a‖ ≤ ‖a - B z q‖ + C * ‖q‖ := by
    have := norm_le_norm_add_norm_sub' a (B z q)
    linarith [(B z).le_of_opNorm_le hC q]
  rcases hz with hz | ⟨p, hp, hz⟩
  · have h2 := h.1 hz
    have h3 : Z.indicator (fun _ => K) z * ‖q.1‖ ≤ |K| * ‖q‖ := by
      refine mul_le_mul ?_ (norm_fst_le q) (norm_nonneg _) (abs_nonneg _)
      by_cases hZ : z ∈ Z
      · rw [indicator_of_mem hZ]
        exact le_abs_self K
      · rw [indicator_of_notMem hZ]
        exact abs_nonneg K
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self μ) (norm_nonneg q),
      mul_nonneg (abs_nonneg η) (norm_nonneg q)]
  · have h2 := norm_sub_le_of_le (h.2 p hp hz) (hB.2 p hp hz)
    rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_endTurn, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self η) (norm_nonneg q),
      mul_nonneg (abs_nonneg μ) (norm_nonneg q), mul_nonneg (abs_nonneg K) (norm_nonneg q)]

end Near

variable [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)
  {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
  {θ : v.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)

include hY hS hθ hθs

/-- **Equations that are near a regular linear one off a small set can be solved**, and the solution
is unique. -/
theorem exists_forall_exists_eq : ∃ η > 0, ∀ B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ,
    ContinuousOn B v.interior → (∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C) → IsRegularTerm hY θ B →
    ∀ s : v.Domain → ℝ, (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) →
    ∀ N : v.Domain → Set v.Domain, (∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p) →
    (∀ z ∈ v.interior, ∀ q, IsNearTerm v σ l B (fun p => S p (s p)) N ∅ ∅ 0 0 η z (B z q) q) →
    ∀ K : ℝ, ∃ (μ C : ℝ) (Q : Set v.Domain), 0 < μ ∧ IsCompact Q ∧ Q ⊆ v.interior ∧
      (∀ z ∈ v.interior \ Q, ∃ p ∈ v.punctures, z ∈ N p) ∧
      ∀ (G : v.Domain → ℂ × ℂ × ℂ → ℂ) (Z : Set v.Domain),
        ContinuousOn (fun x : v.Domain × ℂ × ℂ × ℂ => G x.1 x.2) (v.interior ×ˢ univ) →
        (∀ z ∈ v.interior, G z 0 = 0) →
        (surfaceMetric hY).volume {z : surface v | ↑z ∈ Z} ≤ ENNReal.ofReal μ →
        (∀ z ∈ v.interior, ∀ q q', IsNearTerm v σ l B (fun p => S p (s p)) N Q Z K μ η z
          (G z q - G z q') (q - q')) →
        ∀ (g : SquareField hY) (c : ℝ), ∃ k : SobolevField hY, ‖k‖ ≤ C * (‖g‖ + |c|) ∧
          ∀ k' : SobolevField hY, ((∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
            (weakJet hY k' z).2.1 + I * (weakJet hY k' z).2.2 = G z (weakJet hY k' z) + g z) ∧
          ∫ z : surface v, (θ z * (weakJet hY k' z).1).re ∂(surfaceMetric hY).volume = c) ↔
            k' = k := by
  obtain ⟨η, hη, H⟩ := exists_forall_norm_sobolev_le hY hS hθ hθs
  refine ⟨η, hη, fun B hBc hBb hreg s hs N hN hB K => ?_⟩
  obtain ⟨μ, C, Q, hμ, hQ, hQv, hQN, H⟩ := H B hBc hBb hreg s hs N hN K
  refine ⟨μ, C, Q, hμ, hQ, hQv, hQN, fun G Z hG hG0 hZ hGB g c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hBb
  have hz (z : v.Domain) (hz : z ∈ v.interior) : z ∈ Q ∨ ∃ p ∈ v.punctures, z ∈ N p :=
    or_iff_not_imp_left.2 fun h => hQN z ⟨hz, h⟩
  -- the operators
  obtain ⟨NB, hNB, hNB'⟩ := exists_superposition (hY := hY) (G := fun z q => B z q) (L := |C₁|)
    ((hBc.comp continuousOn_fst fun x hx => hx.1).clm_apply continuousOn_snd)
    (fun z _ => map_zero _) (abs_nonneg _) fun z hz q q' => by
      rw [← map_sub]
      exact (B z).le_of_opNorm_le ((hC₁ z hz).trans (le_abs_self _)) _
  obtain ⟨NG, hNG, hNG'⟩ := exists_superposition (hY := hY) (G := G)
    (L := |C₁| + |μ| + |K| + 2 * |η|) hG hG0 (by positivity) fun z hz' q q' =>
      (hGB z hz' q q').norm_le (hB z hz' _) (hz z hz') ((hC₁ z hz').trans (le_abs_self _))
  have hT : MemLp (fun z : surface v => (0 : v.Domain → ℂ →L[ℝ] ℂ) z) ∞ (surfaceMetric hY).volume :=
    memLp_top_const 0
  set D := surfaceMap hY hT
  have hD (k : SobolevField hY) : D k =ᵐ[(surfaceMetric hY).volume] fun z =>
      (weakJet hY k z).2.1 + I * (weakJet hY k z).2.2 := by
    filter_upwards [surfaceMap_weakJet_ae hT k] with z h
    exact h.trans (add_zero _)
  set Θ : SobolevField hY → ℝ := fun k =>
    ∫ z : surface v, (θ z * (weakJet hY k z).1).re ∂(surfaceMetric hY).volume with hΘd
  have hΘ (x y : SobolevField hY) : Θ x - Θ y = Θ (x - y) := by
    rw [hΘd]
    dsimp only
    rw [← integral_sub (integrable_mul_weakJet hθ hθs x) (integrable_mul_weakJet hθ hθs y)]
    refine integral_congr_ae ?_
    filter_upwards [weakJet_sub_ae x y] with z h
    rw [h, Prod.fst_sub, mul_sub, sub_re]
  set F : ℝ → SobolevField hY → SquareField hY × ℝ := fun t k =>
    (D k - (1 - t) • NB k - t • NG k, Θ k) with hF
  have hF' (t : ℝ) (k : SobolevField hY) : (F t k).1 =ᵐ[(surfaceMetric hY).volume] fun z =>
      (weakJet hY k z).2.1 + I * (weakJet hY k z).2.2 -
        ((1 - t) • B z (weakJet hY k z) + t • G z (weakJet hY k z)) := by
    filter_upwards [hD k, hNB k, hNG k, Lp.coeFn_sub (D k - (1 - t) • NB k) (t • NG k),
      Lp.coeFn_sub (D k) ((1 - t) • NB k), Lp.coeFn_smul (1 - t) (NB k), Lp.coeFn_smul t (NG k)]
      with z h1 h2 h3 h4 h5 h6 h7
    rw [h4, Pi.sub_apply, h5, Pi.sub_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h1, h2, h3,
      sub_sub]
  -- the estimate
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ C * (‖(F t x).1 - (F t y).1‖ + |Θ x - Θ y|) :=
    fun t ht x y => by
      rw [hΘ]
      refine H (x - y) ((F t x).1 - (F t y).1) Z hZ ?_
      filter_upwards [hF' t x, hF' t y, weakJet_sub_ae x y, Lp.coeFn_sub (F t x).1 (F t y).1]
        with z h1 h2 h3 h4
      have h5 := (hGB z z.2 (weakJet hY x z) (weakJet hY y z)).segment
        (hB z z.2 (weakJet hY x z - weakJet hY y z)) ht
      rw [h3, h4, Pi.sub_apply, h1, h2]
      convert h5 using 1
      rw [map_sub]
      simp only [Prod.snd_sub, Prod.fst_sub, smul_sub]
      ring
  have hfst (t : ℝ) (x y : SobolevField hY) : ‖(F t x).1 - (F t y).1‖ ≤ ‖F t x - F t y‖ :=
    norm_fst_le (F t x - F t y)
  have hsnd (t : ℝ) (x y : SobolevField hY) : |Θ x - Θ y| ≤ ‖F t x - F t y‖ :=
    norm_snd_le (F t x - F t y)
  have hsurj : Function.Surjective (F 1) := by
    refine FloerAnalysis.surjective_of_forall_le_norm_sub (c := (2 * |C| + 1)⁻¹)
      (K := 2 * |C₁| + 2 * (|C₁| + |μ| + |K| + 2 * |η|)) (by positivity) (fun y => ?_)
      (fun t ht x y => ?_) fun t ht t' ht' x y => ?_
    · obtain ⟨k, ⟨hk, hk'⟩, -⟩ := hreg y.1 y.2
      refine ⟨k, Prod.ext (Lp.ext ?_) hk'⟩
      filter_upwards [hF' 0 k, hk] with z h1 h2
      rw [h1, h2]
      simp
    · rw [inv_mul_le_iff₀ (by positivity)]
      have h1 := (hle t ht x y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left (add_le_add (hfst t x y) (hsnd t x y)) (abs_nonneg C)
      linarith [norm_nonneg (F t x - F t y)]
    · have e : F t' x - F t x - (F t' y - F t y) =
          ((t' - t) • ((NB x - NB y) - (NG x - NG y)), 0) := by
        refine Prod.ext ?_ ?_
        · simp only [hF, Prod.fst_sub]
          module
        · simp [hF]
      rw [e, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      have h1 := (norm_sub_le (NB x - NB y) (NG x - NG y)).trans (add_le_add (hNB' x y) (hNG' x y))
      refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq ?_
      ring
  obtain ⟨k, hk⟩ := hsurj (g, c)
  have hiff (k' : SobolevField hY) : ((∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
      (weakJet hY k' z).2.1 + I * (weakJet hY k' z).2.2 = G z (weakJet hY k' z) + g z) ∧
        Θ k' = c) ↔ F 1 k' = (g, c) := by
    rw [Prod.ext_iff]
    refine and_congr ⟨fun h => Lp.ext ?_, fun h => ?_⟩ Iff.rfl
    · filter_upwards [hF' 1 k', h] with z h1 h2
      rw [h1, h2]
      simp
    · have h' : (F 1 k').1 = g := h
      filter_upwards [hF' 1 k'] with z h1
      rw [← h', h1]
      simp
  refine ⟨k, ?_, fun k' => (hiff k').trans ⟨fun h => ?_, fun h => h ▸ hk⟩⟩
  · obtain ⟨h1, h2⟩ := (hiff k).2 hk
    rw [← h2]
    refine H k g Z hZ ?_
    filter_upwards [h1] with z h1
    rw [h1, add_sub_cancel_right]
    simpa [hG0 z z.2] using hGB z z.2 (weakJet hY k z) 0
  · have h1 := hle 1 ⟨zero_le_one, le_rfl⟩ k' k
    have h2 : Θ k' = Θ k := congrArg Prod.snd (h.trans hk.symm)
    rw [h, hk, sub_self, norm_zero, h2, sub_self, abs_zero, add_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end EmbeddedContact
