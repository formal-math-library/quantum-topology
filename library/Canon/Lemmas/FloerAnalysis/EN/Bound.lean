/-
The energy of a tamed map of a plane domain is bounded by the signed counts of its intersections
with the divisors.
-/
import Canon.FloerAnalysis.Energy
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.EN.PreimageCount
import Canon.Lemmas.FloerAnalysis.EN.Taming

/-!
# The energy bound on a plane domain

Let `u` be a smooth map of an open set of the plane into `Sym^d(S)` solving `du ∘ i = F du` for
fields `F`, which may depend on the point of the domain, that are tamed with one constant `C` and
are the complex structure on `V`.  The energy is then at most `C` times the integral of the area
density, and so at most `C` times the area of the surface times a bound on the signed counts of
the intersections with the divisors (Ozsváth and Szabó, Lemma 3.5).  No constant depends on the
map or on the fields, so the bound serves strips, polygons and moving structures.

## Main results

* `FloerAnalysis.exists_energy_le_of_counts`: the bound.
-/

open MeasureTheory Set Filter Function SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

omit [Nonempty S] in
/-- The squared length of a tangent vector of the surface is not negative. -/
theorem inner_surface_self_nonneg
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (p : S) (y : ℂ) : 0 ≤ g.inner p y y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact (map_zero (g.inner p (0 : ℂ))).ge
  · exact (g.pos p y hy).le

omit [Nonempty S] in
/-- The negative of the area of two vectors is at most the mean of their squared lengths. -/
theorem neg_inner_I_mul_le (hg : IsInvariantI g) (p : S) (v w : ℂ) :
    -g.inner p (Complex.I * v) w ≤ (g.inner p v v + g.inner p w w) / 2 := by
  have h0 := inner_surface_self_nonneg g p (Complex.I * v + w)
  have key : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, (∀ a b, B a b = B b a) →
      0 ≤ B (Complex.I * v + w) (Complex.I * v + w) →
      -B (Complex.I * v) w ≤ (B (Complex.I * v) (Complex.I * v) + B w w) / 2 := by
    intro B hs h
    simp only [map_add, add_apply] at h
    linarith [hs w (Complex.I * v)]
  have h := key (g.inner p) (g.symm p) h0
  exact h.trans_eq (by rw [← hg p v v]; rfl)

/-- A smooth map lifts locally, with derivatives, where its values have distinct points. -/
theorem exists_isLocalLift {u : ℂ → SymmetricProductSpace S d} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u Ω) {z : ℂ} (hz : z ∈ Ω)
    (hn : (points (u z)).Nodup) : ∃ W P, z ∈ W ∧ IsLocalLift u W P := by
  obtain ⟨p, hp⟩ := mk_surjective (u z)
  obtain ⟨W, P, hW, hzW, -, -, hsm, hmk, hd, -⟩ :=
    exists_smoothLift hΩ hu hz hp (nodup_points_mk.1 (hp ▸ hn))
  exact ⟨W, P, hzW, hW, fun y hy => ⟨(hmk y hy).1, (hmk y hy).2,
    fun k => ((hsm k y hy).contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp), hd y hy⟩⟩

variable [CompactSpace S]
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **The energy bound.**  With `K` the area of the surface, a map of finite energy tamed with
constant `C` whose signed counts are at most `M` has energy at most `C K M`. -/
theorem exists_energy_le_of_counts (hg : IsInvariantI g) :
    ∃ K : ℝ≥0, ∀ (V : Set (SymmetricProductSpace S d)) (C : ℝ≥0)
      (F : ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
      (Ω : Set ℂ) (u : ℂ → SymmetricProductSpace S d), IsOpen Ω →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u Ω →
      (∀ z ∈ Ω, IsTamedField g G V C (F z) ∧
        ∀ x ∈ V, ∀ v : Fin d → ℂ, F z x v = Complex.I • v) →
      (∀ z ∈ Ω, planeDeriv u z Complex.I = F z (u z) (planeDeriv u z 1)) →
      {z ∈ Ω | ¬ (points (u z)).Nodup}.Countable →
      energy G Ω u ≠ ⊤ →
      ∀ N : Set S, IsChartNull N → (∀ w ∉ N, IsCompact {z ∈ Ω | w ∈ points (u z)}) →
      ∀ M : ℕ, (∀ w ∉ N, ∀ (T : Finset ℂ) (ε : ℂ → ℤ),
          (∀ z, z ∈ Ω ∧ w ∈ points (u z) ↔ z ∈ T) →
          (∀ z ∈ T, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = w ∧
            0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
          ∑ z ∈ T, ε z ≤ M) →
      energy G Ω u ≤ C * K * M := by
  obtain ⟨K, hK⟩ := exists_lintegral_areaDensity_le (g := g) hg
  refine ⟨K, fun V C F Ω u hΩ hu hF heq hZ hfin N hN hcompact M hcount => ?_⟩
  set e : ℂ → ℝ := fun z => G.inner (u z) (planeDeriv u z 1) (planeDeriv u z 1) +
    G.inner (u z) (planeDeriv u z Complex.I) (planeDeriv u z Complex.I) with he
  have henergy : energy G Ω u = 2⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (e z) := rfl
  have hnn : ∀ z ∈ Ω, 0 ≤ areaDensity g u z := fun z hz => by
    by_cases hn : (points (u z)).Nodup
    · exact ((hF z hz).1.inner_planeDeriv_le g hn (heq z hz)).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hneg : ∀ z ∈ Ω, ∀ (p : Fin d → S) (v w : Fin d → ℂ), IsVectorLift u z p v w →
      ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (w k)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (e z) := by
    intro z hz p v w hl
    have hinj : Injective p := hl.2.1
    have hvw : mkDeriv p w = F z (mk p) (mkDeriv p v) := by
      rw [hl.2.2.1, hl.2.2.2, heq z hz, hl.1]
    by_cases hV : mk p ∈ V
    · rw [(hF z hz).2 _ hV, ← mkDeriv_smul_I] at hvw
      obtain rfl : w = Complex.I • v := (bijective_mkDeriv hinj).1 hvw
      refine (Finset.sum_eq_zero fun k _ => ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 ?_)).trans_le
        zero_le
      simp only [Pi.smul_apply, smul_eq_mul]
      exact inner_surface_self_nonneg g (p k) (Complex.I * v k)
    · obtain ⟨-, -, hoff⟩ := (hF z hz).1 p hinj v w hvw
      have hle := hoff hV
      rw [hl.2.2.1, hl.2.2.2, hl.1] at hle
      set s : Fin d → ℝ := fun k => g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k) with hs
      have hs0 : ∀ k, 0 ≤ s k := fun k =>
        add_nonneg (inner_surface_self_nonneg g (p k) (v k))
          (inner_surface_self_nonneg g (p k) (w k))
      calc ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (w k))
          ≤ ∑ k, ENNReal.ofReal (s k) := Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
            ((neg_inner_I_mul_le hg (p k) (v k) (w k)).trans (half_le_self (hs0 k)))
        _ = ENNReal.ofReal (∑ k, s k) := (ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k).symm
        _ ≤ ENNReal.ofReal (C * e z) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal C * ENNReal.ofReal (e z) := ENNReal.ofReal_mul (NNReal.coe_nonneg C)
  have hint : ∫⁻ z in Ω, ENNReal.ofReal C * ENNReal.ofReal (e z) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun h => hfin ?_
    rw [henergy, h, ENNReal.mul_top (by simp)]
  have hA := hK d Ω u hΩ hZ (fun z hz hn => exists_isLocalLift hΩ hu hz hn) hnn _ hint hneg N hN
    hcompact M hcount
  have hae : ∫⁻ z in Ω, ENNReal.ofReal (e z) ≤
      ∫⁻ z in Ω, ENNReal.ofReal C * ENNReal.ofReal (areaDensity g u z) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hZ.measure_zero volume))] with z hz hzZ
    rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    exact ENNReal.ofReal_le_ofReal ((hF z hz).1.inner_planeDeriv_le g
      (not_not.1 fun hn => hzZ ⟨hz, hn⟩) (heq z hz)).2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_coe_nnreal] at hae
  rw [henergy, mul_assoc]
  calc 2⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (e z)
      ≤ 1 * ((C : ℝ≥0∞) * ∫⁻ z in Ω, ENNReal.ofReal (areaDensity g u z)) :=
        mul_le_mul' (ENNReal.inv_le_one.2 (by norm_num)) hae
    _ ≤ C * (K * M) := by rw [one_mul]; exact mul_le_mul' le_rfl hA

end FloerAnalysis
