/-
A gauge of a member of a continuous family deforms to gauges of the nearby members.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FamilyContinuity

/-!
# Gauges along a continuous family

Let a gauge of one member of a continuous family of representatives be given.  Projected to the
intertwiners of the structures in the frames of a nearby member and corrected by a factor near
one, which interpolates between the factors that the edges and the ends ask for, it is a gauge
of that member with the same shift, uniformly close to the given one.  So nearby members are
joined to it by paths of operators in gauges.

## Main results

* `FloerAnalysis.Orientation.isSupContinuous_edgeFrame`: the frames of the edges along a family.
* `FloerAnalysis.Orientation.IsGauge.eventually_exists_gauge`: close gauges of nearby members.
* `FloerAnalysis.Orientation.IsGauge.eventually_exists_gaugedPath`: the paths to them.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : ℝ → StripRep d X}

/-- The part of a field that intertwines `i` with the structure `A`. -/
def intertwinePart (A G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 / 2 : ℝ) • (G - A * G * Gauge.mulI d)

/-- The part intertwines. -/
theorem mul_intertwinePart {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1)
    (G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    A * intertwinePart A G = intertwinePart A G * Gauge.mulI d := by
  have hA' : ∀ w, A (A w) = -w := fun w => DFunLike.congr_fun hA w
  ext v : 1
  simp [intertwinePart, smul_smul, hA', add_comm]

/-- It differs from an intertwiner of `A₀` by the difference of the structures. -/
theorem norm_intertwinePart_sub {A A₀ G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : A₀ * G = G * Gauge.mulI d) {C ζ : ℝ} (hA : ‖A - A₀‖ ≤ ζ) (hGn : ‖G‖ ≤ C)
    (hI : ‖Gauge.mulI d‖ ≤ C) : ‖intertwinePart A G - G‖ ≤ C ^ 2 * ζ := by
  have e : intertwinePart A G - G = (-(1 / 2) : ℝ) • ((A - A₀) * G * Gauge.mulI d) := by
    have hG' : ∀ w, A₀ (G w) = G (Complex.I • w) := fun w => DFunLike.congr_fun hG w
    ext v : 1
    simp [intertwinePart, hG', smul_smul]
    module
  have hC : 0 ≤ C := (norm_nonneg _).trans hGn
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans hA
  rw [e, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
  calc _ ≤ ζ * C * C := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hA hGn (norm_nonneg _) hζ)) hI (norm_nonneg _) (by positivity))
    _ = C ^ 2 * ζ := by ring

/-- If `P` and `B` intertwine `i` with the same structure, `P⁻¹ B` is complex linear. -/
theorem commute_inverse_mul {A B J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (hJA : J * A = A * Gauge.mulI d) (hJB : J * B = B * Gauge.mulI d) :
    Commute (Ring.inverse A * B) (Gauge.mulI d) := by
  have e : Ring.inverse A * J = Gauge.mulI d * Ring.inverse A := by
    calc Ring.inverse A * J = Ring.inverse A * (J * A) * Ring.inverse A := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hA, mul_one]
      _ = _ := by rw [hJA, ← mul_assoc, Ring.inverse_mul_cancel _ hA, one_mul]
  show Ring.inverse A * B * Gauge.mulI d = Gauge.mulI d * (Ring.inverse A * B)
  rw [mul_assoc, ← hJB, ← mul_assoc, e, mul_assoc]

/-- The quotient of two maps close to a third is close to one. -/
theorem norm_inverse_mul_sub_one {R : Type*} [NormedRing R] {A B G : R} {C ζ ζ' : ℝ}
    (hA : IsUnit A) (hAn : ‖Ring.inverse A‖ ≤ C) (hB : ‖B - G‖ ≤ ζ) (hAG : ‖A - G‖ ≤ ζ') :
    ‖Ring.inverse A * B - 1‖ ≤ C * (ζ + ζ') := by
  have e : Ring.inverse A * B - 1 = Ring.inverse A * (B - A) := by
    rw [mul_sub, Ring.inverse_mul_cancel _ hA]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul hAn ((norm_sub_le_norm_sub_add_norm_sub _ G _).trans
    (add_le_add hB (by rwa [norm_sub_rev]))) (norm_nonneg _) ((norm_nonneg _).trans hAn))

/-- Factors near one on the edges and at the ends are those of such a field on the strip. -/
theorem exists_factor_near_one {n : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {u₀ u₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {κ : ℝ}
    (hns : ∀ ε, ContDiffOn ℝ ∞ (n ε) (Icc 0 1)) (hn : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1,
      Commute (n ε s) (Gauge.mulI d) ∧ ‖n ε s - 1‖ ≤ κ)
    (hu₀s : ContDiff ℝ ∞ u₀) (hu₀ : ∀ p, Commute (u₀ p) (Gauge.mulI d) ∧ ‖u₀ p - 1‖ ≤ κ)
    (hu₀l : ∀ ε, EndLimit u₀ (fun _ => n ε 0) ε)
    (hu₁s : ContDiff ℝ ∞ u₁) (hu₁ : ∀ p, Commute (u₁ p) (Gauge.mulI d) ∧ ‖u₁ p - 1‖ ≤ κ)
    (hu₁l : ∀ ε, EndLimit u₁ (fun _ => n ε 1) ε) (hκ : 8 * κ < 1) :
    ∃ N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ N HeegaardFloer.strip ∧
      (∀ p ∈ HeegaardFloer.strip,
        ‖N p - 1‖ ≤ 8 * κ ∧ Commute (N p) (Gauge.mulI d) ∧ IsUnit (N p)) ∧
      (∀ ε, EndLimit N (n ε) ε) ∧ ∀ t, N (0, t) = u₀ (0, t) ∧ N (1, t) = u₁ (1, t) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set ρ : ℤˣ → ℝ → ℝ := fun ε t => Real.smoothTransition (((ε : ℤ) : ℝ) * t) with hρ
  set V : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    1 + (ρ 1 p.2 • (n 1 p.1 - 1) + ρ (-1) p.2 • (n (-1) p.1 - 1)) with hV
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    V p + ((1 - p.1) • (u₀ p - V (0, p.2)) + p.1 • (u₁ p - V (1, p.2))) with hN
  have hρs : ∀ ε, ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ ε p.2 := fun ε =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hns' : ∀ ε, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => n ε p.1 - 1) HeegaardFloer.strip := fun ε =>
    ((hns ε).comp contDiff_fst.contDiffOn fun p hp => hp.1).sub contDiffOn_const
  have hVs : ContDiffOn ℝ ∞ V HeegaardFloer.strip := contDiffOn_const.add
    (((hρs 1).contDiffOn.smul (hns' 1)).add ((hρs (-1)).contDiffOn.smul (hns' (-1))))
  have hVe : ∀ ε, EndLimit V (n ε) ε := fun ε => by
    refine (EndLimit.of_fst (hns ε) ε).congr (T₀ := 1) fun p _ hT => ?_
    have e₁ : ρ ε p.2 = 1 := Real.smoothTransition.one_of_one_le hT
    have e₂ : ρ (-ε) p.2 = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      push_cast
      linarith
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [hV, e₁, e₂]; module
    · rw [neg_neg] at e₂; simp only [hV, e₁, e₂]; module
  have hVc : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => V (c, p.2)) HeegaardFloer.strip := fun hcI =>
    hVs.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun p _ => ⟨hcI, mem_univ _⟩
  have hNs : ContDiffOn ℝ ∞ N HeegaardFloer.strip := hVs.add
    (((contDiff_const.sub contDiff_fst).contDiffOn.smul (hu₀s.contDiffOn.sub (hVc h0m))).add
      (contDiff_fst.contDiffOn.smul (hu₁s.contDiffOn.sub (hVc h1m))))
  have hNe : ∀ ε, EndLimit N (n ε) ε := fun ε => by
    have hs : ∀ {w : ℝ → ℝ} {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        ContDiff ℝ ∞ w → EndLimit f (fun _ => 0) ε →
        EndLimit (fun p => w p.1 • f p) (fun _ => 0) ε := fun hw hf =>
      (((EndLimit.of_fst hw.contDiffOn ε).prodMk hf).comp_contDiff
        (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.1 • a.2)
        (contDiff_fst.smul contDiff_snd)).congr_limit fun s _ => by ext v : 1; simp
    have h₀ : EndLimit (fun p => u₀ p - V (0, p.2)) (fun _ => 0) ε :=
      ((hu₀l ε).sub ((hVe ε).atEdge h0m)).congr_limit fun s _ => (sub_self _).symm
    have h₁ : EndLimit (fun p => u₁ p - V (1, p.2)) (fun _ => 0) ε :=
      ((hu₁l ε).sub ((hVe ε).atEdge h1m)).congr_limit fun s _ => (sub_self _).symm
    exact ((hVe ε).add ((hs (w := fun s => 1 - s) (contDiff_const.sub contDiff_id) h₀).add
      (hs (w := fun s => s) contDiff_id h₁))).congr_limit fun s _ => by simp
  have hsm : ∀ {t K : ℝ} {w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, 0 ≤ t → t ≤ 1 → ‖w‖ ≤ K →
      ‖t • w‖ ≤ K := fun {t K w} h0 h1 hw => by
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hw
  have hVn : ∀ p ∈ HeegaardFloer.strip, ‖V p - 1‖ ≤ 2 * κ ∧
      Commute (V p) (Gauge.mulI d) := by
    intro p hp
    refine ⟨?_, (Commute.one_left _).add_left
      ((commute_smul (((hn 1 p.1 hp.1).1).sub_left (Commute.one_left _)) _).add_left
        (commute_smul (((hn (-1) p.1 hp.1).1).sub_left (Commute.one_left _)) _))⟩
    simp only [hV, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ((add_le_add
      (hsm (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (hn 1 p.1 hp.1).2)
      (hsm (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hn (-1) p.1 hp.1).2)).trans_eq (two_mul κ).symm)
  have hNn : ∀ p ∈ HeegaardFloer.strip, ‖N p - 1‖ ≤ 8 * κ ∧
      Commute (N p) (Gauge.mulI d) ∧ IsUnit (N p) := by
    intro p hp
    obtain ⟨hv, hvI⟩ := hVn p hp
    obtain ⟨hv₀, hvI₀⟩ := hVn (0, p.2) ⟨h0m, mem_univ _⟩
    obtain ⟨hv₁, hvI₁⟩ := hVn (1, p.2) ⟨h1m, mem_univ _⟩
    have hd : ∀ {a b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖a - 1‖ ≤ κ →
        ‖b - 1‖ ≤ 2 * κ → ‖a - b‖ ≤ 3 * κ := fun {a b} ha hb =>
      (norm_sub_le_norm_sub_add_norm_sub a 1 b).trans
        ((add_le_add ha ((norm_sub_rev _ _).trans_le hb)).trans_eq (by ring))
    have h : ‖N p - 1‖ ≤ 8 * κ := by
      rw [show N p - 1 = (V p - 1) + ((1 - p.1) • (u₀ p - V (0, p.2)) +
        p.1 • (u₁ p - V (1, p.2))) by simp only [hN]; abel]
      refine (norm_add_le _ _).trans ((add_le_add hv ((norm_add_le _ _).trans (add_le_add
        (hsm (by linarith [hp.1.2]) (by linarith [hp.1.1]) (hd (hu₀ p).2 hv₀))
        (hsm hp.1.1 hp.1.2 (hd (hu₁ p).2 hv₁))))).trans_eq (by ring))
    refine ⟨h, hvI.add_left ((commute_smul ((hu₀ p).1.sub_left hvI₀) _).add_left
      (commute_smul ((hu₁ p).1.sub_left hvI₁) _)), ?_⟩
    have := (Units.oneSub (1 - N p) (lt_of_le_of_lt
      ((norm_sub_rev _ _).trans_le h) hκ)).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at this
  exact ⟨N, hNs, hNn, hNe, fun t => ⟨by simp only [hN]; module, by simp only [hN]; module⟩⟩

/-- **The frames of the edges** of a continuous family vary continuously, uniformly on the
strip. -/
theorem isSupContinuous_edgeFrame {T : Set X} {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {c : ℝ} (hF : ExtendsLocallyAlong T frame) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) (hcI : c ∈ Icc (0 : ℝ) 1)
    (hT : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, (r τ).map (c, t) ∈ T) (hx : x ∈ T) (hy : y ∈ T) :
    IsSupContinuous (fun τ => edgeFrame (r τ) frame c) (Icc 0 1) := by
  have hcs : ∀ q : ℝ × ℝ, (c, q.2) ∈ HeegaardFloer.strip := fun q => ⟨hcI, mem_univ _⟩
  have heq : ∀ {z : X} {O : Set X} {f : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      O ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      (∀ w ∈ T ∩ O, (chartDeriv z w).comp ((frame w).restrictScalars ℝ) =
        f (extChartAt 𝓘(ℝ, Fin d → ℂ) z w)) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, (r τ).map (c, p.2) ∈ O →
      edgeFrame (r τ) frame c p = Ring.inverse ((r τ).frameInChart z (c, p.2)) *
        f (extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map (c, p.2))) := by
    intro z O f hOs hfF τ hτ p hp
    rw [← hfF _ ⟨hT τ hτ p.2, hp⟩, ← frameInChart_mul_edgeFrame (hr τ hτ) hcI z p, ← mul_assoc,
      Ring.inverse_mul_cancel _ (frameInChart_inverse ((hr τ hτ).2.1 _ (hcs p)) (hOs hp)),
      one_mul]
  have himg : ∀ {z : X} {O : Set X}, IsOpen O → O ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      IsOpen (extChartAt 𝓘(ℝ, Fin d → ℂ) z '' O) := fun {z O} hO hOs => by
    simpa using (chartAt (Fin d → ℂ) z).isOpen_image_of_subset_source hO
      (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  refine isSupContinuous_of_uniform_ends ?_ fun σ ε hε => ?_
  · rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    set z := (r τ).map (c, p.2)
    obtain ⟨O, hO, hzO, hOs, f, hf, hfF⟩ := hF z (hT τ hτ p.2)
    set G : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun a => (a.1, c, a.2.2)
    have hG : ContinuousWithinAt G (Icc 0 1 ×ˢ HeegaardFloer.strip) (τ, p) :=
      (by fun_prop : Continuous G).continuousWithinAt
    have hGm : MapsTo G (Icc 0 1 ×ˢ HeegaardFloer.strip) (Icc 0 1 ×ˢ HeegaardFloer.strip) :=
      fun a ha => ⟨ha.1, hcs a.2⟩
    have hmap : ContinuousWithinAt (fun a => (r (G a).1).map (G a).2)
        (Icc 0 1 ×ˢ HeegaardFloer.strip) (τ, p) :=
      ContinuousWithinAt.comp (g := fun b : ℝ × (ℝ × ℝ) => (r b.1).map b.2)
        (continuousOn_map_family hc _ (hGm ⟨hτ, hp⟩)) hG hGm
    have hfr : ContinuousWithinAt (fun a => (r (G a).1).frameInChart z (G a).2)
        (Icc 0 1 ×ˢ HeegaardFloer.strip) (τ, p) :=
      ContinuousWithinAt.comp (g := fun b : ℝ × (ℝ × ℝ) => (r b.1).frameInChart z b.2)
        (continuousWithinAt_frameInChart_family hc (hGm ⟨hτ, hp⟩) (hOs hzO)) hG hGm
    obtain ⟨u, hu⟩ := frameInChart_inverse ((hr τ hτ).2.1 _ (hcs p)) (hOs hzO)
    refine ((u.continuousAt_ringInverse.comp_continuousWithinAt_of_eq hfr hu.symm).clm_comp
      ((hf.continuousOn.continuousAt ((himg hO hOs).mem_nhds
        (mem_image_of_mem _ hzO))).comp_continuousWithinAt_of_eq
          ((continuousAt_extChartAt z).comp_continuousWithinAt_of_eq hmap rfl)
          rfl)).congr_of_eventuallyEq
      ?_ (heq hOs hfF τ hτ p hzO)
    filter_upwards [self_mem_nhdsWithin, hmap.preimage_mem_nhdsWithin (hO.mem_nhds hzO)]
      with a ha ha'
    exact heq hOs hfF a.1 ha.1 a.2 ha'
  · obtain ⟨z, hzT, hu, he⟩ : ∃ z, z ∈ T ∧ StripRep.HasUniformEnd r z σ ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [⟨y, hy, hc.2.2.2, fun τ hτ => (hr τ hτ).2.2.2.2.2.2⟩,
        ⟨x, hx, hc.2.2.1, fun τ hτ => (hr τ hτ).2.2.2.2.2.1⟩]
    obtain ⟨l, hl, hlu, hlR⟩ := exists_frame_end hc hu he
    obtain ⟨O, hO, hzO, hOs, f, hf, hfF⟩ := hF z hzT
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (himg hO hOs) (e z) (mem_image_of_mem _ hzO)
    set Φ : ℝ × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) →
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun b => Ring.inverse b.2.2 * f b.2.1
    have hcen : ContinuousOn (fun a : ℝ => (e z, l (a, c))) (Icc 0 1) :=
      continuousOn_const.prodMk (hl.comp (continuous_id.prodMk continuous_const).continuousOn
        fun a ha => ⟨ha, hcI⟩)
    obtain ⟨δ, hδ, hΦ⟩ := exists_dist_lt_of_continuousWithinAt isCompact_Icc hcen (f := Φ)
      (fun a ha => by
        obtain ⟨u, hu⟩ := hlu (a, c) ⟨ha, hcI⟩
        exact ((u.continuousAt_ringInverse.comp_of_eq continuous_snd.snd.continuousAt
          hu.symm).clm_comp ((hf.continuousOn.continuousAt ((himg hO hOs).mem_nhds
            (mem_image_of_mem _ hzO))).comp_of_eq continuous_snd.fst.continuousAt rfl)
          ).continuousWithinAt) (half_pos hε)
    obtain ⟨R, hR⟩ := hlR (min δ (ρ / 2)) (lt_min hδ (half_pos hρ))
    have key : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        dist (edgeFrame (r τ) frame c p) (Φ (τ, e z, l (τ, c))) < ε / 2 := by
      intro τ hτ p hpR
      obtain ⟨h₀, h₁, h₂⟩ := hR τ hτ (c, p.2) (hcs p) hpR
      obtain ⟨w, hwO, hw⟩ : e ((r τ).map (c, p.2)) ∈ e '' O := hball (mem_ball_iff_norm.2
        ((h₁.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)))
      rw [heq hOs hfF τ hτ p (by rwa [← e.injOn (hOs hwO) h₀ hw])]
      exact hΦ τ hτ (e ((r τ).map (c, p.2)), (r τ).frameInChart z (c, p.2))
        ((max_le h₁ h₂).trans (min_le_left _ _))
    refine ⟨R, fun τ hτ s _ t t' ht ht' => ?_⟩
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans ((add_le_add (key τ hτ (s, t) ht).le
      (key τ hτ (s, t') ht').le).trans_eq (add_halves ε))

/-- At an end the frames of a continuous family have limits that are continuous in the parameter
and in `s`. -/
theorem exists_family_endLimit (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) {z : X} {σ : ℤˣ}
    (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) :
    ∃ l : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContinuousOn l (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsUnit (l a)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, EndLimit ((r τ).frameInChart z) (fun s => l (τ, s)) σ ∧
        ∃ R : ℝ, ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
          (r τ).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  obtain ⟨l, hl, hlu, hlR⟩ := exists_frame_end hc hu he
  refine ⟨l, hl, hlu, fun τ hτ => ?_⟩
  obtain ⟨R, l', hR, -, -, hl', -⟩ := exists_rep_end (hr τ hτ) (he τ hτ)
  refine ⟨hl'.congr_limit fun s hs => ?_, R, hR⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨T₁, h₁⟩ := hlR (ε / 2) (half_pos hε)
  obtain ⟨T₂, h₂⟩ := hl'.exists_norm_sub_le (half_pos hε)
  set T := ((σ : ℤ) : ℝ) * max T₁ T₂
  have e : ((σ : ℤ) : ℝ) * T = max T₁ T₂ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [T]
  have hp : (s, T) ∈ HeegaardFloer.strip := ⟨hs, mem_univ _⟩
  have a₁ := (h₁ τ hτ (s, T) hp ((le_max_left _ _).trans e.ge)).2.2
  have a₂ := h₂ (s, T) hp ((le_max_right _ _).trans e.ge)
  rw [← dist_eq_norm, dist_comm] at a₁
  rw [← dist_eq_norm] at a₂
  exact (dist_triangle _ _ _).trans ((add_le_add a₁ a₂).trans_eq (add_halves ε))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- The structures in the frames of a continuous family vary continuously, uniformly on the
strip. -/
theorem isSupContinuous_frameStructure (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) :
    IsSupContinuous (fun τ => frameStructure (r τ)) (Icc 0 1) := by
  obtain ⟨J, hJ, hJI⟩ : ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
        ∀ s q, GLUB.flatPath J s q = Gauge.mulI d :=
    ⟨_, ComplexStructurePath.isAlmostComplexPath_smul_I, fun s q => rfl⟩
  have hJc : ∀ z : X, ContinuousOn
      (fun a : ℝ × (ℝ × (Fin d → ℂ)) => coefficients ((fun _ : ℝ => J) a.1) z a.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) :=
    continuousOn_coefficients_of_continuousOn continuousOn_const fun _ _ => hJ
  have h : IsSupContinuous (fun τ => lead (r τ) J) (Icc 0 1) :=
    isSupContinuous_lead (J := fun _ : ℝ => J) (g := fun τ => τ) continuousOn_id (mapsTo_id _)
      hr hc hJc isCompact_Icc
  refine h.congr fun τ _ p _ => ?_
  show frameStructure (r τ) p = lead (r τ) J p
  rw [lead, hJI, frameStructure]

variable {F : FramedTori (d := d) Tα Tβ} {τ₀ : ℝ} {k : ℤ}
  {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A gauge, its inverse and `i` are bounded. -/
theorem IsGauge.exists_norm_bound {r : StripRep d X} (hr : r.IsOver φ)
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsGauge F r x y k G) :
    ∃ C : ℝ, 1 ≤ C ∧ ‖Gauge.mulI d‖ ≤ C ∧
      ∀ p ∈ HeegaardFloer.strip, ‖G p‖ ≤ C ∧ ‖Ring.inverse (G p)‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (hG.hasBoundedDeriv hr).1.2 0
  obtain ⟨C₂, hC₂⟩ := (hG.hasBoundedDeriv hr).2.2 0
  refine ⟨max 1 (max (max C₁ C₂) ‖Gauge.mulI d‖), le_max_left _ _,
    (le_max_right _ _).trans (le_max_right _ _), fun p hp => ?_⟩
  have a₁ := hC₁ p hp
  have a₂ := hC₂ p hp
  rw [norm_iteratedFDerivWithin_zero] at a₁ a₂
  exact ⟨a₁.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
    a₂.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The factor on an edge.** A field that intertwines `i` with the structure and is near a field
equal to the frame of the edge of another representative is carried to the frame of the edge by a
factor near one, whose limits are read off the limits of the frames. -/
theorem exists_edgeFactor {r r₀ : StripRep d X} (hr : r.IsOver φ) (hr₀ : r₀.IsOver φ) {T : Set X}
    {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hf : ExtendsLocallyAlong T f)
    (hb : ∀ q ∈ T, Function.Bijective (f q)) {c : ℝ} (hcI : c ∈ Icc (0 : ℝ) 1)
    (hT : ∀ t, r.map (c, t) ∈ T) {G P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hedge : ∀ t v, r₀.frame (c, t) (G (c, t) v) = f (r₀.map (c, t)) v) {C ζ ζ' : ℝ}
    (hclose : ∀ p ∈ HeegaardFloer.strip, ‖edgeFrame r f c p - edgeFrame r₀ f c p‖ ≤ ζ)
    (hPs : ContDiffOn ℝ ∞ P HeegaardFloer.strip)
    (hP : ∀ p ∈ HeegaardFloer.strip, IsUnit (P p) ∧
      frameStructure r p * P p = P p * Gauge.mulI d ∧ ‖Ring.inverse (P p)‖ ≤ C ∧
      ‖P p - G p‖ ≤ ζ')
    {z : ℤˣ → X} {l π : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hz : ∀ ε, z ε ∈ T)
    (he : ∀ ε, r.HasEnd (z ε) ε)
    (hl : ∀ ε, EndLimit (r.frameInChart (z ε)) (l ε) ε ∧ ∃ R : ℝ, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((ε : ℤ) : ℝ) * p.2 → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (z ε)).source)
    (hlu : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l ε s)) (hπ : ∀ ε, EndLimit P (π ε) ε)
    (hπu : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (π ε s)) :
    ∃ u : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ u ∧
      (∀ p, Commute (u p) (Gauge.mulI d) ∧ ‖u p - 1‖ ≤ C * (ζ + ζ')) ∧
      (∀ ε, EndLimit u (fun _ => Ring.inverse (π ε c) *
        (Ring.inverse (l ε c) * (f (z ε)).restrictScalars ℝ)) ε) ∧
      ∀ t v, r.frame (c, t) ((P (c, t) * u (c, t)) v) = f (r.map (c, t)) v := by
  have hcs : ∀ q : ℝ × ℝ, (c, q.2) ∈ HeegaardFloer.strip := fun q => ⟨hcI, mem_univ _⟩
  refine ⟨fun p => Ring.inverse (P (c, p.2)) * edgeFrame r f c p, ?_, fun p => ⟨?_, ?_⟩,
    fun ε => ?_, fun t v => ?_⟩
  · exact (contDiffOn_univ.1 (contDiffOn_inverse (hPs.comp
      (contDiff_const.prodMk contDiff_snd).contDiffOn fun q _ => hcs q)
        fun q _ => (hP _ (hcs q)).1)).clm_comp (contDiff_edgeFrame hf hr hcI hT)
  · exact commute_inverse_mul (hP _ (hcs p)).1 (hP _ (hcs p)).2.1
      (edgeFrame_spec hr hb hcI hT p).2
  · obtain ⟨hu, -, hi, hd⟩ := hP _ (hcs p)
    have he' : edgeFrame r₀ f c (c, p.2) = G (c, p.2) := by
      ext v : 1
      show r₀.coframe (c, p.2) (f (r₀.map (c, p.2)) v) = G (c, p.2) v
      rw [← hedge]
      exact DFunLike.congr_fun (hr₀.2.1 _ (hcs p)).2 _
    exact norm_inverse_mul_sub_one hu hi (he' ▸ hclose (c, p.2) (hcs p)) hd
  · obtain ⟨hl', R, hR⟩ := hl ε
    have hlim := endLimit_chart_frame hf hr hcI hT (hz ε) (he ε)
    rw [chartDeriv_self] at hlim
    have he' : EndLimit (edgeFrame r f c)
        (fun _ => Ring.inverse (l ε c) * (f (z ε)).restrictScalars ℝ) ε := by
      refine (((hl'.inverse (hlu ε)).atEdge hcI).mul hlim).congr
        (T₀ := R) (fun p _ hT' => ?_) |>.congr_limit fun s _ => ?_
      · rw [← frameInChart_mul_edgeFrame hr hcI, ← mul_assoc, Ring.inverse_mul_cancel _
          (frameInChart_inverse (hr.2.1 _ (hcs p)) (hR (c, p.2) (hcs p) hT')), one_mul]
      · rfl
    exact (((hπ ε).inverse (hπu ε)).atEdge hcI).mul he'
  · rw [← mul_assoc, Ring.mul_inverse_cancel _ (hP _ (hcs (c, t))).1, one_mul]
    exact DFunLike.congr_fun (hr.2.1 (c, t) (hcs (c, t))).1 _

/-- **Gauges of nearby members**, uniformly close to a given one. -/
theorem IsGauge.eventually_exists_gauge (hF : F.ExtendsLocally)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r x y)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hG₀ : IsGauge F (r τ₀) x y k G₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∃ G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsGauge F (r τ) x y k G ∧ ∀ p ∈ HeegaardFloer.strip, ‖G p - G₀ p‖ ≤ δ := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver (hr τ₀ hτ₀)
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two ends
  set z : ℤˣ → X := fun ε => if ε = 1 then y else x with hz
  set θ : ℤˣ → Fin d → ℝ := fun ε => if ε = 1 then shiftEnd k (F.angle y) else F.angle x with hθ
  set H : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun ε s =>
    (F.frameβ (z ε)).restrictScalars ℝ * TR.endRotation (θ ε) s with hH
  have hzI : ∀ ε, z ε ∈ Tα ∩ Tβ := fun ε => by
    simp only [hz]; split <;> assumption
  have hzE : ∀ ε, StripRep.HasUniformEnd r (z ε) ε ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd (z ε) ε) ∧
      ConvergesAtEnd (fun p => ((r τ₀).frameInChart (z ε) p).comp (G₀ p)) (H ε) ε := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [hz, hθ, hH, if_pos]
      exact ⟨hc.2.2.2, fun τ hτ => (hr τ hτ).2.2.2.2.2.2, hG₀.right⟩
    · simp only [hz, hθ, hH, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
      exact ⟨hc.2.2.1, fun τ hτ => (hr τ hτ).2.2.2.2.2.1, hG₀.left⟩
  have hHs : ∀ ε, ContDiffOn ℝ ∞ (H ε) (Icc 0 1) := fun ε =>
    contDiffOn_const.clm_comp (contDiffOn_rotation _)
  have hHu : ∀ ε s, IsUnit (H ε s) := fun ε s =>
    ((ContinuousLinearMap.isUnit_iff_bijective (f := (F.frameβ (z ε)).restrictScalars ℝ)).2
      (F.bijective_β _ (hzI ε).2)).mul
      (isUnit_endRotation _ s)
  have hθ1 : ∀ ε, TR.endRotation (θ ε) 1 = TR.endRotation (F.angle (z ε)) 1 := fun ε => by
    simp only [hθ, hz]
    split
    · exact endRotation_shiftEnd_one k _
    · rfl
  have hH0 : ∀ ε, H ε 0 = (F.frameβ (z ε)).restrictScalars ℝ := fun ε => by
    have : TR.endRotation (θ ε) 0 = 1 := by ext v i; simp
    simp only [hH, this, mul_one]
  have hH1 : ∀ ε, H ε 1 = (F.frameα (z ε)).restrictScalars ℝ := fun ε => by
    simp only [hH, hθ1]
    exact (ContinuousLinearMap.ext (F.rotation _ (hzI ε))).symm
  choose l hlc hlu hle using fun ε => exists_family_endLimit hr hc (hzE ε).1 (hzE ε).2.1
  set m : ℤˣ → ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun ε τ s =>
    Ring.inverse (l ε (τ, s)) * H ε s with hm
  have hlim₀ : ∀ ε, EndLimit G₀ (m ε τ₀) ε := fun ε => by
    obtain ⟨hl₀, R, hR⟩ := hle ε τ₀ hτ₀
    refine ((hl₀.inverse fun s hs => hlu ε (τ₀, s) ⟨hτ₀, hs⟩).mul (hG₀.endLimit_frameInChart_mul
      (hr τ₀ hτ₀) ((hzE ε).2.1 τ₀ hτ₀) (hHs ε) (hzE ε).2.2)).congr (T₀ := R) fun p hp hT => ?_
    show G₀ p = Ring.inverse _ * (_ * G₀ p)
    rw [← mul_assoc, Ring.inverse_mul_cancel _
      (frameInChart_inverse ((hr τ₀ hτ₀).2.1 p hp) (hR p hp hT)), one_mul]
  -- the constants
  obtain ⟨C, hC1, hI, hG₀n⟩ := hG₀.exists_norm_bound (hr τ₀ hτ₀)
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC1
  set ζ := min (1 / (64 * C ^ 4)) (δ / (65 * C ^ 4))
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hζ1 : C ^ 4 * ζ ≤ 1 / 64 := by
    calc C ^ 4 * ζ ≤ C ^ 4 * (1 / (64 * C ^ 4)) := by gcongr; exact min_le_left _ _
      _ = 1 / 64 := by field_simp
  have hζδ : 65 * C ^ 4 * ζ ≤ δ := by
    calc 65 * C ^ 4 * ζ ≤ 65 * C ^ 4 * (δ / (65 * C ^ 4)) := by
          gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  have hC3 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
  have hC23 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC1 (by norm_num)
  -- nearby the data are close
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖m ε τ s - m ε τ₀ s‖ ≤ ζ := by
    refine eventually_all.2 fun ε => ?_
    have hmc : ContinuousOn (Function.uncurry (m ε)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      refine ContinuousOn.clm_comp (fun a ha => ?_)
        ((hHs ε).continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2)
      obtain ⟨u, hu⟩ := hlu ε a ha
      exact u.continuousAt_ringInverse.comp_continuousWithinAt_of_eq (hlc ε a ha) hu.symm
    obtain ⟨v, hv, hv'⟩ := isCompact_Icc.mem_uniformity_of_prod hmc hτ₀
      (Metric.dist_mem_uniformity hζ)
    filter_upwards [hv] with τ hτ s hs
    exact (dist_eq_norm (m ε τ s) (m ε τ₀ s)) ▸ (hv' τ hτ s hs).le
  have h0T : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, (r τ).map (0, t) ∈ Tβ := fun τ hτ t =>
    (map_edge_mem (hr τ hτ) t).2
  have h1T : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, (r τ).map (1, t) ∈ Tα := fun τ hτ t =>
    (map_edge_mem (hr τ hτ) t).1
  filter_upwards [self_mem_nhdsWithin, hev,
    isSupContinuous_frameStructure hr hc τ₀ hτ₀ ζ hζ,
    isSupContinuous_edgeFrame hF.2 hr hc h0m h0T hxI.2 hyI.2 τ₀ hτ₀ ζ hζ,
    isSupContinuous_edgeFrame hF.1 hr hc h1m h1T hxI.1 hyI.1 τ₀ hτ₀ ζ hζ]
    with τ hτ hmn hjn hβn hαn
  have hrτ := hr τ hτ
  -- the projection to the intertwiners of the structures of `r τ`
  set j := frameStructure (r τ) with hj
  set P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => intertwinePart (j p) (G₀ p) with hP
  have hPI : ∀ p ∈ HeegaardFloer.strip, j p * P p = P p * Gauge.mulI d := fun p hp =>
    mul_intertwinePart (frameStructure_mul_self hrτ hp) _
  have hPn : ∀ p ∈ HeegaardFloer.strip, ‖P p - G₀ p‖ ≤ C ^ 2 * ζ ∧ IsUnit (P p) ∧
      ‖P p‖ ≤ 2 * C ∧ ‖Ring.inverse (P p)‖ ≤ 2 * C := by
    intro p hp
    have h : ‖P p - G₀ p‖ ≤ C ^ 2 * ζ := norm_intertwinePart_sub
      (hG₀.frameStructure_mul (hr τ₀ hτ₀) hp) (hjn p hp) (hG₀n p hp).1 hI
    obtain ⟨hu, hi⟩ := isUnit_and_norm_inverse_le (x := P p) (hG₀.isUnit hp) (hG₀n p hp).2 (by
      calc C * ‖P p - G₀ p‖ ≤ C * (C ^ 2 * ζ) := by gcongr
        _ = C ^ 3 * ζ := by ring
        _ ≤ 1 / 2 := by nlinarith)
    refine ⟨h, hu, ?_, hi⟩
    have := norm_le_norm_add_norm_sub' (P p) (G₀ p)
    nlinarith [(hG₀n p hp).1]
  have hPs : ContDiffOn ℝ ∞ P HeegaardFloer.strip :=
    (hG₀.contDiffOn.sub (((contDiffOn_frameStructure hrτ).clm_comp hG₀.contDiffOn).clm_comp
      contDiffOn_const)).const_smul _
  -- its limits and the factors at the ends
  set jl : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun ε s =>
    Ring.inverse (l ε (τ, s)) * Gauge.mulI d * l ε (τ, s) with hjl
  set π : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun ε s =>
    intertwinePart (jl ε s) (m ε τ₀ s) with hπ
  have hjle : ∀ ε, EndLimit j (jl ε) ε := fun ε => by
    obtain ⟨hl, R, hR⟩ := hle ε τ hτ
    exact ((((hl.inverse fun s hs => hlu ε (τ, s) ⟨hτ, hs⟩).mul
      (EndLimit.const (Gauge.mulI d) ε)).mul hl)).congr (T₀ := R) fun p hp hT =>
        frameStructure_eq hrτ hp (hR p hp hT)
  have hπe : ∀ ε, EndLimit P (π ε) ε := fun ε =>
    ((hlim₀ ε).sub (((hjle ε).mul (hlim₀ ε)).mul (EndLimit.const _ ε))).comp_contDiff
      (contDiff_const_smul _)
  have hπn : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, ‖π ε s - m ε τ₀ s‖ ≤ C ^ 2 * ζ ∧ IsUnit (π ε s) ∧
      ‖Ring.inverse (π ε s)‖ ≤ 2 * C := by
    intro ε s hs
    have h := ((hπe ε).sub (hlim₀ ε)).norm_limit_le (fun p hp => (hPn p hp).1) hs
    refine ⟨h, isUnit_and_norm_inverse_le
      ((hlu ε (τ₀, s) ⟨hτ₀, hs⟩).ringInverse.mul (hHu ε s))
      (((hlim₀ ε).inverse fun s hs => (hlu ε (τ₀, s) ⟨hτ₀, hs⟩).ringInverse.mul
        (hHu ε s)).norm_limit_le (fun p hp => (hG₀n p hp).2) hs) ?_⟩
    calc C * ‖π ε s - m ε τ₀ s‖ ≤ C * (C ^ 2 * ζ) := by gcongr
      _ = C ^ 3 * ζ := by ring
      _ ≤ 1 / 2 := by nlinarith
  have hκ : 2 * C * (ζ + C ^ 2 * ζ) ≤ 4 * C ^ 3 * ζ := by
    nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hC1 (show (3 : ℕ) ≠ 0 by norm_num)) hζ.le]
  set n : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun ε s =>
    Ring.inverse (π ε s) * m ε τ s with hn
  have hne : ∀ ε, EndLimit (fun p => n ε p.1) (n ε) ε := fun ε => by
    refine EndLimit.of_fst ((contDiffOn_inverse (hπe ε).contDiffOn_limit
      fun s hs => (hπn ε s hs).2.1).clm_comp ?_) ε
    exact (contDiffOn_inverse (hle ε τ hτ).1.contDiffOn_limit
      fun s hs => hlu ε (τ, s) ⟨hτ, hs⟩).clm_comp (hHs ε)
  have hnI : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, Commute (n ε s) (Gauge.mulI d) ∧
      ‖n ε s - 1‖ ≤ 4 * C ^ 3 * ζ := by
    intro ε s hs
    obtain ⟨hd, hu, hi⟩ := hπn ε s hs
    refine ⟨commute_inverse_mul (J := jl ε s) hu ?_ ?_, ?_⟩
    · have hd0 : ∀ q ∈ HeegaardFloer.strip, ‖j q * P q - P q * Gauge.mulI d‖ ≤ 0 := fun q hq => by
        rw [hPI q hq, sub_self, norm_zero]
      exact sub_eq_zero.1 (norm_le_zero_iff.1
        ((((hjle ε).mul (hπe ε)).sub ((hπe ε).mul (EndLimit.const _ ε))).norm_limit_le hd0 hs))
    · have hHI : Gauge.mulI d * H ε s = H ε s * Gauge.mulI d := by
        simp only [hH]
        rw [← mul_assoc, mul_assoc _ (TR.endRotation (θ ε) s), (commute_endRotation (θ ε) s).eq,
          ← mul_assoc]
        congr 1
        ext v : 1
        exact (map_smul (F.frameβ (z ε)) Complex.I v).symm
      simp only [hjl, hm]
      rw [mul_assoc, ← mul_assoc (l ε (τ, s)), Ring.mul_inverse_cancel _ (hlu ε (τ, s) ⟨hτ, hs⟩),
        one_mul, mul_assoc, hHI, ← mul_assoc]
    · exact (norm_inverse_mul_sub_one hu hi (hmn ε s hs) hd).trans hκ
  -- the factors on the edges
  have hP' : ∀ p ∈ HeegaardFloer.strip, IsUnit (P p) ∧ j p * P p = P p * Gauge.mulI d ∧
      ‖Ring.inverse (P p)‖ ≤ 2 * C ∧ ‖P p - G₀ p‖ ≤ C ^ 2 * ζ := fun p hp =>
    ⟨(hPn p hp).2.1, hPI p hp, (hPn p hp).2.2.2, (hPn p hp).1⟩
  obtain ⟨u₀, hu₀s, hu₀, hu₀l, hu₀e⟩ := exists_edgeFactor hrτ (hr τ₀ hτ₀) hF.2 F.bijective_β h0m
    (h0T τ hτ) hG₀.edge_zero hβn hPs hP' (fun ε => (hzI ε).2) (fun ε => (hzE ε).2.1 τ hτ)
    (fun ε => hle ε τ hτ) (fun ε s hs => hlu ε (τ, s) ⟨hτ, hs⟩) hπe fun ε s hs => (hπn ε s hs).2.1
  obtain ⟨u₁, hu₁s, hu₁, hu₁l, hu₁e⟩ := exists_edgeFactor hrτ (hr τ₀ hτ₀) hF.1 F.bijective_α h1m
    (h1T τ hτ) hG₀.edge_one hαn hPs hP' (fun ε => (hzI ε).1) (fun ε => (hzE ε).2.1 τ hτ)
    (fun ε => hle ε τ hτ) (fun ε s hs => hlu ε (τ, s) ⟨hτ, hs⟩) hπe fun ε s hs => (hπn ε s hs).2.1
  -- the factor
  obtain ⟨N, hNs, hNn, hNe, hNedge⟩ := exists_factor_near_one
    (fun ε => (hne ε).contDiffOn_limit) hnI hu₀s (fun p => ⟨(hu₀ p).1, (hu₀ p).2.trans hκ⟩)
    (fun ε => by simpa only [hn, hm, hH0] using hu₀l ε) hu₁s
    (fun p => ⟨(hu₁ p).1, (hu₁ p).2.trans hκ⟩)
    (fun ε => by simpa only [hn, hm, hH1] using hu₁l ε) (by nlinarith)
  have hend : ∀ ε, ConvergesAtEnd (fun p => ((r τ).frameInChart (z ε) p).comp (P p * N p))
      (H ε) ε := fun ε => by
    refine (((hle ε τ hτ).1.mul ((hπe ε).mul (hNe ε))).congr_limit fun s hs => ?_).convergesAtEnd
    simp only [hn, hm]
    rw [← mul_assoc (π ε s), Ring.mul_inverse_cancel _ (hπn ε s hs).2.1, one_mul, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hlu ε (τ, s) ⟨hτ, hs⟩), one_mul]
  refine ⟨fun p => P p * N p, ⟨hPs.clm_comp hNs, fun p hp =>
    ContinuousLinearMap.isUnit_iff_bijective.1 ((hPn p hp).2.1.mul (hNn p hp).2.2),
    fun p hp v => ?_, fun t v => ?_, fun t v => ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · have e : frameStructure (r τ) p * (P p * N p) = P p * N p * Gauge.mulI d := by
      rw [← mul_assoc, ← hj, hPI p hp, mul_assoc, ← (hNn p hp).2.1.eq, mul_assoc]
    have e' : (P p * N p) (Complex.I • v) = frameStructure (r τ) p ((P p * N p) v) :=
      (DFunLike.congr_fun e v).symm
    rw [e', frame_frameStructure hrτ hp]
  · rw [(hNedge t).1]
    exact hu₀e t v
  · rw [(hNedge t).2]
    exact hu₁e t v
  · simpa [hz, hθ, hH, ContinuousLinearMap.mul_def] using hend (-1)
  · simpa [hz, hθ, hH, ContinuousLinearMap.mul_def] using hend 1
  · obtain ⟨hd, -, hn', -⟩ := hPn p hp
    rw [show P p * N p - G₀ p = P p * (N p - 1) + (P p - G₀ p) by rw [mul_sub, mul_one]; abel]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul hn' (hNn p hp).1 (norm_nonneg _) (by positivity))) hd).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right (hC23.trans hC3) hζ.le]

/-- **Paths of gauges along a family.** Every nearby member has a gauge with the same shift that
is joined to the given one by a path of operators in gauges near the first operator. -/
theorem IsGauge.eventually_exists_gaugedPath (hF : F.ExtendsLocally)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r x y)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hG₀ : IsGauge F (r τ₀) x y k G₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∃ (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGauge F (r τ) x y k G ∧
        IsGaugedPath (F.angle x) (shiftEnd k (F.angle y)) Q B ∧
        EqOn (Q 0) G₀ HeegaardFloer.strip ∧ EqOn (B 0) (r τ₀).potential HeegaardFloer.strip ∧
        EqOn (Q 1) G HeegaardFloer.strip ∧ EqOn (B 1) (r τ).potential HeegaardFloer.strip ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
          ‖gaugedLead (Q σ) p - frameStructure (r τ₀) p‖ ≤ η ∧
            ‖B σ p - (r τ₀).potential p‖ ≤ η := by
  obtain ⟨δ, hδ, hpath⟩ := hG₀.exists_gaugedPath (hr τ₀ hτ₀) hη
  filter_upwards [self_mem_nhdsWithin, hG₀.eventually_exists_gauge hF hr hc hτ₀ hδ,
    isSupContinuous_potential continuousOn_id (mapsTo_id _) hc τ₀ hτ₀ δ hδ] with τ hτ hτG hτB
  obtain ⟨G, hG, hGn⟩ := hτG
  obtain ⟨Q, B, h⟩ := hpath (r τ) φ G (hr τ hτ) hG fun p hp => ⟨hGn p hp, hτB p hp⟩
  exact ⟨G, Q, B, hG, h⟩

end FloerAnalysis.Orientation
