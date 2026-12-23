/-
Functionals that annihilate the linearised equation of a disc and the motions of the circles vanish
along the strands that are not constant.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovingStrand
import Canon.Lemmas.FloerAnalysis.GenericCurves.OneStrand
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Functionals along a moving strand

Let a functional annihilate the linearised equation of a disc and the motions of the circles near a
flat crossing that is a point of the tuple at the first end.  If the disc leaves this point, the
functional vanishes on the fields along its strand near this end: the diameters meet at an angle of
one radian, and one is not a rational multiple of `π`.

## Main result

* `FloerAnalysis.GenericCurves.exists_eq_zero_of_moving`
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} {φ : OpenPartialHomeomorph S ℂ}

/-- A functional that kills the linearised equation of a disc and the motions of the circles near a
point of `x` kills, near the end at `x`, everything along the strand of the disc from this point,
if it is not constant. -/
theorem exists_eq_zero_of_moving (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b)
    (hφ : IsFlat a b φ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∉ strip ∨ q₀ ∈ openStrip)
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath _) ξ η) = 0) {c : S} (hc : c ∈ points x)
    (hmove : ∃ q ∈ strip, c ∉ points (stripForm u q))
    (hmotion : ∀ ε : ℤˣ, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ × ℝ → Fin d → ℂ,
      ContDiffOn ℝ ∞ σ strip ∧ (∃ T, ∀ q ∈ strip, T ≤ |q.2| → σ q = 0) ∧
      (∀ᶠ q in 𝓝[strip] q₀, σ q = 0) ∧ (∀ t : ℝ, σ (0, t) = 0) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => Ψ ((1, t), SymmetricProductSpace.map
        (shift φ fun z => s * motion (φ c) ε n z) (stripForm u (1, t)))) (σ (1, t)) 0) ∧
      ∀ hm : MemLp (linearExpr Φ (complexStructurePath _) (CR.rep ξ) σ) p (volume.restrict strip),
        l (hm.toLp _) = 0) :
    ∃ T : ℝ, ∀ f : ℂ → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ {ζ | ζ.im < T} →
      ∀ hm : MemLp (fun q => strandField Ψ
        (fun q z => moveIn φ (φ c) (7 / 8) z (stripForm u q)) q (f (planePoint q))) p
          (volume.restrict strip), l (hm.toLp _) = 0 := by
  have hcr := mem_crossings_of_mem_points hx hc
  have hball := hφ.closedBall_subset c hcr
  have hcs := hφ.mem_source c hcr
  have hat := hφ.mem_maximalAtlas
  have hxl := hφ.mem_lonePoint ha hx hc
  have hO : IsOpen (strandSet u φ (φ c) q₀) := isOpen_strandSet hball
  have hG := isStrand_moveIn ha hb hφ hcr hu hhol hsm q₀
  have hw1 : ∀ z ∈ closedBall (φ c) 1, φ.symm z ∈ Manifold3.circleSet a ↔
      ((z - φ c) * 1).im = 0 := by
    simpa only [mul_one] using hφ.fst c hcr
  have hq₀O : q₀ ∈ strip → planePoint q₀ ∉ strandSet u φ (φ c) q₀ := fun _ h => h.2 rfl
  have hst0 : ∀ t : ℝ, toStrip (t * I) = (0, t) := fun t => by simp [toStrip]
  have hst1 : ∀ t : ℝ, toStrip (1 + t * I) = (1, t) := fun t => by simp [toStrip]
  have hq₁ : ∀ t : ℝ, 1 + t * I ≠ planePoint q₀ := fun t ht => by
    have h1 : q₀.1 = 1 := by simpa using (congrArg re ht).symm
    rcases hq₀ with h2 | h2
    · exact h2 ⟨⟨by rw [h1]; exact zero_le_one, h1.le⟩, mem_univ _⟩
    · exact h2.1.2.ne h1
  obtain ⟨T, hT⟩ := (exists_subset_strandSet (q₀ := q₀) hball hu).1 hxl.1
  obtain ⟨C, hC⟩ := exists_bound_moveIn hat hball h hξ
  obtain ⟨L, hLl, hLb, hker⟩ := hG.exists_functional hO h hp hp' hhol hsm hends hξ
    (fun q hq hqO => hC q hq (stripForm_mem_of_mem_strandSet hq hqO)) hq₀O hl
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  have hclosed : ∀ r < 3 / 4, IsClosed {t : ℝ | 1 + t * I ∈ strandSet u φ (φ c) q₀ ∧
      ‖strandCoordinate u φ (φ c) (1 + t * I)‖ ≤ r} := fun r hr =>
    isClosed_setOf_norm_strandCoordinate_le ha hball hw1 (e := fun t : ℝ => 1 + t * I)
      (by fun_prop) hq₁ (fun t => by rw [hst1]; exact StripDisc.stripForm_mem_of_one hu t) hr
  have hne : ∀ {N : Set ℂ}, IsOpen N → N ⊆ strandSet u φ (φ c) q₀ →
      (N ∩ verticalStrip 0 1).Nonempty →
      ∃ ζ ∈ verticalClosedStrip 0 1, ζ ∈ N ∧ strandCoordinate u φ (φ c) ζ ≠ 0 :=
    fun hN hNO hne => by
      obtain ⟨ζ, hζ, h0⟩ := exists_strandCoordinate_ne_zero hhol hcs hmove hN hNO hne
      exact ⟨ζ, Ioo_subset_Icc_self hζ.2, hζ.1, h0⟩
  have hmem : ∀ t : ℝ, (⟨1 / 2, t⟩ : ℂ) ∈ verticalStrip 0 1 := fun t =>
    ⟨by norm_num, by norm_num⟩
  have hsmall : ∀ δ > 0, ∃ T : ℝ, ∀ t : ℝ, T < |t| → 1 + t * I ∈ strandSet u φ (φ c) q₀ →
      ‖strandCoordinate u φ (φ c) (1 + t * I)‖ < δ := fun δ hδ => by
    obtain ⟨h1, h2⟩ := exists_norm_strandCoordinate_lt hat hball hu hδ
    obtain ⟨T₁, hT₁⟩ := h1 hxl
    obtain ⟨T₂, hT₂⟩ : ∃ T₂ : ℝ, ∀ ζ ∈ strandSet u φ (φ c) q₀, T₂ < ζ.im →
        ‖strandCoordinate u φ (φ c) ζ‖ < δ := by
      by_cases hcy : c ∈ points y
      · obtain ⟨T₂, hT₂⟩ := h2 (hφ.mem_lonePoint ha hy hcy)
        exact ⟨T₂, fun ζ _ => hT₂ ζ⟩
      · obtain ⟨T₂, hT₂⟩ := hφ.eventually_notMem (q₀ := q₀) hu hy hcr hcy
        exact ⟨T₂, fun ζ hζ h => absurd h (hT₂ ζ hζ).not_gt⟩
    refine ⟨max |T₁| |T₂|, fun t ht htO => ?_⟩
    obtain ⟨h3, h4⟩ := max_lt_iff.1 ht
    have him : (1 + t * I : ℂ).im = t := by simp
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h4
      exact hT₂ _ htO (by rw [him]; exact (le_abs_self _).trans_lt h4)
    · rw [abs_of_nonpos h0] at h3
      exact hT₁ _ (by rw [him]; linarith [neg_abs_le T₁])
  have htop : (∀ᶠ t : ℝ in atTop, 1 + t * I ∉ strandSet u φ (φ c) q₀) ∨
      ∃ T' : ℝ, {ζ : ℂ | T' < ζ.im} ⊆ strandSet u φ (φ c) q₀ ∧
        ∃ ζ ∈ verticalClosedStrip 0 1, T' < ζ.im ∧ strandCoordinate u φ (φ c) ζ ≠ 0 := by
    by_cases hcy : c ∈ points y
    · obtain ⟨T', hT'⟩ := (exists_subset_strandSet (q₀ := q₀) hball hu).2
        (hφ.mem_lonePoint ha hy hcy).1
      exact .inr ⟨T', hT', hne (isOpen_Ioi.preimage continuous_im) hT'
        ⟨⟨1 / 2, T' + 1⟩, lt_add_one T', hmem _⟩⟩
    · obtain ⟨T', hT'⟩ := hφ.eventually_notMem (q₀ := q₀) hu hy hcr hcy
      refine .inl ((eventually_ge_atTop T').mono fun t ht htO => (hT' _ htO).not_ge ?_)
      simpa using ht
  have key := eq_zero_of_bumps (θ := 1) (r := 3 / 4) (T := T) (O := strandSet u φ (φ c) q₀)
    (a := strandCoordinate u φ (φ c)) (p := r) (C := ‖l‖ * |C|) (L := L)
    (by rw [one_div]; exact irrational_pi.inv) (by norm_num) hO hT
    ((continuousOn_strandCoordinate hat hball).mono inter_subset_left)
    (differentiableOn_strandCoordinate hat hball hhol)
    (fun ζ hζ => norm_strandCoordinate_lt hζ.1) (fun t ht => by
      have h1 := strandCoordinate_edge ha hball hw1 ht
        (by rw [hst1]; exact StripDisc.stripForm_mem_of_one hu t)
      rwa [mul_one] at h1)
    (fun t ht => by
      have h1 := strandCoordinate_edge hb hball (hφ.snd c hcr) ht
        (by rw [hst0]; exact StripDisc.stripForm_mem_of_zero hu t)
      rwa [ofReal_one, one_mul]) hclosed
    (hne (isOpen_Iio.preimage continuous_im) hT ⟨⟨1 / 2, T - 1⟩, sub_one_lt T, hmem _⟩) htop
    (by exact_mod_cast hp.le) hLb hker
    (fun ε => (hmotion ε).mono fun n ⟨σ, hσ, hσT, hσq₀, hσ0, hσ1, hlσ⟩ => by
      obtain ⟨hm, hmc, hmO⟩ := edgeMotion_props hat hball hsm hclosed hsmall ε n
      obtain ⟨χ, hχ, hχc, hχO, hχ0, hχ1⟩ := exists_extension_of_edge hO hm hmc hmO
      refine ⟨χ, hχ, hχc, hχO, hχ0, fun t ht => ?_, fun f hf => ?_⟩
      · rw [hχ1, edgeMotion, if_pos ht]
      · obtain ⟨hm', hLf⟩ := hLl f
        rw [hLf]
        refine hG.apply_eq_zero hO h hp hp' hhol hsm hends hξ hq₀O hl hχ hχc hχO hσ hσT hσq₀
          (fun t => ?_) (fun t => ?_) hlσ hf hm'
        · rw [hσ0, hχ0, map_zero]
        · rw [hχ1]
          refine eq_strandField_of_hasDerivAt ha hball hw1 (StripDisc.stripForm_mem_of_one hu t)
            (hq₁ t) (fun ht => hG.differentiableAt h hξ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ ?_)
            (hσ1 t)
          have h1 : planePoint (1, t) = 1 + t * I := by simp [planePoint]
          rwa [h1])
  refine ⟨T, fun f hf hfc hfT hm => ?_⟩
  have h1 := key ⟨f, hf, hfc, hfT.trans hT⟩ hfT
  obtain ⟨hm', hLf⟩ := hLl ⟨f, hf, hfc, hfT.trans hT⟩
  rw [hLf] at h1
  exact h1

end FloerAnalysis.GenericCurves
