/-
Two gauges along one representative on the triangle are joined by gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Change
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Uniqueness of gauges on the triangle

Two gauges differ by a change, which continues by one over the origin, so its winding vanishes
and the shifts agree.  It is first made one near the origin by a segment; then it is a change of
the strip, which is joined to one, and the path is pushed off the origin.  So the gauges are
joined, continuously with their inverses and their weighted potentials uniformly on the triangle.

## Main definitions

* `FarFloer.Signs.extendOne`: a field on the triangle continued by one.
* `FarFloer.Signs.GaugeJoined`: joined by a uniformly continuous path of gauges.

## Main results

* `FarFloer.Signs.IsTriangleGauge.shift_eq`: two gauges have the same shift.
* `FarFloer.Signs.IsTriangleGauge.exists_joined`: they are joined through a third.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field on the triangle, continued by one. -/
def extendOne (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  open Classical in if p ∈ triangleStrip then M p else 1

/-- On the triangle it is the field. -/
theorem extendOne_of_mem {p : ℝ × ℝ} (hp : p ∈ triangleStrip) : extendOne M p = M p :=
  if_pos hp

/-- Elsewhere it is one. -/
theorem extendOne_of_notMem {p : ℝ × ℝ} (hp : p ∉ triangleStrip) : extendOne M p = 1 :=
  if_neg hp

/-- A scalar leaves a product on the left. -/
theorem smul_mul_field (c : ℝ) (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    c • A * B = c • (A * B) :=
  ContinuousLinearMap.smul_comp c A B

/-- A scalar leaves a product on the right. -/
theorem mul_smul_field (c : ℝ) (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    A * c • B = c • (A * B) :=
  ContinuousLinearMap.ext fun w => map_smul A c (B w)

/-- A segment in the weighted potentials gives uniform continuity. -/
theorem isTriangleSupContinuous_of_weighted {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : Set ℝ}
    (h : IsSupContinuous (fun τ => triangleStrip.indicator fun p => triangleWeight p • S τ p) K) :
    IsTriangleSupContinuous S K := fun τ₀ hτ₀ ε hε => by
  filter_upwards [h τ₀ hτ₀ ε hε] with τ hτ p hp
  have := hτ p hp.1
  rwa [indicator_of_mem hp, indicator_of_mem hp,
    show triangleWeight p • S τ p - triangleWeight p • S τ₀ p =
      triangleWeight p • (S τ p - S τ₀ p) by module] at this

/-- A change is near one near the origin. -/
theorem IsTriangleChange.exists_near_one (hM : IsTriangleChange M) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ρ < 1 / 2 ∧ ∀ p ∈ triangleStrip, ‖p‖ < ρ → ‖M p - 1‖ ≤ η := by
  obtain ⟨T, hT⟩ := hM.corner.exists_norm_sub_le hη
  obtain ⟨ρ, hρ, hρ2, hlt⟩ := exists_cornerCoordinate_lt T
  refine ⟨ρ, hρ, hρ2, fun p hp hn => ?_⟩
  have hs : p.1 < 1 / 2 :=
    ((le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hn)).trans hρ2
  have h := hT (cornerCoordinate p) (cornerCoordinate_mem hp hs).1 (by
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    linarith [hlt p hp hn])
  rwa [cornerPoint_cornerCoordinate hp hs] at h

/-- A change of the strip that is one near the origin is a change of the triangle. -/
theorem isTriangleChange_of_isChange (hM : IsChange M) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ p ∈ strip, ‖p‖ < ρ → M p = 1) : IsTriangleChange M where
  contDiffOn := hM.contDiffOn.mono sdiff_subset
  isUnit p hp := hM.isUnit p hp.1
  commute p hp := hM.commute p hp.1
  edge p hp := hM.edge p hp.1
  endLimit := hM.endLimit
  corner := by
    obtain ⟨R, hR⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt hρ
    refine (EndLimit.const 1 (-1)).congr (T₀ := max R 1) fun q hq hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    exact h _ (cornerPoint_mem hq (by linarith [le_max_right R 1])).1.1
      (hR q (by linarith [le_max_left R 1]))

/-- A map of the strip to itself that collapses a neighbourhood of the origin, is the identity
outside a larger one and has bounded derivative. -/
theorem exists_collapse {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (C : ℝ), ContDiff ℝ ∞ g ∧ MapsTo g strip strip ∧
      (∀ p, ρ ≤ ‖p‖ → g p = p) ∧ (∀ p, ‖p‖ ≤ ρ / 2 → g p = 0) ∧ (∀ p, ‖g p‖ ≤ ‖p‖) ∧
      (∀ p, p.1 = 0 ∨ p.1 = 1 → (g p).1 = p.1) ∧ ∀ p, ‖fderiv ℝ g p‖ ≤ C := by
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (1 - β p) • p
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub β.contDiff).smul contDiff_id
  have hout : ∀ p : ℝ × ℝ, ρ ≤ ‖p‖ → g p = p := fun p hp => by
    simp [g, β.zero_of_le_dist (x := p) (by simpa [dist_zero_right] using hp)]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) ρ).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  refine ⟨g, max C 1, hg, fun p hp => ?_, hout, fun p hp => ?_, fun p => ?_, fun p hp => ?_,
    fun p => ?_⟩
  · have b0 : 0 ≤ β p := β.nonneg
    have b1 : β p ≤ 1 := β.le_one
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only [g, Prod.smul_fst, smul_eq_mul] <;>
      nlinarith [hp.1.1, hp.1.2]
  · simp [g, β.one_of_mem_closedBall (x := p) (by simpa [dist_zero_right] using hp)]
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 β.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg p) (by linarith [β.nonneg (x := p)])
  · rcases hp with h | h
    · simp [g, h]
    · rw [hout p (hρ1.trans (le_of_eq_of_le (by rw [h, norm_one]) (norm_fst_le p)))]
  · by_cases hp : ‖p‖ ≤ ρ
    · exact (hC p (by simpa using hp)).trans (le_max_left _ _)
    · have he : g =ᶠ[𝓝 p] fun q => q := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (not_le.1 hp)] with q hq
        exact hout q (le_of_lt hq)
      rw [he.fderiv_eq, fderiv_fun_id]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)

/-- A family of changes continuous with its derivatives stays so after a map with bounded
derivative. -/
theorem isSupContinuous_fderivWithin_comp {Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : Set ℝ} (hQ : ∀ t ∈ K, ContDiffOn ℝ ∞ (Q t) strip) (hc : IsSupContinuousC1 Q K)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (hm : MapsTo g strip strip) {C : ℝ}
    (hC : ∀ p, ‖fderiv ℝ g p‖ ≤ C) (u : ℝ × ℝ) :
    IsSupContinuous (fun t p => fderivWithin ℝ (fun q => Q t (g q)) strip p u) K := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have key : ∀ t ∈ K, ∀ p ∈ strip, fderivWithin ℝ (fun q => Q t (g q)) strip p u =
      (fderiv ℝ g p u).1 • fderivWithin ℝ (Q t) strip (g p) (1, 0) +
        (fderiv ℝ g p u).2 • fderivWithin ℝ (Q t) strip (g p) (0, 1) := fun t ht p hp => by
    have h := (((hQ t ht) (g p) (hm hp)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p
      ((hg.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt) hm
    rw [show (fun q => Q t (g q)) = Q t ∘ g from rfl,
      h.fderivWithin (uniqueDiffOn_strip p hp), ContinuousLinearMap.comp_apply, ← map_smul,
      ← map_smul, ← map_add]
    congr 1
    simp
  intro t₀ ht₀ ε hε
  set η := ε / (2 * (C * ‖u‖ + 1))
  have hη : 0 < η := by positivity
  filter_upwards [hc.2 (1, 0) t₀ ht₀ η hη, hc.2 (0, 1) t₀ ht₀ η hη, self_mem_nhdsWithin]
    with t h1 h2 ht p hp
  rw [key t ht p hp, key t₀ ht₀ p hp]
  set a := fderiv ℝ g p u
  have ha : ‖a‖ ≤ C * ‖u‖ :=
    ((fderiv ℝ g p).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hC p) (norm_nonneg u))
  rw [add_sub_add_comm,
    show ∀ (c : ℝ) (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), c • A - c • B = c • (A - B) from
      fun c A B => by module,
    show a.2 • fderivWithin ℝ (Q t) strip (g p) (0, 1) -
        a.2 • fderivWithin ℝ (Q t₀) strip (g p) (0, 1) =
      a.2 • (fderivWithin ℝ (Q t) strip (g p) (0, 1) -
        fderivWithin ℝ (Q t₀) strip (g p) (0, 1)) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc ‖a.1‖ * _ + ‖a.2‖ * _ ≤ C * ‖u‖ * η + C * ‖u‖ * η := by
        gcongr
        · exact (norm_fst_le a).trans ha
        · exact h1 _ (hm hp)
        · exact (norm_snd_le a).trans ha
        · exact h2 _ (hm hp)
    _ ≤ ε := by
        have : η * (2 * (C * ‖u‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k k' : ℤ}
  {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Joined by a path of gauges that is continuous, with the inverses and the weighted potentials,
uniformly on the triangle. -/
def GaugeJoined (F : FramedTriple (d := d) Tα Tβ Tγ) (r : StripRep d X) (x y v : X) (k : ℤ)
    (G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∃ Γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), EqOn (Γ 0) G triangleStrip ∧
    EqOn (Γ 1) G' triangleStrip ∧ (∀ σ ∈ Icc (0 : ℝ) 1, IsTriangleGauge F r x y v k (Γ σ)) ∧
    IsSupContinuous (fun σ => extendOne (Γ σ)) (Icc 0 1) ∧
    IsSupContinuous (fun σ => extendOne fun p => Ring.inverse (Γ σ p)) (Icc 0 1) ∧
    IsTriangleSupContinuous (fun σ => gaugePotential r (Γ σ)) (Icc 0 1)

/-- A gauge and its inverse are bounded. -/
theorem IsTriangleGauge.exists_bound (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) :
    ∃ C, ∀ p ∈ strip, ‖extendOne G p‖ ≤ C ∧ ‖extendOne (fun q => Ring.inverse (G q)) p‖ ≤ C := by
  obtain ⟨he, l, hlu, hl⟩ := hG.exists_endLimit hr hK
  obtain ⟨a, hau, ha⟩ := he (-1)
  obtain ⟨c, hcu, hc⟩ := he 1
  obtain ⟨C, hC⟩ := exists_bound_triangle hG.contDiffOn.continuousOn ha hc hl
  obtain ⟨C', hC'⟩ := exists_bound_triangle
    (contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).continuousOn
    (ha.inverse hau) (hc.inverse hcu) (hl.inverse hlu)
  refine ⟨max (max C C') ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖, fun p _ => ?_⟩
  by_cases h : p ∈ triangleStrip
  · rw [extendOne_of_mem h, extendOne_of_mem h]
    exact ⟨(hC p h).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hC' p h).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · rw [extendOne_of_notMem h, extendOne_of_notMem h]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- A gauge followed by a continuous path of changes is a continuous path of gauges. -/
theorem gaugeJoined_of_changes (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K)
    (hG' : IsTriangleGauge F r x y v k G')
    {C : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hC : ∀ σ ∈ Icc (0 : ℝ) 1, IsTriangleChange (C σ))
    (hc : IsSupContinuous (fun σ => extendOne (C σ)) (Icc 0 1))
    (hd : IsSupContinuous (fun σ => triangleStrip.indicator fun p =>
      triangleWeight p • dbarField (C σ) p) (Icc 0 1))
    (hdb : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ B, ∀ p ∈ triangleStrip,
      ‖triangleWeight p • dbarField (C σ) p‖ ≤ B)
    {G₀ G₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h0 : EqOn (fun p => G' p * C 0 p) G₀ triangleStrip)
    (h1 : EqOn (fun p => G' p * C 1 p) G₁ triangleStrip) :
    GaugeJoined F r x y v k G₀ G₁ := by
  obtain ⟨B, hB⟩ := hG'.exists_bound hr hK
  have hu : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (extendOne (C σ) p) := fun σ hσ p _ => by
    by_cases h : p ∈ triangleStrip
    · rw [extendOne_of_mem h]; exact (hC σ hσ).isUnit p h
    · rw [extendOne_of_notMem h]; exact isUnit_one
  have hCb : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ b, ∀ p ∈ strip,
      ‖extendOne (C σ) p‖ ≤ b ∧ ‖Ring.inverse (extendOne (C σ) p)‖ ≤ b := fun σ hσ => by
    have h := hC σ hσ
    obtain ⟨b, hb⟩ := h.exists_bound
    obtain ⟨b', hb'⟩ := exists_bound_triangle
      (contDiffOn_inverse h.contDiffOn h.isUnit).continuousOn
      ((h.endLimit (-1)).inverse fun _ _ => isUnit_one)
      ((h.endLimit 1).inverse fun _ _ => isUnit_one) (h.corner.inverse fun _ _ => isUnit_one)
    refine ⟨max (max b b') ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖, fun p _ => ?_⟩
    by_cases hp : p ∈ triangleStrip
    · rw [extendOne_of_mem hp]
      exact ⟨(hb p hp).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hb' p hp).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · rw [extendOne_of_notMem hp, Ring.inverse_one]
      exact ⟨le_max_right _ _, le_max_right _ _⟩
  have hci : IsSupContinuous (fun σ p => Ring.inverse (extendOne (C σ) p)) (Icc 0 1) :=
    hc.inverse hu fun σ hσ => (hCb σ hσ).imp fun b hb p hp => (hb p hp).2
  have bI : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ b, ∀ p ∈ strip, ‖Ring.inverse (extendOne (C σ) p)‖ ≤ b :=
    fun σ hσ => (hCb σ hσ).imp fun b hb p hp => (hb p hp).2
  have bC : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ b, ∀ p ∈ strip, ‖extendOne (C σ) p‖ ≤ b :=
    fun σ hσ => (hCb σ hσ).imp fun b hb p hp => (hb p hp).1
  refine ⟨fun σ p => G' p * C σ p, h0, h1, fun σ hσ => hG'.mul_change hr (hC σ hσ), ?_, ?_, ?_⟩
  · refine ((isSupContinuous_const (extendOne G')).mul hc
      (fun _ _ => ⟨B, fun p hp => (hB p hp).1⟩) bC).congr fun σ _ p _ => ?_
    by_cases h : p ∈ triangleStrip
    · simp only [extendOne_of_mem h]
    · simp only [extendOne_of_notMem h, mul_one]
  · refine (hci.mul (isSupContinuous_const (extendOne fun q => Ring.inverse (G' q))) bI
      (fun _ _ => ⟨B, fun p hp => (hB p hp).2⟩)).congr fun σ hσ p _ => ?_
    by_cases h : p ∈ triangleStrip
    · obtain ⟨g, hg⟩ := hG'.isUnit h
      obtain ⟨m, hm⟩ := (hC σ hσ).isUnit p h
      simp only [extendOne_of_mem h, ← hg, ← hm, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev]
    · simp only [extendOne_of_notMem h, Ring.inverse_one, mul_one]
  · obtain ⟨b₀, hb₀⟩ := (hG'.isTrianglePotential hr hK).exists_bound
    set S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
      triangleStrip.indicator fun p => triangleWeight p • gaugePotential r G' p
    have hS₀ : ∀ p ∈ strip, ‖S₀ p‖ ≤ |b₀| := fun p _ => by
      by_cases h : p ∈ triangleStrip
      · simp only [S₀, indicator_of_mem h]
        exact (hb₀ p h).trans (le_abs_self _)
      · simp [S₀, indicator_of_notMem h]
    have bd : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ b, ∀ p ∈ strip, ‖triangleStrip.indicator
        (fun q => triangleWeight q • dbarField (C σ) q) p + S₀ p * extendOne (C σ) p‖ ≤ b :=
      fun σ hσ => by
        obtain ⟨b, hb⟩ := hdb σ hσ
        obtain ⟨b', hb'⟩ := bC σ hσ
        refine ⟨|b| + |b₀| * b', fun p hp => (norm_add_le _ _).trans (add_le_add ?_
          ((norm_mul_le _ _).trans
            (mul_le_mul (hS₀ p hp) (hb' p hp) (norm_nonneg _) (abs_nonneg _))))⟩
        by_cases h : p ∈ triangleStrip
        · rw [indicator_of_mem h]
          exact (hb p h).trans (le_abs_self _)
        · simp [indicator_of_notMem h]
    refine isTriangleSupContinuous_of_weighted ((hci.mul
      (hd.add ((isSupContinuous_const S₀).mul hc (fun _ _ => ⟨|b₀|, hS₀⟩) bC)) bI bd).congr
        fun σ hσ p _ => ?_)
    by_cases h : p ∈ triangleStrip
    · simp only [S₀, indicator_of_mem h, extendOne_of_mem h]
      rw [gaugePotential_mul_triangle hr hG' (hC σ hσ).contDiffOn (hC σ hσ).isUnit
        (fun q _ => rfl) h, smul_mul_field,
        show ∀ (c : ℝ) (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), c • A + c • B = c • (A + B) from
          fun c A B => by module, mul_smul_field]
    · simp [S₀, indicator_of_notMem h]

namespace IsTriangleGauge

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Two gauges agree on the edges. -/
theorem edge_eq (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsTriangleGauge F r x y v k' G') {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (he : p.1 = 0 ∨ p.1 = 1) : G p = G' p := by
  ext w : 1
  have h : r.frame p (G p w) = r.frame p (G' p w) := by
    obtain ⟨s, t⟩ := p
    rcases he with h | h <;> simp only at h <;> subst h
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · rw [hG.edge_lower t ht, hG'.edge_lower t ht]
      · exact absurd (by rw [ht]; rfl) hp.2
      · rw [hG.edge_upper t ht, hG'.edge_upper t ht]
    · rw [hG.edge_one, hG'.edge_one]
  have e : ∀ u, r.coframe p (r.frame p u) = u := fun u => DFunLike.congr_fun (hr.2.1 p hp).2 u
  rw [← e (G p w), h, e]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The field by which two gauges differ commutes with `i`. -/
theorem commute_div (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsTriangleGauge F r x y v k' G') {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    Commute (Ring.inverse (G' p) * G p) (FloerAnalysis.Gauge.mulI d) := by
  show _ * _ = _ * _
  rw [mul_assoc, ← hG.frameStructure_mul hr hp, ← mul_assoc,
    hG'.inverse_mul_frameStructure hr hp, mul_assoc]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The field by which two gauges differ, at the three corners. -/
theorem endLimits_div (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsTriangleGauge F r x y v k' G') :
    EndLimit (fun p => Ring.inverse (G' p) * G p) (fun _ => 1) (-1) ∧
      EndLimit (fun p => Ring.inverse (G' p) * G p) (zeroRotation d (k' - k)) 1 ∧
      EndLimit (fun q => Ring.inverse (G' (cornerPoint q)) * G (cornerPoint q)) (fun _ => 1)
        (-1) := by
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨hx, hv, hy⟩ := hG.endLimits_chart hr
  obtain ⟨hx', hv', hy'⟩ := hG'.endLimits_chart hr
  obtain ⟨T, ε, hT, hε, -, hcx, hcv, hcy⟩ := exists_triangle_charts hr
  obtain ⟨R, hR⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt hε
  have hu : ∀ {A B : Set X} (H : FramedTori (d := d) A B) {z : X}, z ∈ B →
      IsUnit ((H.frameβ z).restrictScalars ℝ) := fun H z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (H.bijective_β z hz)
  have hdiv : ∀ {z : X} {p : ℝ × ℝ}, p ∈ triangleStrip →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      Ring.inverse (G' p) * G p =
        Ring.inverse (r.frameInChart z p * G' p) * (r.frameInChart z p * G p) :=
      fun {z p} hp hz => by
    obtain ⟨a, ha⟩ := frameInChart_inverse (hr.2.1 p hp) hz
    obtain ⟨g, hg⟩ := hG'.isUnit hp
    rw [← ha, ← hg, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
      Units.val_mul, mul_assoc, ← mul_assoc (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      Units.inv_mul, one_mul]
  have hlim : ∀ {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (θ θ' : Fin d → ℝ) (s : ℝ), IsUnit B →
      Ring.inverse (B * FloerAnalysis.TR.endRotation θ' s) *
          (B * FloerAnalysis.TR.endRotation θ s) =
        FloerAnalysis.TR.endRotation (θ - θ') s := fun {B} θ θ' s hB => by
    rw [show B * FloerAnalysis.TR.endRotation θ s = B * FloerAnalysis.TR.endRotation θ' s *
        FloerAnalysis.TR.endRotation (θ - θ') s by
        rw [mul_assoc, ← endRotation_add, add_sub_cancel],
      Ring.inverse_mul_cancel_left _ _ (hB.mul (isUnit_endRotation θ' s))]
  refine ⟨(((hx'.inverse fun s _ => (hu F.ab hxI.2).mul (isUnit_endRotation _ s)).mul hx).congr
      (T₀ := max T 1) fun p hp hpT => ?_).congr_limit fun s _ => ?_,
    (((hv'.inverse fun s _ => (hu F.ac hvI.2).mul (isUnit_endRotation _ s)).mul hv).congr
      (T₀ := max T 1) fun p hp hpT => ?_).congr_limit fun s _ => ?_,
    (((hy'.inverse fun s _ => (hu F.bc hyI.2).mul (isUnit_endRotation _ s)).mul hy).congr
      (T₀ := max R 1) fun q hq hqT => ?_).congr_limit fun s _ => ?_⟩
  · have hm := mem_triangleStrip_of_end (σ := -1) hp
      (lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right T 1)) hpT)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hpT
    exact hdiv hm (hcx p hm (by linarith [le_max_left T 1]))
  · beta_reduce
    rw [hlim _ _ s (hu F.ab hxI.2), sub_self]
    exact (endRotation_zero_left s).symm
  · have hm := mem_triangleStrip_of_end (σ := 1) hp
      (lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right T 1)) hpT)
    simp only [Units.val_one, Int.cast_one, one_mul] at hpT
    exact hdiv hm (hcv p hm (by linarith [le_max_left T 1]))
  · beta_reduce
    rw [hlim _ _ s (hu F.ac hvI.2)]
    show FloerAnalysis.TR.endRotation _ s = FloerAnalysis.TR.endRotation _ s
    congr 1
    rw [shiftEnd_eq_add k, shiftEnd_eq_add k']
    funext i
    simp only [shiftEnd, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> push_cast <;> ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hqT
    have hm := (cornerPoint_mem hq (show q.2 < 0 by linarith [le_max_right R 1])).1
    exact hdiv hm (hcy _ hm (hR q (by linarith [le_max_left R 1])))
  · beta_reduce
    rw [hlim _ _ s (hu F.bc hyI.2), sub_self]
    exact (endRotation_zero_left s).symm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Two gauges have the same shift.** -/
theorem shift_eq (hd : 0 < d) (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F r x y v k G)
    (hG' : IsTriangleGauge F r x y v k' G') : k = k' := by
  obtain ⟨hl, hR, hc⟩ := hG.endLimits_div hr hG'
  set M := fun p => Ring.inverse (G' p) * G p with hMdef
  have hMs : ContDiffOn ℝ ∞ M triangleStrip :=
    (contDiffOn_inverse hG'.contDiffOn fun p hp => hG'.isUnit hp).clm_comp hG.contDiffOn
  have hext : ∀ {σ : ℤˣ} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, EndLimit M l σ →
      EndLimit (extendOne M) l σ := fun {σ l} h => h.congr (T₀ := 1) fun p hp hT =>
    extendOne_of_mem (mem_triangleStrip_of_end hp (lt_of_lt_of_le one_pos hT))
  -- continuity at the origin uses only the corner
  have hcont : ContinuousOn (extendOne M) strip := by
    refine fun p hp => ?_
    by_cases h : p = 0
    · subst h
      refine Metric.continuousWithinAt_iff'.2 fun η hη => ?_
      obtain ⟨T, hT⟩ := hc.exists_norm_sub_le (half_pos hη)
      obtain ⟨ρ, hρ, hρ2, hlt⟩ := exists_cornerCoordinate_lt T
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ)] with q hq hqρ
      rw [extendOne_of_notMem (p := (0 : ℝ × ℝ)) fun h => h.2 rfl, dist_eq_norm]
      by_cases hqt : q ∈ triangleStrip
      · have hn : ‖q‖ < ρ := by simpa [dist_zero_right] using hqρ
        have hs : q.1 < 1 / 2 :=
          ((le_abs_self q.1).trans_lt ((norm_fst_le q).trans_lt hn)).trans hρ2
        have h := hT (cornerCoordinate q) (cornerCoordinate_mem hqt hs).1 (by
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
          linarith [hlt q hqt hn])
        rw [cornerPoint_cornerCoordinate hqt hs] at h
        rw [extendOne_of_mem hqt]
        exact h.trans_lt (half_lt_self hη)
      · simpa [extendOne_of_notMem hqt] using hη
    · have hpt : p ∈ triangleStrip := ⟨hp, h⟩
      refine ((hMs.continuousOn p hpt).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h))).congr_of_eventuallyEq ?_
        (extendOne_of_mem hpt)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h)] with q hq hq0
      exact extendOne_of_mem ⟨hq, hq0⟩
  have := eq_zero_of_endLimits hd (n := k' - k) hcont (fun p _ => ?_) (fun p _ he => ?_)
    (hext hl) (hext hR)
  · omega
  · by_cases h : p ∈ triangleStrip
    · rw [extendOne_of_mem h]
      exact ⟨(hG'.isUnit h).ringInverse.mul (hG.isUnit h), hG.commute_div hr hG' h⟩
    · rw [extendOne_of_notMem h]
      exact ⟨isUnit_one, Commute.one_left _⟩
  · by_cases h : p ∈ triangleStrip
    · rw [extendOne_of_mem h, hMdef]
      show Ring.inverse (G' p) * G p = 1
      rw [hG.edge_eq hr hG' h he, Ring.inverse_mul_cancel _ (hG'.isUnit h)]
    · exact extendOne_of_notMem h

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- In dimension zero every shift will do. -/
theorem of_subsingleton (hG : IsTriangleGauge F r x y v k G) (h : d = 0) :
    IsTriangleGauge F r x y v k' G := by
  subst h
  exact { hG with
    right := Subsingleton.elim (shiftEnd k' (F.ac.angle v)) (shiftEnd k (F.ac.angle v)) ▸ hG.right }

/-- **Two gauges with the same shift are joined** through a gauge that differs from the second
only away from the origin. -/
theorem exists_joined (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K)
    (hG : IsTriangleGauge F r x y v k G) (hG' : IsTriangleGauge F r x y v k G') :
    ∃ G₁, GaugeJoined F r x y v k G G₁ ∧ GaugeJoined F r x y v k G' G₁ := by
  obtain ⟨hl, hR, hcn⟩ := hG.endLimits_div hr hG'
  set M := fun p => Ring.inverse (G' p) * G p with hMdef
  have hM : IsTriangleChange M :=
    ⟨(contDiffOn_inverse hG'.contDiffOn fun p hp => hG'.isUnit hp).clm_comp hG.contDiffOn,
      fun p hp => (hG'.isUnit hp).ringInverse.mul (hG.isUnit hp),
      fun p hp => hG.commute_div hr hG' hp,
      fun p hp he => by
        show Ring.inverse (G' p) * G p = 1
        rw [hG.edge_eq hr hG' hp he, Ring.inverse_mul_cancel _ (hG'.isUnit hp)],
      fun σ => by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · exact hR.congr_limit fun s _ => by simp [zeroRotation_zero]
        · exact hl, hcn⟩
  obtain ⟨ρ, hρ, hρ2, hnear⟩ := hM.exists_near_one (show (0 : ℝ) < 1 / 2 by norm_num)
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set M₁ := extendOne fun p => 1 + (1 - β p) • (M p - 1) with hM₁def
  have hβ0 : ∀ p : ℝ × ℝ, ρ ≤ ‖p‖ → β p = 0 := fun p hp =>
    β.zero_of_le_dist (by simpa [dist_zero_right] using hp)
  have hM₁n : ∀ p : ℝ × ℝ, ‖p‖ ≤ ρ / 2 → M₁ p = 1 := fun p hp => by
    by_cases h : p ∈ triangleStrip
    · simp only [hM₁def, extendOne_of_mem h,
        β.one_of_mem_closedBall (x := p) (by simpa [dist_zero_right] using hp), sub_self]
      module
    · exact extendOne_of_notMem h
  have hM₁f : ∀ p ∈ triangleStrip, ρ ≤ ‖p‖ → M₁ p = M p := fun p hp h => by
    simp only [hM₁def, extendOne_of_mem hp, hβ0 p h, sub_zero, one_smul]
    module
  have hpos : ∀ p ∈ triangleStrip, ∀ σ ∈ Icc (0 : ℝ) 1,
      IsUnit (1 + (1 - σ * β p) • (M p - 1)) := fun p hp σ hσ => by
    rcases lt_or_ge ‖p‖ ρ with h | h
    · have hn : ‖-((1 - σ * β p) • (M p - 1))‖ < 1 := by
        have b0 : 0 ≤ β p := β.nonneg
        have b1 : β p ≤ 1 := β.le_one
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by nlinarith [hσ.1, hσ.2])]
        exact lt_of_le_of_lt (mul_le_mul (show 1 - σ * β p ≤ 1 by nlinarith [hσ.1])
          (hnear p hp h) (norm_nonneg _) zero_le_one) (by norm_num)
      simpa [Units.val_oneSub] using (Units.oneSub _ hn).isUnit
    · rw [hβ0 p h, mul_zero, sub_zero, one_smul, add_sub_cancel]
      exact hM.isUnit p hp
  have hM₁c : IsChange M₁ := by
    refine ⟨fun p hp => ?_, fun p _ => ?_, fun p _ => ?_, fun p hp he => ?_, fun σ => ?_⟩
    · by_cases hn : ‖p‖ < ρ / 2
      · refine contDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => (1 : _ →L[ℝ] _)) ?_
          (hM₁n p hn.le)
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm
          continuous_const).mem_nhds hn)] with q hq
        exact hM₁n q (le_of_lt hq)
      · have hp0 : p ≠ 0 := fun e => hn (by rw [e, norm_zero]; linarith)
        have hpt : p ∈ triangleStrip := ⟨hp, hp0⟩
        refine (((contDiffOn_const.add ((contDiffOn_const.sub β.contDiff.contDiffOn).smul
          (hM.contDiffOn.sub contDiffOn_const))) p hpt).mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp0))).congr_of_eventuallyEq
              ?_ (extendOne_of_mem hpt)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hp0)] with q hq hq0
        exact extendOne_of_mem ⟨hq, hq0⟩
    · by_cases h : p ∈ triangleStrip
      · simpa [hM₁def, extendOne_of_mem h] using hpos p h 1 (right_mem_Icc.2 zero_le_one)
      · rw [hM₁def, extendOne_of_notMem h]
        exact isUnit_one
    · by_cases h : p ∈ triangleStrip
      · rw [hM₁def, extendOne_of_mem h]
        exact (Commute.one_left _).add_left
          (commute_smul ((hM.commute p h).sub_left (Commute.one_left _)) _)
      · rw [hM₁def, extendOne_of_notMem h]
        exact Commute.one_left _
    · by_cases h : p ∈ triangleStrip
      · simp only [hM₁def, extendOne_of_mem h, hM.edge p h he, sub_self]
        module
      · exact extendOne_of_notMem h
    · refine (hM.endLimit σ).congr (T₀ := 1) fun p hp hT => ?_
      have hm := mem_triangleStrip_of_end hp (lt_of_lt_of_le one_pos hT)
      refine hM₁f p hm ((le_trans (by linarith) hT).trans ?_)
      refine le_trans (le_abs_self _) (le_of_eq_of_le ?_ (norm_snd_le p))
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hM₁t : IsTriangleChange M₁ :=
    isTriangleChange_of_isChange hM₁c (half_pos hρ) fun p _ h => hM₁n p h.le
  refine ⟨fun p => G' p * M₁ p, ?_, ?_⟩
  · -- the segment near the origin
    have hext : extendOne M₁ = M₁ := funext fun p => by
      by_cases h : p ∈ triangleStrip
      · exact extendOne_of_mem h
      · rw [extendOne_of_notMem h, hM₁def, extendOne_of_notMem h]
    have hseg : ∀ σ : ℝ, ∀ p ∈ triangleStrip, (1 - σ) • M p + σ • M₁ p =
        1 + (1 - σ * β p) • (M p - 1) := fun σ p hp => by
      simp only [hM₁def, extendOne_of_mem hp]
      module
    have hdiff : ∀ {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ N triangleStrip →
        ∀ p ∈ triangleStrip, DifferentiableWithinAt ℝ N strip p := fun hN p hp =>
      (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((hN p hp).differentiableWithinAt (by simp))
    obtain ⟨b, hb⟩ := hM.exists_bound
    obtain ⟨b₁, hb₁⟩ := hM₁c.exists_bound
    obtain ⟨s, hs⟩ := (hG.isTrianglePotential hr hK).exists_bound
    obtain ⟨s', hs'⟩ := (hG'.isTrianglePotential hr hK).exists_bound
    have hMd : ∀ p ∈ triangleStrip, ‖triangleWeight p • dbarField M p‖ ≤
        |b| * |s| + |s'| * |b| := fun p hp => by
      have e : G p = G' p * M p := by
        rw [hMdef]
        show G p = G' p * (Ring.inverse (G' p) * G p)
        rw [← mul_assoc, Ring.mul_inverse_cancel _ (hG'.isUnit hp), one_mul]
      have h := gaugePotential_mul_triangle hr hG' hM.contDiffOn hM.isUnit (G := G)
        (fun q hq => by
          rw [hMdef]
          show G q = G' q * (Ring.inverse (G' q) * G q)
          rw [← mul_assoc, Ring.mul_inverse_cancel _ (hG'.isUnit hq), one_mul]) hp
      have h' : M p * (triangleWeight p • gaugePotential r G p) -
          (triangleWeight p • gaugePotential r G' p) * M p =
            triangleWeight p • dbarField M p := by
        rw [h, mul_smul_field, smul_mul_field,
          Ring.mul_inverse_cancel_left _ _ (hM.isUnit p hp)]
        module
      rw [← h']
      refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul ((hb p hp).trans (le_abs_self _)) ((hs p hp).trans (le_abs_self _))
          (norm_nonneg _) (abs_nonneg _)
      · exact mul_le_mul ((hs' p hp).trans (le_abs_self _)) ((hb p hp).trans (le_abs_self _))
          (norm_nonneg _) (abs_nonneg _)
    obtain ⟨u₁, hu₁⟩ := hM₁c.exists_bound_fderivWithin (1, 0)
    obtain ⟨u₂, hu₂⟩ := hM₁c.exists_bound_fderivWithin (0, 1)
    set D₁ := |u₁| + ‖FloerAnalysis.Gauge.mulI d‖ * |u₂| with hD₁
    have hM₁d : ∀ p ∈ triangleStrip, ‖triangleWeight p • dbarField M₁ p‖ ≤ D₁ := fun p hp => by
      rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
      refine (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans
        ((norm_add_le _ _).trans (add_le_add ((hu₁ p hp.1).trans (le_abs_self _))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
            ((hu₂ p hp.1).trans (le_abs_self _)) (norm_nonneg _)))))
    have hdseg : ∀ σ : ℝ, ∀ p ∈ triangleStrip,
        triangleWeight p • dbarField (fun q => (1 - σ) • M q + σ • M₁ q) p =
          (1 - σ) • (triangleWeight p • dbarField M p) +
            σ • (triangleWeight p • dbarField M₁ p) := fun σ p hp => by
      have h1 := (hdiff hM.contDiffOn p hp).hasFDerivWithinAt
      have h2 := (hdiff hM₁t.contDiffOn p hp).hasFDerivWithinAt
      simp only [dbarField]
      rw [((h1.fun_const_smul (1 - σ)).fun_add (h2.fun_const_smul σ)).fderivWithin
        (uniqueDiffOn_strip p hp.1)]
      simp only [add_apply, smul_apply, mul_add, mul_smul_field]
      module
    refine gaugeJoined_of_changes hr hK hG' (C := fun σ p => (1 - σ) • M p + σ • M₁ p)
      (fun σ hσ => ⟨(hM.contDiffOn.const_smul (1 - σ)).add (hM₁t.contDiffOn.const_smul σ),
        fun p hp => hseg σ p hp ▸ hpos p hp σ hσ,
        fun p hp => (commute_smul (hM.commute p hp) _).add_left
          (commute_smul (hM₁t.commute p hp) _),
        fun p hp he => by
          beta_reduce
          rw [hM.edge p hp he, hM₁t.edge p hp he]
          module,
        fun ε => (((hM.endLimit ε).comp_contDiff (contDiff_const_smul (1 - σ))).add
          ((hM₁t.endLimit ε).comp_contDiff (contDiff_const_smul σ))).congr_limit
            fun s _ => by module,
        ((hM.corner.comp_contDiff (contDiff_const_smul (1 - σ))).add
          (hM₁t.corner.comp_contDiff (contDiff_const_smul σ))).congr_limit
            fun s _ => by module⟩)
      ?_ ?_ (fun σ hσ => ⟨|1 - σ| * (|b| * |s| + |s'| * |b|) + |σ| * D₁, fun p hp => ?_⟩)
      (fun p hp => ?_) fun p hp => ?_
    · refine (isSupContinuous_segment (c := id) continuousOn_id (S := extendOne M)
        (S' := extendOne M₁) (C := max |b| ‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ + |b₁|)
        fun p hp => ?_).congr fun σ _ p hp => ?_
      · rw [hext]
        refine (norm_sub_le _ _).trans ?_
        rw [add_comm]
        refine add_le_add ?_ ((hb₁ p hp).trans (le_abs_self _))
        by_cases h : p ∈ triangleStrip
        · rw [extendOne_of_mem h]
          exact ((hb p h).trans (le_abs_self _)).trans (le_max_left _ _)
        · rw [extendOne_of_notMem h]
          exact le_max_right _ _
      · by_cases h : p ∈ triangleStrip
        · simp only [id_eq, extendOne_of_mem h]
        · simp only [id_eq, extendOne_of_notMem h]
          module
    · refine (isSupContinuous_segment (c := id) continuousOn_id
        (S := triangleStrip.indicator fun p => triangleWeight p • dbarField M p)
        (S' := triangleStrip.indicator fun p => triangleWeight p • dbarField M₁ p)
        (C := D₁ + (|b| * |s| + |s'| * |b|)) fun p hp => ?_).congr fun σ _ p hp => ?_
      · by_cases h : p ∈ triangleStrip
        · rw [indicator_of_mem h, indicator_of_mem h]
          exact (norm_sub_le _ _).trans (add_le_add (hM₁d p h) (hMd p h))
        · simp only [indicator_of_notMem h, sub_self, norm_zero]
          positivity
      · by_cases h : p ∈ triangleStrip
        · simp only [id_eq, indicator_of_mem h, hdseg σ p h]
        · simp only [id_eq, indicator_of_notMem h]
          module
    · rw [hdseg σ p hp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_eq_abs] <;> gcongr
      exacts [hMd p hp, hM₁d p hp]
    · show G' p * ((1 - (0 : ℝ)) • M p + (0 : ℝ) • M₁ p) = G p
      rw [show (1 - (0 : ℝ)) • M p + (0 : ℝ) • M₁ p = M p by module, hMdef]
      show G' p * (Ring.inverse (G' p) * G p) = G p
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (hG'.isUnit hp), one_mul]
    · show G' p * ((1 - (1 : ℝ)) • M p + (1 : ℝ) • M₁ p) = G' p * M₁ p
      rw [show (1 - (1 : ℝ)) • M p + (1 : ℝ) • M₁ p = M₁ p by module]
  · -- the path of changes of the strip, pushed off the origin
    obtain ⟨Q, hQ0, hQ1, hQ, hQc⟩ := hM₁c.joined_one
    obtain ⟨g, D, hg, hgm, hgo, hgi, hgn, hge, hgD⟩ :=
      exists_collapse (half_pos hρ) (show ρ / 2 ≤ 1 by linarith)
    have hC : ∀ t ∈ Icc (0 : ℝ) 1, IsChange (fun p => Q t (g p)) := fun t ht =>
      ⟨(hQ t ht).contDiffOn.comp hg.contDiffOn hgm, fun p hp => (hQ t ht).isUnit _ (hgm hp),
        fun p hp => (hQ t ht).commute _ (hgm hp),
        fun p hp he => (hQ t ht).edge _ (hgm hp) (by rwa [hge p he]),
        fun σ => ((hQ t ht).endLimit σ).congr (T₀ := 1) fun p hp hT => by
          rw [hgo p (le_trans (le_trans (by linarith) hT) (le_trans (le_abs_self _)
            (le_of_eq_of_le (by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp)
              (norm_snd_le p))))]⟩
    have h00 : ∀ t ∈ Icc (0 : ℝ) 1, Q t 0 = 1 := fun t ht =>
      (hQ t ht).edge 0 ⟨by simp, mem_univ _⟩ (Or.inl rfl)
    have hext : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (extendOne fun q => Q t (g q)) (fun q => Q t (g q))
        strip := fun t ht p hp => by
      by_cases h : p ∈ triangleStrip
      · exact extendOne_of_mem h
      · obtain rfl : p = 0 := by_contra fun e => h ⟨hp, e⟩
        rw [extendOne_of_notMem h]
        beta_reduce
        rw [hgi 0 (by rw [norm_zero]; linarith), h00 t ht]
    refine gaugeJoined_of_changes hr hK hG' (C := fun t p => Q t (g p))
      (fun t ht => isTriangleChange_of_isChange (hC t ht) (show 0 < ρ / 4 by linarith)
        fun p _ hn => by rw [hgi p (by linarith), h00 t ht])
      (IsSupContinuous.congr (S := fun t p => Q t (g p)) ?_ hext)
      ?_ (fun t ht => ?_) (fun p hp => ?_) fun p hp => ?_
    · intro t₀ ht₀ ε hε
      filter_upwards [hQc.1 t₀ ht₀ ε hε] with t ht p hp
      exact ht _ (hgm hp)
    · intro t₀ ht₀ ε hε
      set η := ε / (1 + ‖FloerAnalysis.Gauge.mulI d‖)
      have hη : 0 < η := by positivity
      have hder := fun u => isSupContinuous_fderivWithin_comp
        (fun t ht => (hQ t ht).contDiffOn) hQc hg hgm hgD u
      filter_upwards [hder (1, 0) t₀ ht₀ η hη, hder (0, 1) t₀ ht₀ η hη] with t h1 h2 p hp
      by_cases h : p ∈ triangleStrip
      · rw [indicator_of_mem h, indicator_of_mem h,
          show ∀ (a : ℝ) (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), a • A - a • B = a • (A - B)
            from fun a A B => by module,
          norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
        refine (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans ?_
        simp only [dbarField, add_sub_add_comm, ← mul_sub]
        refine (norm_add_le _ _).trans ((add_le_add (h1 p hp) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (h2 p hp) (norm_nonneg _)))).trans_eq ?_)
        simp only [η]
        field_simp
      · simp only [indicator_of_notMem h, sub_self, norm_zero]
        exact hε.le
    · obtain ⟨u₁, hu₁⟩ := (hC t ht).exists_bound_fderivWithin (1, 0)
      obtain ⟨u₂, hu₂⟩ := (hC t ht).exists_bound_fderivWithin (0, 1)
      refine ⟨u₁ + ‖FloerAnalysis.Gauge.mulI d‖ * u₂, fun p hp => ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
      exact (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans
        ((norm_add_le _ _).trans (add_le_add (hu₁ p hp.1)
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hu₂ p hp.1) (norm_nonneg _)))))
    · show G' p * Q 0 (g p) = G' p
      rw [hQ0 (hgm hp.1), mul_one]
    · show G' p * Q 1 (g p) = G' p * M₁ p
      rw [hQ1 (hgm hp.1)]
      rcases le_total (ρ / 2) ‖p‖ with h | h
      · rw [hgo p h]
      · rw [hM₁n p h, hM₁n _ ((hgn p).trans h)]

end IsTriangleGauge

end FarFloer.Signs
