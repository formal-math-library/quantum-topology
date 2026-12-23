/-
Discs with constant boundary in a manifold that need not be compact.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.PlaneFrames

/-!
# Discs with constant boundary on open manifolds

A disc that is constant on the boundary circle is, up to homotopy, the constant disc with a sphere
spliced in, and inserted spheres keep the ratio of two systems of orientations.  With frames along
the boxed disc from the static complex frames this holds on every complex manifold, as the
symmetric products of open surfaces are.

## Main results

* `FarFloer.Signs.hasSignRatio_one_of_boundary_const`: the ratio over such a class is one.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  {o o' : CoherentOrientation 𝒥 Tα Tβ} {x : ↥(Tα ∩ Tβ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

-- the representatives are large terms
/-- **A disc with constant boundary has ratio one.**  Two systems of orientations, with one ratio
over the class of a disc that is constant on the boundary circle, agree over this class. -/
theorem hasSignRatio_one_of_boundary_const (F : FramedTori (d := d) Tα Tβ) (hJ : J ∈ 𝒥)
    (hJI : ∀ (s : ℝ) (y : X) (v : Fin d → ℂ), (show Fin d → ℂ from J s y v) = Complex.I • v)
    {φ : WhitneyClass Tα Tβ (x : X) x}
    (hφ : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ (x : X) x u),
      Quot.mk _ ⟨u, h⟩ = φ ∧
        ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x)
    (hε : ∃ ε : ℤˣ, HasSignRatio o o' φ ε) : HasSignRatio o o' φ 1 := by
  obtain ⟨u, hu, hφu, hux⟩ := hφ
  obtain ⟨ε, hε⟩ := hε
  obtain ⟨v, hv, hvx, u', hu', hclass, hmap⟩ := exists_boxMap (d := d) hu hux
  set a : Fin d → ℝ := F.angle (x : X)
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ (x : X)).restrictScalars ℝ
  have ha : IsGeneric a := F.isGeneric _ x.2
  have hB : IsUnit B ∧ Commute B (Gauge.mulI d) :=
    ⟨ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β _ x.2.2),
      commute_mulI_iff.2 fun z => map_smul (F.frameβ (x : X)) Complex.I z⟩
  obtain ⟨k, Ψ, hΨu, hΨs, hΨout⟩ := exists_wideBoxFrame hv hvx hB a
  set w : ℝ × ℝ → X := fun q => v (scaled q)
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ w :=
    hv.comp (contMDiff_iff_contDiff.2 contDiff_scaled)
  -- the constant representative
  set Ψ₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => B * TR.endRotation a q.1
  have hu₀ : ∀ q, IsUnit (Ψ₀ q) ∧ Commute (Ψ₀ q) (Gauge.mulI d) := fun q =>
    ⟨hB.1.mul (isUnit_endRotation _ _), hB.2.mul_left (commute_endRotation _ _)⟩
  set r₀ : StripRep d X := frameRep (fun _ => (x : X)) Ψ₀ (fun _ => diagI a)
  set u₀ : C(Metric.closedBall (0 : ℂ) 1, X) := ContinuousMap.const _ (x : X)
  have hu₀W : IsWhitneyDisk Tα Tβ (x : X) x u₀ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  set φ₀ : WhitneyClass Tα Tβ (x : X) x := Quot.mk _ ⟨u₀, hu₀W⟩
  have hend₀ : ∀ σ : ℤˣ, r₀.HasEnd (x : X) σ := fun σ =>
    hasEnd_frameRep (R := 0) hB.1 (chartDeriv_self _) (fun q _ _ => ⟨rfl, rfl⟩) (EndLimit.const _ σ)
  have hedge : ∀ t : ℝ, Ψ₀ (1, t) '' realVectors d = tangentVectors Tα (x : X) ∧
      Ψ₀ (0, t) '' realVectors d = tangentVectors Tβ (x : X) :=
    fun _ => image_crossingFrame F x.2
  have hr₀ : r₀.IsOver φ₀ :=
    isOver_frameRep hu₀ contMDiff_const
      (fun q z _ => (contDiff_const.clm_comp
        (contDiff_const.clm_comp ((TR.contDiff_endRotation a).comp contDiff_fst))).contDiffAt)
      contDiffOn_const
      ⟨u₀, hu₀W, rfl, fun q _ => by simp [u₀, diskExtension]⟩ hedge (hend₀ _) (hend₀ _)
  have hb₀ : (noBorder d).IsFraming (r₀.operator J) (stripSections d) (stripTargets d)
      (stripForms d) := by
    rw [operator_frameRep hu₀ hJI]
    exact isModelFraming_noBorder ha
  have h₀ : IsRatioAt o o' φ₀ J r₀ 1 := by
    refine isRatioAt_of_framing hJ hr₀ hb₀ ?_
    rw [sign_noBorder o hJ hr₀ (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hb₀,
      sign_noBorder o' hJ hr₀ (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hb₀]
    simp
  -- the representative with the sphere
  set n : ℕ := k.natAbs
  obtain ⟨cw, hcw, hcw'⟩ : ∃ cw : ℤ, cw * n = -k ∧ (cw = -1 ∨ cw = 1) := by
    rcases le_total 0 k with hk | hk
    · exact ⟨-1, by rw [Int.natCast_natAbs, abs_of_nonneg hk]; ring, Or.inl rfl⟩
    · exact ⟨1, by rw [Int.natCast_natAbs, abs_of_nonpos hk]; ring, Or.inr rfl⟩
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => diagI a + (cw : ℝ) • firstEntry d (logDbar (zeroFactor n) q)
  have hS : IsPotential a (shiftEnd k a) S := by
    have h := isPotential_logDbar n a cw
    rwa [hcw, neg_neg] at h
  set r : StripRep d X := frameRep w Ψ S
  have hwx : ∀ q : ℝ × ℝ, 1 ≤ |(scaled q).1| ∨ 1 ≤ |(scaled q).2| → w q = x := fun q h => hvx _ h
  have hleft : r.HasEnd (x : X) (-1) := by
    refine hasEnd_frameRep (R := 3) (a := a) hB.1 (chartDeriv_self _) (fun q _ hq => ?_)
      hS.endLimit_left
    simp at hq
    have h1 : (scaled q).2 ≤ -2 := by simp [scaled]; linarith
    refine ⟨hwx q (Or.inr (le_abs.2 (Or.inr (by linarith)))), ?_⟩
    rw [hΨout q (Or.inr (Or.inl h1)), turnAngle, phaseShare,
      Real.smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
    simp [firstScale_one]
  have hright : r.HasEnd (x : X) 1 := by
    refine hasEnd_frameRep (R := 3) (a := shiftEnd k a) hB.1 (chartDeriv_self _) (fun q _ hq => ?_)
      hS.endLimit_right
    simp at hq
    have h1 : 3 ≤ (scaled q).2 := by simp [scaled]; linarith
    refine ⟨hwx q (Or.inr (le_abs.2 (Or.inl (by linarith)))), ?_⟩
    rw [hΨout q (Or.inr (Or.inr h1)), turnAngle, phaseShare,
      Real.smoothTransition.one_of_one_le (by linarith), if_pos (by linarith), mul_assoc,
      ← endRotation_mul_firstScale]
    simp
  have hr : r.IsOver φ := by
    refine isOver_frameRep hΨu hw hΨs hS.contDiffOn ⟨u', hu', hclass.trans hφu, hmap⟩
      (fun t => ?_) hleft hright
    have h0 : 2 ≤ |(scaled (0, t)).1| := by norm_num [scaled]
    have h1 : 2 ≤ |(scaled (1, t)).1| := by norm_num [scaled]
    rw [hwx _ (Or.inl (one_le_two.trans h0)), hwx _ (Or.inl (one_le_two.trans h1)),
      hΨout _ (Or.inl h0), hΨout _ (Or.inl h1),
      (turn_edge k t).1, (turn_edge k t).2, firstScale_one, mul_one, mul_one]
    exact hedge t
  -- the sphere
  have hhalf : ∀ q, StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) q ≤ 7 / 16 →
      q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun q h => by
    obtain ⟨z, rfl, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) q
    rw [distFrom_add] at h
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp <;> linarith
  have hball : ∀ z : ℂ, 7 / 16 / 3 ≤ ‖z‖ →
      w (((1 / 2 : ℝ), (0 : ℝ)) + Complex.equivRealProdCLM z) = (x : X) := fun z hz => by
    refine hwx _ ?_
    by_contra h
    simp [scaled, abs_mul] at h
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hpts : ∀ j, StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) (zeroPoint n j) < 7 / 16 := fun j => by
    obtain ⟨h0, h1⟩ := zeroHeight_mem n j
    obtain ⟨z, hz, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) (zeroPoint n j)
    rw [hz, distFrom_add]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    simp [zeroPoint] at hz
    obtain ⟨e1, e2⟩ := hz
    rw [show z.re = 0 by linarith, ← e2, abs_zero, abs_of_nonneg (by positivity)]
    linarith
  have hout : ∀ q : ℝ × ℝ, 7 / 16 ≤ StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) q →
      w q = x ∧ Ψ q = Ψ₀ q *
        firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * turnAngle q)) ∧
      zeroFactor n q = Complex.exp (-(2 * Real.pi * Complex.I) * n * turnAngle q) := fun q h => by
    obtain ⟨z, rfl, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) q
    rw [distFrom_add] at h
    set q := ((1 / 2 : ℝ), (0 : ℝ)) + Complex.equivRealProdCLM z
    have hz := h.trans (Complex.norm_le_abs_re_add_abs_im z)
    have hbox : 2 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -2 ∨ 3 ≤ (scaled q).2 := by
      by_contra hc
      simp [q, scaled, abs_mul] at hc
      rcases abs_cases z.im with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hz <;> linarith
    exact ⟨hball z (by linarith), hΨout q hbox,
      zeroFactor_of_outside (hbox.imp (one_le_two.trans ·)
        (Or.imp (fun h2 => by linarith) fun h3 => by linarith))⟩
  have hgen := isGeneric_shiftEnd (d := d) k ha
  have hεr : IsRatioAt o o' φ J r ε := hε J r hJ hr
  have hsplit : ε = 1 := by
    rcases hcw' with hw1 | hw1
    · -- from the constant disc
      have hkn : (n : ℤ) = k := by rw [hw1] at hcw; linarith
      have hi : IsInsertion a a (fun _ => diagI a) S
          (fun q => firstScale d (zeroFactor n q)) (zeroPoint n)
          (fun _ => ContinuousLinearMap.proj (0 : Fin d)) := by
        simpa [S, hw1, shiftEnd_zero] using isInsertion_zeroFactor n a 0
      obtain ⟨Sph, hsp⟩ := exists_isSpliced_of_const hw.continuous (by norm_num) hball hhalf
      refine (eq_of_isInsertion hJ hJI hu₀ hΨu hr₀ hr hi ha ha hsp hpts (fun q _ hq => ?_)
        h₀ hεr).symm
      obtain ⟨h1, h2, h3⟩ := hout q hq
      refine ⟨h1, ?_⟩
      rw [h2, h3, mul_assoc, firstScale_mul, ← Complex.exp_add, ← hkn]
      simp [firstScale_one]
    · -- to the constant disc
      have hkn : (n : ℤ) = -k := by rw [hw1, one_mul] at hcw; exact hcw
      have hi : IsInsertion a (shiftEnd k a) S (fun _ => diagI a)
          (fun q => firstScale d (zeroFactor n q)) (zeroPoint n)
          (fun _ => ContinuousLinearMap.proj (0 : Fin d)) := by
        simpa [S, hw1, hkn] using isInsertion_zeroFactor n a 1
      obtain ⟨Sph, hsp⟩ := exists_isSpliced_to_const hw.continuous (by norm_num) hball hhalf
      refine eq_of_isInsertion hJ hJI hΨu hu₀ hr hr₀ hi ha hgen hsp hpts (fun q _ hq => ?_)
        hεr h₀
      obtain ⟨h1, h2, h3⟩ := hout q hq
      refine ⟨h1.symm, ?_⟩
      rw [h2, h3]
      congr 3
      rw [show (n : ℂ) = ((n : ℤ) : ℂ) by simp, hkn]
      push_cast
      ring
  exact hsplit ▸ hε

end FarFloer.Signs
