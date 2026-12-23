/-
The transverse field filled in at its locus and at the knot.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFrame
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorIndex
import Canon.Lemmas.EulerStructure.Locus.Fill
import Canon.Lemmas.EulerStructure.Locus.WindingLog
import Canon.Lemmas.EulerStructure.TorusProfiles
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Fillings

A transverse field turned by a function with the exponent minus one at its locus has no winding
round the locus and is filled in without zeros.  Turned by a function with the exponent one at a
knot along which the first field runs it becomes, near the knot, the radial field turned along
the knot.

## Main results

* `CGP.ExteriorCharge.exists_fill_locus`, `CGP.ExteriorCharge.exists_fill_knot`
-/

open Set Filter Topology Metric Complex SmoothEulerStructure.Locus
open Manifold3.UnknotCharge (unitClamp continuous_unitClamp unitClamp_mem unitClamp_of_nonpos
  unitClamp_of_one_le)
open scoped Manifold ContDiff Real RealInnerProductSpace

noncomputable section

namespace CGP.ExteriorCharge

open Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The action commutes with the projection to the plane. -/
theorem planePart_turn {u : E3} (hu : u ≠ 0) (c : ℂ) (w : E3) :
    planePart u (turn u c w) = turn u c (planePart u w) := by
  have hc : ∀ a : ℝ, cross u (a • u) = 0 := fun a => by simp [cross]
  have hw : w = planePart u w + (⟪u, w⟫ / ‖u‖ ^ 2) • u := by simp [planePart]
  have hsplit : turn u c w =
      turn u c (planePart u w) + (c.re * (⟪u, w⟫ / ‖u‖ ^ 2)) • u := by
    conv_lhs => rw [hw]
    simp only [turn, cross_add, hc, add_zero, smul_add, smul_smul]
    abel
  rw [hsplit]
  exact Knot.Tube.planePart_turn_add_smul hu (inner_planePart hu w) c _

/-- A function cut off near the core is continuous across it. -/
private theorem continuousOn_cut {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ × ℂ → Y} (hg : ContinuousOn g {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1}) :
    ContinuousOn (fun p : ℝ × ℂ => unitClamp (2 * ‖p.2‖ - 1) • g p) {p | ‖p.2‖ ≤ 1} := by
  intro p hp
  by_cases h : p.2 = 0
  · refine ((continuousAt_const (y := (0 : Y))).congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖p.2‖ < 1 / 2 by rw [h, norm_zero]; norm_num)] with q hq
    rw [unitClamp_of_nonpos (by
      have : ‖q.2‖ < 1 / 2 := hq
      linarith), zero_smul]
  · refine ((continuous_unitClamp.comp (by fun_prop)).continuousWithinAt.smul
      (hg p ⟨h, hp⟩)).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
      (((isOpen_compl_singleton (x := (0 : ℂ))).preimage continuous_snd).mem_nhds h))
        self_mem_nhdsWithin) fun q hq => ⟨hq.1, hq.2⟩

variable {K : Link (𝓡 3) E3 1} (D : Tube K) {U W : S3 → E3} {f : S3 → ℂ} {M : ℤ}
  {Φ : ℝ × ℂ → ℂ}

private theorem mem_closedTube (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ 1) :
    D.toSphere 0 p ∈ D.toSphere.closedTube :=
  mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩

private theorem notMem_carrier {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    D.toSphere 0 p ∉ K.toSphere.carrier := fun h => by
  obtain ⟨i, t, e⟩ := mem_iUnion.1 h
  rw [← D.toSphere.core i t] at e
  exact hp (D.toSphere.injective e).2.1.symm

private theorem exists_eq_of_mem {x : S3} (hx : x ∈ D.toSphere.closedTube) :
    ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ D.toSphere 0 p = x := by
  obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
  exact ⟨p, mem_closedBall_zero_iff.1 hp, by rw [Fin.fin_one_eq_zero i]⟩

/-- **The filling at the locus.** -/
theorem exists_fill_locus (hD : 0 < D.coreFrameDet 0)
    (hU : ContinuousOn U D.toSphere.closedTube) (hU0 : ∀ x ∈ D.toSphere.closedTube, U x ≠ 0)
    (hW : ContinuousOn W D.toSphere.closedTube)
    (hind : ∀ x ∈ D.toSphere.closedTube, x ∉ K.toSphere.carrier →
      LinearIndependent ℝ ![U x, W x])
    (hidx : ∃ (v₃ : E3) (W₃ : E3 → E3),
      mfderiv (𝓡 3) (𝓡 3) stereoInv (K 0 0) v₃ =
        Manifold.quatFrame (stereoInv (K 0 0)) (U (stereoInv (K 0 0))) ∧
      (∀ᶠ y in 𝓝 (K 0 0), mfderiv (𝓡 3) (𝓡 3) stereoInv y (W₃ y) =
        Manifold.quatFrame (stereoInv y) (W (stereoInv y))) ∧
      W₃ (K 0 0) = 0 ∧ DifferentiableAt ℝ W₃ (K 0 0) ∧
      ∀ x y, 0 < Canon.tripleProduct (deriv (K 0) 0) x y →
        0 < Canon.tripleProduct v₃ (fderiv ℝ W₃ (K 0 0) x) (fderiv ℝ W₃ (K 0 0) y))
    (hf : ContinuousOn f (D.toSphere.closedTube \ K.toSphere.carrier))
    (hΦ : ContinuousOn Φ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1})
    (hΦper : ∀ t z, Φ (t + 2 * π, z) = Φ (t, z))
    (hfe : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 →
      f (stereoInv (D 0 p)) = exp (M * p.1 * I) * p.2⁻¹ * exp (Φ p)) :
    ∃ X : S3 → E3, ContinuousOn X D.toSphere.closedTube ∧
      (∀ x ∈ D.toSphere.closedTube, x ∉ D.toSphere.openTube → X x = turn (U x) (f x) (W x)) ∧
      ∀ x ∈ D.toSphere.closedTube, LinearIndependent ℝ ![U x, X x] := by
  have hsm : D.toSphere 0 = fun p => stereoInv (D 0 p) := rfl
  have hind' : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 →
      LinearIndependent ℝ ![U (D.toSphere 0 p), W (D.toSphere 0 p)] := fun p hp hp1 =>
    hind _ (mem_closedTube D p hp1) (notMem_carrier D hp)
  obtain ⟨e, hec, heper, he⟩ := D.toSphere.exists_planeFrame hU hU0
    (hW.comp_continuous ((D.toSphere.continuous 0).comp (by fun_prop)) fun t =>
      mem_closedTube D (t, 1) (by simp))
    (fun t => hind' (t, 1) one_ne_zero (by simp))
  have hUD : ContinuousOn (fun p => U (D.toSphere 0 p)) {p : ℝ × ℂ | ‖p.2‖ ≤ 1} :=
    hU.comp (D.toSphere.continuous 0).continuousOn fun p hp => mem_closedTube D p hp
  have hWD : ContinuousOn (fun p => W (D.toSphere 0 p)) {p : ℝ × ℂ | ‖p.2‖ ≤ 1} :=
    hW.comp (D.toSphere.continuous 0).continuousOn fun p hp => mem_closedTube D p hp
  have hu0 : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → U (D.toSphere 0 p) ≠ 0 := fun p hp =>
    hU0 _ (mem_closedTube D p hp)
  set ρ : ℝ × ℂ → ℂ := fun p =>
    ratio (U (D.toSphere 0 p)) (e p) (planePart (U (D.toSphere 0 p)) (W (D.toSphere 0 p)))
  have hρc : ContinuousOn ρ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1} :=
    (continuousOn_ratio hUD hec (continuousOn_planePart hUD hWD hu0) hu0
      fun p hp => (he p hp).2).mono fun p hp => hp.2
  have hρ0 : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 → ρ p ≠ 0 := fun p hp hp1 =>
    ratio_ne_zero (hu0 p hp1) (he p hp1).2 (he p hp1).1 (inner_planePart (hu0 p hp1) _)
      ((linearIndependent_iff_planePart (hu0 p hp1)).1 (hind' p hp hp1))
  have hρper : ∀ t z, ρ (t + 2 * π, z) = ρ (t, z) := fun t z => by
    simp only [ρ, D.toSphere.periodic, heper]
  obtain ⟨M', d, Φ', hΦ', hΦ'per, hρe⟩ := exists_log_punctured one_pos hρc hρ0 hρper
  have hd : d = 1 := by
    obtain ⟨v₃, W₃, hv₃, hW₃, hW0, hWd, hpos⟩ := hidx
    have hx₀ : stereoInv (K 0 0) = D.toSphere 0 (0, 0) := (D.toSphere.core 0 0).symm
    have hO : D.toSphere.closedTube ∈ 𝓝 (stereoInv (K 0 0)) :=
      mem_of_superset (D.toSphere.isOpen_openTube.mem_nhds (mem_iUnion.2
        ⟨0, (0, 0), ⟨mem_univ _, mem_ball_zero_iff.2 (by simp)⟩, hx₀.symm⟩))
        fun x hx => D.toSphere.closedTube_eq ▸ Or.inl hx
    have hmem0 : ((0, 0) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ ≤ 1} := by simp
    have hec0 : ContinuousAt (fun z : ℂ => e (0, z)) 0 :=
      (hec.continuousAt (mem_of_superset ((isOpen_lt (continuous_norm.comp continuous_snd)
        continuous_const).mem_nhds (show ‖((0, 0) : ℝ × ℂ).2‖ < 1 by simp))
        fun p (hp : ‖p.2‖ < 1) => hp.le)).comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)
    obtain ⟨c, hc, hev⟩ := eventually_ratio_mem_slitPlane D hD
      hv₃ (hU.continuousAt hO)
      (hU0 _ (mem_of_mem_nhds hO)) hW₃ hW0 hWd hpos hec0 (he _ hmem0).2
      (by
        show ⟪U (stereoInv (K 0 0)), _⟫ = (0 : ℝ)
        rw [hx₀]
        exact (he _ hmem0).1)
    obtain ⟨ε, hε, hεpos, hε1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    exact degree_eq_one (t₀ := 0) hΦ' hεpos hε1.le hc hρe hε
  subst hd
  set N : ℤ := M + M'
  set Ψ : ℝ × ℂ → ℂ := fun p => unitClamp (2 * ‖p.2‖ - 1) • (Φ p + Φ' p)
  set μ : ℝ × ℂ → ℝ := fun p => unitClamp (2 * ‖p.2‖ - 1) •
    (⟪U (D.toSphere 0 p), turn (U (D.toSphere 0 p)) (f (D.toSphere 0 p)) (W (D.toSphere 0 p))⟫ /
      ‖U (D.toSphere 0 p)‖ ^ 2)
  have hXc : ContinuousOn (fun x => turn (U x) (f x) (W x))
      (D.toSphere.closedTube \ K.toSphere.carrier) :=
    continuousOn_turn (hU.mono sdiff_subset) hf (hW.mono sdiff_subset) fun x hx => hU0 x hx.1
  have hXD : ContinuousOn (fun p => turn (U (D.toSphere 0 p)) (f (D.toSphere 0 p))
      (W (D.toSphere 0 p))) {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1} :=
    hXc.comp (D.toSphere.continuous 0).continuousOn fun p hp =>
      ⟨mem_closedTube D p hp.2, notMem_carrier D hp.1⟩
  obtain ⟨X, hXc', hXout, hXin, hXind⟩ := D.toSphere.exists_fill subset_rfl hU hU0 hXc hec heper he
    (h := fun p => exp (N * p.1 * I) * exp (Ψ p))
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuous_exp.comp_continuousOn (continuousOn_cut (hΦ.add hΦ'))))
    (fun t z => by
      simp only [Ψ, hΦper, hΦ'per]
      congr 1
      rw [ofReal_add, mul_add, add_mul, exp_add, ofReal_mul, ofReal_ofNat,
        show (N : ℂ) * (2 * (π : ℂ)) * I = N * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I,
        mul_one])
    (μ := μ)
    (continuousOn_cut (((hUD.mono fun p hp => hp.2).inner hXD).div
      ((hUD.mono fun p hp => hp.2).norm.pow 2)
      fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.2 (hu0 p hp.2))))
    (fun t z => by simp only [μ, D.toSphere.periodic])
    (fun p hp => by
      have hz : p.2 ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact one_pos)
      have hcut : unitClamp (2 * ‖p.2‖ - 1) = 1 := unitClamp_of_one_le (by rw [hp]; norm_num)
      simp only [Ψ, μ, hcut, one_smul]
      set u := U (D.toSphere 0 p)
      set w := turn u (f (D.toSphere 0 p)) (W (D.toSphere 0 p))
      have hh : exp (N * p.1 * I) * exp (Φ p + Φ' p) = f (D.toSphere 0 p) * ρ p := by
        rw [show f (D.toSphere 0 p) = f (stereoInv (D 0 p)) from rfl, hfe p hz hp.le,
          hρe p hz hp.le, zpow_one]
        simp only [N, Int.cast_add, add_mul, exp_add]
        field_simp
      rw [hh, ← turn_turn (hu0 p hp.le) (he p hp.le).1,
        turn_ratio (hu0 p hp.le) (he p hp.le).2 (he p hp.le).1 (inner_planePart (hu0 p hp.le) _),
        ← planePart_turn (hu0 p hp.le), planePart, sub_add_cancel])
  refine ⟨X, hXc', hXout, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem D hx
  exact hXind p hp (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))

/-- **The filling at the knot.** -/
theorem exists_fill_knot
    (hτ : ∀ p : ℝ × ℂ, 0 < (ratio (tubeVec D.toSphere 0 p (1, 0))
      (planePart (tubeVec D.toSphere 0 p (1, 0)) (tubeVec D.toSphere 0 p (0, 1)))
      (planePart (tubeVec D.toSphere 0 p (1, 0)) (tubeVec D.toSphere 0 p (0, Complex.I)))).im)
    (hU : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → U (D.toSphere 0 p) = tubeVec D.toSphere 0 p (1, 0))
    (hW : ContinuousOn W D.toSphere.closedTube)
    (hind : ∀ x ∈ D.toSphere.closedTube, LinearIndependent ℝ ![U x, W x])
    (hUc : ContinuousOn U D.toSphere.closedTube)
    (hf : ContinuousOn f (D.toSphere.closedTube \ K.toSphere.carrier))
    (hΦ : ContinuousOn Φ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1})
    (hΦper : ∀ t z, Φ (t + 2 * π, z) = Φ (t, z))
    (hfe : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 →
      f (stereoInv (D 0 p)) = exp (M * p.1 * I) * p.2 * exp (Φ p)) :
    ∃ (X : S3 → E3) (N : ℤ), ContinuousOn X D.toSphere.closedTube ∧
      (∀ x ∈ D.toSphere.closedTube, x ∉ D.toSphere.openTube → X x = turn (U x) (f x) (W x)) ∧
      (∀ x ∈ D.toSphere.closedTube, x ∉ K.toSphere.carrier → LinearIndependent ℝ ![U x, X x]) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 / 4 →
        X (D.toSphere 0 p) = tubeVec D.toSphere 0 p (0, exp (N * p.1 * I) * p.2) := by
  set T := D.toSphere
  set e : ℝ × ℂ → E3 := fun p => planePart (tubeVec T 0 p (1, 0)) (tubeVec T 0 p (0, 1))
  have hu0 : ∀ p : ℝ × ℂ, tubeVec T 0 p (1, 0) ≠ 0 := fun p => tubeVec_ne_zero T 0 p (by simp)
  have hU0 : ∀ x ∈ T.closedTube, U x ≠ 0 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem D hx
    rw [hU p hp]
    exact hu0 p
  have hlin : ∀ p : ℝ × ℂ, LinearIndependent ℝ ![tubeVec T 0 p (1, 0), tubeVec T 0 p (0, 1)] :=
    fun p => linearIndependent_tubeVec T 0 p (LinearIndependent.pair_iff.2 fun a b h => by
      simpa using h)
  have he : ∀ p : ℝ × ℂ, ⟪tubeVec T 0 p (1, 0), e p⟫ = 0 ∧ e p ≠ 0 := fun p =>
    ⟨inner_planePart (hu0 p) _, (linearIndependent_iff_planePart (hu0 p)).1 (hlin p)⟩
  have hu1 : Continuous fun p => tubeVec T 0 p (1, 0) :=
    continuous_tubeVec T 0 continuous_id continuous_const
  have hec : Continuous e := continuousOn_univ.1 (continuousOn_planePart hu1.continuousOn
    (continuous_tubeVec T 0 continuous_id continuous_const).continuousOn fun p _ => hu0 p)
  have heper : ∀ t z, e (t + 2 * π, z) = e (t, z) := fun t z => by
    simp only [e, tubeVec_periodic]
  set τ : ℝ × ℂ → ℂ := fun p =>
    ratio (tubeVec T 0 p (1, 0)) (e p) (planePart (tubeVec T 0 p (1, 0)) (tubeVec T 0 p (0, I)))
  have hτc : Continuous τ := continuousOn_univ.1 (continuousOn_ratio hu1.continuousOn
    hec.continuousOn (continuousOn_planePart hu1.continuousOn
      (continuous_tubeVec T 0 continuous_id continuous_const).continuousOn fun p _ => hu0 p)
    (fun p _ => hu0 p) fun p _ => (he p).2)
  -- the transverse field in the frame
  have hUD : ContinuousOn (fun p => U (T 0 p)) {p : ℝ × ℂ | ‖p.2‖ ≤ 1} :=
    hUc.comp (T.continuous 0).continuousOn fun p hp => mem_closedTube D p hp
  have hWD : ContinuousOn (fun p => W (T 0 p)) {p : ℝ × ℂ | ‖p.2‖ ≤ 1} :=
    hW.comp (T.continuous 0).continuousOn fun p hp => mem_closedTube D p hp
  obtain ⟨M', Φ', hΦ', hΦ'per, hρe⟩ := exists_log_solid
    (h := fun p => ratio (tubeVec T 0 p (1, 0)) (e p) (planePart (tubeVec T 0 p (1, 0)) (W (T 0 p))))
    one_pos
    (continuousOn_ratio hu1.continuousOn hec.continuousOn
      (continuousOn_planePart hu1.continuousOn hWD fun p _ => hu0 p) (fun p _ => hu0 p)
      fun p _ => (he p).2)
    (fun p hp => ratio_ne_zero (hu0 p) (he p).2 (he p).1 (inner_planePart (hu0 p) _)
      ((linearIndependent_iff_planePart (hu0 p)).1 (hU p hp ▸ hind _ (mem_closedTube D p hp))))
    (fun t z => by simp only [tubeVec_periodic, heper, T.periodic])
  set N : ℤ := M + M'
  set ζ : ℝ × ℂ → ℂ := fun p => exp (N * p.1 * I) * p.2
  have hζper : ∀ t z, ζ (t + 2 * π, z) = ζ (t, z) := fun t z => by
    simp only [ζ]
    rw [ofReal_add, mul_add, add_mul, exp_add, ofReal_mul, ofReal_ofNat,
      show (N : ℂ) * (2 * (π : ℂ)) * I = N * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, mul_one]
  set lam : ℝ × ℂ → ℝ := fun p => unitClamp (4 * ‖p.2‖ - 1)
  have hlam : Continuous lam := continuous_unitClamp.comp (by fun_prop)
  set cut : ℝ × ℂ → ℝ := fun p => unitClamp (2 * ‖p.2‖ - 1)
  have hcut : Continuous cut := continuous_unitClamp.comp (by fun_prop)
  set h : ℝ × ℂ → ℂ := fun p => exp (cut p • (Φ p + Φ' p)) *
    (((ζ p).re : ℂ) + ((ζ p).im : ℂ) * ((1 - lam p : ℝ) • τ p + lam p • I))
  set μT : ℝ × ℂ → ℝ := fun p =>
    ⟪U (T 0 p), tubeVec T 0 p (0, ζ p)⟫ / ‖U (T 0 p)‖ ^ 2
  set μ : ℝ × ℂ → ℝ := fun p => cut p •
      (⟪U (T 0 p), turn (U (T 0 p)) (f (T 0 p)) (W (T 0 p))⟫ / ‖U (T 0 p)‖ ^ 2) +
    (1 - cut p) * μT p
  have hXc : ContinuousOn (fun x => turn (U x) (f x) (W x))
      (T.closedTube \ K.toSphere.carrier) :=
    continuousOn_turn (hUc.mono sdiff_subset) hf (hW.mono sdiff_subset) fun x hx => hU0 x hx.1
  have hXD : ContinuousOn (fun p => turn (U (T 0 p)) (f (T 0 p)) (W (T 0 p)))
      {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1} :=
    hXc.comp (T.continuous 0).continuousOn fun p hp =>
      ⟨mem_closedTube D p hp.2, notMem_carrier D hp.1⟩
  have hζc : Continuous ζ := by fun_prop
  have hu0' : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → U (T 0 p) ≠ 0 := fun p hp => hU0 _ (mem_closedTube D p hp)
  obtain ⟨X, hXc', hXout, hXin, hXind⟩ := T.exists_fill subset_rfl hUc hU0 hXc hec.continuousOn
    heper (fun p hp => by rw [hU p hp]; exact he p) (h := h)
    ((continuous_exp.comp_continuousOn (continuousOn_cut (hΦ.add (hΦ'.mono fun p hp => hp.2)))).mul
      (Continuous.continuousOn (by fun_prop)))
    (fun t z => by simp only [h, cut, lam, τ, hζper, hΦper, hΦ'per, tubeVec_periodic, heper])
    (μ := μ)
    ((continuousOn_cut (((hUD.mono fun p hp => hp.2).inner hXD).div
      ((hUD.mono fun p hp => hp.2).norm.pow 2)
      fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.2 (hu0' p hp.2)))).add
      ((continuous_const.sub hcut).continuousOn.mul ((hUD.inner
        (continuous_tubeVec T 0 continuous_id (continuous_const.prodMk hζc)).continuousOn).div
          (hUD.norm.pow 2) fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.2 (hu0' p hp)))))
    (fun t z => by simp only [μ, μT, cut, hζper, T.periodic, tubeVec_periodic])
    (fun p hp => by
      have hz : p.2 ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact one_pos)
      have hc1 : cut p = 1 := unitClamp_of_one_le (by rw [hp]; norm_num)
      have hl1 : lam p = 1 := unitClamp_of_one_le (by rw [hp]; norm_num)
      simp only [h, μ, hc1, hl1, one_smul, sub_self, zero_smul, zero_mul, zero_add, add_zero,
        re_add_im]
      have hρ := hρe p hp.le
      rw [← hU p hp.le] at hρ
      set u := U (T 0 p)
      have hh : exp (Φ p + Φ' p) * ζ p = f (T 0 p) * ratio u (e p) (planePart u (W (T 0 p))) := by
        rw [show f (T 0 p) = f (stereoInv (D 0 p)) from rfl, hfe p hz hp.le, hρ]
        simp only [ζ, N, Int.cast_add, add_mul, exp_add]
        ring
      have he' : ⟪u, e p⟫ = 0 ∧ e p ≠ 0 := by
        simp only [u]
        rw [hU p hp.le]
        exact he p
      rw [hh, ← turn_turn (hu0' p hp.le) he'.1, turn_ratio (hu0' p hp.le) he'.2 he'.1
        (inner_planePart (hu0' p hp.le) _), ← planePart_turn (hu0' p hp.le), planePart,
        sub_add_cancel])
  refine ⟨X, N, hXc', hXout, fun x hx hxK => ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem D hx
    have hz : p.2 ≠ 0 := fun hz => hxK (mem_iUnion.2 ⟨0, p.1, by
      rw [← T.core 0 p.1, show p = (p.1, 0) from Prod.ext rfl hz]⟩)
    refine hXind p hp (mul_ne_zero (exp_ne_zero _) fun e0 => ?_)
    have hi : 0 < ((1 - lam p : ℝ) • τ p + lam p • I).im := by
      have h0 := unitClamp_mem (4 * ‖p.2‖ - 1)
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, I_im, mul_one]
      rcases h0.1.eq_or_lt with hl | hl
      · simp only [lam]
        rw [← hl]
        simpa using hτ p
      · nlinarith [hτ p, h0.2]
    have him := congrArg Complex.im e0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add, Complex.zero_im] at him
    have him0 : (ζ p).im = 0 := (mul_eq_zero.1 him).resolve_right hi.ne'
    rw [him0] at e0
    have hre0 : (ζ p).re = 0 := by simpa using congrArg Complex.re e0
    exact mul_ne_zero (exp_ne_zero _) hz (Complex.ext hre0 him0 : ζ p = 0)
  · have hp1 : ‖p.2‖ ≤ 1 := by linarith
    have hc0 : cut p = 0 := unitClamp_of_nonpos (by linarith)
    have hl0 : lam p = 0 := unitClamp_of_nonpos (by linarith)
    rw [hXin p hp1]
    simp only [h, μ, μT, hc0, hl0, zero_smul, exp_zero, one_mul, sub_zero, one_smul, zero_add,
      add_zero]
    rw [hU p hp1]
    set u := tubeVec T 0 p (1, 0)
    have hlin2 : tubeVec T 0 p (0, ζ p) =
        (ζ p).re • tubeVec T 0 p (0, 1) + (ζ p).im • tubeVec T 0 p (0, I) := by
      simp only [tubeVec_eq, ← map_smul, ← map_add]
      refine congrArg _ (Prod.ext (by simp) ?_)
      simp [Complex.real_smul, re_add_im]
    have hτe : turn u (τ p) (e p) = planePart u (tubeVec T 0 p (0, I)) :=
      turn_ratio (hu0 p) (he p).2 (he p).1 (inner_planePart (hu0 p) _)
    rw [turn_add, turn_ofReal_mul, hτe, hlin2]
    have hre : turn u (((ζ p).re : ℝ) : ℂ) (e p) = (ζ p).re • e p := by simp [turn]
    rw [hre]
    simp only [e, planePart, inner_add_right, inner_smul_right, add_div, mul_div_assoc]
    module

end CGP.ExteriorCharge
