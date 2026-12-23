/-
Turning the bands of a framed link over about their cores.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Projections

/-!
# Turning bands over

A framed link of the library is a set of points, so its annuli have no orientation.  Some sources
orient them.  In an oriented three-manifold this makes no difference for the isotopy classes: a
band can be turned about its core until it covers the same annulus with its two edges exchanged,
which is the annulus with the opposite orientation.

## Main result

* `Checks.TurnedBand.exists_family`: the isotopy, for any choice of the bands that are turned over.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Checks.TurnedBand

/-- The plane of the first two coordinates, turned by the angle `θ` about the first axis. -/
def turn (θ : ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (Real.cos θ • EuclideanSpace.single 1 1 + Real.sin θ • EuclideanSpace.single 2 1)

/-- The coordinates of a turned point. -/
theorem turn_apply (θ : ℝ) (p : ℝ × ℝ) (j : Fin 3) :
    turn θ p j = ![p.1, p.2 * Real.cos θ, p.2 * Real.sin θ] j := by
  fin_cases j <;> simp [turn]

/-- Turning is smooth, jointly in the angle. -/
theorem contDiff_turn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => turn p.1 p.2 := by
  simp only [turn, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  fun_prop

/-- The turned plane is a plane. -/
theorem injective_turn (θ : ℝ) : Function.Injective (turn θ) := fun v v' hv => by
  have hj : ∀ j, turn θ v j = turn θ v' j := fun j => by rw [hv]
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  simp only [turn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  refine Prod.ext h0 ?_
  linear_combination Real.cos θ * h1 + Real.sin θ * h2 - (v.2 - v'.2) * Real.sin_sq_add_cos_sq θ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Bands turned about their cores by a part of a half turn are germs of bands. -/
theorem exists_germs (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ Φ : ℝ → Fin n → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∧
      (∀ u, IsBandGerm I (Φ u)) ∧ (∀ u i s, Φ u i (s, 0) = b i (s, 0)) ∧
      Φ 0 = b ∧ Φ 1 = fun i p => b i (p.1, ε i * p.2) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  choose Ψ hΨ hper hΨb hpres using fun i => CoreTube.exists_preservesAt_axis o hE (hb.1 i)
    (hb.2.1 i) (fun s => hb.2.2.1 i s 0 h0) (fun s => hb.2.2.2.2 i s 0 h0)
  let Φ : ℝ → Fin n → ℝ × ℝ → M := fun u i p => Ψ i (turn (u * Real.arccos (ε i)) p)
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2 := fun i =>
    (hΨ i).comp (contDiff_turn.comp
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)).contMDiff
  have hcore : ∀ u i s, Φ u i (s, 0) = b i (s, 0) := fun u i s =>
    (hΨb i (turn (u * Real.arccos (ε i)) (s, 0)) (by simp [turn_apply])).trans
      (by simp [turn_apply])
  have hgerm : ∀ u, IsBandGerm I (Φ u) := fun u => by
    refine ⟨fun i => (hΨ i).comp (turn (u * Real.arccos (ε i))).contDiff.contMDiff,
      fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
    · have e : turn (u * Real.arccos (ε i)) (s + 1, t) =
          turn (u * Real.arccos (ε i)) (s, t) + EuclideanSpace.single 0 1 := by
        ext j
        fin_cases j <;> simp [turn_apply]
      exact (congrArg (Ψ i) e).trans (hper i (turn (u * Real.arccos (ε i)) (s, t)))
    · have hp : turn (u * Real.arccos (ε i)) (s, 0) = !₂[s, 0, 0] := by
        ext j
        fin_cases j <;> simp [turn_apply]
      have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I) (s, (0 : ℝ))
        ((hΨ i).mdifferentiableAt (by simp))
        (turn (u * Real.arccos (ε i))).differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, hp] at hd
      have hinj := (injective_mfderiv_of_preservesAt (hpres i s)).comp
        (injective_turn (u * Real.arccos (ε i)))
      intro v v' hv
      refine hinj ?_
      have e := fun v => DFunLike.congr_fun hd v
      exact (e v).symm.trans (hv.trans (e v'))
    · rw [hcore, hcore] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 h0 h0 h
      exact ⟨hij, hk⟩
    · rw [hcore]
      exact hb.2.2.2.2 i s 0 h0
  have hstart : Φ 0 = b := by
    funext i p
    exact (hΨb i (turn (0 * Real.arccos (ε i)) p) (by simp [turn_apply])).trans
      (by simp [turn_apply])
  have hend : Φ 1 = fun i p => b i (p.1, ε i * p.2) := by
    funext i p
    have hs : Real.sin (Real.arccos (ε i)) = 0 := by
      rcases hε i with h | h <;> simp [h]
    have hc : Real.cos (Real.arccos (ε i)) = ε i := by
      rcases hε i with h | h <;> simp [h]
    exact (hΨb i (turn (1 * Real.arccos (ε i)) p) (by simp [turn_apply, hs])).trans
      (by simp [turn_apply, hc, mul_comm])
  exact ⟨Φ, hΦ, hgerm, hcore, hstart, hend⟩

/-- **Turning bands over is an isotopy.**  In an oriented three-manifold let `b` be a family of
bands, and let `ε i` be a sign for every band.  Then `b` is joined by a smooth family of families
of bands, all with the same cores, to the family in which the two edges of the bands with the sign
`-1` are exchanged. -/
theorem exists_family [T2Space M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ F : ℝ → Fin n → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) ∧ (∀ u i s, F u i (s, 0) = b i (s, 0)) ∧
      F 0 = b ∧ F 1 = fun i p => b i (p.1, ε i * p.2) := by
  obtain ⟨Φ, hΦ, hgerm, hcore, hstart, hend⟩ := exists_germs o hE hb hε
  obtain ⟨w₀, hw₀, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦ fun u _ => hgerm u
  -- the bands are made thin, turned, and made wide again
  let w : ℝ := min w₀ 1
  have hw : 0 < w := lt_min hw₀ one_pos
  let θ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 1)
  let ρ : ℝ → ℝ := fun u =>
    1 - (1 - w) * (Real.smoothTransition (3 * u) * Real.smoothTransition (3 - 3 * u))
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))))
  have hρ' : ∀ u, w ≤ ρ u ∧ ρ u ≤ 1 := fun u => by
    have h1 := Real.smoothTransition.nonneg (3 * u)
    have h2 := Real.smoothTransition.nonneg (3 - 3 * u)
    have h3 := mul_le_one₀ (Real.smoothTransition.le_one (3 * u)) h2
      (Real.smoothTransition.le_one (3 - 3 * u))
    have h4 : 0 ≤ 1 - w := sub_nonneg.2 (min_le_right _ _)
    constructor
    · have := mul_le_of_le_one_right h4 h3
      simp only [ρ]
      linarith
    · have := mul_nonneg h4 (mul_nonneg h1 h2)
      simp only [ρ]
      linarith
  refine ⟨fun u => thinBand (ρ u) (Φ (θ u)), fun i => ?_, fun u hu => ?_, fun u i s => ?_, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (θ p.1, widthAffine 0 (ρ p.1) p.2) :=
      (hθ.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.add ((hρ.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))))
    exact (hΦ i).comp h.contMDiff
  · rcases le_total u (1 / 3) with h1 | h1
    · have : θ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [this, hstart]
      exact hb.thinBand (hw.trans_le (hρ' u).1) (hρ' u).2
    rcases le_total (2 / 3) u with h2 | h2
    · have : θ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp only [this, hend]
      exact (hb.comp_sign hε).thinBand (hw.trans_le (hρ' u).1) (hρ' u).2
    · have : ρ u = w := by
        simp only [ρ]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      simp only [this]
      exact hfam _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ w hw
        (min_le_left _ _)
  · simp [thinBand, widthAffine, hcore]
  · have h1 : θ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : ρ 0 = 1 := by simp [ρ]
    simp only [h1, h2, thinBand_one, hstart]
  · have h1 : θ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : ρ 1 = 1 := by simp [ρ]
    simp only [h1, h2, thinBand_one, hend]

end Checks.TurnedBand
