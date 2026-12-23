/-
The charge of a field of the exterior which is straight along a knot, with a transverse field.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFrame
import Canon.Lemmas.EulerStructure.Locus.CylinderPush
import Canon.Bridge.Proofs.EulerStructure.Locus.PuncturePush
import Canon.Lemmas.EulerStructure.TorusFieldHomology
import Canon.Lemmas.EulerStructure.TorusProfiles
import Canon.Lemmas.Knot.PolarChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Chern classes read off a transverse field

Let `U` be a field of the exterior directed outside, `W` a field which is longitudinal on the
collars and vanishes only along a knot `l`, independent of `U` elsewhere, with `U` directed along
`l` there.  Turning `U` through `W` joins it to its opposite twisted along `l`, so the Chern class
of the class of `U` is that of `l`.

## Main results

* `CGP.ExteriorCharge.isChargeField_of_twist`
-/

open Set Filter Topology Metric Manifold3.IsChargeStructure
open Manifold3.UnknotCharge (unitClamp continuous_unitClamp unitClamp_mem unitClamp_of_mem
  unitClamp_of_nonpos unitClamp_of_one_le)
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace CGP.ExteriorCharge

open Knot
open SmoothEulerStructure.Locus (continuousOn_quatFrame)

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)

/-- Coefficients without zeros which point along the radii into the tubes on the boundary give a
field directed outside. -/
private theorem isOutwardOn_quatFrame {A : Set S3} {c : S3 → E3} (h0 : ∀ x ∈ A, c x ≠ 0)
    (hb : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → T i p ∈ A →
      ∃ r : ℝ, 0 < r ∧ c (T i p) = tubeVec T i p (0, ((-r : ℝ) : ℂ) * p.2)) :
    IsOutwardOn (range fun i => collar T i 1) A fun x => Manifold.quatFrame x (c x) := by
  refine ⟨fun x hx e => h0 x hx ((Manifold.quatFrame x).map_eq_zero_iff.1 e), ?_⟩
  rintro _ ⟨i, rfl⟩ p hp hA
  have hq : Tube.polarMap 1 (1 / 2) p = (p.1, Complex.exp (p.2.1 * Complex.I)) := by
    simp [Tube.polarMap, hp]
  beta_reduce at hA ⊢
  rw [SphereTube.collar_eq_polar] at hA ⊢
  beta_reduce at hA ⊢
  obtain ⟨r, hr, e⟩ := hb i _ (by rw [hq]; exact Complex.norm_exp_ofReal_mul_I _) hA
  refine ⟨(0, 0, -2 * r), ?_, by show -2 * r < 0; linarith⟩
  rw [T.mfderiv_comp_polarMap, e, tubeVec, quatFrame_coeff, Tube.fderiv_polarMap, hq]
  congr 2
  push_cast
  ring

/-- Homotopic coefficients give homologous fields of the exterior. -/
private theorem homologousOn_of_homotopy {c c' : S3 → E3} (G : ℝ × S3 → E3)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ T.exterior))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.exterior, G (s, x) ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 →
      ∃ r : ℝ, 0 < r ∧ G (s, T i p) = tubeVec T i p (0, ((-r : ℝ) : ℂ) * p.2))
    (h01 : ∀ x ∈ T.exterior, G (0, x) = c x ∧ G (1, x) = c' x) :
    HomologousOn (range fun i => collar T i 1) T.exterior (fun x => Manifold.quatFrame x (c x))
      fun x => Manifold.quatFrame x (c' x) := by
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a : S3 → E3, (∀ x ∈ T.exterior, G (s, x) = a x) →
      IsRelativeOn (range fun i => collar T i 1) T.exterior
        fun x => Manifold.quatFrame x (a x) := by
    intro s hs a ha
    refine ⟨continuousOn_quatFrame continuousOn_id ((hG.comp
      (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, hx⟩).congr
      fun x hx => (ha x hx).symm), isOutwardOn_quatFrame T (fun x hx => ha x hx ▸ h0 s hs x hx)
      fun i p hp hA => ?_⟩
    obtain ⟨r, hr, e⟩ := hb s hs i p hp
    exact ⟨r, hr, (ha _ hA).symm.trans e⟩
  refine ⟨hend 0 ⟨le_rfl, zero_le_one⟩ c fun x hx => (h01 x hx).1,
    hend 1 ⟨zero_le_one, le_rfl⟩ c' fun x hx => (h01 x hx).2, fun x _ => ?_⟩
  have hsub : connectedComponentIn T.exterior x \ {x} ⊆ T.exterior :=
    sdiff_subset.trans (connectedComponentIn_subset _ x)
  refine ⟨fun s y => Manifold.quatFrame y (G (s, y)), ?_, fun s hs => ?_,
    fun y hy => ⟨congrArg _ (h01 y (hsub hy)).1, congrArg _ (h01 y (hsub hy)).2⟩⟩
  · exact continuousOn_quatFrame continuous_snd.continuousOn (hG.mono (prod_mono subset_rfl hsub))
  · exact isOutwardOn_quatFrame T (fun y hy => h0 s hs y (hsub hy))
      fun i p hp _ => hb s hs i p hp

private theorem mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- The opposite of the field of a given size, turned through the transverse one. -/
private def opposite (ρ : S3 → ℝ) (U W : S3 → E3) (a : ℝ) (x : S3) : E3 :=
  Real.cos (π * ρ x) • (a • U x) + Real.sin (π * ρ x) • W x

/-- The normal form of half the field on the collars and its opposite. -/
private theorem isOppositeOn_opposite {ρ : S3 → ℝ} {U W : S3 → E3}
    (hρin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → ρ (T i p) = unitClamp (2 * (‖p.2‖ - 1)))
    (hρout : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → T i p ≠ x) → ρ x = 1)
    (hUT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 2 →
      U (T i p) = tubeVec T i p (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2))
    (hWT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 2 → W (T i p) = tubeVec T i p (1, 0)) :
    IsOppositeOn (range fun i => collar T i 1) T.exterior
      (fun x => Manifold.quatFrame x ((1 / 2 : ℝ) • U x))
      fun x => Manifold.quatFrame x (opposite ρ U W (1 / 2) x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ p ⟨h0, h1⟩
    beta_reduce
    rw [SphereTube.collar_eq_polar]
    beta_reduce
    set q := Tube.polarMap 1 (1 / 2) p with hq
    have hn : ‖q.2‖ = 1 + p.2.2 / 2 := by
      rw [hq]
      show ‖((_ : ℝ) : ℂ) * _‖ = _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      ring
    have hρq : ρ (T i q) = p.2.2 := by
      rw [hρin i q (by rw [hn]; linarith), hn,
        show 2 * (1 + p.2.2 / 2 - 1) = p.2.2 by ring]
      exact unitClamp_of_mem ⟨h0, h1⟩
    have e1 : Manifold.quatFrame (T i q) ((1 / 2 : ℝ) • U (T i q)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun a => T i (Tube.polarMap 1 (1 / 2) a)) p (0, 0, -1) := by
      rw [hUT i q (by rw [hn]; linarith) (by rw [hn]; linarith), tubeVec_eq, ← map_smul,
        ← tubeVec_eq, tubeVec, quatFrame_coeff, T.mfderiv_comp_polarMap, Tube.fderiv_polarMap,
        ← hq, hn]
      congr 1
      refine Prod.ext (by simp) ?_
      have hc : ((1 : ℂ) + (p.2.2 : ℂ) / 2) ≠ 0 := by
        rw [show (1 : ℂ) + (p.2.2 : ℂ) / 2 = ((1 + p.2.2 / 2 : ℝ) : ℂ) by push_cast; rfl]
        exact_mod_cast (by linarith : (0 : ℝ) < 1 + p.2.2 / 2).ne'
      have hc2 : (2 : ℂ) + (p.2.2 : ℂ) ≠ 0 := fun h => hc (by linear_combination h / 2)
      simp [hq, Tube.polarMap, Complex.real_smul]
      field_simp
    have e2 : Manifold.quatFrame (T i q) (W (T i q)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun a => T i (Tube.polarMap 1 (1 / 2) a)) p (1, 0, 0) := by
      rw [hWT i q (by rw [hn]; linarith) (by rw [hn]; linarith), tubeVec, quatFrame_coeff,
        T.mfderiv_comp_polarMap, Tube.fderiv_polarMap, ← hq]
      simp
    refine ⟨e1, ?_⟩
    simp only [opposite]
    rw [hρq]
    simp only [map_add, map_smul]
    rw [e2]
  · intro x hx hnot
    have h1 : ρ x = 1 := by
      refine hρout x fun i p hp e => ?_
      have h := T.apply_mem_exterior_iff.1 (e.symm ▸ hx : T i p ∈ T.exterior)
      refine hnot _ ⟨i, rfl⟩ (p.1, Complex.arg p.2, 2 * (‖p.2‖ - 1))
        ⟨by linarith, by linarith⟩ ?_
      rw [← e]
      simp only [collar]
      rw [show 1 + 1 * (2 * (‖p.2‖ - 1)) / 2 = ‖p.2‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    simp [opposite, h1]

/-- The twist of the opposite along the knot of zeros of the transverse field is homologous to
the field. -/
private theorem exists_twist {l : Knot.Link (𝓡 3) S3 1} (V : Knot.Tube l)
    (hVI : V.closedTube ⊆ interior T.exterior) {ρ : S3 → ℝ} (hρ : Continuous ρ)
    (hρV : ∀ x ∈ V.closedTube, ρ x = 1) (hρ0 : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → ρ (T i p) = 0)
    (hbV : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → T i p ∉ V.openTube) {U W : S3 → E3}
    (hU : ContinuousOn U T.exterior) (hW : ContinuousOn W T.exterior)
    (hU0 : ∀ x ∈ T.exterior, U x ≠ 0)
    (hb : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → ∀ a : ℝ,
      a • U (T i p) = tubeVec T i p (0, ((-a : ℝ) : ℂ) * p.2))
    {M : ℤ} (hUV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → U (V 0 p) = tubeVec V 0 p (1, 0))
    (hWV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → W (V 0 p) =
      tubeVec V 0 p (0, Complex.exp (M * p.1 * Complex.I) * p.2))
    (hind : ∀ x ∈ T.exterior, (∀ t, l 0 t ≠ x) → LinearIndependent ℝ ![U x, W x])
    (hop0 : ∀ x ∈ T.exterior, opposite ρ U W 1 x ≠ 0) :
    ∃ v : S3 → E3, IsTwistOn T.exterior V (fun x => Manifold.quatFrame x (opposite ρ U W 1 x))
        (fun x => Manifold.quatFrame x (v x)) ∧
      HomologousOn (range fun i => collar T i 1) T.exterior
        (fun x => Manifold.quatFrame x (U x)) fun x => Manifold.quatFrame x (v x) := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hVA : V.closedTube ⊆ T.exterior := hVI.trans interior_subset
  have hVmem : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → V 0 p ∈ V.closedTube := fun p hp =>
    mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
  obtain ⟨rV, hrV, hrVin, hrVout⟩ := V.exists_replace 1
    (A := univ) (f := fun _ => (1 : ℝ)) continuousOn_const (fun _ p => ‖p.2‖)
    (fun _ => continuous_snd.norm.continuousOn) (fun _ _ _ => rfl) (fun _ p hp _ => hp)
  rw [continuousOn_univ] at hrV
  have hopV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → opposite ρ U W 1 (V 0 p) = tubeVec V 0 p (-1, 0) :=
    fun p hp => by
    simp only [opposite, hρV _ (hVmem p hp), mul_one, Real.cos_pi, Real.sin_pi, zero_smul,
      add_zero, one_smul, hUV p hp, tubeVec_eq, ← map_smul, Prod.smul_mk, smul_eq_mul, smul_zero]
  have hcop : ContinuousOn (opposite ρ U W 1) T.exterior := by
    unfold opposite
    simp only [one_smul]
    exact ((Real.continuous_cos.comp (hρ.const_mul π)).continuousOn.smul hU).add
      ((Real.continuous_sin.comp (hρ.const_mul π)).continuousOn.smul hW)
  have htw0 : ∀ {r : ℝ}, Real.cos r = 0 → Real.sinc r ≠ 0 ∧ r ≠ 0 := fun {r} h => by
    have hr : r ≠ 0 := fun e => by simp [e] at h
    refine ⟨?_, hr⟩
    rw [Real.sinc_of_ne_zero hr]
    exact div_ne_zero (fun e => by simpa [h, e] using Real.sin_sq_add_cos_sq r) hr
  set tw : ℝ × ℂ → ℝ × ℂ := fun p =>
    (Real.cos (π * ‖p.2‖), ((π * Real.sinc (π * ‖p.2‖) : ℝ) : ℂ) * p.2) with htw
  have htwne : ∀ p, tw p ≠ 0 := fun p e => by
    obtain ⟨hs, hr⟩ := htw0 (congrArg Prod.fst e)
    rcases mul_eq_zero.1 (congrArg Prod.snd e) with h | h
    · exact hs (by simpa [Real.pi_ne_zero] using h)
    · exact hr (by simp [h])
  have htwc : Continuous tw := by
    have h : Continuous fun p : ℝ × ℂ => π * ‖p.2‖ := continuous_snd.norm.const_mul π
    exact (Real.continuous_cos.comp h).prodMk ((Complex.continuous_ofReal.comp
      ((Real.continuous_sinc.comp h).const_mul π)).mul continuous_snd)
  obtain ⟨v, hv, hvin, hvout⟩ := V.exists_replace 1 hcop (fun _ p => tubeVec V 0 p (tw p))
    (fun _ => (continuous_tubeVec V 0 continuous_id htwc).continuousOn)
    (fun _ t z => tubeVec_periodic V 0 t z _)
    (fun i p hp _ => by
      rw [Subsingleton.elim i 0, hopV p hp.le]
      exact congrArg _ (by simp [htw, hp, Real.sinc_of_ne_zero Real.pi_ne_zero]))
  have hvop : ∀ x, x ∉ V.openTube → v x = opposite ρ U W 1 x ∧ rV x = 1 := by
    intro x hx
    by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      have h1 : ‖p.2‖ = 1 :=
        le_antisymm hp (not_lt.1 fun h => hx (V.apply_mem_openTube_iff.2 h))
      refine ⟨?_, (hrVin 0 p hp).trans h1⟩
      rw [hvin 0 p hp, hopV p hp]
      exact congrArg _ (by simp [htw, h1, Real.sinc_of_ne_zero Real.pi_ne_zero])
    · simp only [not_exists, not_and] at h
      have h' : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → V i p ≠ x := fun i p hp => by
        rw [Subsingleton.elim i 0]; exact h p hp
      exact ⟨hvout x h', hrVout x h'⟩
  have hv0 : ∀ x ∈ T.exterior, v x ≠ 0 := by
    intro x hx
    by_cases h : x ∈ V.openTube
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim i 0, hvin 0 p (mem_ball_zero_iff.1 hp).le]
      exact tubeVec_ne_zero V 0 p (htwne p)
    · exact (hvop x h).1 ▸ hop0 x hx
  -- the turn of the field through the transverse one
  let G : ℝ × S3 → E3 := fun q => Real.cos (q.1 * π * ρ q.2 * rV q.2) • U q.2 +
    (q.1 * π * ρ q.2 * Real.sinc (q.1 * π * ρ q.2 * rV q.2)) • W q.2
  have hG : ContinuousOn G (Icc 0 1 ×ˢ T.exterior) := by
    have h1 : Continuous fun q : ℝ × S3 => q.1 * π * ρ q.2 :=
      (continuous_fst.mul continuous_const).mul (hρ.comp continuous_snd)
    have h2 := h1.mul (hrV.comp continuous_snd)
    exact ((Real.continuous_cos.comp h2).continuousOn.smul
      (hU.comp continuous_snd.continuousOn fun q hq => hq.2)).add
      ((h1.mul (Real.continuous_sinc.comp h2)).continuousOn.smul
        (hW.comp continuous_snd.continuousOn fun q hq => hq.2))
  have hG0 : ∀ s, ∀ x ∈ T.exterior, G (s, x) ≠ 0 := by
    intro s x hx e
    simp only [G] at e
    by_cases hx' : ∀ t, l 0 t ≠ x
    · obtain ⟨hc, hd⟩ := LinearIndependent.pair_iff.1 (hind x hx hx') _ _ e
      obtain ⟨hs, hr⟩ := htw0 hc
      exact (mul_eq_zero.1 hd).elim (fun h => hr (by rw [h, zero_mul])) hs
    · obtain ⟨t, rfl⟩ := not_forall_not.1 hx'
      have h : ‖((t, (0 : ℂ)) : ℝ × ℂ).2‖ ≤ 1 := by simp
      rw [← V.core 0 t, hrVin 0 _ h, hWV _ h, norm_zero, mul_zero, mul_zero, Real.cos_zero,
        one_smul, show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, tubeVec_eq, map_zero, smul_zero,
        add_zero] at e
      exact hU0 _ hx (V.core 0 t ▸ e)
  have hGb : ∀ s, ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 →
      ∃ r : ℝ, 0 < r ∧ G (s, T i p) = tubeVec T i p (0, ((-r : ℝ) : ℂ) * p.2) :=
    fun s i p hp => ⟨1, one_pos, by rw [← hb i p hp 1]; simp [G, hρ0 i p hp]⟩
  have hG1out : ∀ x, x ∉ V.openTube → G (1, x) = v x := fun x hx => by
    rw [(hvop x hx).1]
    simp [G, opposite, (hvop x hx).2, mul_sinc_eq_sin]
  -- it ends, off a point, at the twist
  have hV0 : ∀ z : ℂ, ‖z‖ ≤ 1 → v (V 0 (0, z)) = G (1, V 0 (0, z)) := by
    intro z hz
    rw [hvin 0 (0, z) hz]
    simp only [G, hρV _ (hVmem (0, z) hz), hrVin 0 (0, z) hz, hUV (0, z) hz, hWV (0, z) hz,
      tubeVec_eq, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext (by simp [htw]) ?_)
    simp [htw, Complex.real_smul]
  obtain ⟨K, hK, hK01, hKval, hKout⟩ := V.exists_homotopy_off_point hVA
    (f := fun x => G (1, x)) (f' := v)
    (hG.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h11, hx⟩) hv
    (fun x _ hx => (hG1out x hx).symm) hV0
  set x₀ : S3 := V 0 (π, 0)
  have hK' : ContinuousOn (fun q : ℝ × S3 => K q.2 (projIcc 0 1 zero_le_one q.1))
      (Icc (0 : ℝ) 1 ×ˢ (T.exterior \ {x₀})) := by
    have h := (hK.comp continuous_snd.continuousOn
      fun (q : ℝ × S3) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (T.exterior \ {x₀})) => hq.2).prodMk
      ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
        (continuous_fst (X := ℝ) (Y := S3))).continuousOn
    exact continuous_eval.comp_continuousOn h
  have hfull : HomologousOn (range fun i => collar T i 1) T.exterior
      (fun x => Manifold.quatFrame x (U x)) fun x => Manifold.quatFrame x (G (1, x)) :=
    homologousOn_of_homotopy T G hG (fun s _ => hG0 s) (fun s _ => hGb s)
      fun x _ => ⟨by simp [G], rfl⟩
  have hvb : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 →
      ∃ r : ℝ, 0 < r ∧ v (T i p) = tubeVec T i p (0, ((-r : ℝ) : ℂ) * p.2) := fun i p hp => by
    rw [← hG1out _ (hbV i p hp)]
    exact hGb 1 i p hp
  have hvrel : IsRelativeOn (range fun i => collar T i 1) T.exterior
      fun x => Manifold.quatFrame x (v x) :=
    ⟨continuousOn_quatFrame continuousOn_id hv,
      isOutwardOn_quatFrame T hv0 fun i p hp _ => hvb i p hp⟩
  refine ⟨v, ⟨hVI, fun t w hw => ⟨?_, ?_⟩, fun x _ hx => ?_⟩, hfull.trans ?_⟩
  · show Manifold.quatFrame _ (opposite ρ U W 1 (V 0 (t, w))) = _
    rw [hopV (t, w) hw, tubeVec, quatFrame_coeff]
  · show Manifold.quatFrame _ (v (V 0 (t, w))) = _
    rw [hvin 0 (t, w) hw, tubeVec, quatFrame_coeff]
    congr 1
    refine Prod.ext (by simp [htw]) ?_
    show ((π * Real.sinc (π * ‖w‖) : ℝ) : ℂ) * w = ((Real.sin (π * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hn := norm_ne_zero_iff.2 hw0
      rw [← mul_sinc_eq_sin (π * ‖w‖)]
      congr 2
      field_simp
  · exact congrArg _ (hvop x fun h => hx (by
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim i 0]
      exact hVmem p (mem_ball_zero_iff.1 hp).le)).1
  · refine SmoothEulerStructure.Locus.homologousOn_of_homotopy_off_point T
      (hVI (hVmem (π, 0) (by simp))) hfull.2.1 hvrel _ hK'
      (fun s _ => isOutwardOn_quatFrame T (fun x hx e => ?_) fun i p hp hA => ?_) fun x hx => ?_
    · obtain ⟨y, hy, h | h⟩ := hKval x hx (projIcc 0 1 zero_le_one s)
      · exact hG0 1 y hy (h.symm.trans e)
      · exact hv0 y hy (h.symm.trans e)
    · obtain ⟨r, hr, e⟩ := hGb 1 i p hp
      exact ⟨r, hr, (hKout _ hA.1 (hbV i p hp) _).trans e⟩
    · refine ⟨?_, ?_⟩
      · exact (congrArg _ (projIcc_left zero_le_one)).trans (hK01 x hx).1
      · exact (congrArg _ (projIcc_right zero_le_one)).trans (hK01 x hx).2

/-- **Twisting along the zeros of a transverse field.**  A field homotopic to `U` has the Chern
class of the knot along which `W` vanishes. -/
theorem isChargeField_of_twist {l : Knot.Link (𝓡 3) S3 1} (V : Knot.Tube l) {k : Fin n → ℤ}
    (hk : HasLinkingVector L l k)
    (hVT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 7 / 4 → T i p ∉ V.closedTube)
    {u U W : S3 → E3} (hW : ContinuousOn W T.exterior) {M : ℤ}
    (H : ℝ × S3 → E3) (hH : ContinuousOn H (Icc 0 1 ×ˢ T.exterior))
    (hH0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.exterior, H (s, x) ≠ 0)
    (hH01 : ∀ x ∈ T.exterior, H (0, x) = u x ∧ H (1, x) = U x)
    (hHT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 2 →
      H (s, T i p) = tubeVec T i p (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2))
    (hWT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 7 / 4 → W (T i p) = tubeVec T i p (1, 0))
    (hUV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → U (V 0 p) = tubeVec V 0 p (1, 0))
    (hWV : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → W (V 0 p) =
      tubeVec V 0 p (0, Complex.exp (M * p.1 * Complex.I) * p.2))
    (hind : ∀ x ∈ T.exterior, (∀ t, l 0 t ≠ x) → LinearIndependent ℝ ![U x, W x]) :
    IsChargeField T k (fun x => Manifold.quatFrame x (u x)) := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hU : ContinuousOn U T.exterior :=
    (hH.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨h11, hx⟩).congr
      fun x hx => ((hH01 x hx).2).symm
  have hU0 : ∀ x ∈ T.exterior, U x ≠ 0 := fun x hx => (hH01 x hx).2 ▸ hH0 1 h11 x hx
  have hUT : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 2 →
      U (T i p) = tubeVec T i p (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2) := fun i p h1 h2 =>
    (hH01 _ (T.apply_mem_exterior_iff.2 h1)).2.symm.trans (hHT 1 h11 i p h1 h2)
  -- the solid torus of the knot lies inside the exterior
  have hVI : V.closedTube ⊆ interior T.exterior := by
    have ho : (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (7 / 4)))ᶜ ⊆ interior T.exterior :=
      interior_maximal (compl_subset_compl.2 (iUnion_mono fun _ => image_mono (prod_mono subset_rfl
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))))
        (T.isClosed_iUnion_image_closedBall (7 / 4)).isOpen_compl
    intro x hx
    refine ho fun h => ?_
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
    exact hVT i p (mem_closedBall_zero_iff.1 hp) hx
  have hbV : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → T i p ∉ V.openTube := fun i p hp h => by
    obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 h
    refine hVT i p (by rw [hp]; norm_num) (e ▸ mem_iUnion.2 ⟨j, q, ⟨mem_univ _, ?_⟩, rfl⟩)
    exact ball_subset_closedBall hq
  -- the height in the collars
  obtain ⟨ρ, hρ, hρin, hρout⟩ := T.exists_replace (3 / 2)
    (A := univ) (f := fun _ => (1 : ℝ)) continuousOn_const
    (fun _ p => unitClamp (2 * (‖p.2‖ - 1)))
    (fun _ => (continuous_unitClamp.comp (by fun_prop)).continuousOn) (fun _ _ _ => rfl)
    (fun i p hp _ => unitClamp_of_one_le (by rw [hp]; norm_num))
  rw [continuousOn_univ] at hρ
  have hρV : ∀ x ∈ V.closedTube, ρ x = 1 := fun x hx =>
    hρout x fun i p hp e => hVT i p (by linarith) (e ▸ hx)
  have hρ0 : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → ρ (T i p) = 0 := fun i p hp => by
    rw [hρin i p (by rw [hp]; norm_num)]
    exact unitClamp_of_nonpos (by rw [hp]; norm_num)
  have hb : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → ∀ a : ℝ,
      a • U (T i p) = tubeVec T i p (0, ((-a : ℝ) : ℂ) * p.2) := by
    intro i p hp a
    rw [hUT i p hp.ge (by rw [hp]; norm_num), tubeVec_eq, tubeVec_eq, ← map_smul, hp]
    refine congrArg _ (Prod.ext (by simp) ?_)
    simp [Complex.real_smul]
  have hop0 : ∀ {a : ℝ}, 0 < a → ∀ x ∈ T.exterior, opposite ρ U W a x ≠ 0 := by
    intro a ha x hx e
    simp only [opposite, smul_smul] at e
    by_cases hs : Real.sin (π * ρ x) = 0
    · simp only [hs, zero_smul, add_zero] at e
      have hc : Real.cos (π * ρ x) ≠ 0 := fun h => by
        simpa [h, hs] using Real.sin_sq_add_cos_sq (π * ρ x)
      exact hU0 x hx ((smul_eq_zero.1 e).resolve_left (mul_ne_zero hc ha.ne'))
    · refine hs (LinearIndependent.pair_iff.1 (hind x hx fun t ht => hs ?_) _ _ e).2
      rw [hρV x (ht ▸ V.core 0 t ▸ mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, rfl⟩),
        mul_one, Real.sin_pi]
  have hopb : ∀ i (p : ℝ × ℂ), ‖p.2‖ = 1 → ∀ a : ℝ,
      opposite ρ U W a (T i p) = tubeVec T i p (0, ((-a : ℝ) : ℂ) * p.2) := fun i p hp a => by
    rw [← hb i p hp a]
    simp [opposite, hρ0 i p hp]
  obtain ⟨v, hv, hUv⟩ := exists_twist T V hVI hρ hρV hρ0 hbV hU hW hU0 hb hUV hWV hind
    (hop0 one_pos)
  have huU : HomologousOn (range fun i => collar T i 1) T.exterior
      (fun x => Manifold.quatFrame x (u x)) fun x => Manifold.quatFrame x (U x) :=
    homologousOn_of_homotopy T H hH hH0
      (fun s hs i p hp => ⟨1, one_pos,
        (hHT s hs i p hp.ge (by rw [hp]; norm_num)).trans (by rw [hp]; norm_num)⟩) hH01
  refine ⟨l, V, ⟨fun x => Manifold.quatFrame x (opposite ρ U W (1 / 2) x),
    ⟨fun x => Manifold.quatFrame x ((1 / 2 : ℝ) • U x), ?_,
      isOppositeOn_opposite T hρin hρout hUT fun i p h1 h2 => hWT i p h1 (by linarith)⟩,
    ⟨fun x => Manifold.quatFrame x (opposite ρ U W 1 x), fun x => Manifold.quatFrame x (v x), ?_,
      hv, hUv.symm.trans huU.symm⟩⟩, hk⟩
  · refine huU.trans (homologousOn_of_homotopy T (fun q => (1 - q.1 / 2) • U q.2)
      ((continuous_const.sub (continuous_fst.div_const 2)).continuousOn.smul
        (hU.comp continuous_snd.continuousOn fun q hq => hq.2))
      (fun s hs x hx => smul_ne_zero (by linarith [hs.2]) (hU0 x hx))
      (fun s hs i p hp => ⟨_, by linarith [hs.2], hb i p hp _⟩)
      fun x _ => ⟨by simp, by norm_num⟩)
  · refine homologousOn_of_homotopy T (fun q => opposite ρ U W ((1 + q.1) / 2) q.2) ?_
      (fun s hs x hx => hop0 (by linarith [hs.1]) x hx)
      (fun s hs i p hp => ⟨_, by linarith [hs.1], hopb i p hp _⟩) fun x _ => ⟨by simp, by norm_num⟩
    have h1 : Continuous fun q : ℝ × S3 => π * ρ q.2 := (hρ.comp continuous_snd).const_mul π
    exact ((Real.continuous_cos.comp h1).continuousOn.smul
      (((continuous_const.add continuous_fst).div_const 2).continuousOn.smul
        (hU.comp continuous_snd.continuousOn fun q hq => hq.2))).add
      ((Real.continuous_sin.comp h1).continuousOn.smul
        (hW.comp continuous_snd.continuousOn fun q hq => hq.2))

end CGP.ExteriorCharge
