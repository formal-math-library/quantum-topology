/-
Discs whose coordinates straighten a parametrised square.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.DiscParam
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SquareCoords

/-!
# Discs in square coordinates

A parametrisation of an open set of a surface by an open set of the plane, followed by coordinates
`Φ` whose image holds a large square, gives a disc of radius `6` whose coordinates relative to the
centre are `Φ`.

## Main definitions

* `DefectTQFT.Net.Disc.rel U x`: the coordinates relative to the centre.

## Main results

* `DefectTQFT.Net.exists_squareDisc`: the discs.
-/

open Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The coordinates relative to the centre of a disc, as a pair. -/
def Disc.rel (U : Disc X) (x : X) : ℝ × ℝ :=
  (U.coord x 0 - U.centre 0, U.coord x 1 - U.centre 1)

variable [IsManifold (𝓡∂ 2) ∞ X]

/-- The coordinates of the plane, as a pair. -/
private def planePair : Plane →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

/-- **Discs in square coordinates.** -/
theorem exists_squareDisc {O S : Set (ℝ × ℝ)} {G : ℝ × ℝ → X} {Φ : ℝ × ℝ → ℝ × ℝ}
    (hO : IsOpen O) (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G O) (hGi : InjOn G O)
    (hGb : ∀ q ∈ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G q))
    (hS : IsOpen S) (hSO : S ⊆ O) (hΦ : ContDiffOn ℝ ∞ Φ S) (hΦi : InjOn Φ S)
    (hΦb : ∀ q ∈ S, Bijective (fderiv ℝ Φ q))
    (hΦR : Icc (-7 : ℝ) 7 ×ˢ Icc (-7 : ℝ) 7 ⊆ Φ '' S) :
    ∃ U : Disc X, U.radius = 6 ∧ U.carrier ⊆ (𝓡∂ 2).interior X ∧
      (∀ x ∈ U.chart.source, ∃ q ∈ S, G q = x ∧ U.rel x = Φ q) ∧
      (∀ q ∈ S, Φ q ∈ Plane.closedSquare → G q ∈ U.chart.source ∧ U.rel (G q) = Φ q) ∧
      (∀ x ∈ U.chart.source, U.rel x ∈ Plane.closedSquare → x ∈ U.carrier) ∧
      ∀ σ : ℝ, IsPreconnected (U.carrier ∩ {x | 0 < σ * (U.rel x).1}) := by
  classical
  set c₇ : Plane := !₂[7, 0] with hc₇
  set B := Metric.ball c₇ 7
  set w : Plane → ℝ × ℝ := fun z => planePair z - planePair c₇ with hw
  have hwd : ∀ z, HasFDerivAt w planePair z := fun z => planePair.hasFDerivAt.sub_const _
  have hwa : ∀ z, w z = (z 0 - c₇ 0, z 1 - c₇ 1) := fun z => rfl
  have hws : ContDiff ℝ ∞ w := planePair.contDiff.sub contDiff_const
  have hwb : Bijective planePair := by
    refine ⟨fun z z' h => ?_, fun p => ⟨!₂[p.1, p.2], rfl⟩⟩
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  have hwi : Injective w := fun z z' h => hwb.1 (sub_left_injective h)
  have hwS : ∀ z ∈ B, w z ∈ Φ '' S := fun z hz => by
    rw [hwa]
    refine hΦR ⟨abs_le.1 ?_, abs_le.1 ?_⟩
    all_goals
      refine le_trans ?_ (Metric.mem_ball.1 hz).le
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le (p := 2) z c₇ _
  set Ψ : ℝ × ℝ → ℝ × ℝ := invFunOn Φ S
  have hΨm : ∀ y ∈ Φ '' S, Ψ y ∈ S ∧ Φ (Ψ y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hint : ∀ q ∈ S, q ∈ (𝓘(ℝ, ℝ × ℝ)).interior (ℝ × ℝ) := fun _ _ =>
    BoundarylessManifold.isInteriorPoint
  have hΦm : ∀ q ∈ S, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ q) := fun q hq => by
    rw [mfderiv_eq_fderiv]
    exact hΦb q hq
  have hopen : IsOpen (Φ '' S) :=
    (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv hS hint hΦ.contMDiffOn hΦm).1
  have hΨs : ∀ y ∈ Φ '' S, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ y := by
    rintro _ ⟨q, hq, rfl⟩
    exact Clasper.SupportedIsotopy.contMDiffAt_invFunOn hS hint hΦ.contMDiffOn hΦi hΦm hq
  set P : Plane → X := fun z => G (Ψ (w z)) with hP
  have hΨw : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) ∞ (Ψ ∘ w) z := fun z hz =>
    (hΨs _ (hwS z hz)).comp z hws.contMDiff.contMDiffAt
  have hPs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ P B := fun z hz =>
    ((hG.contMDiffAt (hO.mem_nhds (hSO (hΨm _ (hwS z hz)).1))).comp z
      (hΨw z hz)).contMDiffWithinAt
  have hPi : InjOn P B := fun z hz z' hz' h => by
    obtain ⟨h1, h2⟩ := hΨm _ (hwS z hz)
    obtain ⟨h1', h2'⟩ := hΨm _ (hwS z' hz')
    refine hwi ?_
    rw [← h2, ← h2', hGi (hSO h1) (hSO h1') h]
  have hPb : ∀ z ∈ B, Bijective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) P z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hΨm _ (hwS z hz)
    have hΨd : DifferentiableAt ℝ Ψ (w z) :=
      (contMDiffAt_iff_contDiffAt.1 (hΨs _ (hwS z hz))).differentiableAt (by simp)
    have hid : (fderiv ℝ Φ (Ψ (w z))).comp (fderiv ℝ Ψ (w z)) = ContinuousLinearMap.id ℝ _ :=
      (((hΦ.contDiffAt (hS.mem_nhds h1)).differentiableAt (by simp)).hasFDerivAt.comp (w z)
        hΨd.hasFDerivAt).unique ((hasFDerivAt_id (w z)).congr_of_eventuallyEq (by
          filter_upwards [hopen.mem_nhds (hwS z hz)] with y hy using (hΨm y hy).2))
    have hΨb : Bijective (fderiv ℝ Ψ (w z)) := by
      rw [← Function.Bijective.of_comp_iff' (hΦb _ h1), ← ContinuousLinearMap.coe_comp, hid]
      exact bijective_id
    have hd : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) (Ψ ∘ w) z = (fderiv ℝ Ψ (w z)).comp planePair := by
      rw [mfderiv_eq_fderiv]
      exact (hΨd.hasFDerivAt.comp z (hwd z)).fderiv
    have e : mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) P z = _ :=
      mfderiv_comp z ((hG.contMDiffAt (hO.mem_nhds (hSO h1))).mdifferentiableAt (by simp))
        ((hΨw z hz).mdifferentiableAt (by simp))
    rw [e]
    refine (hGb _ (hSO h1)).comp ?_
    rw [show (fun z => Ψ (w z)) = Ψ ∘ w from rfl, hd]
    exact hΨb.comp hwb
  obtain ⟨U, hUc, hUR, hUs, hUcar, hUint, hUco⟩ := exists_disc_of_parametrisation
    (R := 6) (R' := 7) (by norm_num) (by norm_num) (by simp [hc₇]) hPs hPi hPb
  have hrel : ∀ z ∈ B, U.rel (P z) = w z := fun z hz => by
    rw [Disc.rel, hUco z hz, hUc, hwa]
  have hsmall : ∀ z, w z ∈ Plane.closedSquare → z ∈ Metric.closedBall c₇ 6 := fun z hz => by
    rw [hwa] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
    refine ⟨by norm_num, ?_⟩
    simp only [Real.dist_eq, sq_abs]
    nlinarith
  have hball : Metric.closedBall c₇ 6 ⊆ B := Metric.closedBall_subset_ball (by norm_num)
  refine ⟨U, hUR, hUint, fun x hx => ?_, fun q hq hqQ => ?_, fun x hx hxQ => ?_, fun σ => ?_⟩
  · rw [hUs] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := hΨm _ (hwS z hz)
    exact ⟨Ψ (w z), h1, rfl, (hrel z hz).trans h2.symm⟩
  · set z : Plane := !₂[(Φ q).1 + c₇ 0, (Φ q).2 + c₇ 1] with hz
    have hwz : w z = Φ q := by simp [hwa, hz]
    have hzb : z ∈ B := hball (hsmall z (hwz ▸ hqQ))
    have hPz : P z = G q := by
      show G (Ψ (w z)) = G q
      rw [hwz, show Ψ (Φ q) = q from hΦi.leftInvOn_invFunOn hq]
    exact ⟨hUs ▸ hPz ▸ mem_image_of_mem P hzb, by rw [← hPz, hrel z hzb, hwz]⟩
  · rw [hUs] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hrel z hz] at hxQ
    exact hUcar ▸ mem_image_of_mem P (hsmall z hxQ)
  · have hset : U.carrier ∩ {x | 0 < σ * (U.rel x).1} =
        P '' (Metric.closedBall c₇ 6 ∩ {z | 0 < σ * (z 0 - c₇ 0)}) := by
      rw [hUcar]
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        rwa [mem_ofPred_eq, hrel z (hball hz), hwa] at h
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩
        refine ⟨mem_image_of_mem P hz, ?_⟩
        rw [mem_ofPred_eq, hrel z (hball hz), hwa]
        exact h
    rw [hset]
    refine Convex.isPreconnected ?_ |>.image P (hPs.continuousOn.mono fun z hz => hball hz.1)
    refine (convex_closedBall _ _).inter ?_
    intro y hy y' hy' a b ha hb hab
    simp only [mem_ofPred_eq] at hy hy' ⊢
    have e : σ * ((a • y + b • y') 0 - c₇ 0) =
        a * (σ * (y 0 - c₇ 0)) + b * (σ * (y' 0 - c₇ 0)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (σ * c₇ 0) * hab
    rw [e]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith [show b = 1 by linarith]
    · nlinarith [mul_nonneg hb hy'.le, mul_pos ha' hy]

end DefectTQFT.Net

end
