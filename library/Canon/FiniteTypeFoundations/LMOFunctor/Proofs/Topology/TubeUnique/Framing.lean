/-
Framings read in the coordinates of a tube.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.PeriodicCarried
import Canon.Lemmas.Tangle.Reparam
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Framings read in the coordinates of a tube

What the comparison of periodic tubes asks of one component: the sign of the change of
coordinates along the core, the homotopy that a deformation of the framing gives in the coordinates
of the second tube, and the periodic continuation of a change of parameter of the unit interval.

## Main definitions and results

* `FiniteTypeFoundations.frameDet`
* `FiniteTypeFoundations.exists_framing_homotopy`
* `FiniteTypeFoundations.exists_periodic_extension`
* `FiniteTypeFoundations.IsPeriodicTubes.transform`
-/

open Set Filter Topology Metric Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations

/-- The determinant of the change of coordinates of the discs from `D` to `D'`. -/
def frameDet (D D' : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (conj (D'.inverse (D (0, 1))).2 * (D'.inverse (D (0, Complex.I))).2).im

variable {D D' : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- A bijective linear map is an equivalence. -/
theorem exists_equiv_of_bijective (h : Bijective D) :
    ∃ L : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D :=
  ⟨(LinearEquiv.ofBijective D.toLinearMap h).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem apply_inverse_of_bijective (h : Bijective D) (x : EuclideanSpace ℝ (Fin 3)) :
    D (D.inverse x) = x := by
  obtain ⟨L, rfl⟩ := exists_equiv_of_bijective h
  simp

theorem inverse_apply_of_bijective (h : Bijective D) (x : ℝ × ℂ) : D.inverse (D x) = x := by
  obtain ⟨L, rfl⟩ := exists_equiv_of_bijective h
  simp

theorem frameDet_self (h : Bijective D) : frameDet D D = 1 := by
  simp [frameDet, inverse_apply_of_bijective h]

/-- Reflecting the discs of the first map changes the sign of the determinant. -/
theorem frameDet_comp_conj (D D' : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frameDet (D.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) D' =
      -frameDet D D' := by
  have h : ((0 : ℝ), conj Complex.I) = -((0 : ℝ), Complex.I) := by simp [Complex.conj_I]
  simp only [frameDet, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, h, map_neg, Prod.snd_neg]
  simp [Complex.mul_im]

/-- **The change of coordinates of the discs is not degenerate** when the first map carries the
direction of the core into that of the second. -/
theorem frameDet_ne_zero (h : Bijective D) (h' : Bijective D') {l : ℝ} (hl : l ≠ 0)
    (hcore : D (1, 0) = l • D' (1, 0)) : frameDet D D' ≠ 0 := by
  set p := D'.inverse (D (0, 1))
  set q := D'.inverse (D (0, Complex.I))
  intro h0
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : ℝ, x • p.2 + y • q.2 = 0 ∧ ¬(x = 0 ∧ y = 0) := by
    by_cases hp : p.2 = 0
    · exact ⟨1, 0, by simp [hp], by simp⟩
    · refine ⟨(conj p.2 * q.2).re, -Complex.normSq p.2, ?_, fun h => ?_⟩
      · have hr : conj p.2 * q.2 = ((conj p.2 * q.2).re : ℂ) :=
          Complex.ext (by simp) (by simpa [frameDet] using h0)
        have he : p.2 * (conj p.2 * q.2) = (Complex.normSq p.2 : ℂ) * q.2 := by
          rw [← Complex.mul_conj]; ring
        rw [Complex.real_smul, Complex.real_smul, ← hr, Complex.ofReal_neg, neg_mul]
        linear_combination he
      · exact hp (Complex.normSq_eq_zero.1 (neg_eq_zero.1 h.2))
  set v : ℝ × ℂ := (0, (x : ℂ) + y * Complex.I)
  have hv : v = x • ((0 : ℝ), (1 : ℂ)) + y • ((0 : ℝ), Complex.I) := by
    simp [v, Complex.real_smul]
  have hL : D'.inverse (D v) = (x * p.1 + y * q.1, 0) := by
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    exact Prod.ext rfl hxy
  set s := x * p.1 + y * q.1
  have hD : D v = D ((s / l) • ((1 : ℝ), (0 : ℂ))) := by
    rw [map_smul, hcore, smul_smul, div_mul_cancel₀ _ hl, ← map_smul,
      show s • ((1 : ℝ), (0 : ℂ)) = (s, 0) by simp, ← hL, apply_inverse_of_bijective h']
  have e : (x : ℂ) + y * Complex.I = 0 := by
    simpa [v] using congrArg Prod.snd (h.1 hD)
  exact hne ⟨by simpa using congrArg Complex.re e, by simpa using congrArg Complex.im e⟩

variable {F F' : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {T A : Set ℝ} {φ : ℝ → ℝ}

/-- The differential along the core of a map smooth there depends continuously on the parameter. -/
theorem continuousOn_fderiv_core (hd : ∀ t ∈ T, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F p) :
    ContinuousOn (fun t => fderiv ℝ F (t, 0)) T := fun t ht =>
  ((((hd t ht).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).comp
    (f := fun s : ℝ => ((s, 0) : ℝ × ℂ))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

/-- Reading vectors in the coordinates of the discs is continuous. -/
theorem continuousOn_inverse_snd
    (hd : ∀ t ∈ T, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F' p) ∧
      Bijective (fderiv ℝ F' (t, 0)))
    {X : Type*} [TopologicalSpace X] {s : Set X} {θ : X → ℝ} (hθ : ContinuousOn θ s)
    (hθs : MapsTo θ s T) {W : X → EuclideanSpace ℝ (Fin 3)} (hW : ContinuousOn W s) :
    ContinuousOn (fun x => ((fderiv ℝ F' (θ x, 0)).inverse (W x)).2) s := by
  have h1 : ContinuousOn (fun x => fderiv ℝ F' (θ x, 0)) s :=
    (continuousOn_fderiv_core fun t ht => (hd t ht).1).comp hθ hθs
  have h2 : ContinuousOn (fun x => (fderiv ℝ F' (θ x, 0)).inverse) s := fun x hx => by
    obtain ⟨L, hL⟩ := exists_equiv_of_bijective (hd _ (hθs hx)).2
    have h3 : ContinuousAt ContinuousLinearMap.inverse (fderiv ℝ F' (θ x, 0)) :=
      hL ▸ (contDiffAt_map_inverse (n := 0) L).continuousAt
    exact Tendsto.comp h3 (h1 x hx)
  exact continuous_snd.comp_continuousOn (h2.clm_apply hW)

/-- The determinant is continuous along the cores. -/
theorem continuousOn_frameDet (hd : ∀ t ∈ T, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F p)
    (hd' : ∀ t ∈ T, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F' p) ∧
      Bijective (fderiv ℝ F' (t, 0)))
    (hφ : Continuous φ) (hφT : MapsTo φ T T) :
    ContinuousOn (fun t => frameDet (fderiv ℝ F (t, 0)) (fderiv ℝ F' (φ t, 0))) T :=
  Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn
    (continuousOn_inverse_snd hd' hφ.continuousOn hφT
      ((continuousOn_fderiv_core hd).clm_apply continuousOn_const))).mul
    (continuousOn_inverse_snd hd' hφ.continuousOn hφT
      ((continuousOn_fderiv_core hd).clm_apply continuousOn_const)))

/-- A continuous function without zeros on a connected set keeps its sign. -/
theorem pos_of_isPreconnected {d : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hd : ContinuousOn d s) (h0 : ∀ t ∈ s, d t ≠ 0) {a : ℝ} (ha : a ∈ s) (hpos : 0 < d a) {t : ℝ}
    (ht : t ∈ s) : 0 < d t := by
  by_contra h
  obtain ⟨c, hc, e⟩ := hs.intermediate_value ht ha hd ⟨not_lt.1 h, hpos.le⟩
  exact h0 c hc e

/-- **A deformation of the framing gives a homotopy of the first direction of the discs.**  In
the coordinates of the second tube the vectors `W`, nowhere along the core, give a path from the
positive reals to the first direction of the first tube. -/
theorem exists_framing_homotopy (hT : IsOpen T) (hA : IsOpen A) (hTA : Tᶜ ⊆ A)
    (hT1 : ∀ t, t + 1 ∈ T ↔ t ∈ T) (hφ : Continuous φ) (hφ1 : ∀ t, φ (t + 1) = φ t + 1)
    (hφT : ∀ t ∈ T, φ t ∈ T)
    (hd' : ∀ t ∈ T, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ F' p) ∧
      Bijective (fderiv ℝ F' (t, 0)))
    (hper : ∀ t ∈ T, fderiv ℝ F' (t + 1, 0) = fderiv ℝ F' (t, 0))
    {W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hW : ContinuousOn (uncurry W) (Icc (0 : ℝ) 1 ×ˢ T))
    (hW1 : ∀ u, ∀ t ∈ T, W u (t + 1) = W u t)
    (hWne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T, ∀ r : ℝ, W u t ≠ r • fderiv ℝ F' (φ t, 0) (1, 0))
    (h0 : ∀ t ∈ T, ∃ C d : ℝ, 0 < C ∧
      fderiv ℝ F' (φ t, 0) (0, 1) = C • W 0 t + d • fderiv ℝ F' (φ t, 0) (1, 0))
    (h1 : ∀ t ∈ T, ∃ C d : ℝ, 0 < C ∧
      fderiv ℝ F (t, 0) (0, 1) = C • W 1 t + d • fderiv ℝ F' (φ t, 0) (1, 0))
    (hWA : ∀ t ∈ A ∩ T, ∀ u ∈ Icc (0 : ℝ) 1, W u t = W 0 t) :
    ∃ Z : ℝ → ℝ → ℂ, ContinuousOn (uncurry Z) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ u t, u ∈ Icc (0 : ℝ) 1 → Z u t ≠ 0) ∧ (∀ u, Periodic (Z u) 1) ∧
      (∀ t, ∃ c : ℝ, 0 < c ∧ Z 0 t = c) ∧
      (∀ t ∈ T, ∃ c : ℝ, 0 < c ∧ Z 1 t =
        c • ((fderiv ℝ F' (φ t, 0)).inverse (fderiv ℝ F (t, 0) (0, 1))).2) ∧
      ∀ t ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ Z u t = c := by
  classical
  let Y : ℝ → ℝ → ℂ := fun u t => ((fderiv ℝ F' (φ t, 0)).inverse (W u t)).2
  have hbij : ∀ t ∈ T, Bijective (fderiv ℝ F' (φ t, 0)) := fun t ht => (hd' _ (hφT t ht)).2
  have hY : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T, Y u t ≠ 0 := fun u hu t ht e => by
    refine hWne u hu t ht ((fderiv ℝ F' (φ t, 0)).inverse (W u t)).1 ?_
    conv_lhs => rw [← apply_inverse_of_bijective (hbij t ht) (W u t)]
    rw [← map_smul]
    exact congrArg _ (Prod.ext (by simp) (e.trans (by simp)))
  have hC : ∀ t ∈ T, ∀ u C d, ∀ x : EuclideanSpace ℝ (Fin 3),
      x = C • W u t + d • fderiv ℝ F' (φ t, 0) (1, 0) →
      ((fderiv ℝ F' (φ t, 0)).inverse x).2 = C • Y u t := fun t ht u C d x e => by
    rw [e, map_add, map_smul, map_smul, inverse_apply_of_bijective (hbij t ht)]
    simp [Y]
  have hY0 : ∀ t ∈ T, ∃ c : ℝ, 0 < c ∧ Y 0 t = c := fun t ht => by
    obtain ⟨C, d, hC0, e⟩ := h0 t ht
    have e' := hC t ht 0 C d _ e
    rw [inverse_apply_of_bijective (hbij t ht)] at e'
    refine ⟨C⁻¹, inv_pos.2 hC0, ?_⟩
    rw [← inv_smul_smul₀ hC0.ne' (Y 0 t), ← e']
    simp [Complex.real_smul]
  let Z : ℝ → ℝ → ℂ := fun u t => if t ∈ T then ‖Y u t‖⁻¹ • Y u t else 1
  have hone : ∀ t ∈ T, ∀ u, (∃ c : ℝ, 0 < c ∧ Y u t = c) → Z u t = 1 := fun t ht u hc => by
    obtain ⟨c, hc, e⟩ := hc
    simp [Z, ht, e, abs_of_pos hc, Complex.real_smul, hc.ne']
  have hZA : ∀ t ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, Z u t = 1 := fun t ht u hu => by
    by_cases hT' : t ∈ T
    · refine hone t hT' u ?_
      simpa [Y, hWA t ⟨ht, hT'⟩ u hu] using hY0 t hT'
    · exact if_neg hT'
  refine ⟨Z, fun q hq => ?_, fun u t hu => ?_, fun u t => ?_, fun t => ⟨1, one_pos, ?_⟩,
    fun t ht => ?_, fun t ht u hu => ⟨1, one_pos, by simpa using hZA t ht u hu⟩⟩
  · by_cases hq' : q.2 ∈ A
    · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => (1 : ℂ))
        continuousWithinAt_const ?_ (hZA _ hq' _ hq.1)
      filter_upwards [inter_mem_nhdsWithin _ ((hA.preimage continuous_snd).mem_nhds hq')] with p hp
      exact hZA _ hp.2 _ hp.1.1
    · have hqT : q.2 ∈ T := not_not.1 fun h => hq' (hTA h)
      have hYc : ContinuousOn (uncurry Y) (Icc (0 : ℝ) 1 ×ˢ T) :=
        continuousOn_inverse_snd hd' (hφ.comp continuous_snd).continuousOn
          (fun p hp => hφT _ hp.2) hW
      have hfor : ContinuousOn (fun p : ℝ × ℝ => ‖uncurry Y p‖⁻¹ • uncurry Y p)
          (Icc (0 : ℝ) 1 ×ˢ T) :=
        (hYc.norm.inv₀ fun p hp => norm_ne_zero_iff.2 (hY _ hp.1 _ hp.2)).smul hYc
      have hn : Icc (0 : ℝ) 1 ×ˢ T ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] q := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨_, (hT.preimage continuous_snd).mem_nhds hqT, fun p hp => ⟨hp.2.1, hp.1⟩⟩
      exact ((hfor.congr fun p hp => by simp [Z, uncurry, hp.2]) q ⟨hq.1, hqT⟩).mono_of_mem_nhdsWithin
        hn
  · by_cases ht : t ∈ T
    · simp [Z, ht, hY u hu t ht]
    · simp [Z, ht]
  · by_cases ht : t ∈ T
    · simp [Z, Y, ht, (hT1 t).2 ht, hW1 u t ht, hφ1, hper _ (hφT t ht)]
    · simp [Z, ht, (hT1 t).not.2 ht]
  · by_cases ht : t ∈ T
    · simpa using hone t ht 0 (hY0 t ht)
    · simp [Z, ht]
  · obtain ⟨C, d, hC0, e⟩ := h1 t ht
    refine ⟨‖Y 1 t‖⁻¹ * C⁻¹, mul_pos (inv_pos.2 (norm_pos_iff.2
      (hY 1 (right_mem_Icc.2 zero_le_one) t ht))) (inv_pos.2 hC0), ?_⟩
    rw [hC t ht 1 C d _ e, smul_smul, mul_assoc, inv_mul_cancel₀ hC0.ne', mul_one]
    simp [Z, ht]

/-- A point within less than `δ ≤ 1 / 2` of an integer is so near to the integer that it has as
fractional part or as the part missing to one. -/
theorem fract_lt_of_norm_lt {t δ : ℝ} (h : ‖(t : AddCircle (1 : ℝ))‖ < δ) :
    Int.fract t < δ ∨ 1 - δ < Int.fract t := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, min_lt_iff] at h
  exact h.imp_right fun h => by linarith

/-- **A change of parameter of the unit interval that is the identity near its ends continues
periodically.** -/
theorem exists_periodic_extension {φ : ℝ → ℝ} (hφ : TangleB.IsIncrDiffeo φ) (h0 : φ 0 = 0)
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hid : ∀ t ∈ Icc 0 η ∪ Icc (1 - η) 1, φ t = t) :
    ∃ ψ : ℝ → ℝ, TangleB.IsIncrDiffeo ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      (∀ t, ψ t = ⌊t⌋ + φ (Int.fract t)) ∧ ∀ t : ℝ, ‖(t : AddCircle (1 : ℝ))‖ < η → ψ t = t := by
  let ψ : ℝ → ℝ := fun t => ⌊t⌋ + φ (Int.fract t)
  have hid' : ∀ t : ℝ, ‖(t : AddCircle (1 : ℝ))‖ < η → ψ t = t := fun t ht => by
    have hm : Int.fract t ∈ Icc 0 η ∪ Icc (1 - η) 1 :=
      (fract_lt_of_norm_lt ht).imp (fun h => ⟨Int.fract_nonneg t, h.le⟩)
        fun h => ⟨h.le, (Int.fract_lt_one t).le⟩
    simp only [ψ, hid _ hm, Int.floor_add_fract]
  have hnear : IsOpen {t : ℝ | ‖(t : AddCircle (1 : ℝ))‖ < η} :=
    isOpen_lt (continuous_norm.comp (AddCircle.continuous_mk' 1)) continuous_const
  have hloc : ∀ t, ∃ d : ℝ, 0 < d ∧ HasDerivAt ψ d t ∧ ContDiffAt ℝ ∞ ψ t := by
    intro t
    by_cases ht : ‖(t : AddCircle (1 : ℝ))‖ < η
    · have he : ψ =ᶠ[𝓝 t] id := by
        filter_upwards [hnear.mem_nhds ht] with s hs using hid' s hs
      exact ⟨1, one_pos, (hasDerivAt_id t).congr_of_eventuallyEq he,
        contDiffAt_id.congr_of_eventuallyEq he⟩
    · have hf : Int.fract t ≠ 0 := fun h => ht (by
        rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, h]
        simpa using hη)
      have hfl : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
        ⟨(Int.floor_le t).lt_of_ne fun e => hf (by rw [← e, Int.fract_intCast]),
          Int.lt_floor_add_one t⟩
      have he : ψ =ᶠ[𝓝 t] fun s => (⌊t⌋ : ℝ) + φ (s - ⌊t⌋) := by
        filter_upwards [isOpen_Ioo.mem_nhds hfl] with s hs
        have e : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩
        simp only [ψ, Int.fract, e]
      exact ⟨_, hφ.deriv_pos (t - ⌊t⌋),
        (((hφ.hasDerivAt _).comp_sub_const t _).const_add _).congr_of_eventuallyEq he,
        ((contDiffAt_const.add ((hφ.contDiff.comp
          (contDiff_id.sub contDiff_const)).contDiffAt)).congr_of_eventuallyEq he)⟩
  have hc : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun t =>
    let ⟨_, _, _, h⟩ := hloc t; h
  have hint : ∀ n : ℤ, ψ n = n := fun n => by simp [ψ, h0]
  refine ⟨ψ, ⟨hc, fun t => ?_, fun y => ?_⟩, fun t => ?_, fun t => rfl, hid'⟩
  · obtain ⟨d, hd, h, -⟩ := hloc t
    rwa [h.deriv]
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (⌊y⌋ : ℝ) ≤ ⌊y⌋ + 1 by linarith)
      hc.continuous.continuousOn
      (show y ∈ Icc (ψ (⌊y⌋ : ℝ)) (ψ ((⌊y⌋ : ℝ) + 1)) by
        rw [hint, ← Int.cast_one, ← Int.cast_add, hint]
        exact ⟨Int.floor_le y, by push_cast; exact (Int.lt_floor_add_one y).le⟩)
    exact ⟨x, hx⟩
  · simp only [ψ, Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring

/-- A family of periodic tubes carried by a homeomorphism, renumbered and perhaps reflected in the
discs, is one. -/
theorem IsPeriodicTubes.transform {ι ι' : Type*} {F : ι → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {T : ι → Set ℝ} {T' : ι' → Set ℝ} {R : ℝ} (h : IsPeriodicTubes F T R)
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) {π : ι' → ι} (hπ : Injective π)
    (hT : ∀ i, T (π i) = T' i) (ρ : ι' → ℂ ≃ₗᵢ[ℝ] ℂ) :
    IsPeriodicTubes (fun i p => H (F (π i) (p.1, ρ i p.2))) T' R where
  isOpen i := hT i ▸ h.isOpen (π i)
  add_one_mem i := hT i ▸ h.add_one_mem (π i)
  continuousOn i := H.continuous.comp_continuousOn ((h.continuousOn (π i)).comp
    (continuous_fst.prodMk ((ρ i).continuous.comp continuous_snd)).continuousOn
    fun p hp => ⟨(hT i).symm ▸ hp.1, by simpa using hp.2⟩)
  periodic i p hp := congrArg H (h.periodic (π i) (p.1, ρ i p.2)
    ⟨(hT i).symm ▸ hp.1, by simpa using hp.2⟩)
  inj i j p hp q hq e := by
    obtain ⟨hij, n, hn⟩ := h.inj (π i) (π j) (p.1, ρ i p.2) ⟨(hT i).symm ▸ hp.1, by simpa using hp.2⟩
      (q.1, ρ j q.2) ⟨(hT j).symm ▸ hq.1, by simpa using hq.2⟩ (H.injective e)
    obtain rfl := hπ hij
    refine ⟨rfl, n, Prod.ext ?_ ?_⟩
    · simpa using congrArg Prod.fst hn
    · exact (ρ i).injective (by simpa using congrArg Prod.snd hn)

end FiniteTypeFoundations

end
