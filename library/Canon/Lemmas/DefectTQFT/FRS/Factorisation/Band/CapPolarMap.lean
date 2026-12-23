/-
The half-discs of a cut sheet in polar coordinates.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Polar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces

/-!
# Polar coordinates of the half-discs

The band of radii in `(0, 1]` and angles near those of a half turn, with the first coordinate the
distance from the circle, is embedded into a cut sheet by each of its two half-discs, the circle
going to the boundary.

## Main definitions

* `DefectTQFT.FRS.IntervalCut.capPolarMap Y b (v, φ)`: the point of radius `1 - v` and angle `φ`
  of the half-disc of side `b`.

## Main results

* `DefectTQFT.FRS.IntervalCut.contMDiffOn_capPolarMap`,
  `DefectTQFT.FRS.IntervalCut.capPolarMap_mem_boundary_iff`,
  `DefectTQFT.FRS.IntervalCut.capPolarMap_injective`,
  `DefectTQFT.FRS.IntervalCut.injective_mfderivWithin_capPolarMap`.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open FlatDisc

/-- Distances from the circle below `1` and angles at most `ε` off those of the half turn. -/
def capStrip (ε : ℝ) : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ioo (-ε) (π + ε)

/-- A point of the strip has its angle in the range of the polar coordinates. -/
theorem capStrip_snd_mem {ε : ℝ} (hε : ε < 1) {p : ℝ × ℝ} (hp : p ∈ capStrip ε) :
    p.2 ∈ Ioo (-(π / 2)) (3 * π / 2) :=
  ⟨by linarith [hp.2.1, Real.two_le_pi], by linarith [hp.2.2, Real.two_le_pi]⟩

/-- The polar points of the strip lie in the half-disc. -/
theorem capPolar_mem_discCap {ε : ℝ} (hε : 0 < ε) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ capStrip ε) :
    capPolar b (1 - p.1) p.2 ∈ discCap ε b := by
  have hρ : 1 - p.1 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
  have hs : -ε < Real.sin p.2 := by
    rcases le_or_gt 0 p.2 with h0 | h0
    · rcases le_or_gt p.2 π with hπ | hπ
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ]
      · have h := Real.sin_le (sub_nonneg.2 hπ.le)
        rw [Real.sin_sub_pi] at h
        linarith [hp.2.2]
    · have h := Real.sin_le (neg_nonneg.2 h0.le)
      rw [Real.sin_neg] at h
      linarith [hp.2.1]
  refine ⟨capPolar_mem_disc b _ ⟨hρ.1.le, hρ.2⟩, ?_⟩
  rw [side_mul_capPolar_snd]
  nlinarith [mul_le_mul_of_nonneg_right hρ.2 hε.le, mul_lt_mul_of_pos_left hs hρ.1]

theorem contDiff_capPolar_sub (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => capPolar b (1 - p.1) p.2 := by
  unfold capPolar
  fun_prop

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The point of distance `v` from the circle and angle `φ` of the half-disc of side `b`. -/
def capPolarMap (b : Bool) (p : ℝ × ℝ) : Y.sheet.carrier :=
  Y.cap b (capPolar b (1 - p.1) p.2)

theorem contMDiffOn_capPolarMap (hε : 0 < ε) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Y.capPolarMap b) (capStrip ε) :=
  (Y.cap_smooth b).comp (contDiff_capPolar_sub b).contMDiff.contMDiffOn fun _ hp =>
    capPolar_mem_discCap hε b hp

theorem capPolarMap_mem_boundary_iff (hε : 0 < ε) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ capStrip ε) :
    Y.capPolarMap b p ∈ (𝓡∂ 2).boundary Y.sheet.carrier ↔ p.1 = 0 := by
  rw [capPolarMap, (Y.cap_positive b _ (capPolar_mem_discCap hε b hp)).1]
  have h : (capPolar b (1 - p.1) p.2).1 ^ 2 + (capPolar b (1 - p.1) p.2).2 ^ 2 = (1 - p.1) ^ 2 := by
    have hs : side b * side b = 1 := by cases b <;> simp [side]
    simp only [capPolar]
    linear_combination (1 - p.1) ^ 2 * Real.sin_sq_add_cos_sq p.2 +
      (1 - p.1) ^ 2 * Real.sin p.2 ^ 2 * hs
  rw [h]
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1]; norm_num⟩
  rcases sq_eq_one_iff.1 h1 with h2 | h2 <;> linarith [hp.1.1, hp.1.2]

/-- The two maps are jointly injective. -/
theorem capPolarMap_injective (hε : ε ∈ Ioo (0 : ℝ) 1) {b b' : Bool} {p p' : ℝ × ℝ}
    (hp : p ∈ capStrip ε) (hp' : p' ∈ capStrip ε) (h : Y.capPolarMap b p = Y.capPolarMap b' p') :
    b = b' ∧ p = p' := by
  obtain ⟨rfl, he⟩ := Y.cap_injective b b' _ _ (capPolar_mem_discCap hε.1 b hp)
    (capPolar_mem_discCap hε.1 b' hp') h
  have h1 := capCoords_capPolar b (show 0 < 1 - p.1 by linarith [hp.1.2])
    (Ioo_subset_Ioc_self (capStrip_snd_mem hε.2 hp))
  rw [he, capCoords_capPolar b (show 0 < 1 - p'.1 by linarith [hp'.1.2])
    (Ioo_subset_Ioc_self (capStrip_snd_mem hε.2 hp'))] at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  exact ⟨rfl, Prod.ext (by linarith) h3.symm⟩

theorem injective_mfderivWithin_capPolarMap (hε : ε ∈ Ioo (0 : ℝ) 1) (b : Bool) {p : ℝ × ℝ}
    (hp : p ∈ capStrip ε) : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.capPolarMap b) (capStrip ε) p) := by
  set P : ℝ × ℝ → ℝ × ℝ := fun q => capPolar b (1 - q.1) q.2 with hP
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (capStrip ε) p :=
    ((uniqueDiffOn_Ico 0 1).prod (isOpen_Ioo.uniqueDiffOn) p hp).uniqueMDiffWithinAt
  have hin : ∀ q ∈ capStrip ε, P q ∈ disc := fun q hq => (capPolar_mem_discCap hε.1 b hq).1
  set g : ℝ × ℝ → Carrier := flatPt ∘ P with hg
  have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (capStrip ε) p :=
    ((contMDiffOn_flatPt.comp (contDiff_capPolar_sub b).contMDiff.contMDiffOn hin) p
      hp).mdifferentiableWithinAt (by simp)
  have hPinj : Function.Injective (fderiv ℝ P p) := fun a a' h => by
    have hslit : capVec b (P p) ∈ Complex.slitPlane := by
      rw [hP, capVec_capPolar, Complex.mem_slitPlane_iff]
      have hφ := capStrip_snd_mem hε.2 hp
      have hρ : 0 < 1 - p.1 := by linarith [hp.1.2]
      rcases eq_or_ne (Real.cos p.2) 0 with hc | hc
      · refine Or.inl (mul_pos hρ ?_)
        rcases le_or_gt p.2 0 with h0 | h0
        · exact absurd hc (Real.cos_pos_of_mem_Ioo ⟨hφ.1, by linarith [Real.pi_pos]⟩).ne'
        · rcases lt_or_ge p.2 π with h1 | h1
          · exact Real.sin_pos_of_pos_of_lt_pi h0 h1
          · exact absurd hc
              (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos])
                (by linarith [hφ.2])).ne
      · exact Or.inr (neg_ne_zero.2 (mul_ne_zero hρ.ne' hc))
    have hev : capCoords b ∘ P =ᶠ[𝓝 p] fun q => (1 - q.1, q.2) := by
      filter_upwards [((isOpen_Iio (a := (1 : ℝ))).preimage continuous_fst).mem_nhds
          (show p.1 < 1 from hp.1.2),
        ((isOpen_Ioo (a := -(π / 2)) (b := 3 * π / 2)).preimage continuous_snd).mem_nhds
          (capStrip_snd_mem hε.2 hp)] with q hq1 hq2
      exact capCoords_capPolar b (sub_pos.2 hq1) (Ioo_subset_Ioc_self hq2)
    have hd := (((hasFDerivAt_fst (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_sub 1).prodMk
      (hasFDerivAt_snd (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_of_eventuallyEq hev
    have hc := ((contDiffAt_capCoords b hslit).differentiableAt (by simp)).hasFDerivAt.comp p
      ((contDiff_capPolar_sub b).differentiable (by simp) p).hasFDerivAt
    have he := DFunLike.congr_fun (hd.unique hc) (a - a')
    rw [ContinuousLinearMap.comp_apply, ← hP, map_sub (fderiv ℝ P p), h, sub_self, map_zero] at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    exact Prod.ext (sub_eq_zero.1 (neg_eq_zero.1 e1)) (sub_eq_zero.1 e2)
  have hflat : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord (g p) :=
    contMDiff_flatCoord.mdifferentiable (by simp) _
  have hginj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (capStrip ε) p) := by
    refine Function.Injective.of_comp (f := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord (g p)) ?_
    have hcomp := (hflat.hasMFDerivAt.comp_hasMFDerivWithinAt p
      hgd.hasMFDerivWithinAt).congr_of_eventuallyEq (f₁ := P)
      (eventually_nhdsWithin_of_forall fun q hq => (flatCoord_flatPt (hin q hq)).symm)
      (flatCoord_flatPt (hin p hp)).symm
    have hP' : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) P (capStrip ε) p (fderiv ℝ P p) :=
      ((contDiff_capPolar_sub b).differentiable (by simp)
        p).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    intro a a' h
    exact hPinj (((DFunLike.congr_fun (hu.eq hP' hcomp) a).trans h).trans
      (DFunLike.congr_fun (hu.eq hP' hcomp) a').symm)
  have hloc := Y.isLocalDiffeomorphAt_cap b (capPolar_mem_discCap hε.1 b hp)
  have hcapd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Y.cap b ∘ flatCoord) (g p) :=
    hloc.contMDiffAt.mdifferentiableAt (by simp)
  have hq : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.capPolarMap b) (capStrip ε) p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b ∘ flatCoord) (g p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (capStrip ε) p) :=
    ((hcapd.hasMFDerivAt.comp_hasMFDerivWithinAt p hgd.hasMFDerivWithinAt).congr_of_eventuallyEq
      (f₁ := Y.capPolarMap b)
      (eventually_nhdsWithin_of_forall fun q hq => congrArg (Y.cap b)
        (flatCoord_flatPt (hin q hq)).symm)
      (congrArg (Y.cap b) (flatCoord_flatPt (hin p hp)).symm)).mfderivWithin hu
  rw [hq]
  exact (hloc.bijective_mfderiv (by simp)).1.comp hginj

end IntervalCut

end DefectTQFT.FRS

end
