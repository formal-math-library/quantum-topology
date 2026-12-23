/-
Straight pieces of lines across a band and of meridians of caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames
import Canon.Lemmas.DefectTQFT.FRS.Net.Segments

/-!
# Straight lines at a circle

The lines `φ = const` of a band and the meridians of the caps are run through at constant speed
between two heights.

## Main definitions

* `DefectTQFT.FRS.bandLine f r φ`: the line of a band at the angle `φ`, by the height.
* `DefectTQFT.FRS.between lo hi`: the affine change of parameter from `lo` to `hi`.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.regular_bandLine`, `DefectTQFT.FRS.CircleCut.regular_meridian`:
  the lines are regular.
* `DefectTQFT.FRS.mfderivWithin_comp_between`: their velocity at constant speed.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Real
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The affine map of `[0, 1]` onto the heights from `lo` to `hi`. -/
def between (lo hi s : ℝ) : ℝ :=
  lo + (hi - lo) * s

theorem between_level (lo hi : ℝ) (e : Bool) :
    between lo hi (level e) = if e then hi else lo := by
  cases e <;> simp [between, level]

theorem between_mem {lo hi s : ℝ} (h : lo ≤ hi) (hs : s ∈ Icc (0 : ℝ) 1) :
    between lo hi s ∈ Icc lo hi := by
  constructor <;> simp only [between] <;> nlinarith [hs.1, hs.2]

theorem between_mem_uIcc {lo hi s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    between lo hi s ∈ uIcc lo hi := by
  rcases le_total lo hi with h | h
  · exact Icc_subset_uIcc (between_mem h hs)
  · refine Icc_subset_uIcc' ⟨?_, ?_⟩ <;> simp only [between] <;> nlinarith [hs.1, hs.2]

theorem between_injective {lo hi : ℝ} (h : lo ≠ hi) : Function.Injective (between lo hi) :=
  fun _ _ e => mul_left_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel e)

theorem contDiff_between (lo hi : ℝ) : ContDiff ℝ ∞ (between lo hi) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem hasDerivAt_between (lo hi s : ℝ) : HasDerivAt (between lo hi) (hi - lo) s :=
  ((((hasDerivAt_id s).const_mul (hi - lo)).const_add lo).congr_deriv (mul_one _))

/-- The velocity of a curve run through affinely. -/
theorem mfderivWithin_comp_between {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {g : ℝ → X} {lo hi s : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (between lo hi s)) (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (g ∘ between lo hi) (Icc 0 1) s 1 :
        EuclideanSpace ℝ (Fin 2)) = (hi - lo) •
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (between lo hi s) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  refine (Net.mfderivWithin_comp_apply_one (J := univ) hg.mdifferentiableWithinAt
    (hasDerivAt_between lo hi s).hasDerivWithinAt univ_mem
    (uniqueDiffOn_Icc zero_lt_one s hs)).trans ?_
  rw [mfderivWithin_univ]

/-- A regular curve run through affinely is regular. -/
theorem regular_comp_between {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {g : ℝ → X} {lo hi : ℝ} (h : lo ≠ hi)
    (hg : ∀ a ∈ uIcc lo hi, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g a)
    (hr : ∀ a ∈ uIcc lo hi, (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g ∘ between lo hi) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (g ∘ between lo hi) (Icc 0 1) s 1 ≠ 0 := by
  refine ⟨fun s hs => ((hg _ (between_mem_uIcc hs)).comp s
    (contDiff_between lo hi).contMDiff.contMDiffAt).contMDiffWithinAt, fun s hs => ?_⟩
  rw [mfderivWithin_comp_between ((hg _ (between_mem_uIcc hs)).mdifferentiableAt (by simp)) hs]
  exact smul_ne_zero (sub_ne_zero.2 h.symm) (hr _ (between_mem_uIcc hs))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ}

/-- The line of a band at one angle, by the height. -/
def bandLine {α : Type*} (f : ℝ × ℝ × ℝ → α) (r φ a : ℝ) : α :=
  bandMap f r (φ, a)

namespace IsCircleCollar

theorem contMDiffAt_bandLine (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (φ : ℝ) {a : ℝ} (ha : |a| ≤ 3) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (bandLine f r φ) a :=
  (hf.contMDiffAt_bandMap (q := (φ, a)) hr (mul_abs_lt hr hr3 ha)).comp a
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt

theorem regular_bandLine (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) (φ : ℝ)
    {a : ℝ} (ha : |a| ≤ 3) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (bandLine f r φ) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  have hloc := hf.isLocalDiffeomorphAt_bandMap (q := (φ, a)) hr (mul_abs_lt hr hr3 ha)
  have hc : HasDerivAt (fun s : ℝ => (φ, s)) ((0 : ℝ), (1 : ℝ)) a :=
    (hasDerivAt_const a φ).prodMk (hasDerivAt_id a)
  have hd := ((hloc.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f := fun s => (φ, s)) a
    hc.hasFDerivAt.hasMFDerivAt).mfderiv
  intro h
  have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) (φ, a) ((0 : ℝ), (1 : ℝ)) = 0 := by
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (congrArg (fun L : ℝ →L[ℝ] _ => L 1) hd).symm
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) (φ, a))
      (one_smul ℝ ((0 : ℝ), (1 : ℝ)))).symm
  exact one_ne_zero (congrArg Prod.snd ((hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    (Eq.trans h' (map_zero _).symm)))

/-- The line meets each height once. -/
theorem bandLine_inj (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) {φ ψ a b : ℝ}
    (ha : |a| ≤ 3) (hb : |b| ≤ 3) (h : bandLine f r φ a = bandLine f r ψ b) :
    a = b ∧ cos φ = cos ψ ∧ sin φ = sin ψ :=
  (hf.bandMap_eq_iff (q := (φ, a)) (q' := (ψ, b)) hr (mul_abs_lt hr hr3 ha)
    (mul_abs_lt hr hr3 hb)).1 h

end IsCircleCollar

variable {i j i' j' : C} {φ₁ : bulkFields k A i j} {φ₂ : bulkFields k A i' j'}

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ₁ φ₂)

theorem annulusPoint_mem_sphereCap {b : Bool} {φ z : ℝ} (hz : |z| < 1) (hb : -ε < side b * z) :
    annulusPoint φ z ∈ sphereCap ε b :=
  ⟨annulusPoint_mem_roundSphere hz.le, hb⟩

theorem contMDiffAt_meridian {b : Bool} {z : ℝ} (hz : |z| < 1) (hb : -ε < side b * z) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Y.meridian b) z := by
  set φ := capAngle b
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  have hA : ContDiffAt ℝ ∞ (annulusPoint φ) z := by
    have hS : ContDiffAt ℝ ∞ (fun z : ℝ => √(1 - z ^ 2)) z :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (one_sub_sq_pos hz).ne'
    exact (hS.mul contDiffAt_const).prodMk ((hS.mul contDiffAt_const).prodMk contDiffAt_id)
  exact (hs.contMDiffAt (hO.mem_nhds (hsub (annulusPoint_mem_sphereCap hz hb)))).comp z
    hA.contMDiffAt

theorem regular_meridian {b : Bool} {z : ℝ} (hz : |z| < 1) (hb : -ε < side b * z) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Y.meridian b) z (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  set φ := capAngle b
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_annulusPoint (φ := φ) hz
  have hmem := annulusPoint_mem_sphereCap (ε := ε) (φ := φ) hz hb
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  have hc : HasDerivAt (fun s : ℝ => (φ, s)) ((0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z φ).prodMk (hasDerivAt_id z)
  have hd := ((hs.contMDiffAt (hO.mem_nhds (hsub hmem))).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt.comp (f := fun s => annulusPoint φ s) z
      (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => annulusPoint q.1 q.2) z hL
        hc).hasFDerivAt.hasMFDerivAt
  intro h
  have he := congrArg (fun M : ℝ →L[ℝ] _ => M 1) hd.mfderiv
  have hw : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (annulusPoint φ z) (L (0, 1)) = 0 := by
    refine Eq.trans ?_ h
    refine Eq.trans ?_ he.symm
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (annulusPoint φ z))
      (one_smul ℝ (L (0, 1)))).symm
  have hsq := sq_sqrt (one_sub_sq_pos hz).le
  have hcs := sin_sq_add_cos_sq φ
  have htan : ∀ x y, (annulusPoint φ z).1 * (L (x, y)).1 +
      (annulusPoint φ z).2.1 * (L (x, y)).2.1 + (annulusPoint φ z).2.2 * (L (x, y)).2.2 = 0 := by
    intro x y
    have := sqrt_pos.2 (one_sub_sq_pos hz)
    rw [hLv]
    simp [annulusPoint]
    field_simp
    linear_combination (-(z * y)) * hcs
  have hdet : 0 < det3 (annulusPoint φ z) (L (1, 0)) (L (0, 1)) := by
    refine lt_of_lt_of_eq one_pos ?_
    have := sqrt_pos.2 (one_sub_sq_pos hz)
    rw [hLv, hLv]
    simp [det3, annulusPoint]
    field_simp
    rw [hsq]
    linear_combination (-1) * hcs
  exact ((Y.cap_positive b _ hmem).2 _ _ (htan 1 0) (htan 0 1) hdet).right_ne_zero hw

end CircleCut

end DefectTQFT.FRS

end
