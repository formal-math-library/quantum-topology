/-
A slide of the marked points that is the identity near them.
-/
import Canon.Bridge.Proofs.Surface.ClosedFamilySetting
import Canon.Bridge.Proofs.Surface.RelHomotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Twists in the handles followed by a slide that is locally trivial at the points

The slide of the other part of the library shears the band at the marked points.  With an amount that is
constant near each of their heights the composite is the identity near the points, and it is
homotopic to the composite of the other part of the library relative to the points.

## Main definitions

* `QuantumRep.stepAmount`, `QuantumRep.flatSlide`, `QuantumRep.flatWordSlide`.

## Main results

* `QuantumRep.flatWordSlide_eq_self`: the identity near each point;
* `QuantumRep.homotopicRel_flatWordSlide`: homotopic to `Canon.StandardSurface.wordSlide`
  relative to the points;
* `QuantumRep.smoothIsotopicThrough_flatWordSlide_handleWord`: isotopic to the twists, the
  points free.
-/

open Set Function Canon
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface Canon.RegularFunction

variable {g : ℕ}

/-- The bump at the height of the `i`-th of `n` points. -/
def heightBump (n i : ℕ) : ContDiffBump (slideHeight n i) :=
  ⟨1 / (32 * (n + 1)), 1 / (16 * (n + 1)), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩

/-- An amount that is `i + 1` near the height of the `i`-th point. -/
def stepAmount (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * heightBump n i s

/-- The amount is smooth. -/
theorem contDiff_stepAmount (n : ℕ) : ContDiff ℝ ∞ (stepAmount n) :=
  ContDiff.sum fun i _ => contDiff_const.mul (heightBump n i).contDiff

/-- The amount vanishes beyond height one half. -/
theorem stepAmount_of_notMem {n : ℕ} {s : ℝ} (h : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    stepAmount n s = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [ContDiffBump.zero_of_le_dist, mul_zero]
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt (Finset.mem_range.1 hi)
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
  have h0 : 0 ≤ slideHeight n i ∧ slideHeight n i ≤ 1 / 4 := by
    refine ⟨by unfold slideHeight; positivity, ?_⟩
    rw [slideHeight, div_le_iff₀ (by positivity)]
    linarith
  have hr : 1 / (16 * ((n : ℝ) + 1)) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  show 1 / (16 * ((n : ℝ) + 1)) ≤ dist s (slideHeight n i)
  simp only [mem_Icc, not_and_or, not_le] at h
  rw [Real.dist_eq]
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith [h0.1])]; linarith [h0.1]
  · rw [abs_of_nonneg (by linarith [h0.2])]; linarith [h0.2]

/-- Near the height of a point the amount is its number of turns. -/
theorem stepAmount_of_near {n i : ℕ} (hi : i < n) {s : ℝ}
    (hs : |s - slideHeight n i| < 1 / (32 * (n + 1))) : stepAmount n s = ((i + 1 : ℕ) : ℤ) := by
  rw [stepAmount, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · rw [ContDiffBump.one_of_mem_closedBall]
    · push_cast; ring
    · rw [Metric.mem_closedBall, Real.dist_eq]; exact hs.le
  · intro l _ hl
    rw [ContDiffBump.zero_of_le_dist, mul_zero]
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - l| := by
      rcases lt_or_gt_of_ne hl with h | h
      · have : (l : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (i : ℝ) + 1 ≤ l := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
    have hd : 1 / (4 * (n : ℝ)) ≤ |slideHeight n i - slideHeight n l| := by
      rw [show slideHeight n i - slideHeight n l = ((i : ℝ) - l) / (4 * n) by
        simp only [slideHeight]; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * n)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hb : 1 / (16 * ((n : ℝ) + 1)) + 1 / (32 * ((n : ℝ) + 1)) ≤ 1 / (4 * (n : ℝ)) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    show 1 / (16 * ((n : ℝ) + 1)) ≤ dist s (slideHeight n l)
    rw [Real.dist_eq]
    have := abs_sub_le (slideHeight n i) s (slideHeight n l)
    rw [abs_sub_comm (slideHeight n i) s] at this
    linarith

/-- The slide by the step amount. -/
def flatSlide (hg : 0 < g) (n : ℕ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toFun := Band.slide (slideBand hg) fun s => (1 : ℝ) * stepAmount n s
  invFun := Band.slide (slideBand hg) fun s => (-1 : ℝ) * stepAmount n s
  left_inv x := by
    rw [Band.slide_slide (isAnnularBand_slideBand hg)]
    simp [Band.slide_zero (isAnnularBand_slideBand hg)]
  right_inv x := by
    rw [Band.slide_slide (isAnnularBand_slideBand hg)]
    simp [Band.slide_zero (isAnnularBand_slideBand hg)]
  contMDiff_toFun := (Band.contMDiff_slide_family (isAnnularBand_slideBand hg)
    (contDiff_stepAmount n) fun _ => stepAmount_of_notMem).comp
      (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (Band.contMDiff_slide_family (isAnnularBand_slideBand hg)
    (contDiff_stepAmount n) fun _ => stepAmount_of_notMem).comp
      (contMDiff_const.prodMk contMDiff_id)

/-- The slides by the multiples of the step amount. -/
def flatSlideMap (hg : 0 < g) (n : ℕ) (t : ℝ) : Surface g → Surface g :=
  Band.slide (slideBand hg) fun s => t * stepAmount n s

/-- The twists in the handles followed by the flat slide. -/
def flatWordSlide (hg : 0 < g) (n : ℕ) (k : ℕ → ℤ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (handleWord g k g).trans (flatSlide hg n)

/-- The open set about the `i`-th point on which the composite is the identity. -/
def flatRegion (hg : 0 < g) (n i : ℕ) : Set (Surface g) :=
  slideBand hg '' (univ ×ˢ {s | |s - slideHeight n i| < 1 / (32 * ((n : ℝ) + 1))}) ∩
    {p | 2 < incl p 1 ∧ 0 < incl p 2}

/-- The region is open. -/
theorem isOpen_flatRegion (hg : 0 < g) (n i : ℕ) : IsOpen (flatRegion hg n i) := by
  refine IsOpen.inter ?_ ?_
  · exact (isAnnularBand_slideBand hg).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
      (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))
  · have hc : Continuous (incl : Surface g → Space) := contMDiff_incl.continuous
    exact (isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp hc)).inter
      (isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hc))

/-- The point is in its region. -/
theorem slidePoint_mem_flatRegion (hg : 2 ≤ g) (n i : ℕ) :
    slidePoint (g := g) (by omega) n i ∈ flatRegion (g := g) (by omega) n i := by
  refine ⟨⟨_, ⟨mem_univ _, by simp; positivity⟩, rfl⟩, ?_, incl_slideBand_two_pos _⟩
  have h := (slideRadius_mem g (slideHeight n i)).1
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  rw [slidePoint, incl_slideBand]
  simp [slidePlane, mul_neg, show 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 by ring] at h ⊢
  simp only [innerRadius, centreBetween] at h
  push_cast at h
  linarith

/-- The composite is the identity on the region of a point. -/
theorem flatWordSlide_eq_self (hg : 0 < g) {n i : ℕ} (hi : i < n) (k : ℕ → ℤ) {p : Surface g}
    (hp : p ∈ flatRegion hg n i) : flatWordSlide hg n k p = p := by
  obtain ⟨⟨q, ⟨-, hq⟩, rfl⟩, hy, hz⟩ := hp
  have hreg : slideBand hg q ∈ slideRegion g :=
    ⟨⟨by simpa [sign] using (show (0 : ℝ) ≤ _ by linarith), by simpa [sign] using hz.le⟩,
      Or.inl hy.le⟩
  simp only [flatWordSlide, Diffeomorph.coe_trans, comp_apply,
    handleWord_eq_self k g hreg]
  show Band.slide (slideBand hg) (fun s => (1 : ℝ) * stepAmount n s) _ = _
  exact Band.slide_apply_of_int (isAnnularBand_slideBand hg) (m := ((i + 1 : ℕ) : ℤ))
    (by rw [one_mul, stepAmount_of_near hi hq])

/-- The composite fixes the points. -/
theorem flatWordSlide_slidePoint (hg : 2 ≤ g) {n i : ℕ} (hi : i < n) (k : ℕ → ℤ) :
    flatWordSlide (g := g) (by omega) n k (slidePoint (by omega) n i) =
      slidePoint (by omega) n i :=
  flatWordSlide_eq_self _ hi k (slidePoint_mem_flatRegion hg n i)

/-- The continuous map under the composite. -/
def flatWordSlideMap (hg : 0 < g) (n : ℕ) (k : ℕ → ℤ) : C(Surface g, Surface g) :=
  ⟨flatWordSlide hg n k, (flatWordSlide hg n k).continuous⟩

/-- Relative to the points the composite is homotopic to the one of the other part of the library. -/
theorem homotopicRel_flatWordSlide (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) :
    (flatWordSlideMap (g := g) (by omega) n k).HomotopicRel
      ⟨(wordSlide hg n k : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩
      (slidePoints (g := g) (by omega) n : Set (Surface g)) := by
  have hg0 : 0 < g := by omega
  have he := isAnnularBand_slideBand hg0
  have h1 : Continuous fun p : ℝ × Surface g => flatSlideMap hg0 n p.1 p.2 :=
    (Band.contMDiff_slide_family he (contDiff_stepAmount n)
      fun _ => stepAmount_of_notMem).continuous
  have h2 : Continuous fun p : ℝ × Surface g => slideMap hg0 n p.1 p.2 :=
    (contMDiff_slideMap hg0 n).continuous
  let K : I × Surface g → Surface g := fun p =>
    slideMap hg0 n p.1 (flatSlideMap hg0 n (1 - p.1) (handleWord g k g p.2))
  have hK : Continuous K := by
    have h3 : Continuous fun p : I × Surface g =>
        flatSlideMap hg0 n (1 - p.1) (handleWord g k g p.2) :=
      h1.comp₂ (e := fun p : I × Surface g => 1 - (p.1 : ℝ))
        (f := fun p : I × Surface g => handleWord g k g p.2) (by fun_prop)
        ((handleWord g k g).continuous.comp continuous_snd)
    exact h2.comp₂ (e := fun p : I × Surface g => (p.1 : ℝ)) (f := fun p : I × Surface g => _)
      (continuous_subtype_val.comp continuous_fst) h3
  refine ⟨⟨⟨⟨K, hK⟩, fun x => ?_, fun x => ?_⟩, fun t p hp => ?_⟩⟩
  · show slideMap hg0 n ((0 : I) : ℝ) _ = _
    rw [Icc.coe_zero, slideMap_zero]
    show flatSlideMap hg0 n (1 - ((0 : I) : ℝ)) _ = _
    rw [Icc.coe_zero, sub_zero]
    rfl
  · show slideMap hg0 n ((1 : I) : ℝ) (flatSlideMap hg0 n (1 - ((1 : I) : ℝ)) _) = _
    rw [Icc.coe_one, sub_self]
    simp only [flatSlideMap, zero_mul, Band.slide_zero he]
    rfl
  · obtain ⟨i, hi, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
    refine Eq.trans ?_ (flatWordSlide_slidePoint hg hi k).symm
    show slideMap hg0 n t (flatSlideMap hg0 n (1 - t) (handleWord g k g _)) = _
    rw [handleWord_eq_self k g (slidePoint_mem hg n i), slideMap, flatSlideMap,
      Band.slide_slide he, slidePoint]
    refine Band.slide_apply_of_int he (m := ((i + 1 : ℕ) : ℤ)) ?_
    simp only
    rw [slideAmount_slideHeight hi, stepAmount_of_near hi (by simp; positivity)]
    ring

/-- With the points free the composite is isotopic to the twists. -/
theorem smoothIsotopicThrough_flatWordSlide_handleWord (hg : 0 < g) (n : ℕ) (k : ℕ → ℤ) :
    ∃ F : ℝ → Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Surface g => F p.1 p.2) ∧
        ⇑(F 0) = flatWordSlide hg n k ∧ ⇑(F 1) = handleWord g k g := by
  have he := isAnnularBand_slideBand hg
  have hs := Band.contMDiff_slide_family he (contDiff_stepAmount n) fun _ => stepAmount_of_notMem
  let S : ℝ → Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g := fun t =>
    { toFun := flatSlideMap hg n t
      invFun := flatSlideMap hg n (-t)
      left_inv := fun x => by
        simp only [flatSlideMap, Band.slide_slide he]; simp [Band.slide_zero he]
      right_inv := fun x => by
        simp only [flatSlideMap, Band.slide_slide he]; simp [Band.slide_zero he]
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨fun t => (handleWord g k g).trans (S (1 - t)), ?_, ?_, ?_⟩
  · exact hs.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk
      ((handleWord g k g).contMDiff.comp contMDiff_snd))
  · funext x
    show flatSlideMap hg n (1 - 0) _ = _
    rw [sub_zero]; rfl
  · funext x
    show flatSlideMap hg n (1 - 1) _ = _
    rw [sub_self]
    simp [flatSlideMap, Band.slide_zero he]

end QuantumRep
