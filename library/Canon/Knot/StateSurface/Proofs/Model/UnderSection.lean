/-
The model state surface near an undercrossing arc.
-/
import Canon.Knot.StateSurface.Proofs.Model.Band
import Canon.Knot.StateSurface.Proofs.Model.Slope

/-!
# The surface near an undercrossing arc

In a fibre over the point `(0, v)` of an undercrossing arc, with height `z`, let `ℓ` be the linear
function `A (z + δ β v) - B u`. In the middle of the arc `A = 1` and `B = 0`: the band rises
from the arc. Towards the ends `A = -1` and `|B|` is between the slope of the band and that of
the depth: the band rises to the plane and the disc falls from it, and `ℓ` grows strictly along
both. So the surface is the graph over `ℓ ≥ 0` near the arc.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.IsUnderFrame`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_isUnderFrame`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.IsUnderFrame.eventually_unique`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.IsUnderFrame.eventually_exists`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- Near the end on the side `s` of the second axis the state circle is the graph of this
function of the second coordinate. -/
def cornerGraph (s v : ℝ) : ℝ := -(s * max (1 - s * v) 0)

/-- The graph is one-Lipschitz. -/
theorem lipschitzWith_cornerGraph {s : ℝ} (hs : s = 1 ∨ s = -1) :
    LipschitzWith 1 (cornerGraph s) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  simp only [cornerGraph, Real.dist_eq, NNReal.coe_one, one_mul]
  have h := abs_max_sub_max_le_abs (1 - s * v) (1 - s * w) 0
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, sub_neg_eq_add, neg_neg] at h ⊢
  · rw [show -max (1 - v) 0 + max (1 - w) 0 = -(max (1 - v) 0 - max (1 - w) 0) by ring, abs_neg]
    refine h.trans (le_of_eq ?_)
    rw [show 1 - v - (1 - w) = -(v - w) by ring, abs_neg]
  · refine h.trans (le_of_eq ?_)
    ring_nf

/-- Beyond the end the graph is the axis. -/
theorem cornerGraph_eq_zero {s v : ℝ} (h : 1 ≤ s * v) : cornerGraph s v = 0 := by
  simp [cornerGraph, h]

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The chart of a box with the second coordinate first is a local chart on the wide square. -/
theorem exists_swapChart (x : D.crossings) {v u : ℝ} (h : ((u, v) : ℝ × ℝ) ∈ wide) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasStrictFDerivAt (fun p : ℝ × ℝ => X.box x (p.2, p.1))
        (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v, u) := by
  set M := (fderiv ℝ (X.box x) (u, v)).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hdet := X.planeDet_fderiv_box_pos x h
  have hinj : Function.Injective (M : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have e : q.2 • fderiv ℝ (X.box x) (u, v) (1, 0) + q.1 • fderiv ℝ (X.box x) (u, v) (0, 1) =
        0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      simpa [M] using hq
    have h0 : ∀ l, q.2 * fderiv ℝ (X.box x) (u, v) (1, 0) l +
        q.1 * fderiv ℝ (X.box x) (u, v) (0, 1) l = 0 := fun l => by
      simpa using congrFun (congrArg WithLp.ofLp e) l
    simp only [planeDet] at hdet
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hdet.ne')
      ((mul_eq_zero.1 ?_).resolve_right hdet.ne')
    · linear_combination (fderiv ℝ (X.box x) (u, v) (1, 0) 0) * h0 1 -
        (fderiv ℝ (X.box x) (u, v) (1, 0) 1) * h0 0
    · linear_combination (fderiv ℝ (X.box x) (u, v) (0, 1) 1) * h0 0 -
        (fderiv ℝ (X.box x) (u, v) (0, 1) 0) * h0 1
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj (by simp)).toContinuousLinearEquiv, ?_⟩
  have hM : HasStrictFDerivAt (fun p : ℝ × ℝ => X.box x (p.2, p.1)) M (v, u) :=
    ((X.contDiff_box x).contDiffAt.hasStrictFDerivAt (by simp)).comp (v, u)
      (hasStrictFDerivAt_snd.prodMk hasStrictFDerivAt_fst)
  exact hM.congr_fderiv (by ext <;> rfl)

namespace StateDiscs

variable {X} (S : X.StateDiscs) {δ : ℝ}

/-- Near a point of the second axis at or beyond the end of the arc the state circles are one
circle, a Lipschitz graph, whose disc has a depth which grows at a positive rate. -/
theorem exists_axisSide (x : D.crossings) {s v₀ : ℝ} (hs : s = 1 ∨ s = -1) (h1 : 1 ≤ s * v₀)
    (h2 : s * v₀ < 2) :
    ∃ (j : Fin S.count) (σ κ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < κ ∧
      X.box x (0, v₀) ∈ S.circle j ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
        (X.box x (p.2, p.1) ∈ S.disc j ↔ 0 ≤ σ * (p.2 - cornerGraph s p.1)) ∧
        (X.box x (p.2, p.1) ∈ S.circle j ↔ p.2 = cornerGraph s p.1)) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (v₀, 0, 0), 0 ≤ σ * (p.2.1 - cornerGraph s p.1) →
        σ * p.2.1 < σ * p.2.2 →
          S.depth j (X.box x (p.2.1, p.1)) + κ * |p.2.2 - p.2.1| ≤
            S.depth j (X.box x (p.2.2, p.1)) := by
  have hg0 : cornerGraph s v₀ = 0 := cornerGraph_eq_zero h1
  have habs : |v₀| < 2 := by rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨a1, a2⟩ := abs_lt.1 habs
  have hw : ((0, v₀) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
    ⟨⟨by norm_num, by norm_num⟩, a1, a2⟩
  have hsne : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  have hS : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
      X.box x (p.2, p.1) ∈ X.stateCurves ↔ p.2 = cornerGraph s p.1 := by
    have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
        (p.2, p.1) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
      continuous_swap.continuousAt.preimage_mem_nhds
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hw)
    have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), 1 / 2 < s * p.1 :=
      continuousAt_const.eventually_lt (continuous_const.mul continuous_fst).continuousAt
        (by simp only []; linarith)
    filter_upwards [e1, e2] with ⟨v, u⟩ hp hv
    have hpw : ((u, v) : ℝ × ℝ) ∈ wide := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp
    have hpath : cornerPath (-s) (s * v) = (cornerGraph s v, v) := by
      have hm : max (s * v) 0 = s * v := max_eq_left (by linarith)
      ext
      · simp only [cornerPath, cornerGraph]
        ring
      · simp only [cornerPath, hm]
        rcases hs with rfl | rfl <;> ring
    constructor
    · intro hq
      have hpth : ∀ σ' : ℝ, (σ' = 1 ∨ σ' = -1) → ∀ τ ∈ Ioo (-1 : ℝ) 2,
          X.box x (cornerPath σ' τ) = X.box x (u, v) → u = cornerGraph s v := by
        intro σ' hσ' τ hτ he
        have heq := X.injOn_box x (cornerPath_mem_wide hσ' (Ioo_subset_Icc_self hτ)) hpw he
        have h2' : v = -(σ' * max τ 0) := (congrArg Prod.snd heq).symm
        have hσ : σ' = -s := by
          rcases hσ' with rfl | rfl <;> rcases hs with rfl | rfl
          · exfalso; simp only [] at hv; nlinarith [le_max_right τ 0]
          · norm_num
          · rfl
          · exfalso; simp only [] at hv; nlinarith [le_max_right τ 0]
        subst hσ
        have hτv : τ = s * v := by
          rcases le_total τ 0 with h | h
          · rw [max_eq_right h, mul_zero, neg_zero] at h2'
            rw [h2'] at hv
            norm_num at hv
          · rw [max_eq_left h] at h2'
            rcases hs with rfl | rfl <;> linarith
        rw [hτv, hpath] at heq
        exact (congrArg Prod.fst heq).symm
      rcases X.stateCurves_subset x hq with (⟨τ, hτ, he⟩ | ⟨τ, hτ, he⟩) | h
      · exact hpth 1 (Or.inl rfl) τ hτ he
      · exact hpth (-1) (Or.inr rfl) τ hτ he
      · exact absurd h (X.disjoint_otherPart hp)
    · rintro (rfl : u = cornerGraph s v)
      rw [← hpath]
      exact X.box_cornerPath_mem x hsne
        ⟨by linarith, by rcases hs with rfl | rfl <;> linarith [hp.2.1, hp.2.2]⟩
  have hq : X.box x (0, v₀) ∈ X.stateCurves := hS.self_of_nhds.2 hg0.symm
  rw [← S.iUnion_eq] at hq
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨A, hA⟩ := X.exists_swapChart x (u := 0) (v := v₀)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hw)
  obtain ⟨σ, hσ, hside, κ, hκ, hslope⟩ := S.exists_side (j := j) (t₀ := v₀) (g := cornerGraph s)
    (Γ := fun p : ℝ × ℝ => X.box x (p.2, p.1)) (A := A) (by rw [hg0]; exact hA)
    (lipschitzWith_cornerGraph hs) (by rw [hg0]; exact hj) (by rw [hg0]; exact hS)
  rw [hg0] at hside hslope
  exact ⟨j, σ, κ, hσ, hκ, hj, hside, hslope⟩

/-- A pair of functions `A`, `B` of the second coordinate is a **frame** for the undercrossing arc
of a box: along the band, and along the disc near and beyond the ends of the arc, the linear
function `A (z + δ β v) - B u` grows strictly. -/
structure IsUnderFrame (x : D.crossings) (δ : ℝ) (A B : ℝ → ℝ) : Prop where
  continuous_A : Continuous A
  continuous_B : Continuous B
  center : 0 < A 0 ∧ B 0 = 0
  sign : ∀ v, 0 ≤ B v * v
  band : ∀ v : ℝ, 0 < |v| → ∀ a a', 0 ≤ a → a < a' → a' ≤ |v| → a' + |v| ≤ 1 →
    0 < A v * (bandHeight δ a' |v| - bandHeight δ a |v|) + |B v| * (a' - a)
  disc : ∀ v₀ : ℝ, 1 ≤ |v₀| → |v₀| < 2 → ∃ (s : ℝ) (j : Fin S.count) (σ κ : ℝ),
    (s = 1 ∨ s = -1) ∧ s * v₀ = |v₀| ∧ (σ = 1 ∨ σ = -1) ∧ A v₀ = -1 ∧ |B v₀| < κ ∧
      X.box x (0, v₀) ∈ S.circle j ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
        (X.box x (p.2, p.1) ∈ S.disc j ↔ 0 ≤ σ * (p.2 - cornerGraph s p.1)) ∧
        (X.box x (p.2, p.1) ∈ S.circle j ↔ p.2 = cornerGraph s p.1)) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (v₀, 0, 0), 0 ≤ σ * (p.2.1 - cornerGraph s p.1) →
        σ * p.2.1 < σ * p.2.2 →
          S.depth j (X.box x (p.2.1, p.1)) + κ * |p.2.2 - p.2.1| ≤
            S.depth j (X.box x (p.2.2, p.1))

/-- Every undercrossing arc has a smooth frame which is vertical away from the box. -/
theorem exists_isUnderFrame (hδ : 0 < δ) (x : D.crossings) :
    ∃ A B : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ v : ℝ, 5 / 4 ≤ |v| → A v = -1 ∧ B v = 0) ∧ S.IsUnderFrame x δ A B := by
  obtain ⟨j₁, σ₁, κ₁, hσ₁, hκ₁, -, hside₁, hslope₁⟩ :=
    S.exists_axisSide x (s := 1) (v₀ := 1) (Or.inl rfl) (by norm_num) (by norm_num)
  obtain ⟨j₂, σ₂, κ₂, hσ₂, hκ₂, -, hside₂, hslope₂⟩ :=
    S.exists_axisSide x (s := -1) (v₀ := -1) (Or.inr rfl) (by norm_num) (by norm_num)
  set c := min κ₁ κ₂ / 2 with hc
  have hc0 : 0 < c := by positivity
  have key : ∀ (s : ℝ) (j : Fin S.count) (σ κ : ℝ),
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, 0),
        (X.box x (p.2, p.1) ∈ S.disc j ↔ 0 ≤ σ * (p.2 - cornerGraph s p.1)) ∧
        (X.box x (p.2, p.1) ∈ S.circle j ↔ p.2 = cornerGraph s p.1)) →
      (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s, 0, 0), 0 ≤ σ * (p.2.1 - cornerGraph s p.1) →
        σ * p.2.1 < σ * p.2.2 →
          S.depth j (X.box x (p.2.1, p.1)) + κ * |p.2.2 - p.2.1| ≤
            S.depth j (X.box x (p.2.2, p.1))) →
      ∀ᶠ v in 𝓝 s,
        (∀ᶠ p : ℝ × ℝ in 𝓝 (v, 0),
          (X.box x (p.2, p.1) ∈ S.disc j ↔ 0 ≤ σ * (p.2 - cornerGraph s p.1)) ∧
          (X.box x (p.2, p.1) ∈ S.circle j ↔ p.2 = cornerGraph s p.1)) ∧
        ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (v, 0, 0), 0 ≤ σ * (p.2.1 - cornerGraph s p.1) →
          σ * p.2.1 < σ * p.2.2 →
            S.depth j (X.box x (p.2.1, p.1)) + κ * |p.2.2 - p.2.1| ≤
              S.depth j (X.box x (p.2.2, p.1)) := fun s j σ κ h h' =>
    ((continuous_id.prodMk continuous_const).continuousAt (x := s)).eventually h.eventually_nhds
      |>.and (((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousAt
        (x := s)).eventually h'.eventually_nhds)
  obtain ⟨ν₁, hν₁, hnear₁⟩ := Metric.eventually_nhds_iff.1 (key 1 j₁ σ₁ κ₁ hside₁ hslope₁)
  obtain ⟨ν₂, hν₂, hnear₂⟩ := Metric.eventually_nhds_iff.1 (key (-1) j₂ σ₂ κ₂ hside₂ hslope₂)
  set ν := min (min ν₁ ν₂) (1 / 4) with hν
  have hν0 : 0 < ν := by positivity
  obtain ⟨ζ, hζ, hbound⟩ := exists_slope_bound hδ (show 0 < c / 2 by linarith)
  set den := (1 - ζ / 2) ^ 2 - (1 - ζ) ^ 2 with hdendef
  have hden : 0 < den := by rw [hdendef]; nlinarith [hζ.1, hζ.2]
  set A := fun v : ℝ => -1 + 2 * Real.smoothTransition (((1 - ζ / 2) ^ 2 - v ^ 2) / den) with hA
  set T := fun v : ℝ => Real.smoothTransition ((v - (1 - 2 * ζ)) / ζ) *
    Real.smoothTransition ((1 + ν - v) / (ν / 2)) with hT
  set B := fun v : ℝ => c * (T v - T (-v)) with hB
  have hTnn : ∀ v, 0 ≤ T v := fun v =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hTle : ∀ v, T v ≤ 1 := fun v =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hTlow : ∀ v, v ≤ 1 - 2 * ζ → T v = 0 := fun v hv => by
    simp only [hT]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hζ.1.le), zero_mul]
  have hThigh : ∀ v, 1 + ν ≤ v → T v = 0 := fun v hv => by
    simp only [hT]
    rw [Real.smoothTransition.zero_of_nonpos (x := (1 + ν - v) / (ν / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
  have habs : ∀ v, |B v| = c * T |v| ∧ 0 ≤ B v * v := fun v => by
    rcases le_total 0 v with hv | hv
    · have h0 : T (-v) = 0 := hTlow _ (by linarith [hζ.2])
      simp only [hB, h0, sub_zero, abs_of_nonneg hv]
      exact ⟨abs_of_nonneg (mul_nonneg hc0.le (hTnn _)),
        mul_nonneg (mul_nonneg hc0.le (hTnn _)) hv⟩
    · have h0 : T v = 0 := hTlow _ (by linarith [hζ.2])
      simp only [hB, h0, zero_sub, abs_of_nonpos hv, mul_neg, abs_neg]
      refine ⟨abs_of_nonneg (mul_nonneg hc0.le (hTnn _)), ?_⟩
      nlinarith [mul_nonneg hc0.le (hTnn (-v))]
  have hA1 : ∀ v, -1 ≤ A v := fun v => by
    simp only [hA]
    linarith [Real.smoothTransition.nonneg (((1 - ζ / 2) ^ 2 - v ^ 2) / den)]
  have hAmid : ∀ v, |v| ≤ 1 - ζ → A v = 1 := fun v hv => by
    simp only [hA]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · rw [le_div_iff₀ hden, hdendef, ← sq_abs v]
      nlinarith [abs_nonneg v]
  have hAout : ∀ v, 1 - ζ / 2 ≤ |v| → A v = -1 := fun v hv => by
    simp only [hA]
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
      rw [← sq_abs v]
      nlinarith [abs_nonneg v, hζ.2]
  have hAs : ContDiff ℝ ∞ A :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)))
  have hTs : ContDiff ℝ ∞ T :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hBs : ContDiff ℝ ∞ B := contDiff_const.mul (hTs.sub (hTs.comp contDiff_neg))
  refine ⟨A, B, hAs, hBs, fun v hv => ⟨hAout v (by linarith [hζ.1]), ?_⟩,
    hAs.continuous, hBs.continuous, ⟨?_, ?_⟩, fun v => (habs v).2,
    fun v hv a a' ha haa ha' hle => ?_, fun v₀ h1 h2 => ?_⟩
  · refine abs_eq_zero.1 ?_
    rw [(habs v).1, hThigh |v| (by linarith [min_le_right (min ν₁ ν₂) (1 / 4)]), mul_zero]
  · rw [hAmid 0 (by rw [abs_zero]; linarith [hζ.2])]
    exact one_pos
  · simp [hB]
  · have hrise := bandHeight_strictMono hδ ha haa ha' hle
    rcases lt_or_ge 0 (A v) with hpos | hneg
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos (sub_pos.2 hrise))
        (mul_nonneg (abs_nonneg _) (sub_nonneg.2 haa.le))
    · have hvζ : 1 - ζ < |v| := by
        by_contra h
        rw [hAmid v (not_lt.1 h)] at hneg
        linarith
      have hT1 : T |v| = 1 := by
        simp only [hT]
        rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hζ.1]; linarith),
          Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
          one_mul]
      rw [(habs v).1, hT1, mul_one]
      nlinarith [hbound |v| a a' hvζ.le ha haa.le ha' hle, hA1 v]
  · have hA0 := hAout v₀ (by linarith [hζ.1])
    obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * v₀ = |v₀| := by
      rcases le_total 0 v₀ with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
    rcases lt_or_ge |v₀| (1 + ν) with hlt | hge
    · have hd : dist v₀ s < ν := by
        rw [Real.dist_eq]
        rcases hs with rfl | rfl
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
      have hBle : |B v₀| ≤ c := by
        rw [(habs v₀).1]
        exact mul_le_of_le_one_right hc0.le (hTle _)
      have hmin := min_le_left κ₁ κ₂
      have hmin' := min_le_right κ₁ κ₂
      rcases hs with rfl | rfl
      · obtain ⟨hsd, hsl⟩ := hnear₁ (lt_of_lt_of_le hd
          ((min_le_left _ _).trans (min_le_left _ _)))
        exact ⟨1, j₁, σ₁, κ₁, Or.inl rfl, hsv, hσ₁, hA0, by linarith,
          hsd.self_of_nhds.2.2 (cornerGraph_eq_zero (by rw [hsv]; exact h1)).symm, hsd, hsl⟩
      · obtain ⟨hsd, hsl⟩ := hnear₂ (lt_of_lt_of_le hd
          ((min_le_left _ _).trans (min_le_right _ _)))
        exact ⟨-1, j₂, σ₂, κ₂, Or.inr rfl, hsv, hσ₂, hA0, by linarith,
          hsd.self_of_nhds.2.2 (cornerGraph_eq_zero (by rw [hsv]; exact h1)).symm, hsd, hsl⟩
    · obtain ⟨j, σ, κ, hσ, hκ, hj, hsd, hsl⟩ :=
        S.exists_axisSide x hs (hsv ▸ h1) (hsv ▸ h2)
      exact ⟨s, j, σ, κ, hs, hsv, hσ, hA0, by rw [(habs v₀).1, hThigh _ hge, mul_zero]; exact hκ,
        hj, hsd, hsl⟩

namespace IsUnderFrame

variable {S} {x : D.crossings} {A B : ℝ → ℝ}

/-- On the band off the second axis the frame is `A` times the rise plus `|B|` times the
distance. -/
theorem neg_mul_eq (h : S.IsUnderFrame x δ A B) {u v : ℝ} (hv : v ≠ 0) (huv : u * v ≤ 0) :
    -(B v * u) = |B v| * |u| := by
  have hsg := h.sign v
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hb : B v ≤ 0 := by
      by_contra hc
      nlinarith [mul_neg_of_pos_of_neg (not_le.1 hc) hneg]
    have hu : 0 ≤ u := by
      by_contra hc
      nlinarith [mul_pos_of_neg_of_neg (not_le.1 hc) hneg]
    rw [abs_of_nonpos hb, abs_of_nonneg hu]
    ring
  · have hb : 0 ≤ B v := by
      by_contra hc
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hc) hpos]
    have hu : u ≤ 0 := by
      by_contra hc
      nlinarith [mul_pos (not_le.1 hc) hpos]
    rw [abs_of_nonneg hb, abs_of_nonpos hu]
    ring

/-- The frame along the band starts at zero. -/
theorem zero_le_of_band (h : S.IsUnderFrame x δ A B) {a v : ℝ} (hv : v ≠ 0) (ha : 0 ≤ a)
    (hav : a ≤ |v|) (hle : a + |v| ≤ 1) :
    0 ≤ A v * (bandHeight δ a |v| + δ * profile v) + |B v| * a := by
  rcases ha.eq_or_lt with rfl | hapos
  · have he : bandHeight δ 0 |v| = -(δ * profile v) := by
      rw [bandHeight_swap, bandHeight_zero (abs_pos.2 hv),
        show profile |v| = profile v by
          rcases abs_choice v with e | e <;> rw [e]; exact profile_neg v]
    rw [he]
    simp
  · have h1 := h.band v (abs_pos.2 hv) 0 a le_rfl hapos hav hle
    rw [bandHeight_swap δ |v| 0, bandHeight_zero (abs_pos.2 hv),
      show profile |v| = profile v by
        rcases abs_choice v with e | e <;> rw [e]; exact profile_neg v] at h1
    linarith

/-- Two points of a band over one point of the second axis at one distance from it are equal. -/
theorem eq_of_abs_eq {u u' v : ℝ} (hv : v ≠ 0) (hu : u * v ≤ 0) (hu' : u' * v ≤ 0)
    (h : |u| = |u'|) : u = u' := by
  rcases abs_eq_abs.1 h with e | e
  · exact e
  · have : u * v = 0 := by
      have hprod : u * v = -(u' * v) := by rw [e]; ring
      linarith
    have hu0 : u = 0 := (mul_eq_zero.1 this).resolve_right hv
    linarith

/-- Two levels of the frame along a band over one point of the second axis are different. -/
theorem band_injective (h : S.IsUnderFrame x δ A B) {u u' v : ℝ} (hv : v ≠ 0) (hu : u * v ≤ 0)
    (hu' : u' * v ≤ 0) (hle : |u| + |v| ≤ 1) (hle' : |u'| + |v| ≤ 1) (huv : |u| ≤ |v|)
    (huv' : |u'| ≤ |v|)
    (he : A v * (bandHeight δ |u| |v| + δ * profile v) - B v * u =
      A v * (bandHeight δ |u'| |v| + δ * profile v) - B v * u') : u = u' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, h.neg_mul_eq hv hu, h.neg_mul_eq hv hu'] at he
  rcases lt_trichotomy |u| |u'| with hl | hl | hl
  · linarith [h.band v (abs_pos.2 hv) _ _ (abs_nonneg u) hl huv' hle']
  · exact eq_of_abs_eq hv hu hu' hl
  · linarith [h.band v (abs_pos.2 hv) _ _ (abs_nonneg u') hl huv hle]

/-- The corner graph inside the box. -/
theorem cornerGraph_eq {s v : ℝ} (hsv : s * v = |v|) (h1 : |v| ≤ 1) :
    cornerGraph s v = -(s * (1 - |v|)) := by
  rw [cornerGraph, hsv, max_eq_left (sub_nonneg.2 h1)]

/-- The corner graph is on the side of the band. -/
theorem cornerGraph_mul_nonpos {s v : ℝ} (hsv : s * v = |v|) : cornerGraph s v * v ≤ 0 := by
  rw [cornerGraph, show -(s * max (1 - s * v) 0) * v = -((s * v) * max (1 - s * v) 0) by ring, hsv]
  exact neg_nonpos.2 (mul_nonneg (abs_nonneg v) (le_max_right _ _))

/-- The distance of the corner graph from the axis. -/
theorem abs_cornerGraph {s v : ℝ} (hs : s = 1 ∨ s = -1) (hsv : s * v = |v|) (h1 : |v| ≤ 1) :
    |cornerGraph s v| = 1 - |v| := by
  rw [cornerGraph_eq hsv h1, abs_neg, abs_mul,
    show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul, abs_of_nonneg (sub_nonneg.2 h1)]

/-- The frame at the corner, where band and disc meet, is not negative. -/
theorem end_nonneg (h : S.IsUnderFrame x δ A B) {s v : ℝ} (hs : s = 1 ∨ s = -1)
    (hsv : s * v = |v|) (hv : v ≠ 0) (hg : |cornerGraph s v| ≤ |v|) :
    0 ≤ A v * (δ * profile v) - B v * cornerGraph s v := by
  rcases le_or_gt 1 |v| with h1 | h1
  · rw [profile_eq_zero h1, cornerGraph_eq_zero (hsv.symm ▸ h1)]
    simp
  · rw [abs_cornerGraph hs hsv h1.le] at hg
    have h2 := h.zero_le_of_band hv (sub_nonneg.2 h1.le) hg (by linarith)
    rw [bandHeight_eq_zero (by ring : 1 - |v| + |v| = 1), zero_add] at h2
    rw [sub_eq_add_neg, h.neg_mul_eq hv (cornerGraph_mul_nonpos hsv), abs_cornerGraph hs hsv h1.le]
    exact h2

/-- The band stays below the corner. -/
theorem band_le_end (h : S.IsUnderFrame x δ A B) {s u v : ℝ} (hs : s = 1 ∨ s = -1)
    (hsv : s * v = |v|) (hv : v ≠ 0) (hg : |cornerGraph s v| ≤ |v|) (hu : u * v ≤ 0)
    (hle : |u| + |v| ≤ 1) :
    (u = cornerGraph s v ∧ bandHeight δ |u| |v| = 0) ∨
      A v * (bandHeight δ |u| |v| + δ * profile v) - B v * u <
        A v * (δ * profile v) - B v * cornerGraph s v := by
  have h1 : |v| ≤ 1 := by linarith [abs_nonneg u]
  rw [abs_cornerGraph hs hsv h1] at hg
  rcases hle.eq_or_lt with he | hlt
  · refine Or.inl ⟨eq_of_abs_eq hv hu (cornerGraph_mul_nonpos hsv) ?_, bandHeight_eq_zero he⟩
    rw [abs_cornerGraph hs hsv h1]
    linarith
  · refine Or.inr ?_
    have hb := h.band v (abs_pos.2 hv) |u| (1 - |v|) (abs_nonneg u) (by linarith) hg (by linarith)
    rw [bandHeight_eq_zero (by ring : 1 - |v| + |v| = 1)] at hb
    rw [sub_eq_add_neg, sub_eq_add_neg, h.neg_mul_eq hv hu,
      h.neg_mul_eq hv (cornerGraph_mul_nonpos hsv), abs_cornerGraph hs hsv h1]
    linarith

/-- A fall faster than the frame allows raises the level. -/
theorem level_lt {a b d d' u u' κ t : ℝ} (ha : a < 0) (hb : |b| < -a * κ) (hne : u ≠ u')
    (hd : d + κ * |u' - u| ≤ d') : a * (-d + t) - b * u < a * (-d' + t) - b * u' := by
  have h4 : 0 < |u' - u| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith [le_abs_self (b * (u' - u)), abs_mul b (u' - u)]

/-- Near the middle of the arc there is only the band, under the plane. -/
theorem middle_cases (hδ : X.IsLow δ) {v u z : ℝ} (hp : ((u, v) : ℝ × ℝ) ∈ wide) (hz : z < 0)
    (hk : ∀ k, X.box x (u, v) ∈ S.disc k → z ≠ -S.depth k (X.box x (u, v)))
    (hm : lift (X.box x (u, v)) z ∈ S.surface δ) :
    (v = 0 → u = 0 ∧ |z| ≤ δ * profile 0) ∧
      (v ≠ 0 → u * v ≤ 0 ∧ |u| + |v| ≤ 1 ∧ |u| < |v| ∧ z = bandHeight δ |u| |v|) := by
  rcases (S.mem_surface_iff x hp z).1 hm with ⟨k, hk1, hk2⟩ | hb
  · exact absurd hk2 (hk k hk1)
  rcases (X.mem_band_iff hδ.1 x hp z).1 hb with ⟨he, hz'⟩ | ⟨hne, huv, hle, he⟩
  · simp only [Prod.mk.injEq] at he
    exact ⟨fun _ => ⟨he.1, hz'⟩, fun h0 => absurd he.2 h0⟩
  · refine ⟨fun h0 => ?_, fun _ => ⟨huv, hle, ?_, he⟩⟩
    · subst h0
      simp only [abs_zero] at he
      have hu : u ≠ 0 := fun hu => hne (by rw [hu])
      rw [he, bandHeight_zero (abs_pos.2 hu)] at hz
      nlinarith [mul_nonneg hδ.1.le (profile_nonneg |u|)]
    · by_contra hc
      rw [he] at hz
      linarith [bandHeight_nonneg hδ.1 (abs_nonneg v) (not_lt.1 hc)]

/-- Near a point of an undercrossing axis the points are over the wide square. -/
theorem eventually_wide {v₀ z₀ : ℝ} (hv₀ : |v₀| < 2) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (v₀, 0, z₀), (p.2.1, p.1) ∈ wide := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => ((p.2.1, p.1) : ℝ × ℝ) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show ((0, v₀) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
        ⟨⟨by norm_num, by norm_num⟩, (abs_lt.1 hv₀).1, (abs_lt.1 hv₀).2⟩))
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

/-- Uniqueness at the arc, off its ends. -/
theorem eventually_unique_middle (h : S.IsUnderFrame x δ A B) (hδ : X.IsLow δ) {v₀ : ℝ}
    (hlt : |v₀| < 1) :
    ∃ W ∈ 𝓝 ((v₀, 0, -(δ * profile v₀)) : ℝ × ℝ × ℝ),
      (∀ p ∈ W, lift (X.box x (p.2.1, p.1)) p.2.2 ∈ S.surface δ →
        0 ≤ A p.1 * (p.2.2 + δ * profile p.1) - B p.1 * p.2.1) ∧
      ∀ v u z u' z', (v, u, z) ∈ W → (v, u', z') ∈ W →
        lift (X.box x (u, v)) z ∈ S.surface δ → lift (X.box x (u', v)) z' ∈ S.surface δ →
        A v * (z + δ * profile v) - B v * u = A v * (z' + δ * profile v) - B v * u' →
        u = u' ∧ z = z' := by
  set q₀ : ℝ × ℝ × ℝ := (v₀, 0, -(δ * profile v₀))
  have hz0 : -(δ * profile v₀) < 0 := neg_neg_of_pos (mul_pos hδ.1 (profile_pos hlt))
  have hinf := hδ.2 x (0, v₀) (by simpa using hlt)
  simp only [abs_zero, zero_add, profile_abs] at hinf
  have hoff : ∀ k, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 q₀,
      X.box x (p.2.1, p.1) ∈ S.disc k → p.2.2 ≠ -S.depth k (X.box x (p.2.1, p.1)) := fun k => by
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (X.box x (p.2.1, p.1), p.2.2) :=
      ((X.continuous_box x).comp (by fun_prop)).prodMk (by fun_prop)
    refine hc.continuousAt.eventually (S.eventually_off_disc k fun hk he => ?_)
    rcases (Set.ext_iff.1 (S.disc_eq k) _).1 hk with ho | hc'
    · linarith [S.infDist_le_depth ho, neg_inj.1 he]
    · rw [infDist_zero_of_mem (S.circle_subset k hc')] at hinf
      nlinarith [mul_nonneg hδ.1.le (profile_nonneg v₀)]
  refine ⟨{p | (p.2.1, p.1) ∈ wide ∧ p.2.2 < 0 ∧
      ∀ k, X.box x (p.2.1, p.1) ∈ S.disc k → p.2.2 ≠ -S.depth k (X.box x (p.2.1, p.1))},
    (eventually_wide (by linarith)).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        hz0 |>.and (eventually_all.2 hoff)), ?_, ?_⟩
  · rintro ⟨v, u, z⟩ ⟨hp, hz, hk⟩ hm
    obtain ⟨h0, h1⟩ := middle_cases hδ hp hz hk hm
    simp only [] at h0 h1 ⊢
    rcases eq_or_ne v 0 with rfl | hv
    · obtain ⟨rfl, hz'⟩ := h0 rfl
      rw [mul_zero, sub_zero]
      exact mul_nonneg h.center.1.le (by linarith [(abs_le.1 hz').1])
    · obtain ⟨huv, hle, hlt', rfl⟩ := h1 hv
      rw [sub_eq_add_neg, h.neg_mul_eq hv huv]
      exact h.zero_le_of_band hv (abs_nonneg u) hlt'.le hle
  · rintro v u z u' z' ⟨hp, hz, hk⟩ ⟨hp', hz', hk'⟩ hm hm' he
    obtain ⟨h0, h1⟩ := middle_cases hδ hp hz hk hm
    obtain ⟨h0', h1'⟩ := middle_cases hδ hp' hz' hk' hm'
    simp only [] at h0 h1 h0' h1'
    rcases eq_or_ne v 0 with rfl | hv
    · obtain ⟨rfl, -⟩ := h0 rfl
      obtain ⟨rfl, -⟩ := h0' rfl
      refine ⟨rfl, ?_⟩
      have := mul_left_cancel₀ h.center.1.ne' (sub_left_inj.1 he)
      linarith
    · obtain ⟨huv, hle, hlt', rfl⟩ := h1 hv
      obtain ⟨huv', hle', hlt'', rfl⟩ := h1' hv
      have e := h.band_injective hv huv huv' hle hle' hlt'.le hlt''.le he
      exact ⟨e, by rw [e]⟩

/-- Uniqueness at and beyond the ends of the arc. -/
theorem eventually_unique_end (h : S.IsUnderFrame x δ A B) (hδ : X.IsLow δ) {v₀ : ℝ}
    (hge : 1 ≤ |v₀|) (hv₀ : |v₀| < 2) :
    ∃ W ∈ 𝓝 ((v₀, 0, -(δ * profile v₀)) : ℝ × ℝ × ℝ),
      (∀ p ∈ W, lift (X.box x (p.2.1, p.1)) p.2.2 ∈ S.surface δ →
        0 ≤ A p.1 * (p.2.2 + δ * profile p.1) - B p.1 * p.2.1) ∧
      ∀ v u z u' z', (v, u, z) ∈ W → (v, u', z') ∈ W →
        lift (X.box x (u, v)) z ∈ S.surface δ → lift (X.box x (u', v)) z' ∈ S.surface δ →
        A v * (z + δ * profile v) - B v * u = A v * (z' + δ * profile v) - B v * u' →
        u = u' ∧ z = z' := by
  obtain ⟨s, j, σ, κ, hs, hsv₀, hσ, hA0, hB0, hj, hside, hslope⟩ := h.disc v₀ hge hv₀
  set q₀ : ℝ × ℝ × ℝ := (v₀, 0, -(δ * profile v₀))
  have hp0 : profile v₀ = 0 := profile_eq_zero hge
  have hg0 : cornerGraph s v₀ = 0 := cornerGraph_eq_zero (hsv₀.symm ▸ hge)
  have hgc : Continuous (cornerGraph s) := (lipschitzWith_cornerGraph hs).continuous
  have hA := h.continuous_A
  have hB := h.continuous_B
  have hoff : ∀ k, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 q₀,
      k ≠ j → X.box x (p.2.1, p.1) ∈ S.disc k → p.2.2 ≠ -S.depth k (X.box x (p.2.1, p.1)) :=
    fun k => by
    by_cases hkj : k = j
    · exact Eventually.of_forall fun p hne => absurd hkj hne
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (X.box x (p.2.1, p.1), p.2.2) :=
      ((X.continuous_box x).comp (by fun_prop)).prodMk (by fun_prop)
    have hne : X.box x (0, v₀) ∈ S.disc k → -(δ * profile v₀) ≠ -S.depth k (X.box x (0, v₀)) := by
      intro hk he
      rw [hp0, mul_zero, neg_zero, eq_comm, neg_eq_zero] at he
      rcases (Set.ext_iff.1 (S.disc_eq k) _).1 hk with ho | hc'
      · exact (S.depth_pos ho).ne' he
      · exact disjoint_left.1 (S.disjoint hkj) hc' hj
    filter_upwards [hc.continuousAt.eventually (S.eventually_off_disc k hne)] with p hp _ using hp
  -- the conditions on a point of the axis and two points beside it
  have hcond : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (v₀, 0, 0),
      (0 ≤ σ * (p.2.1 - cornerGraph s p.1) → σ * p.2.1 < σ * p.2.2 →
        S.depth j (X.box x (p.2.1, p.1)) + κ * |p.2.2 - p.2.1| ≤
          S.depth j (X.box x (p.2.2, p.1))) ∧
      ((X.box x (p.2.1, p.1) ∈ S.disc j ↔ 0 ≤ σ * (p.2.1 - cornerGraph s p.1)) ∧
        (X.box x (p.2.1, p.1) ∈ S.circle j ↔ p.2.1 = cornerGraph s p.1)) ∧
      A p.1 < 0 ∧ |B p.1| < -A p.1 * κ ∧ 1 / 2 < s * p.1 ∧ |p.2.1| < 1 / 2 ∧
        |cornerGraph s p.1| < 1 / 2 := by
    have c1 : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ) := by fun_prop
    refine hslope.and (((c1.tendsto' (v₀, 0, 0) (v₀, 0) rfl).eventually hside).and ?_)
    refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_))))
    · exact (hA.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simp [hA0])
    · exact (hB.comp continuous_fst).abs.continuousAt.eventually_lt
        ((hA.comp continuous_fst).neg.mul continuous_const).continuousAt
        (by simpa [hA0] using hB0)
    · exact continuousAt_const.eventually_lt (continuous_const.mul continuous_fst).continuousAt
        (by simp only []; linarith)
    · exact (continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt continuousAt_const
        (by simp)
    · exact (hgc.comp continuous_fst).abs.continuousAt.eventually_lt continuousAt_const
        (by simp [hg0])
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 hcond
  have hnear : ∀ v a b, dist v v₀ < η → |a| < η → |b| < η →
      (0 ≤ σ * (a - cornerGraph s v) → σ * a < σ * b →
        S.depth j (X.box x (a, v)) + κ * |b - a| ≤ S.depth j (X.box x (b, v))) ∧
      ((X.box x (a, v) ∈ S.disc j ↔ 0 ≤ σ * (a - cornerGraph s v)) ∧
        (X.box x (a, v) ∈ S.circle j ↔ a = cornerGraph s v)) ∧
      A v < 0 ∧ |B v| < -A v * κ ∧ 1 / 2 < s * v ∧ |a| < 1 / 2 ∧ |cornerGraph s v| < 1 / 2 :=
    fun v a b hv ha hb => hηsub (y := (v, a, b)) (by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq a, Real.dist_eq b, sub_zero, sub_zero]
      exact max_lt hv (max_lt ha hb))
  refine ⟨{p | (p.2.1, p.1) ∈ wide ∧
      (∀ k, k ≠ j → X.box x (p.2.1, p.1) ∈ S.disc k →
        p.2.2 ≠ -S.depth k (X.box x (p.2.1, p.1))) ∧
      dist p.1 v₀ < η ∧ |p.2.1| < η ∧ |cornerGraph s p.1| < η}, ?_, ?_, ?_⟩
  · refine (eventually_wide hv₀).and ((eventually_all.2 hoff).and (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_)))
    · exact (continuous_fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa [q₀] using hη)
    · exact (continuous_fst.comp continuous_snd).abs.continuousAt.eventually_lt continuousAt_const
        (by simpa [q₀] using hη)
    · exact (hgc.comp continuous_fst).abs.continuousAt.eventually_lt continuousAt_const
        (by simpa [q₀, hg0] using hη)
  all_goals
    have hpart : ∀ v u z, ((u, v) : ℝ × ℝ) ∈ wide →
        (∀ k, k ≠ j → X.box x (u, v) ∈ S.disc k → z ≠ -S.depth k (X.box x (u, v))) →
        dist v v₀ < η → |u| < η → |cornerGraph s v| < η →
        lift (X.box x (u, v)) z ∈ S.surface δ →
        (v ≠ 0 ∧ s * v = |v| ∧ |cornerGraph s v| ≤ |v| ∧
          S.depth j (X.box x (cornerGraph s v, v)) = 0) ∧
        ((u * v ≤ 0 ∧ |u| + |v| ≤ 1 ∧ |u| ≤ |v| ∧ z = bandHeight δ |u| |v|) ∨
          (0 ≤ σ * (u - cornerGraph s v) ∧ z = -S.depth j (X.box x (u, v)))) := by
      intro v u z hp hk hv hu hg hm
      obtain ⟨-, hiff, -, -, hsv, hu2, hg2⟩ := hnear v u u hv hu hu
      obtain ⟨-, ⟨-, hcirc⟩, -⟩ := hnear v (cornerGraph s v) u hv hg hu
      have hv0 : v ≠ 0 := fun e => by rw [e] at hsv; norm_num at hsv
      have habs : s * v = |v| := by
        rcases hs with rfl | rfl <;>
          [rw [one_mul, abs_of_pos (by linarith)]; rw [neg_one_mul, abs_of_neg (by linarith)]]
      refine ⟨⟨hv0, habs, by linarith, S.depth_eq_zero (hcirc.2 rfl)⟩, ?_⟩
      rcases (S.mem_surface_iff x hp z).1 hm with ⟨k, hk1, hk2⟩ | hb
      · by_cases hkj : k = j
        · subst hkj
          exact Or.inr ⟨hiff.1.1 hk1, hk2⟩
        · exact absurd hk2 (hk k hkj hk1)
      rcases (X.mem_band_iff hδ.1 x hp z).1 hb with ⟨he, -⟩ | ⟨-, huv, hle, he⟩
      · exact absurd (congrArg Prod.snd he) hv0
      · exact Or.inl ⟨huv, hle, by linarith, he⟩
    have hfall : ∀ v a b, dist v v₀ < η → |a| < η → |b| < η → 0 ≤ σ * (a - cornerGraph s v) →
        σ * a < σ * b →
        A v * (-S.depth j (X.box x (a, v)) + δ * profile v) - B v * a <
          A v * (-S.depth j (X.box x (b, v)) + δ * profile v) - B v * b := by
      intro v a b hv ha hb h0 hab
      obtain ⟨hsl, -, hAn, hBA, -⟩ := hnear v a b hv ha hb
      exact level_lt hAn hBA (fun e => hab.ne (by rw [e])) (hsl h0 hab)
    have hdiscEnd : ∀ v u, dist v v₀ < η → |u| < η → |cornerGraph s v| < η →
        S.depth j (X.box x (cornerGraph s v, v)) = 0 → 0 ≤ σ * (u - cornerGraph s v) →
        (u = cornerGraph s v ∧ -S.depth j (X.box x (u, v)) = 0) ∨
          A v * (δ * profile v) - B v * cornerGraph s v <
            A v * (-S.depth j (X.box x (u, v)) + δ * profile v) - B v * u := by
      intro v u hv hu hg hd h0
      rcases eq_or_lt_of_le h0 with he | hlt'
      · have : u = cornerGraph s v := sub_eq_zero.1 ((mul_eq_zero.1 he.symm).resolve_left
          (by rcases hσ with e | e <;> rw [e] <;> norm_num))
        exact Or.inl ⟨this, by rw [this, hd, neg_zero]⟩
      · refine Or.inr ?_
        have := hfall v (cornerGraph s v) u hv hg hu (by simp) (by linarith)
        rwa [hd, neg_zero, zero_add] at this
  · rintro ⟨v, u, z⟩ ⟨hp, hk, hv, hu, hg⟩ hm
    obtain ⟨⟨hv0, hsv, hgv, hd⟩, hcase⟩ := hpart v u z hp hk hv hu hg hm
    simp only []
    rcases hcase with ⟨huv, hle, huv', rfl⟩ | ⟨h0, rfl⟩
    · rw [sub_eq_add_neg, h.neg_mul_eq hv0 huv]
      exact h.zero_le_of_band hv0 (abs_nonneg u) huv' hle
    · rcases hdiscEnd v u hv hu hg hd h0 with ⟨e1, e2⟩ | hl
      · rw [e2, zero_add, e1]
        exact h.end_nonneg hs hsv hv0 hgv
      · exact ((h.end_nonneg hs hsv hv0 hgv).trans_lt hl).le
  · rintro v u z u' z' ⟨hp, hk, hv, hu, hg⟩ ⟨hp', hk', -, hu', -⟩ hm hm' he
    obtain ⟨⟨hv0, hsv, hgv, hd⟩, hcase⟩ := hpart v u z hp hk hv hu hg hm
    obtain ⟨-, hcase'⟩ := hpart v u' z' hp' hk' hv hu' hg hm'
    have hmixed : ∀ a b, a * v ≤ 0 → |a| + |v| ≤ 1 → |b| < η → 0 ≤ σ * (b - cornerGraph s v) →
        A v * (bandHeight δ |a| |v| + δ * profile v) - B v * a =
          A v * (-S.depth j (X.box x (b, v)) + δ * profile v) - B v * b →
        a = b ∧ bandHeight δ |a| |v| = -S.depth j (X.box x (b, v)) := by
      intro a b ha hle hb h0 he'
      rcases h.band_le_end hs hsv hv0 hgv ha hle with ⟨e1, e2⟩ | hl <;>
        rcases hdiscEnd v b hv hb hg hd h0 with ⟨e1', e2'⟩ | hl'
      · exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩
      · rw [e2, zero_add, e1] at he'
        linarith
      · rw [e2', zero_add, e1'] at he'
        linarith
      · linarith
    rcases hcase with ⟨huv, hle, huv1, rfl⟩ | ⟨h0, rfl⟩ <;>
      rcases hcase' with ⟨huv', hle', huv1', rfl⟩ | ⟨h0', rfl⟩
    · have e := h.band_injective hv0 huv huv' hle hle' huv1 huv1' he
      exact ⟨e, by rw [e]⟩
    · exact hmixed u u' huv hle hu' h0' he
    · obtain ⟨e1, e2⟩ := hmixed u' u huv' hle' hu h0 he.symm
      exact ⟨e1.symm, e2.symm⟩
    · rcases lt_trichotomy (σ * u) (σ * u') with hl | hl | hl
      · linarith [hfall v u u' hv hu hu' h0 hl]
      · have e : u = u' := mul_left_cancel₀ (by rcases hσ with e | e <;> rw [e] <;> norm_num) hl
        exact ⟨e, by rw [e]⟩
      · linarith [hfall v u' u hv hu' hu h0' hl]

/-- **Uniqueness near an undercrossing arc**: near the arc the frame is not negative on the
surface, and a fibre meets a level of the frame in one point of it at most. -/
theorem eventually_unique (h : S.IsUnderFrame x δ A B) (hδ : X.IsLow δ) {v₀ : ℝ}
    (hv₀ : |v₀| < 2) :
    ∃ W ∈ 𝓝 ((v₀, 0, -(δ * profile v₀)) : ℝ × ℝ × ℝ),
      (∀ p ∈ W, lift (X.box x (p.2.1, p.1)) p.2.2 ∈ S.surface δ →
        0 ≤ A p.1 * (p.2.2 + δ * profile p.1) - B p.1 * p.2.1) ∧
      ∀ v u z u' z', (v, u, z) ∈ W → (v, u', z') ∈ W →
        lift (X.box x (u, v)) z ∈ S.surface δ → lift (X.box x (u', v)) z' ∈ S.surface δ →
        A v * (z + δ * profile v) - B v * u = A v * (z' + δ * profile v) - B v * u' →
        u = u' ∧ z = z' := by
  rcases lt_or_ge |v₀| 1 with hlt | hge
  · exact h.eventually_unique_middle hδ hlt
  · exact h.eventually_unique_end hδ hge hv₀

/-- **Existence near an undercrossing arc**: a fibre meets every small level of the frame in a
point of the surface near the arc. -/
theorem eventually_exists (h : S.IsUnderFrame x δ A B) (hδ : X.IsLow δ) {v₀ : ℝ}
    (hv₀ : |v₀| < 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), 0 ≤ p.2 → ∃ u z, |u| ≤ ρ ∧ |z + δ * profile p.1| ≤ ρ ∧
      lift (X.box x (u, p.1)) z ∈ S.surface δ ∧
      A p.1 * (z + δ * profile p.1) - B p.1 * u = p.2 := by
  have hpos : 0 < δ := hδ.1
  have hprof : Continuous profile := contDiff_profile.continuous
  have habsp : ∀ v, profile |v| = profile v := fun v => by
    rcases abs_choice v with e | e <;> rw [e]; exact profile_neg v
  have hband : ∀ v a r, v ≠ 0 → 0 ≤ a → a ≤ |v| → a + |v| ≤ 1 → (u : ℝ) → |u| = a → u * v ≤ 0 →
      (|u| ≤ 2 ∧ |v| ≤ 2) → A v * (bandHeight δ a |v| + δ * profile v) + |B v| * a = r →
      lift (X.box x (u, v)) (bandHeight δ a |v|) ∈ S.surface δ ∧
        A v * (bandHeight δ a |v| + δ * profile v) - B v * u = r := by
    intro v a r hv ha hav hle u hu huv hw he
    have hp : ((u, v) : ℝ × ℝ) ∈ wide := ⟨abs_le.1 hw.1, abs_le.1 hw.2⟩
    refine ⟨(S.mem_surface_iff x hp _).2 (Or.inr ((X.mem_band_iff hpos x hp _).2 (Or.inr
      ⟨fun e => hv (congrArg Prod.snd e), huv, hu ▸ hle, by simp only [hu]⟩))), ?_⟩
    rw [sub_eq_add_neg, h.neg_mul_eq hv huv, hu]
    exact he
  -- a level of the frame on the band between the axis and a point of it
  have hivt : ∀ v m r, v ≠ 0 → 0 ≤ m → m ≤ |v| → m + |v| ≤ 1 → 0 ≤ r →
      r ≤ A v * (bandHeight δ m |v| + δ * profile v) + |B v| * m →
      ∃ u z, |u| ≤ m ∧ u * v ≤ 0 ∧ z = bandHeight δ |u| |v| ∧
        lift (X.box x (u, v)) z ∈ S.surface δ ∧
        A v * (z + δ * profile v) - B v * u = r := by
    intro v m r hv hm hmv hle hr hrm
    have hc : ContinuousOn (fun a => A v * (bandHeight δ a |v| + δ * profile v) + |B v| * a)
        (Icc 0 m) :=
      ((continuousOn_const.mul (((continuousOn_bandHeight δ).comp
        (continuousOn_id.prodMk continuousOn_const) fun a ha =>
          (add_pos_of_nonneg_of_pos ha.1 (abs_pos.2 hv)).ne').add continuousOn_const)).add
        (continuousOn_const.mul continuousOn_id))
    have h0 : A v * (bandHeight δ 0 |v| + δ * profile v) + |B v| * 0 = 0 := by
      rw [bandHeight_swap, bandHeight_zero (abs_pos.2 hv), habsp]
      ring
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc hm hc ⟨le_of_eq_of_le h0 hr, hrm⟩
    obtain ⟨u, hu, huv⟩ : ∃ u : ℝ, |u| = a ∧ u * v ≤ 0 := by
      rcases lt_or_gt_of_ne hv with hn | hp
      · exact ⟨a, abs_of_nonneg ha.1, mul_nonpos_of_nonneg_of_nonpos ha.1 hn.le⟩
      · exact ⟨-a, by rw [abs_neg, abs_of_nonneg ha.1],
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha.1) hp.le⟩
    obtain ⟨h1, h2⟩ := hband v a r hv ha.1 (ha.2.trans hmv) (by linarith [ha.2]) u hu huv
      ⟨by rw [hu]; linarith [ha.2, abs_nonneg v], by linarith [ha.1]⟩ he
    exact ⟨u, _, hu ▸ ha.2, huv, by rw [hu], h1, h2⟩
  rcases lt_or_ge |v₀| 1 with hlt | hge
  · rcases eq_or_ne v₀ 0 with rfl | hv
    · -- the middle of the box
      obtain ⟨hA, -⟩ := h.center
      have hp0 : 0 < δ * profile 0 := mul_pos hpos (profile_pos (by simp))
      set m := min (ρ * A 0 / 2) (A 0 * (δ * profile 0) / 2)
      have hm : 0 < m := lt_min (by positivity) (by positivity)
      have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), A 0 / 2 < A p.1 ∧ |p.1| < min (1 / 2) ρ ∧ p.2 < m ∧
          m < A p.1 * (δ * profile p.1) := by
        refine (continuousAt_const.eventually_lt (h.continuous_A.comp continuous_fst).continuousAt
          (by simp only [Function.comp_apply]; linarith)).and
          ((continuous_fst.abs.continuousAt.eventually_lt continuousAt_const
            (by simp only [abs_zero]; exact lt_min (by norm_num) hρ)).and
          ((continuous_snd.continuousAt.eventually_lt continuousAt_const hm).and
          (continuousAt_const.eventually_lt (((h.continuous_A.comp continuous_fst).mul
            (continuous_const.mul (hprof.comp continuous_fst))).continuousAt) ?_)))
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith [mul_pos hA hp0])
      filter_upwards [e1] with ⟨v, r⟩ ⟨hAv, hv, hr, hm'⟩ hr0
      simp only [] at hAv hv hr hr0 hm' ⊢
      have hApos : 0 < A v := by linarith
      have hρ2 : 2 * r < ρ * A 0 := by
        linarith [min_le_left (ρ * A 0 / 2) (A 0 * (δ * profile 0) / 2)]
      rcases eq_or_ne v 0 with rfl | hv0
      · have hzr : r / A 0 ≤ δ * profile 0 ∧ r / A 0 ≤ ρ := by
          constructor <;> rw [div_le_iff₀ hA]
          · linarith [min_le_right (ρ * A 0 / 2) (A 0 * (δ * profile 0) / 2), mul_pos hA hp0]
          · linarith
        have hr' : 0 ≤ r / A 0 := div_nonneg hr0 hA.le
        have hp : (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) ∈ wide :=
          ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
        refine ⟨0, r / A 0 - δ * profile 0, by simpa using hρ.le, ?_,
          (S.mem_surface_iff x hp _).2 (Or.inr ((X.mem_band_iff hpos x hp _).2
            (Or.inl ⟨rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩))), ?_⟩
        · rw [sub_add_cancel, abs_of_nonneg hr']
          exact hzr.2
        · rw [sub_add_cancel, mul_zero, sub_zero, mul_div_cancel₀ _ hA.ne']
      · have hv2 : |v| < 1 / 2 := hv.trans_le (min_le_left _ _)
        obtain ⟨u, z, hu, huv, hz, hmem, he⟩ := hivt v |v| r hv0 (abs_nonneg v) le_rfl (by linarith)
          hr0
          (by rw [bandHeight_self, zero_add]
              nlinarith [mul_nonneg (abs_nonneg (B v)) (abs_nonneg v)])
        refine ⟨u, z, hu.trans (hv.le.trans (min_le_right _ _)), ?_, hmem, he⟩
        have hrise : 0 ≤ z + δ * profile v := by
          have := bandHeight_le hpos (abs_nonneg v) (abs_nonneg u)
            (add_pos_of_pos_of_nonneg (abs_pos.2 hv0) (abs_nonneg u))
          rw [bandHeight_swap δ |u| |v|, ← hz, habsp] at this
          linarith
        have hBu : 0 ≤ -(B v * u) := by
          rw [h.neg_mul_eq hv0 huv]
          positivity
        rw [abs_of_nonneg hrise]
        nlinarith
    · -- a point of the arc off the middle
      have hv' : 0 < |v₀| := abs_pos.2 hv
      obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1
        (show ∀ᶠ p : ℝ × ℝ in 𝓝 (0, |v₀|), |bandHeight δ p.1 p.2 + δ * profile p.2| < ρ from
        ((continuousOn_bandHeight δ).continuousAt
          ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (by simpa using hv)) |>.add
          (continuous_const.mul (hprof.comp continuous_snd)).continuousAt).abs.eventually_lt
            continuousAt_const (by
              simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
              rw [bandHeight_swap, bandHeight_zero hv']
              simpa using hρ))
      set m := min (min ρ (η / 2)) (min (|v₀| / 2) ((1 - |v₀|) / 2))
      have hm : 0 < m := lt_min (lt_min hρ (by linarith)) (lt_min (by linarith) (by linarith))
      have hm3 : m ≤ |v₀| / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hm4 : m ≤ (1 - |v₀|) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hG : 0 < A v₀ * (bandHeight δ m |v₀| + δ * profile v₀) + |B v₀| * m := by
        have := h.band v₀ hv' 0 m le_rfl hm (by linarith) (by linarith)
        rw [bandHeight_swap δ |v₀| 0, bandHeight_zero hv', habsp] at this
        linarith
      have hcont : ContinuousAt (fun p : ℝ × ℝ =>
          A p.1 * (bandHeight δ m |p.1| + δ * profile p.1) + |B p.1| * m) (v₀, 0) := by
        have hc1 : ContinuousAt (fun p : ℝ × ℝ => bandHeight δ m |p.1|) (v₀, 0) := by
          refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (m, |p.1|))
            (g := fun q : ℝ × ℝ => bandHeight δ q.1 q.2) ?_ (by fun_prop)
          exact (continuousOn_bandHeight δ).continuousAt
            ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds
              (add_pos hm hv').ne')
        have hA := h.continuous_A
        have hB := h.continuous_B
        fun_prop
      have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), p.1 ≠ 0 ∧ |p.1 - v₀| < min (η / 2) (min (|v₀| / 2)
          ((1 - |v₀|) / 2)) ∧
          p.2 < A p.1 * (bandHeight δ m |p.1| + δ * profile p.1) + |B p.1| * m := by
        refine (continuous_fst.continuousAt.eventually_ne hv).and
          (((continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt
            continuousAt_const (by
              simp only [Pi.sub_apply, sub_self, abs_zero]
              exact lt_min (by linarith) (lt_min (by linarith) (by linarith)))).and
          (continuous_snd.continuousAt.eventually_lt hcont hG))
      filter_upwards [e1] with ⟨v, r⟩ ⟨hv0, hd, hr⟩ hr0
      simp only [] at hv0 hd hr hr0 ⊢
      have d1 := abs_sub_abs_le_abs_sub v v₀
      have d2 := abs_sub_abs_le_abs_sub v₀ v
      rw [abs_sub_comm] at d2
      have hd1 := hd.trans_le (min_le_left _ _)
      have hd2 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hd3 := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hm1 : m ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
      have hm2 : m ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
      obtain ⟨u, z, hu, -, hz, hmem, he⟩ :=
        hivt v m r hv0 hm.le (by linarith) (by linarith) hr0 hr.le
      refine ⟨u, z, hu.trans hm1, ?_, hmem, he⟩
      have := hηsub (y := (|u|, |v|)) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_abs]
        exact max_lt (by linarith) (lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub v v₀) (by linarith)))
      simp only [habsp] at this
      rw [hz]
      exact this.le
  · -- at and beyond the end
    obtain ⟨s, j, σ, κ, hs, hsv, hσ, hA0, hB0, hj, hside, hslope⟩ := h.disc v₀ hge hv₀
    have hg0 : cornerGraph s v₀ = 0 := cornerGraph_eq_zero (hsv.symm ▸ hge)
    have hd0 : S.depth j (X.box x (0, v₀)) = 0 := S.depth_eq_zero hj
    have hp0 : profile v₀ = 0 := profile_eq_zero hge
    have hgc : Continuous (cornerGraph s) := (lipschitzWith_cornerGraph hs).continuous
    have hσ1 : |σ| = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
    have hdc : Continuous fun p : ℝ × ℝ => S.depth j (X.box x (p.2, p.1)) :=
      (S.continuous_depth j).comp ((X.continuous_box x).comp (by fun_prop))
    have hclose : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), |p.2| < ρ ∧ (p.2, p.1) ∈ wide ∧
        |-S.depth j (X.box x (p.2, p.1)) + δ * profile p.1| < ρ ∧
        |bandHeight δ |p.2| |p.1| + δ * profile p.1| < ρ ∧
        ((X.box x (p.2, p.1) ∈ S.disc j ↔ 0 ≤ σ * (p.2 - cornerGraph s p.1)) ∧
          (X.box x (p.2, p.1) ∈ S.circle j ↔ p.2 = cornerGraph s p.1)) := by
      refine (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const
        (by simpa using hρ)).and (Filter.Eventually.and ?_ ((Filter.Eventually.and ?_
          (Filter.Eventually.and ?_ hside))))
      · exact continuous_swap.continuousAt.preimage_mem_nhds (Filter.mem_of_superset
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
            (show ((0, v₀) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
              ⟨⟨by norm_num, by norm_num⟩, (abs_lt.1 hv₀).1, (abs_lt.1 hv₀).2⟩))
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      · exact (hdc.neg.add (continuous_const.mul (hprof.comp continuous_fst))).abs.continuousAt
          |>.eventually_lt continuousAt_const (by simpa [hd0, hp0] using hρ)
      · have hne : |(0 : ℝ)| + |v₀| ≠ 0 := by rw [abs_zero, zero_add]; linarith
        have hb : ContinuousAt (fun p : ℝ × ℝ => bandHeight δ |p.2| |p.1|) (v₀, 0) := by
          refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (|p.2|, |p.1|))
            (g := fun q : ℝ × ℝ => bandHeight δ q.1 q.2) ?_ (by fun_prop)
          exact (continuousOn_bandHeight δ).continuousAt
            ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hne)
        refine (hb.add (continuous_const.mul (hprof.comp continuous_fst)).continuousAt).abs
          |>.eventually_lt continuousAt_const ?_
        simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, abs_zero]
        rw [bandHeight_swap, bandHeight_zero (by linarith), habsp, hp0]
        simpa using hρ
    obtain ⟨η, hη, hcl⟩ := Metric.eventually_nhds_iff.1 hclose
    obtain ⟨η₂, hη₂, hsl⟩ := Metric.eventually_nhds_iff.1 hslope
    set m := min η η₂ / 2 with hmdef
    have hm : 0 < m := by positivity
    have hfar : 0 < A v₀ * (-S.depth j (X.box x (σ * m, v₀)) + δ * profile v₀) -
        B v₀ * (σ * m) := by
      have h3 := hsl (y := (v₀, 0, σ * m)) (by
        rw [Prod.dist_eq, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, sub_zero]
        rw [abs_mul, hσ1, one_mul, abs_of_pos hm]
        exact max_lt hη₂ (max_lt hη₂ (by rw [hmdef]; linarith [min_le_right η η₂])))
        (by simp [hg0]) (by rcases hσ with e | e <;> rw [e] <;> linarith)
      simp only [hd0, sub_zero, abs_mul, hσ1, one_mul, abs_of_pos hm, zero_add] at h3
      rw [hA0, hp0]
      have := le_abs_self (B v₀ * (σ * m))
      rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hm] at this
      nlinarith
    have hcontF : Continuous fun p : ℝ × ℝ =>
        A p.1 * (-S.depth j (X.box x (cornerGraph s p.1 + σ * m, p.1)) + δ * profile p.1) -
          B p.1 * (cornerGraph s p.1 + σ * m) := by
      have hA := h.continuous_A
      have hB := h.continuous_B
      have hd' : Continuous fun p : ℝ × ℝ =>
          S.depth j (X.box x (cornerGraph s p.1 + σ * m, p.1)) :=
        (S.continuous_depth j).comp ((X.continuous_box x).comp (by fun_prop))
      fun_prop
    have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), |p.1 - v₀| < min m (1 / 4) ∧
        |cornerGraph s p.1| < min m (1 / 4) ∧
        p.2 < A p.1 * (-S.depth j (X.box x (cornerGraph s p.1 + σ * m, p.1)) + δ * profile p.1) -
          B p.1 * (cornerGraph s p.1 + σ * m) := by
      refine ((continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (by simp only [Pi.sub_apply, sub_self, abs_zero]
                               exact lt_min hm (by norm_num))).and
        (((hgc.comp continuous_fst).abs.continuousAt.eventually_lt continuousAt_const
          (by simp only [Function.comp_apply, hg0, abs_zero]; exact lt_min hm (by norm_num))).and
        (continuous_snd.continuousAt.eventually_lt hcontF.continuousAt ?_))
      simpa [hg0] using hfar
    filter_upwards [e1] with ⟨v, r⟩ ⟨hd, hg, hr⟩ hr0
    simp only [] at hd hg hr hr0 ⊢
    have hd1 := hd.trans_le (min_le_left _ _)
    have hd2 := hd.trans_le (min_le_right _ _)
    have hg1 := hg.trans_le (min_le_left _ _)
    have hg2 := hg.trans_le (min_le_right _ _)
    have hmη : m ≤ η / 2 := by rw [hmdef]; linarith [min_le_left η η₂]
    obtain ⟨e2, e3⟩ := abs_lt.1 hd2
    have hvs : 1 / 2 < s * v := by
      rcases hs with rfl | rfl <;> linarith [abs_nonneg v₀]
    have hv0 : v ≠ 0 := fun e => by rw [e] at hvs; norm_num at hvs
    have habsv : s * v = |v| := by
      rcases hs with rfl | rfl <;>
        [rw [one_mul, abs_of_pos (by linarith)]; rw [neg_one_mul, abs_of_neg (by linarith)]]
    have hnear : ∀ u, |u| < η → |u| < ρ ∧ (u, v) ∈ wide ∧
        |-S.depth j (X.box x (u, v)) + δ * profile v| < ρ ∧
        |bandHeight δ |u| |v| + δ * profile v| < ρ ∧
        ((X.box x (u, v) ∈ S.disc j ↔ 0 ≤ σ * (u - cornerGraph s v)) ∧
          (X.box x (u, v) ∈ S.circle j ↔ u = cornerGraph s v)) := fun u hu => hcl (y := (v, u)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (by linarith) hu)
    set F := fun t => A v * (-S.depth j (X.box x (cornerGraph s v + σ * t, v)) + δ * profile v) -
      B v * (cornerGraph s v + σ * t) with hF
    rcases le_or_gt (F 0) r with hle | hgt
    · have hFc : ContinuousOn F (Icc 0 m) := by
        have hd' : Continuous fun t => S.depth j (X.box x (cornerGraph s v + σ * t, v)) :=
          (S.continuous_depth j).comp ((X.continuous_box x).comp (by fun_prop))
        exact (((continuous_const.mul (hd'.neg.add continuous_const)).sub
          (continuous_const.mul (continuous_const.add
            (continuous_const.mul continuous_id))))).continuousOn
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc hm.le hFc ⟨hle, hr.le⟩
      have hu : |cornerGraph s v + σ * t| < η := by
        refine lt_of_le_of_lt (abs_add_le _ _) ?_
        rw [abs_mul, hσ1, one_mul, abs_of_nonneg ht.1]
        linarith [ht.2]
      obtain ⟨hu1, hp, hc1, -, hiff, -⟩ := hnear _ hu
      refine ⟨_, _, hu1.le, hc1.le, (S.mem_surface_iff x hp _).2 (Or.inl ⟨j, hiff.2 ?_, rfl⟩), he⟩
      rw [add_sub_cancel_left, ← mul_assoc]
      rcases hσ with e | e <;> rw [e] <;> linarith [ht.1]
    · obtain ⟨-, -, -, -, -, hcirc⟩ := hnear _ (show |cornerGraph s v| < η by linarith)
      have hd0' : S.depth j (X.box x (cornerGraph s v, v)) = 0 := S.depth_eq_zero (hcirc.2 rfl)
      simp only [hF, mul_zero, add_zero, hd0', neg_zero, zero_add] at hgt
      have h1v : |v| < 1 := by
        by_contra hc
        rw [profile_eq_zero (not_lt.1 hc), cornerGraph_eq_zero (habsv.symm ▸ not_lt.1 hc)] at hgt
        simp at hgt
        linarith
      have hcg : cornerGraph s v = -(s * (1 - |v|)) := by
        simp only [cornerGraph, habsv, max_eq_left (sub_nonneg.2 h1v.le)]
      have habsg : |cornerGraph s v| = 1 - |v| := by
        rw [hcg, abs_neg, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg (sub_nonneg.2 h1v.le)]
      have huv : cornerGraph s v * v ≤ 0 := by
        rw [hcg, show -(s * (1 - |v|)) * v = -((s * v) * (1 - |v|)) by ring, habsv]
        exact neg_nonpos.2 (mul_nonneg (abs_nonneg v) (sub_nonneg.2 h1v.le))
      obtain ⟨u, z, hu, -, hz, hmem, he⟩ := hivt v (1 - |v|) r hv0 (by linarith)
        (by linarith) (by linarith) hr0 (by
          rw [bandHeight_eq_zero (by ring : 1 - |v| + |v| = 1), zero_add, ← habsg]
          rw [sub_eq_add_neg, h.neg_mul_eq hv0 huv] at hgt
          exact hgt.le)
      obtain ⟨hu1, -, -, hc2, -, -⟩ := hnear u (by linarith)
      exact ⟨u, z, hu1.le, hz ▸ hc2.le, hmem, he⟩

end IsUnderFrame

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
