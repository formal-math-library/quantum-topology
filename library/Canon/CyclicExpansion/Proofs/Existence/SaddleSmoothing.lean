import Canon.CyclicExpansion.Proofs.Existence.SaddleModels

/-!
# The smoothings in the windows

A link with the tilted strands has one with their other pairing, and a link with the two lines of
a crossing has the graphs and the turns as smoothings: outside the cube the new arcs run along the
old ones.

## Main results

* `Canon.Saddle.exists_holdsPair_paired`: the smoothing of the tilted strands.
* `Canon.Saddle.holdsPair_graphs`, `Canon.Saddle.holdsPair_turns`: the smoothings of a crossing.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Saddle

open Skein (bend smoothingWidth modelBox)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {w : ℝ × ℝ → X}

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem mem_image_crossWindow {q : ℝ × ℝ} {θ : ℝ} (k : ℤ) (hq : |q.1| + |q.2| < 1 / 4)
    (hθ : |θ - k| < 1 / 16) : turn w (q, θ) ∈ crossWindow w '' modelBox := by
  obtain ⟨a, a'⟩ := abs_le.1 (le_refl |q.1|)
  obtain ⟨b, b'⟩ := abs_le.1 (le_refl |q.2|)
  obtain ⟨c, c'⟩ := abs_lt.1 hθ
  have hp : crossInverse (q, θ - k) ∈ modelBox := fun i => by
    fin_cases i <;> refine abs_lt.2 ⟨?_, ?_⟩ <;> simp [crossInverse] <;> linarith
  refine ⟨_, hp, (window_apply hp).trans ?_⟩
  have e : crossFrame (crossInverse (q, θ - k)) = (q, θ - k) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [crossFrame, crossInverse] <;> ring
  rw [e]
  refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-k, ?_⟩)
  push_cast
  ring

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem mem_image_sideWindow {q : ℝ × ℝ} {θ : ℝ} (h : |4 * q.2| + |8 * θ| < 1)
    (h' : |q.1 + 2 * q.2 * θ| < 1 / 64) : turn w (q, θ) ∈ sideWindow w '' modelBox := by
  obtain ⟨a, a'⟩ := abs_le.1 (le_refl |4 * q.2|)
  obtain ⟨b, b'⟩ := abs_le.1 (le_refl |8 * θ|)
  obtain ⟨c, c'⟩ := abs_lt.1 h'
  have hp : sideInverse (q, θ) ∈ modelBox := fun i => by
    fin_cases i <;> refine abs_lt.2 ⟨?_, ?_⟩ <;> simp [sideInverse] <;> linarith
  refine ⟨_, hp, (window_apply hp).trans ?_⟩
  have e : sideFrame (sideInverse (q, θ)) = (q, θ) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [sideFrame, sideInverse] <;> ring
  rw [e]

section

variable {R : ℝ} {P Q P' Q' : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)}
  {W : Set (X × Circle)}

/-- Pairs of arcs that lie in a set near the middle and take one another's halves outside agree
outside the set. -/
theorem mem_pairSupport_iff_of_halves
    (hin : ∀ u : ℝ, |u| < 1 / 16 →
      ((P u).proj ∈ W ∧ (Q u).proj ∈ W) ∧ (P' u).proj ∈ W ∧ (Q' u).proj ∈ W)
    (hpos : ∀ u : ℝ, 1 / 16 ≤ u → P' u = P u ∧ Q' u = Q u)
    (hneg : ∀ u : ℝ, u ≤ -(1 / 16) → P' u = Q u ∧ Q' u = P u)
    {z : TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hz : z.proj ∉ W) :
    z ∈ pairSupport R P Q ↔ z ∈ pairSupport R P' Q' := by
  have hcase : ∀ u : ℝ, |u| < 1 / 16 ∨ 1 / 16 ≤ u ∨ u ≤ -(1 / 16) := fun u => by
    rcases lt_or_ge |u| (1 / 16) with h | h
    · exact .inl h
    · exact .inr ((le_abs.1 h).imp id fun h => by linarith)
  constructor <;> rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
    rcases hcase u with h | h | h
  · exact absurd (hin u h).1.1 hz
  · exact .inl ⟨u, hu, (hpos u h).1⟩
  · exact .inr ⟨u, hu, (hneg u h).2⟩
  · exact absurd (hin u h).1.2 hz
  · exact .inr ⟨u, hu, (hpos u h).2⟩
  · exact .inl ⟨u, hu, (hneg u h).1⟩
  · exact absurd (hin u h).2.1 hz
  · exact .inl ⟨u, hu, (hpos u h).1.symm⟩
  · exact .inr ⟨u, hu, (hneg u h).1.symm⟩
  · exact absurd (hin u h).2.2 hz
  · exact .inr ⟨u, hu, (hpos u h).2.symm⟩
  · exact .inl ⟨u, hu, (hneg u h).2.symm⟩

end

theorem smoothingWidth_eight {u : ℝ} (hu : 1 / 16 ≤ |u|) : smoothingWidth (8 * u) = 8 * |u| := by
  rw [Skein.smoothingWidth_eq_abs (bend_eight_eq_zero hu), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 8)]

theorem signStep_of_pos {l h u : ℝ} (hl : 0 ≤ l) (hlh : l < h) (hu : 0 < u) :
    signStep l h u = sideStep l h u ∧ signStep l h (-u) = -sideStep l h (-u) := by
  rw [signStep_neg, sideStep_neg, signStep_of_nonneg hl hlh hu.le,
    sideStep_of_nonneg hl hlh hu.le]
  exact ⟨rfl, rfl⟩

theorem modelHeight_eq_or {u : ℝ} (hu : 1 / 16 ≤ u) :
    modelHeight u = u ∨ 1 / 2 < u ∧ 1 / 2 < modelHeight u := by
  rw [modelHeight_of_ge (by rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)]),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)]
  rcases le_or_gt u (1 / 2) with h | h
  · left
    rw [sideStep_eq_zero (by norm_num) (by rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)])]
    ring
  · exact .inr ⟨h, by linarith [(sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 9 / 10) u).1]⟩

/-- At the height of a turn the lines have the abscissa and the weight of the turn. -/
theorem lines_at_modelHeight {u : ℝ} (hu : 1 / 16 ≤ u) :
    turnAbscissa (modelHeight u) = turnAbscissa u ∧
      scaleWeight (modelHeight u) = scaleWeight u := by
  rcases modelHeight_eq_or hu with e | ⟨h, h'⟩
  · rw [e]; exact ⟨rfl, rfl⟩
  · constructor
    · rw [turnAbscissa_of_ge (by linarith), turnAbscissa_of_ge (by linarith)]
    · rw [scaleWeight, scaleWeight, middle, middle,
        sideStep_eq_one (by norm_num) (by norm_num) (by linarith [le_abs_self (modelHeight u)]),
        sideStep_eq_one (by norm_num) (by norm_num) (by linarith [le_abs_self u])]

theorem turnWidth_of_ge {u : ℝ} (hu : 1 / 16 ≤ |u|) : turnWidth u = |turnAbscissa u| := by
  rw [turnWidth, bend_eight_eq_zero hu, zero_div, add_zero, sqrt_sq_eq_abs]

theorem turnWidth_lt {u : ℝ} (hu : |u| < 1 / 16) : turnWidth u < 1 / 10 := by
  rw [turnWidth, sqrt_lt' (by norm_num), turnAbscissa_of_le (by linarith)]
  nlinarith [Skein.bend_le ((8 * u) ^ 2), sq_abs u, abs_nonneg u]

/-- The conditions on the angles of the two lines near the middle of the crossing. -/
def NearInt (θ : ℝ → ℝ) : Prop :=
  ∀ u, |u| < 1 / 16 → ∃ m : ℤ, |θ u - m| < 1 / 16

variable [IsManifold (𝓡 2) ∞ X] (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
include hws

/-- The link with the tilted strands has one with their smoothing. -/
theorem exists_holdsPair_paired (hwo : IsOpenEmbedding w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p))
    {C : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} [T2Space X]
    (h : HoldsPair w C 2 (tiltedLeft w) (tiltedRight w) L) :
    ∃ L' : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle),
      HoldsPair w C 2 (pairedArc w 1) (pairedArc w (-1)) L' := by
  have hsub : sideWindow w '' modelBox ⊆ slab w := by
    rintro _ ⟨p, hp, rfl⟩
    rw [show sideWindow w p = turn w (sideFrame p) from window_apply hp,
      turn_mem_slab_iff hwo.injective]
    obtain ⟨-, hy, -, -⟩ := abs_coordinates_lt hp
    obtain ⟨a, a'⟩ := abs_lt.1 (hp 0)
    obtain ⟨b, b'⟩ := abs_lt.1 (hp 1)
    obtain ⟨c, c'⟩ := abs_lt.1 (hp 2)
    refine ⟨?_, hy.trans (by norm_num)⟩
    change |-(p 2 + p 0 ^ 2 - p 1 ^ 2) / 64| < 1
    rw [abs_lt]; constructor <;> nlinarith
  have hagree := (isModelPair_tilted hwo.injective hws).agreesWith h hsub
  obtain ⟨L', hL'⟩ := Skein.exists_agreesWith_smoothingModelA
    (isOpenEmbedding_window hws hwo.injective hwi contDiff_sideFrame injective_sideFrame
      abs_sideFrame_lt injective_fderiv_sideFrame)
    (contMDiff_window hws contDiff_sideFrame)
    (fun p => (bijective_mfderiv_window hws hwi contDiff_sideFrame injective_fderiv_sideFrame
      p).injective) hagree
  refine ⟨L', (isModelPair_paired hwo.injective hws).holdsPair h (fun z hz => ?_) hL'⟩
  refine mem_pairSupport_iff_of_halves (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) hz
  · have hu' : |u| ≤ 3 / 10 := by linarith
    have hm := middle_eq_one hu'
    have hs := sideStep_eq_zero (show (3 / 10 : ℝ) < 2 / 5 by norm_num) hu'
    have he : signStep (3 / 10) (2 / 5) u = 0 := by
      rw [signStep, ramp_eq_zero (by norm_num) ((le_abs_self u).trans hu'),
        ramp_eq_zero (by norm_num) ((neg_le_abs u).trans hu'), sub_zero]
    obtain ⟨a, a'⟩ := abs_lt.1 hu
    have hb := Skein.bend_le ((8 * u) ^ 2)
    have hb0 := Skein.bend_nonneg ((8 * u) ^ 2)
    have hw0 := Skein.smoothingWidth_pos (8 * u)
    have hw1 : smoothingWidth (8 * u) < 1 := by
      rw [smoothingWidth, sqrt_lt' (by norm_num)]; nlinarith
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [chartBand, chartPoint_proj] <;>
      refine mem_image_sideWindow (q := (_, u)) ?_ ?_ <;>
      simp only [tiltLeft, tiltRight, pairedAbscissa, hm, hs, he] <;>
      first
        | (rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 8)]
           refine lt_of_lt_of_le (b := 4 * (1 / 16) + 8 * (1 / 16)) ?_ (by norm_num)
           refine add_lt_add_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
           rw [abs_le]; constructor <;> linarith)
        | (rw [abs_lt]; constructor <;> linarith)
  · have hu' : 1 / 16 ≤ |u| := by rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)]
    obtain ⟨he, -⟩ := signStep_of_pos (show (0 : ℝ) ≤ 3 / 10 by norm_num)
      (show (3 / 10 : ℝ) < 2 / 5 by norm_num) (show 0 < u by linarith)
    refine ⟨chartBand_congr hws ?_ ⟨0, ?_⟩ rfl rfl, chartBand_congr hws ?_ ⟨0, ?_⟩ rfl rfl⟩ <;>
      simp only [tiltLeft, tiltRight, tiltAngle, pairedAbscissa, pairedAngle, he,
        smoothingWidth_eight hu', bend_eight_eq_zero hu', Prod.mk.injEq, and_true,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)] <;> push_cast <;> ring
  · have hu' : 1 / 16 ≤ |u| := by rw [abs_of_nonpos (by linarith : u ≤ 0)]; linarith
    obtain ⟨-, he⟩ := signStep_of_pos (show (0 : ℝ) ≤ 3 / 10 by norm_num)
      (show (3 / 10 : ℝ) < 2 / 5 by norm_num) (show 0 < -u by linarith)
    rw [neg_neg] at he
    refine ⟨chartBand_congr hws ?_ ⟨0, ?_⟩ rfl rfl, chartBand_congr hws ?_ ⟨0, ?_⟩ rfl rfl⟩ <;>
      simp only [tiltLeft, tiltRight, tiltAngle, pairedAbscissa, pairedAngle, he,
        smoothingWidth_eight hu', bend_eight_eq_zero hu', Prod.mk.injEq, and_true,
        abs_of_nonpos (by linarith : u ≤ 0)] <;> push_cast <;> ring

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] hws in
theorem crossWindow_subset_slab (hw : Injective w) : crossWindow w '' modelBox ⊆ slab w := by
  rintro _ ⟨p, hp, rfl⟩
  rw [show crossWindow w p = turn w (crossFrame p) from window_apply hp, turn_mem_slab_iff hw]
  obtain ⟨hx, hy, -, -⟩ := abs_coordinates_lt hp
  exact ⟨hx.trans (by norm_num), hy.trans (by norm_num)⟩

section

variable {C : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))}
  {L L' : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} {θ θ' η η' : ℝ → ℝ}

omit [IsManifold (𝓡 2) ∞ X] hws in
theorem lines_mem_image (hθ : NearInt θ) {ε : ℝ} (hε : |ε| = 1) {u : ℝ} (hu : |u| < 1 / 16) :
    (lineArc w θ ε u).proj ∈ crossWindow w '' modelBox := by
  obtain ⟨m, hm⟩ := hθ u hu
  refine mem_image_crossWindow (q := (_, u)) m ?_ hm
  change |ε * turnAbscissa u| + |u| < 1 / 4
  rw [abs_mul, hε, one_mul, turnAbscissa_of_le (by linarith)]
  linarith

/-- The graphs run along the lines: a link agreeing with their model holds them. -/
theorem holdsPair_graphs (hw : Injective w) (hθ₀ : NearInt θ) (hθ₀' : NearInt θ')
    (hη : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, η u = m) (hη' : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, η' u = m)
    (hpos : ∀ u, 1 / 16 ≤ u → (∃ k : ℤ, η u = θ u + k) ∧ ∃ k : ℤ, η' u = θ' u + k)
    (hneg : ∀ u, u ≤ -(1 / 16) → (∃ k : ℤ, η u = θ' u + k) ∧ ∃ k : ℤ, η' u = θ u + k)
    (h : HoldsPair w C 2 (lineArc w θ 1) (lineArc w θ' (-1)) L)
    (hL' : Skein.AgreesWith (crossWindow w) (C ∪ {z ∈ pairSupport 2 (lineArc w θ 1)
      (lineArc w θ' (-1)) | z.proj ∉ crossWindow w '' modelBox}) Skein.smoothingModelA L') :
    HoldsPair w C 2 (graphArc w turnWidth η (fun _ => 0) scaleWeight)
      (graphArc w (fun u => -turnWidth u) η' (fun _ => 0) scaleWeight) L' := by
  refine (isModelPair_graphs hw hws hη hη').holdsPair h (fun z hz => ?_) hL'
  refine mem_pairSupport_iff_of_halves (fun u hu => ⟨⟨lines_mem_image hθ₀ (by simp) hu,
    lines_mem_image hθ₀' (by simp) hu⟩, ?_⟩) (fun u hu => ?_) (fun u hu => ?_) hz
  · obtain ⟨m, hm⟩ := hη u (by linarith)
    obtain ⟨m', hm'⟩ := hη' u (by linarith)
    have := turnWidth_lt hu
    have hp := turnWidth_pos u
    refine ⟨mem_image_crossWindow (q := (_, u)) m ?_ (by rw [hm]; norm_num),
      mem_image_crossWindow (q := (_, u)) m' ?_ (by rw [hm']; norm_num)⟩
    · change |turnWidth u| + |u| < 1 / 4
      rw [abs_of_pos hp]; linarith
    · change |(-turnWidth u)| + |u| < 1 / 4
      rw [abs_neg, abs_of_pos hp]; linarith
  · have e := turnWidth_of_ge (show 1 / 16 ≤ |u| by linarith [le_abs_self u])
    rw [abs_of_pos (turnAbscissa_pos (by linarith : 0 < u))] at e
    exact ⟨chartBand_congr hws (Prod.ext (by simp [e]) rfl) (hpos u hu).1 rfl rfl,
      chartBand_congr hws (Prod.ext (by simp [e]) rfl) (hpos u hu).2 rfl rfl⟩
  · have e := turnWidth_of_ge (show 1 / 16 ≤ |u| by linarith [neg_le_abs u])
    have hp := turnAbscissa_pos (show 0 < -u by linarith)
    rw [turnAbscissa_neg] at hp
    rw [abs_of_neg (by linarith : turnAbscissa u < 0)] at e
    exact ⟨chartBand_congr hws (Prod.ext (by simp [e]) rfl) (hneg u hu).1 rfl rfl,
      chartBand_congr hws (Prod.ext (by simp [e]) rfl) (hneg u hu).2 rfl rfl⟩

/-- The turns run along the lines: a link agreeing with their model holds them. -/
theorem holdsPair_turns (hw : Injective w) (hθ₀ : NearInt θ) (hθ₀' : NearInt θ')
    (hη : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, η u = m) (hη' : ∀ u, |u| ≤ 3 / 10 → ∃ m : ℤ, η' u = m)
    (hpos : ∀ u, 1 / 16 ≤ u → (∃ k : ℤ, η u = θ (modelHeight u) + k) ∧
      ∃ k : ℤ, η' u = θ' (-modelHeight u) + k)
    (hneg : ∀ u, u ≤ -(1 / 16) → (∃ k : ℤ, η u = θ' (modelHeight u) + k) ∧
      ∃ k : ℤ, η' u = θ (-modelHeight u) + k)
    (h : HoldsPair w C 2 (lineArc w θ 1) (lineArc w θ' (-1)) L)
    (hL' : Skein.AgreesWith (crossWindow w) (C ∪ {z ∈ pairSupport 2 (lineArc w θ 1)
      (lineArc w θ' (-1)) | z.proj ∉ crossWindow w '' modelBox}) Skein.smoothingModelB L') :
    HoldsPair w C (31 / 20) (turnArc w modelHeight η scaleWeight 1)
      (turnArc w modelHeight η' scaleWeight (-1)) L' := by
  refine (isModelPair_turns hw hws hη hη').holdsPair h (fun z hz => ?_) hL'
  have hlow : ∀ u : ℝ, |u| < 1 / 16 →
      (turnArc w modelHeight η scaleWeight 1 u).proj ∈ crossWindow w '' modelBox ∧
      (turnArc w modelHeight η' scaleWeight (-1) u).proj ∈ crossWindow w '' modelBox := by
    intro u hu
    obtain ⟨m, hm⟩ := hη u (by linarith)
    obtain ⟨m', hm'⟩ := hη' u (by linarith)
    have := modelHeight_lt hu
    have hp := modelHeight_pos u
    have hx := turnAbscissa_of_le (show |u| ≤ 3 / 10 by linarith)
    refine ⟨mem_image_crossWindow (q := (_, _)) m ?_ (by rw [hm]; norm_num),
      mem_image_crossWindow (q := (_, _)) m' ?_ (by rw [hm']; norm_num)⟩ <;>
      simp only [one_mul, neg_one_mul, abs_neg, abs_of_pos hp, hx] <;> linarith
  -- the images of the four halves
  have hp : ∀ u, 1 / 16 ≤ u →
      turnArc w modelHeight η scaleWeight 1 u = lineArc w θ 1 (modelHeight u) ∧
      turnArc w modelHeight η' scaleWeight (-1) u = lineArc w θ' (-1) (-modelHeight u) := by
    intro u hu
    obtain ⟨ha, hc⟩ := lines_at_modelHeight hu
    refine ⟨chartBand_congr hws (by simp [ha]) (hpos u hu).1 rfl hc.symm,
      chartBand_congr hws (by simp [turnAbscissa_neg, ha]) (hpos u hu).2 rfl ?_⟩
    rw [← hc, scaleWeight, scaleWeight, middle, middle, sideStep_neg]
  have hn : ∀ u, u ≤ -(1 / 16) →
      turnArc w modelHeight η scaleWeight 1 u = lineArc w θ' (-1) (modelHeight u) ∧
      turnArc w modelHeight η' scaleWeight (-1) u = lineArc w θ 1 (-modelHeight u) := by
    intro u hu
    obtain ⟨ha, hc⟩ := lines_at_modelHeight (u := -u) (by linarith)
    rw [modelHeight_neg, turnAbscissa_neg] at ha
    rw [modelHeight_neg, show scaleWeight (-u) = scaleWeight u by
      rw [scaleWeight, scaleWeight, middle, middle, sideStep_neg]] at hc
    refine ⟨chartBand_congr hws (by simp [ha]) (hneg u hu).1 rfl hc.symm,
      chartBand_congr hws (by simp [turnAbscissa_neg, ha]) (hneg u hu).2 rfl ?_⟩
    rw [← hc, scaleWeight, scaleWeight, middle, middle, sideStep_neg]
  -- every height between `1 / 16` and `2` is taken
  have hsurj : ∀ v ∈ Ico (1 / 16 : ℝ) 2, ∃ u ∈ Ico (1 / 16 : ℝ) (31 / 20), modelHeight u = v := by
    intro v hv
    refine intermediate_value_Ico (by norm_num) contDiff_modelHeight.continuous.continuousOn ?_
    rw [modelHeight_of_ge (by norm_num), modelHeight_of_ge (by norm_num),
      sideStep_eq_zero (by norm_num) (by norm_num),
      sideStep_eq_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num at hv ⊢
    exact hv
  have hbound : ∀ u ∈ Ioo (-(31 / 20) : ℝ) (31 / 20), modelHeight u < 2 := by
    intro u hu
    have := blendHeight_lt (s := 0) (abs_nonneg u) (abs_lt.2 hu) (by norm_num)
    rw [blendHeight_zero] at this
    rw [modelHeight_of_ge (u := 31 / 20) (by norm_num),
      sideStep_eq_one (by norm_num) (by norm_num) (by norm_num)] at this
    rcases abs_choice u with e | e <;> rw [e] at this <;> norm_num [modelHeight_neg] at this <;>
      linarith
  have hcase : ∀ u : ℝ, |u| < 1 / 16 ∨ 1 / 16 ≤ u ∨ u ≤ -(1 / 16) := fun u => by
    rcases lt_or_ge |u| (1 / 16) with h | h
    · exact .inl h
    · exact .inr ((le_abs.1 h).imp id fun h => by linarith)
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> rcases hcase v with hc | hc | hc
    · exact absurd (lines_mem_image hθ₀ (by simp) hc) hz
    · obtain ⟨u, hu, rfl⟩ := hsurj v ⟨hc, hv.2⟩
      exact .inl ⟨u, ⟨by linarith [hu.1], hu.2⟩, (hp u hu.1).1⟩
    · obtain ⟨u, hu, e⟩ := hsurj (-v) ⟨by linarith, by linarith [hv.1]⟩
      exact .inr ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        by rw [(hn (-u) (by linarith [hu.1])).2, modelHeight_neg, e, neg_neg]⟩
    · exact absurd (lines_mem_image hθ₀' (by simp) hc) hz
    · obtain ⟨u, hu, rfl⟩ := hsurj v ⟨hc, hv.2⟩
      exact .inl ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        by rw [(hn (-u) (by linarith [hu.1])).1, modelHeight_neg]⟩
    · obtain ⟨u, hu, e⟩ := hsurj (-v) ⟨by linarith, by linarith [hv.1]⟩
      exact .inr ⟨u, ⟨by linarith [hu.1], hu.2⟩, by rw [(hp u hu.1).2, e, neg_neg]⟩
  · have hmem : ∀ u ∈ Ioo (-(31 / 20) : ℝ) (31 / 20), modelHeight u ∈ Ioo (-2 : ℝ) 2 ∧
        -modelHeight u ∈ Ioo (-2 : ℝ) 2 := fun u hu => by
      have h1 := hbound u hu
      have h2 := modelHeight_pos u
      exact ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩⟩
    rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> rcases hcase u with hc | hc | hc
    · exact absurd (hlow u hc).1 hz
    · exact .inl ⟨_, (hmem u hu).1, (hp u hc).1.symm⟩
    · exact .inr ⟨_, (hmem u hu).1, (hn u hc).1.symm⟩
    · exact absurd (hlow u hc).2 hz
    · exact .inr ⟨_, (hmem u hu).2, (hp u hc).2.symm⟩
    · exact .inl ⟨_, (hmem u hu).2, (hn u hc).2.symm⟩

end

end Canon.Saddle

end
