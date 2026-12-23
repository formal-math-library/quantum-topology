/-
The levels of the collar of a seam are isotopic.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Join
import Canon.Lemmas.BordismPresentation.Generation.Twists.SeamTwist
import Canon.Lemmas.Surface.EndIsotopy

/-!
# Levels of the collar of a seam

The levels of a circle in a two-sided collar are isotopic with compact support, so the circles
into which the unitors squeeze the middle circle of a whiskered cylinder may be moved to any level
of the collar of the seam.

## Main results

* `BordismPresentation.Generation.isotopicWithCompactSupport_levels`,
  `isotopicWithCompactSupport_seamLevels`: the levels.
* `BordismPresentation.Generation.image_middleCircle_rightUnit`: the unitor takes the middle
  circle of a whiskered cylinder to a level.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology BordismB BordismB.TwoBordism
open Manifold (halfLineMk halfLineMap halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

/-- The shift of the line by at most `d`, cut off outside `[a - R, a + R]`. -/
private def slide (a d R : ℝ) (t : ℝ) : ℝ :=
  t + d * max 0 (1 - |t - a| / R)

private theorem exists_slide {a d R : ℝ} (hd : |d| < R) :
    ∃ φ : ℝ ≃ₜ ℝ, ∀ t, φ t = slide a d R t := by
  have hR : 0 < R := (abs_nonneg d).trans_lt hd
  have hL : ∀ s t, s ≤ t →
      |max 0 (1 - |t - a| / R) - max 0 (1 - |s - a| / R)| ≤ (t - s) / R := fun s t hst => by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - |t - a| / R - (1 - |s - a| / R) = (|s - a| - |t - a|) / R by ring, abs_div,
      abs_of_pos hR]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hR.le
    rw [show s - a - (t - a) = -(t - s) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 hst)]
  have hm : StrictMono (slide a d R) := fun s t hst => by
    have h := hL s t hst.le
    have h2 : |d * (max 0 (1 - |t - a| / R) - max 0 (1 - |s - a| / R))| < t - s := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg d)).trans_lt ?_
      rw [← mul_div_assoc, div_lt_iff₀ hR, mul_comm (t - s)]
      exact mul_lt_mul_of_pos_right hd (sub_pos.2 hst)
    simp only [slide]
    linarith [(abs_lt.1 h2).1,
      mul_sub d (max 0 (1 - |t - a| / R)) (max 0 (1 - |s - a| / R))]
  have hc : Continuous (slide a d R) := by unfold slide; fun_prop
  have hs : Surjective (slide a d R) := by
    have hfar : ∀ t, R ≤ |t - a| → slide a d R t = t := fun t ht => by
      rw [slide, max_eq_left, mul_zero, add_zero]
      rw [sub_nonpos, le_div_iff₀ hR, one_mul]
      exact ht
    intro y
    rcases le_or_gt R |y - a| with h | h
    · exact ⟨y, hfar y h⟩
    · have h1 : slide a d R (a - R) = a - R := hfar _ (by simp [abs_of_pos hR])
      have h2 : slide a d R (a + R) = a + R := hfar _ (by simp [abs_of_pos hR])
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : a - R ≤ a + R) hc.continuousOn
        (show y ∈ Icc (slide a d R (a - R)) (slide a d R (a + R)) by
          rw [h1, h2]
          exact ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩)
      exact ⟨t, ht⟩
  exact ⟨(StrictMono.orderIsoOfSurjective _ hm hs).toHomeomorph, fun _ => rfl⟩

/-- Two levels of a two-sided collar over a compact space are isotopic with compact support. -/
theorem isotopicWithCompactSupport_levels {X F : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace F] [CompactSpace F] {β : ℝ × F → X} (hβ : IsOpenEmbedding β) (a b : ℝ) :
    Surface.IsotopicWithCompactSupport (β '' {p | p.1 = a}) (β '' {p | p.1 = b}) := by
  refine Surface.IsotopicWithCompactSupport.image_of_isOpenEmbedding hβ ?_
  set R := |b - a| + 1 with hRdef
  have hd : ∀ s : I, |(s : ℝ) * (b - a)| < R := fun s => by
    rw [abs_mul, abs_of_nonneg s.2.1]
    linarith [mul_le_of_le_one_left (abs_nonneg (b - a)) s.2.2]
  choose φ hφ using fun s : I => exists_slide (a := a) (hd s)
  refine ⟨fun s => (φ s).prodCongr (Homeomorph.refl F), ?_, ?_,
    ⟨Icc (a - R) (a + R) ×ˢ univ, isCompact_Icc.prod isCompact_univ, fun s p hp => ?_⟩, ?_⟩
  · have : (fun p : I × ℝ × F => ((φ p.1).prodCongr (Homeomorph.refl F)) p.2) =
        fun p => (slide a ((p.1 : ℝ) * (b - a)) R p.2.1, p.2.2) :=
      funext fun p => Prod.ext (hφ _ _) rfl
    rw [this]
    unfold slide
    fun_prop
  · exact Homeomorph.ext fun p => Prod.ext ((hφ 0 p.1).trans (by simp [slide])) rfl
  · refine Prod.ext ((hφ s p.1).trans ?_) rfl
    have hp' : p.1 ∉ Icc (a - R) (a + R) := fun h => hp ⟨h, mem_univ _⟩
    have : R ≤ |p.1 - a| := by
      by_contra h
      exact hp' ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], by linarith [(abs_lt.1 (not_le.1 h)).2]⟩
    rw [slide, max_eq_left, mul_zero, add_zero]
    rw [sub_nonpos, le_div_iff₀ (by linarith [abs_nonneg (b - a)]), one_mul]
    exact this
  · have h1 : φ 1 a = b := (hφ 1 a).trans (by simp [slide])
    ext ⟨t, y⟩
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t', y'⟩, rfl, e⟩
      exact (congrArg Prod.fst e).symm.trans h1
    · rintro rfl
      exact ⟨(a, y), rfl, Prod.ext h1 rfl⟩

/-- The levels over an open and closed circle of the collar of a seam are isotopic with compact
support. -/
theorem isotopicWithCompactSupport_seamLevels {M N P : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty P.carrier] (f : BordismB M N) (g : BordismB N P) {j : Circle → N.carrier}
    (hj : IsOpenEmbedding j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Surface.IsotopicWithCompactSupport
      (surfaceEquiv (glue f g) '' range fun w => glueL f g (f.outCollar (halfLineMk s, j w)))
      (surfaceEquiv (glue f g) '' range fun w => glueL f g (f.outCollar (halfLineMk t, j w))) := by
  have hX := isGluing_glueL_glueR f g
  let β : ℝ × Circle → (toSurface (glue f g)).carrier :=
    surfaceEquiv (glue f g) ∘ bicollar f g (glueL f g) (glueR f g) ∘ Prod.map id j
  have hβ : IsOpenEmbedding β :=
    (surfaceEquiv (glue f g)).toHomeomorph.isOpenEmbedding.comp
      ((IsOpenEmbedding.of_continuous_injective_isOpenMap
        hX.isLocalDiffeomorph_bicollar.contMDiff.continuous hX.injective_bicollar
        hX.isLocalDiffeomorph_bicollar.isOpenMap).comp (IsOpenEmbedding.id.prodMap hj))
  have hlev : ∀ r : ℝ, 0 ≤ r → β '' {p | p.1 = -r} = surfaceEquiv (glue f g) ''
      range fun w => glueL f g (f.outCollar (halfLineMk r, j w)) := fun r hr => by
    have hr' : ∀ w : Circle, bicollar f g (glueL f g) (glueR f g) (-r, j w) =
        glueL f g (f.outCollar (halfLineMk r, j w)) := fun w =>
      (bicollar_of_nonpos (W₁ := f) (W₂ := g) (j₁ := glueL f g) (j₂ := glueR f g)
        (neg_nonpos.2 hr) (j w)).trans
          (congrArg (fun r' => glueL f g (f.outCollar (halfLineMk r', j w))) (neg_neg r))
    ext v
    constructor
    · rintro ⟨⟨r', w⟩, rfl, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, congrArg (surfaceEquiv (glue f g)) (hr' w).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨(-r, w), rfl, congrArg (surfaceEquiv (glue f g)) (hr' w)⟩
  rw [← hlev s hs, ← hlev t ht]
  exact isotopicWithCompactSupport_levels hβ _ _

/-- The height into which the right unitor squeezes a level of a cylinder is not negative. -/
theorem turnHeight_nonneg {u : ℝ} (hu : u ≤ 1) : 0 ≤ turnHeight u :=
  SmoothReparam.shrink_nonneg one_pos
    (sub_nonneg.2 (Unoriented.BordismB.isCylinderReparam_stdReparam.le_one hu))

/-- The right unitor takes the middle circle of the whiskered cylinder to a circle of the collar
of the seam. -/
theorem image_middleCircle_rightUnit {M P : ClosedOrientedManifold 1}
    (h : BordismB M circle) (l : BordismB circle P) :
    (fun v => glueDiffeo (rightUnitDiffeo h 1 one_pos) (CollarDiffeo.refl l) v) ''
        (glueL _ l '' (glueR h (BordismB.cylinder circle) '' middleCircle)) =
      range fun w : Circle => glueL h l (h.outCollar (halfLineMk (turnHeight (1 / 2)), w)) := by
  have hcyl : ∀ (u : I) (w : Circle), glueDiffeo (rightUnitDiffeo h 1 one_pos) (CollarDiffeo.refl l)
      (glueL _ l (glueR h (BordismB.cylinder circle) ((cylinderDiffeomorph circle).symm (u, w)))) =
        glueL h l (h.outCollar (halfLineMk (turnHeight u), w)) := fun u w => by
    rw [glueDiffeo_glueL, rightUnitDiffeo_glueR, Diffeomorph.apply_symm_apply]
    change glueL h l (h.outCollar
      (halfLineMap (SmoothReparam.shrink 1) (halfLineMk (1 - Unoriented.BordismB.stdReparam u)),
        w)) = _
    rw [halfLineMap, Manifold.halfLineCoord_mk_of_nonneg
      (sub_nonneg.2 (Unoriented.BordismB.isCylinderReparam_stdReparam.le_one u.2.2))]
    rfl
  rw [middleCircle, image_image, image_image, image_image]
  ext v
  constructor
  · rintro ⟨⟨u, w⟩, hu, rfl⟩
    exact ⟨w, ((hcyl u w).trans (by rw [show ((u : ℝ)) = 1 / 2 from hu])).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(⟨1 / 2, by norm_num, by norm_num⟩, w), rfl, hcyl _ w⟩

end BordismPresentation.Generation
