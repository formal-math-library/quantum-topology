/-
The level of the second leg in a handle.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisCurves

/-!
# The other tube of a handle

A level of the collar of the second leg in the reversed pants is, like the meridian, a curve of the
handle which crosses the longitude once; it is apart from the meridian.

## Main definitions

* `BordismPresentation.Separating.rightLevel W t`: the curve.

## Main results

* `BordismPresentation.Separating.crossOnce_rightLevel`: it crosses the longitude once.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Separating

open BordismB BordismPresentation.Generation

variable (W : BordismB (circle.sum circle) circle)

/-- The level `t` of the second leg in the reversed pants of a handle. -/
def rightLevel (t : ℝ) : Set (glue W.reverse W).carrier :=
  range fun z : Circle => glueL W.reverse W (W.inCollar (halfLineMk t, Sum.inr z))

variable {W} {ι : W.carrier → ℂ} {t : ℝ}

/-- The half of the level in the reversed pants. -/
theorem preimage_glueL_rightLevel :
    glueL W.reverse W ⁻¹' rightLevel W t =
      range fun z : Circle => W.inCollar (halfLineMk t, Sum.inr z) := by
  ext p
  exact ⟨fun ⟨z, hz⟩ => ⟨z, (isGluing_glueL_glueR W.reverse W).injective_left hz⟩,
    fun ⟨z, hz⟩ => ⟨z, congrArg (glueL W.reverse W) hz⟩⟩

/-- A point of a collar at a positive level is inside the handle. -/
theorem isInteriorPoint_glueL_inCollar (y : (circle.sum circle).carrier) :
    (𝓡∂ 2).IsInteriorPoint (glueL W.reverse W (W.inCollar (halfLineMk t, y))) :=
  isInteriorPoint_glueL _ _ fun _ e => Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, e.symm⟩

/-- The level lies inside the handle. -/
theorem isInteriorPoint_rightLevel : ∀ w ∈ rightLevel W t, (𝓡∂ 2).IsInteriorPoint w := by
  rintro _ ⟨z, rfl⟩
  exact isInteriorPoint_glueL_inCollar _

/-- The level and the meridian are disjoint. -/
theorem disjoint_handleMeridian_rightLevel :
    Disjoint (handleMeridian W t) (rightLevel W t) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨z', e⟩
  exact Sum.inr_ne_inl (congrArg Prod.snd
    (W.injective_inCollar ((isGluing_glueL_glueR W.reverse W).injective_left e)))

/-- **The level crosses the longitude once.** -/
theorem crossOnce_rightLevel (hW : IsStandardPants W ι) (ht : 0 < t) :
    CrossOnce (rightLevel W t) (handleLongitude W ι) := by
  set z₀ : Circle := -1
  have hz₀ : (z₀ : ℂ) = -1 := by simp [z₀]
  have hmem : ∀ (s : ℝ) (x : ℝ),
      W.inCollar (halfLineMk s, Sum.inr (z₀ * circleArc x)) ∈ legArc ι ↔ x = 0 := fun s x => by
    rw [inr_mem_legArc_iff hW, ← hz₀, ← circleArc_eq_one (s := x), ← mul_eq_left (a := z₀)]
    exact ⟨fun h => Circle.ext h, congrArg _⟩
  have hpos : ∀ s : ℝ, 0 ≤ t * Real.exp s := fun s => (mul_pos ht (Real.exp_pos s)).le
  let φ : ℝ × ℝ → W.carrier := fun p =>
    W.inCollar (halfLineMk (t * Real.exp p.2), Sum.inr (z₀ * circleArc p.1))
  have hφ : IsOpenEmbedding φ :=
    W.isOpenEmbedding_inCollar.comp (((isOpenEmbedding_halfLineMk_exp ht).prodMap
      (IsOpenEmbedding.inr.comp
        ((Homeomorph.mulLeft z₀).isOpenEmbedding.comp isOpenEmbedding_circleArc))).comp
        (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding)
  have hcross : CrossOnce (range fun z : Circle => W.inCollar (halfLineMk t, Sum.inr z))
      (legArc ι) := by
    refine ⟨φ, hφ, subset_antisymm ?_ ?_, ?_, ?_⟩
    · rintro _ ⟨⟨z, rfl⟩, hz⟩
      have h := (inr_mem_legArc_iff hW t z).1 hz
      simp [φ, circleArc_zero, Circle.ext (h.trans hz₀.symm)]
    · rintro _ rfl
      exact ⟨⟨z₀, by simp [φ, circleArc_zero]⟩, (hmem _ _).2 rfl⟩
    · ext p
      constructor
      · rintro ⟨z, e⟩
        have h := congrArg (fun q => halfLineCoord q.1) (W.injective_inCollar e)
        simpa [ht.le, ht.ne', hpos] using h.symm
      · intro h
        exact ⟨z₀ * circleArc p.1, by simp [φ, show p.2 = 0 from h]⟩
    · ext p
      exact hmem _ _
  refine (isInteriorPiece_glueL W.reverse W).crossOnce hcross (fun w hw => ?_)
    preimage_glueL_rightLevel preimage_glueL_handleLongitude ?_
  · obtain ⟨z, rfl⟩ := hw.1
    refine (isInteriorPoint_iff_notMem W.reverse _).2
      ⟨fun y e => Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, e.symm⟩, fun y e => ?_⟩
    have h := congrArg (fun q => halfLineCoord q.1) (W.injective_inCollar e)
    simp [ht.le, ht.ne'] at h
  · rintro w ⟨⟨z, rfl⟩, -⟩
    exact mem_range_self _

/-- The level is a simple closed curve. -/
theorem isSimpleClosedCurve_rightLevel : IsSimpleClosedCurve (rightLevel W t) := by
  refine ⟨_, (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, rfl⟩
  · exact (isGluing_glueL_glueR _ _).continuous_left.comp
      (W.isOpenEmbedding_inCollar.continuous.comp (continuous_const.prodMk continuous_inr))
  · intro w w' e
    exact Sum.inr_injective (congrArg Prod.snd
      (W.injective_inCollar ((isGluing_glueL_glueR W.reverse W).injective_left e)))

end BordismPresentation.Separating
