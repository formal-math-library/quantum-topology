/-
The belt of the handle which adds a genus.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Genus
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisCurves

/-!
# The belt of a new handle

The solid cylinder of `ε†` has as middle circle of its side the two copies of the middle segment
of the band between the legs: the longitude of the new handle.

## Main results

* `BordismPresentation.Generation.hasMarkedCell_epsilonDagger`: the whiskered cell of `ε†` with
  its middle circle.
* `BordismPresentation.Generation.hasBelt_epsilonDagger`: read through isomorphisms of source and
  target it is a handle of index one whose belt is the image of the longitude.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

/-- The arc between the legs is the middle segment of the band. -/
theorem legArc_eq_range {X : Type*} {ι : X → ℂ} (hι : Injective ι) {γ : I → X}
    (hγ : ∀ w, ι (γ w) = (((2 * (w : ℝ) - 1) / 6 : ℝ) : ℂ)) : legArc ι = range γ := by
  ext p
  constructor
  · rintro ⟨him, hre⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 hre
    refine ⟨⟨(6 * (ι p).re + 1) / 2, by linarith, by linarith⟩, hι ?_⟩
    rw [hγ]
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re]
      ring
    · rw [Complex.ofReal_im, him]
  · rintro ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hγ, Complex.ofReal_im]
    · rw [hγ, Complex.ofReal_re, abs_le]
      constructor <;> linarith [w.2.1, w.2.2]

/-- A point of the unit circle of the plane lies on one of the two arcs over its abscissa. -/
private theorem exists_arc {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ = 1) : ∃ w : I,
    z = !₂[2 * (w : ℝ) - 1, -√(1 - (2 * (w : ℝ) - 1) ^ 2)] ∨
      z = !₂[2 * (w : ℝ) - 1, √(1 - (2 * (w : ℝ) - 1) ^ 2)] := by
  have h : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    exact this.symm
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
    (show z 0 * z 0 ≤ 1 by nlinarith [sq_nonneg (z 1)]))
  refine ⟨⟨(z 0 + 1) / 2, by linarith, by linarith⟩, ?_⟩
  have h0 : 2 * ((z 0 + 1) / 2) - 1 = z 0 := by ring
  simp only [h0, show 1 - z 0 ^ 2 = z 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total (z 1) 0 with hs | hs
  · refine .inl (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [abs_of_nonpos hs]
  · refine .inr (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [abs_of_nonneg hs]

variable {J : Model.BuildInput} {ι : J.mul.carrier → ℂ} {M P : ClosedOrientedManifold 1}

/-- **`ε†`, whiskered by any bordism before and after, is a slab with a solid cylinder whose
middle circle is the longitude of the new handle.** -/
theorem hasMarkedCell_epsilonDagger (hJ : J.IsCircleInput)
    (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
    (h : BordismB M circle) (l : BordismB circle P) :
    ∃ d : Bool → EuclideanSpace ℝ (Fin 2) → (glue (glue h (BordismB.cylinder circle)) l).carrier,
      HasMarkedCell (Class.hglue (Class.hglue (Class.id h) (classTimeReverse J.epsilon))
          (Class.id l)) handleEnds (footMap d) beltSet
          (glueL _ l '' (glueR h _ '' handleLongitude J.mul ι)) ∧
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i)) ∧ Injective (uncurry d) ∧
        ∀ i, ∃ v, d i 0 = glueL _ l (glueR h (BordismB.cylinder circle) v) := by
  obtain ⟨V, q, hV, hq⟩ := hJ.epsilon
  obtain ⟨coll, band, f, c, b, hc, hb, -, -, hmid, -, hrim⟩ := exists_genusCell hι hq
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hleg : legArc ι = range fun w => band (m, w) :=
    legArc_eq_range hι.1.1 fun w => hmid m w rfl
  have h0 : HasMarkedCell (classTimeReverse J.epsilon) handleEnds (footMap genusFoot) beltSet
      (handleLongitude J.mul ι) := by
    refine ⟨timeReverse V, c, b, (classTimeReverse_mk V).symm.trans (congrArg classTimeReverse hV),
      hc, hb, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
      obtain rfl : u = m := Subtype.ext hu
      obtain ⟨w, hw⟩ := exists_arc hz
      have hmem : band (m, w) ∈ legArc ι := hleg ▸ ⟨w, rfl⟩
      rcases hw with hw | hw
      · exact ⟨_, .inl ⟨_, hmem, rfl⟩, ((hrim m w z).1 hw).symm⟩
      · exact ⟨_, .inr ⟨_, hmem, rfl⟩, ((hrim m w z).2 hw).symm⟩
    · rintro _ ⟨_, ⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩, rfl⟩ <;> obtain ⟨w, rfl⟩ := hleg.le hp
      all_goals
        have hn : ∀ s : ℝ, s ^ 2 = 1 - (2 * (w : ℝ) - 1) ^ 2 →
            ‖(!₂[2 * (w : ℝ) - 1, s] : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun s hs => by
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
          simp [Fin.sum_univ_two, hs]
        have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (2 * (w : ℝ) - 1) ^ 2 by
          nlinarith [w.2.1, w.2.2])
      · have hz := hn (-√(1 - (2 * (w : ℝ) - 1) ^ 2)) (by rw [neg_sq, h2])
        exact ⟨(m, ⟨_, mem_closedBall_zero_iff.2 hz.le⟩), ⟨rfl, hz⟩, (hrim m w _).1 rfl⟩
      · have hz := hn √(1 - (2 * (w : ℝ) - 1) ^ 2) h2
        exact ⟨(m, ⟨_, mem_closedBall_zero_iff.2 hz.le⟩), ⟨rfl, hz⟩, (hrim m w _).2 rfl⟩
  obtain ⟨hd, hdi⟩ := genusFoot_whiskered h l
  exact ⟨fun i z => glueL _ l (glueR h _ (genusFoot i z)),
    (h0.hglue_id_left h).hglue_id_right l, hd, hdi, fun i => ⟨_, rfl⟩⟩

/-- **The belt of `ε†`**: whiskered between two surfaces and read through isomorphisms of source
and target, it is a handle of index one whose belt is the image of the longitude of the new
handle. -/
theorem hasBelt_epsilonDagger [IsEmpty M.carrier] [IsEmpty P.carrier] (hJ : J.IsCircleInput)
    (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
    (h : BordismB M circle) (l : BordismB circle P) {R T : BordismB M P}
    (p : CollarDiffeo R (glue (glue h (BordismB.cylinder circle)) l))
    (q : CollarDiffeo (glue (glue h (glue (BordismB.reverse J.mul) J.mul)) l) T)
    {W : BordismB (toSurface R) (toSurface T)}
    (hW : toClass (Hom.mk W) = Class.vcomp (Class.ofDiffeo p)
      (Class.vcomp (Class.hglue (Class.hglue (Class.id h) (classTimeReverse J.epsilon))
        (Class.id l)) (Class.ofDiffeo q))) :
    Handle.HasBelt W (surfaceEquiv T '' ((fun v => q v) ''
      (glueL _ l '' (glueR h _ '' handleLongitude J.mul ι)))) := by
  obtain ⟨d, hd, hdl, hdi, -⟩ := hasMarkedCell_epsilonDagger hJ hι h l
  exact hasBelt_of_hasMarkedCell_conj hd hdl hdi p q hW

end BordismPresentation.Generation
