/-
The right unit isomorphism of the gluing of bordisms and the class of its mapping cylinder.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoClassAssoc
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderHUnit
import Canon.Lemmas.Bordism.Unoriented.CollarLineSlide

/-!
# The right unitor of the gluing of bordisms

The gluing of a bordism `W` from `M` to `N` and the cylinder over `N` is isomorphic to `W`:
squeeze `W` into itself along its outgoing collar, cut down to a width `δ`, and put the cylinder
into the room so made.  The class of the mapping cylinder of this isomorphism does not depend on
the width, and it is natural for the horizontal composition with the class of the cylinder over
the cylinder.

## Main definitions

* `Unoriented.BordismB.rightUnitDiffeo W δ hδ`: the isomorphism of bordisms from
  `glue W (cylinder N)` onto `W`, for the width `δ`.

## Main results

* `Unoriented.BordismB.TwoBordism.Class.ofDiffeo_rightUnitDiffeo`: independence of the width.
* `Unoriented.BordismB.TwoBordism.Class.hcomp_id_vcomp_rightUnitDiffeo`: naturality.
* `Unoriented.BordismB.exists_rightUnitDiffeo_form`: the isomorphism moves every line of the
  outgoing collar within itself, fixes the points of `W` beyond the width `δ` of the collar, and
  carries the segments of the cylinder into the lines of the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderChartDown IsCylinderReparam)

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The gluing of a bordism and the cylinder over its outgoing end is isomorphic to the bordism,
by the squeeze along the outgoing collar cut down to the width `δ`. -/
theorem exists_rightUnitDiffeo (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : CollarDiffeo (glue W (cylinder N)) W,
      (∀ w, r (glueL W (cylinder N) w) = collarTwist (shrunkCollar W.outCollar δ) stdShift w) ∧
      ∀ c, r (glueR W (cylinder N) c) = shrunkCollar W.outCollar δ
        (cylinderChartDown stdReparam N.carrier (cylinderDiffeomorph N c)) := by
  obtain ⟨r, h₁, h₂⟩ := (isGluing_glueL_glueR W (cylinder N)).exists_collarDiffeo
    (isGluing_squeezeOut W hδ stdShift strictMono_stdShift stdShift_of_le stdShift_of_le'
      isCylinderReparam_stdReparam) (CollarDiffeo.refl W) (CollarDiffeo.refl (cylinder N))
  exact ⟨r, h₁, h₂⟩

/-- The isomorphism of bordisms from the gluing of `W` and the cylinder over its outgoing end
onto `W`, by the squeeze along the outgoing collar cut down to the width `δ`. -/
def rightUnitDiffeo (W : BordismB M N) (δ : ℝ) (hδ : 0 < δ) :
    CollarDiffeo (glue W (cylinder N)) W :=
  Classical.choose (exists_rightUnitDiffeo W hδ)

@[simp]
theorem rightUnitDiffeo_glueL (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) (w : W.carrier) :
    rightUnitDiffeo W δ hδ (glueL W (cylinder N) w) =
      collarTwist (shrunkCollar W.outCollar δ) stdShift w :=
  (Classical.choose_spec (exists_rightUnitDiffeo W hδ)).1 w

@[simp]
theorem rightUnitDiffeo_glueR (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ)
    (c : (cylinder N).carrier) :
    rightUnitDiffeo W δ hδ (glueR W (cylinder N) c) = shrunkCollar W.outCollar δ
      (cylinderChartDown stdReparam N.carrier (cylinderDiffeomorph N c)) :=
  (Classical.choose_spec (exists_rightUnitDiffeo W hδ)).2 c

/-- The right unit isomorphism moves every line of the outgoing collar of `W` within itself,
fixes the points of `W` off the part of the collar below the height `δ`, and carries the segment
of the cylinder over a point into the line of the collar over this point. -/
theorem exists_rightUnitDiffeo_form (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
      (β : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1),
      (∀ c, rightUnitDiffeo W δ hδ (glueR W (cylinder N) c) =
        W.outCollar (β (cylinderDiffeomorph N c).1, (cylinderDiffeomorph N c).2)) ∧
      (∀ t y, rightUnitDiffeo W δ hδ (glueL W (cylinder N) (W.outCollar (t, y))) =
        W.outCollar (σ t, y)) ∧
      ∀ w, w ∉ W.outCollar '' {q | q.1.1 0 < δ} →
        rightUnitDiffeo W δ hδ (glueL W (cylinder N) w) = w := by
  choose σ hσ using
    exists_collarTwist_shrunkCollar_eq (f := W.outCollar) (δ := δ) W.injective_outCollar hδ stdShift
  refine ⟨σ, fun u => halfLineMap (SmoothReparam.shrink δ) (halfLineMk (1 - stdReparam u)),
    fun c => rightUnitDiffeo_glueR W hδ c, fun t y => ?_, fun w hw => ?_⟩
  · rw [rightUnitDiffeo_glueL, hσ]
  · rw [rightUnitDiffeo_glueL]
    exact collarTwist_of_notMem_range
      (fun ⟨p, hp⟩ => hw (hp ▸ shrunkCollar_mem_image W.outCollar hδ p)) _

namespace TwoBordism

namespace Class

/-- The class of the mapping cylinder of the right unit isomorphism does not depend on the
width. -/
theorem ofDiffeo_rightUnitDiffeo (W : BordismB M N) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ofDiffeo (rightUnitDiffeo W δ hδ) = ofDiffeo (rightUnitDiffeo W δ' hδ') := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_rightUnitDiffeo_form W hδ
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ := exists_rightUnitDiffeo_form W hδ'
  exact ofDiffeo_eq_of_squeezeOut (isGluing_glueL_glueR W (BordismB.cylinder N)).range_union
    (cylinderDiffeomorph N).surjective _ _ h₁' h₂' h₃' h₁ h₂ h₃

/-- **Naturality of the right unitor.**  The class of the mapping cylinder of the right unit
isomorphism intertwines the horizontal composite of a class with the class of the cylinder over
the cylinder, and the class. -/
theorem hcomp_id_vcomp_rightUnitDiffeo {S T : BordismB M N} (f : Class S T) {δ : ℝ}
    (hδ : 0 < δ) :
    vcomp (hcomp (isGluing_glueL_glueR S (BordismB.cylinder N))
        (isGluing_glueL_glueR T (BordismB.cylinder N)) f (Class.id (BordismB.cylinder N)))
        (ofDiffeo (rightUnitDiffeo T δ hδ)) =
      vcomp (ofDiffeo (rightUnitDiffeo S δ hδ)) f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨δ₀, hδ₀, h⟩ := W.exists_isHGluing_cylinder_right
  have hA := isGluing_squeezeOut S hδ₀ stdShift strictMono_stdShift stdShift_of_le stdShift_of_le'
    isCylinderReparam_stdReparam
  have hB := isGluing_squeezeOut T hδ₀ stdShift strictMono_stdShift stdShift_of_le stdShift_of_le'
    isCylinderReparam_stdReparam
  have e : Class.mk W = hcomp hA hB (Class.mk W) (Class.id (BordismB.cylinder N)) :=
    IsHComp.eq_hcomp ⟨W, _, W, _, _, rfl, rfl, rfl, h δ₀ hδ₀ le_rfl stdShift strictMono_stdShift
      stdShift_of_le (1 + 2) stdShift_of_le' stdReparam isCylinderReparam_stdReparam⟩ hA hB
  rw [ofDiffeo_rightUnitDiffeo T hδ hδ₀, ofDiffeo_rightUnitDiffeo S hδ hδ₀]
  have key := hcomp_comm_ofDiffeo (isGluing_glueL_glueR S (BordismB.cylinder N))
    (isGluing_glueL_glueR T (BordismB.cylinder N)) hA hB (rightUnitDiffeo S δ₀ hδ₀)
    (rightUnitDiffeo_glueL S hδ₀) (rightUnitDiffeo_glueR S hδ₀) (rightUnitDiffeo T δ₀ hδ₀)
    (rightUnitDiffeo_glueL T hδ₀) (rightUnitDiffeo_glueR T hδ₀) (Class.mk W)
    (Class.id (BordismB.cylinder N))
  rwa [← e] at key

end Class

end TwoBordism

end BordismB

end

end Unoriented
