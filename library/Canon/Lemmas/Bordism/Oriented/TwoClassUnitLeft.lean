/-
The left unit isomorphism of the gluing of oriented bordisms and the class of its mapping
cylinder.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Bordism.Oriented.TwoClassSlide
import Canon.Lemmas.Bordism.TwoCylinderHUnit

/-!
# The left unitor of the gluing of oriented bordisms

The gluing of the cylinder over `M` and an oriented bordism `W` from `M` to `N` is isomorphic to
`W`: squeeze `W` into itself along its incoming collar, cut down to a width `δ`, and put the
cylinder into the room so made.  The class of the mapping cylinder of this isomorphism does not
depend on the width, and it is natural for the horizontal composition with the class of the
cylinder over the cylinder.

The shift of the line and the reparametrisation of the segment by which the squeeze is made are
those of the unoriented case, `Unoriented.BordismB.stdShift` and `Unoriented.BordismB.stdReparam`.

## Main definitions

* `BordismB.leftUnitDiffeo W δ hδ`: the isomorphism of oriented bordisms from
  `glue (cylinder M) W` onto `W`, for the width `δ`.

## Main results

* `BordismB.TwoBordism.Class.ofDiffeo_leftUnitDiffeo`: independence of the width.
* `BordismB.TwoBordism.Class.hcomp_id_vcomp_leftUnitDiffeo`: naturality.
* `BordismB.exists_leftUnitDiffeo_form`: the isomorphism moves every line of the incoming collar
  within itself, fixes the points of `W` beyond the width `δ` of the collar, and carries the
  segments of the cylinder into the lines of the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open Unoriented.BordismB (stdShift stdReparam strictMono_stdShift stdShift_of_le stdShift_of_le'
  isCylinderReparam_stdReparam)

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The gluing of the cylinder over the incoming end of an oriented bordism and the bordism is
isomorphic to the bordism, by the squeeze along the incoming collar cut down to the width
`δ`. -/
theorem exists_leftUnitDiffeo (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : CollarDiffeo (glue (cylinder M) W) W,
      (∀ c, l (glueL (cylinder M) W c) = shrunkCollar W.inCollar δ
        (cylinderChartUp stdReparam M.carrier (cylinderDiffeomorph M c))) ∧
      ∀ w, l (glueR (cylinder M) W w) = collarTwist (shrunkCollar W.inCollar δ) stdShift w := by
  obtain ⟨l, h₁, h₂⟩ := (isGluing_glueL_glueR (cylinder M) W).exists_collarDiffeo
    (isGluing_squeezeIn W hδ stdShift strictMono_stdShift stdShift_of_le stdShift_of_le'
      isCylinderReparam_stdReparam) (CollarDiffeo.refl (cylinder M)) (CollarDiffeo.refl W)
  exact ⟨l, h₁, h₂⟩

/-- The isomorphism of oriented bordisms from the gluing of the cylinder over the incoming end
of `W` and `W` onto `W`, by the squeeze along the incoming collar cut down to the width `δ`. -/
def leftUnitDiffeo (W : BordismB M N) (δ : ℝ) (hδ : 0 < δ) :
    CollarDiffeo (glue (cylinder M) W) W :=
  Classical.choose (exists_leftUnitDiffeo W hδ)

/-- The left unit isomorphism carries the points of the cylinder into the incoming collar of
`W` cut down to the width `δ`, by the chart of the cylinder. -/
@[simp]
theorem leftUnitDiffeo_glueL (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ)
    (c : (cylinder M).carrier) :
    leftUnitDiffeo W δ hδ (glueL (cylinder M) W c) = shrunkCollar W.inCollar δ
      (cylinderChartUp stdReparam M.carrier (cylinderDiffeomorph M c)) :=
  (Classical.choose_spec (exists_leftUnitDiffeo W hδ)).1 c

/-- On the points of `W` the left unit isomorphism is the squeeze of `W` along its incoming
collar cut down to the width `δ`. -/
@[simp]
theorem leftUnitDiffeo_glueR (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) (w : W.carrier) :
    leftUnitDiffeo W δ hδ (glueR (cylinder M) W w) =
      collarTwist (shrunkCollar W.inCollar δ) stdShift w :=
  (Classical.choose_spec (exists_leftUnitDiffeo W hδ)).2 w

/-- The left unit isomorphism moves every line of the incoming collar of `W` within itself,
fixes the points of `W` off the part of the collar below the height `δ`, and carries the segment
of the cylinder over a point into the line of the collar over this point. -/
theorem exists_leftUnitDiffeo_form (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
      (β : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1),
      (∀ c, leftUnitDiffeo W δ hδ (glueL (cylinder M) W c) =
        W.inCollar (β (cylinderDiffeomorph M c).1, (cylinderDiffeomorph M c).2)) ∧
      (∀ t x, leftUnitDiffeo W δ hδ (glueR (cylinder M) W (W.inCollar (t, x))) =
        W.inCollar (σ t, x)) ∧
      ∀ w, w ∉ W.inCollar '' {q | q.1.1 0 < δ} →
        leftUnitDiffeo W δ hδ (glueR (cylinder M) W w) = w := by
  choose σ hσ using
    exists_collarTwist_shrunkCollar_eq (f := W.inCollar) (δ := δ) W.injective_inCollar hδ stdShift
  refine ⟨σ, fun u => halfLineMap (SmoothReparam.shrink δ) (halfLineMk (stdReparam u)),
    fun c => leftUnitDiffeo_glueL W hδ c, fun t x => ?_, fun w hw => ?_⟩
  · rw [leftUnitDiffeo_glueR, hσ]
  · rw [leftUnitDiffeo_glueR]
    exact collarTwist_of_notMem_range
      (fun ⟨q, hq⟩ => hw (hq ▸ shrunkCollar_mem_image W.inCollar hδ q)) _

namespace TwoBordism

namespace Class

/-- The class of the mapping cylinder of the left unit isomorphism does not depend on the
width. -/
theorem ofDiffeo_leftUnitDiffeo (W : BordismB M N) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ofDiffeo (leftUnitDiffeo W δ hδ) = ofDiffeo (leftUnitDiffeo W δ' hδ') := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_leftUnitDiffeo_form W hδ
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ := exists_leftUnitDiffeo_form W hδ'
  exact ofDiffeo_eq_of_squeezeIn (isGluing_glueL_glueR (BordismB.cylinder M) W).range_union
    (cylinderDiffeomorph M).surjective _ _ h₁' h₂' h₃' h₁ h₂ h₃

/-- **Naturality of the left unitor.**  The class of the mapping cylinder of the left unit
isomorphism intertwines the horizontal composite of the class of the cylinder over the cylinder
with a class, and the class. -/
theorem hcomp_id_vcomp_leftUnitDiffeo {S T : BordismB M N} (f : Class S T) {δ : ℝ}
    (hδ : 0 < δ) :
    vcomp (hcomp (isGluing_glueL_glueR (BordismB.cylinder M) S)
        (isGluing_glueL_glueR (BordismB.cylinder M) T) (Class.id (BordismB.cylinder M)) f)
        (ofDiffeo (leftUnitDiffeo T δ hδ)) =
      vcomp (ofDiffeo (leftUnitDiffeo S δ hδ)) f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨d, hd, H⟩ := W.exists_isHorizontalGluing_cylinder_left
  have hS := isGluing_squeezeIn S hd stdShift strictMono_stdShift stdShift_of_le stdShift_of_le'
    isCylinderReparam_stdReparam
  have hT := isGluing_squeezeIn T hd stdShift strictMono_stdShift stdShift_of_le stdShift_of_le'
    isCylinderReparam_stdReparam
  have e : Class.mk W = hcomp hS hT (Class.id (BordismB.cylinder M)) (Class.mk W) :=
    IsHComp.eq_hcomp ⟨_, _, _, _, _, rfl, rfl, rfl, H d hd le_rfl stdShift strictMono_stdShift
      stdShift_of_le (1 + 2) stdShift_of_le' stdReparam isCylinderReparam_stdReparam⟩ hS hT
  rw [ofDiffeo_leftUnitDiffeo T hδ hd, ofDiffeo_leftUnitDiffeo S hδ hd,
    hcomp_comm_ofDiffeo (isGluing_glueL_glueR (BordismB.cylinder M) S)
      (isGluing_glueL_glueR (BordismB.cylinder M) T) hS hT (leftUnitDiffeo S d hd)
      (leftUnitDiffeo_glueL S hd) (leftUnitDiffeo_glueR S hd) (leftUnitDiffeo T d hd)
      (leftUnitDiffeo_glueL T hd) (leftUnitDiffeo_glueR T hd) (Class.id (BordismB.cylinder M))
      (Class.mk W), ← e]

end Class

end TwoBordism

end BordismB
