/-
Diffeomorphisms extended by the identity over a gluing, with their supports.
-/
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces

/-!
# Twists extended over gluings

An isomorphism extended by the identity over a gluing is supported in the piece it comes from,
and the inclusions of nested pieces preserve orientation.

## Main results

* `glueDiffeo_refl_extends_right`, `glueDiffeo_refl_extends_left`: supports.
* `preservesAt_glueR_comp`, `preservesAt_glueL_comp`: composed pieces preserve orientation.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Generation

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

section Supports

open scoped Manifold

variable {M N P M' N' : ClosedOrientedManifold 1} {S : BordismB M' N'}

/-- An isomorphism extended over a gluing by the identity of the first piece is supported in the
second. -/
theorem glueDiffeo_refl_extends_right (T : BordismB M N) {T' : BordismB N P}
    {j : S.carrier → T'.carrier} {q : S.carrier → S.carrier} {r : CollarDiffeo T' T'}
    (hr : ∀ w, r (j w) = j (q w)) (hro : ∀ z, z ∉ range j → r z = z) :
    (∀ w, glueDiffeo (CollarDiffeo.refl T) r (glueR T T' (j w)) = glueR T T' (j (q w))) ∧
      ∀ z, z ∉ range (glueR T T' ∘ j) → glueDiffeo (CollarDiffeo.refl T) r z = z := by
  refine ⟨fun w => (glueDiffeo_glueR _ r _).trans (congrArg _ (hr w)), fun z hz => ?_⟩
  rcases glue_cases T T' z with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact glueDiffeo_glueL _ r w
  · exact (glueDiffeo_glueR _ r w).trans
      (congrArg _ (hro w fun ⟨v, hv⟩ => hz ⟨v, congrArg _ hv⟩))

/-- An isomorphism extended over a gluing by the identity of the second piece is supported in the
first. -/
theorem glueDiffeo_refl_extends_left {T : BordismB M N} (T' : BordismB N P)
    {j : S.carrier → T.carrier} {q : S.carrier → S.carrier} {r : CollarDiffeo T T}
    (hr : ∀ w, r (j w) = j (q w)) (hro : ∀ z, z ∉ range j → r z = z) :
    (∀ w, glueDiffeo r (CollarDiffeo.refl T') (glueL T T' (j w)) = glueL T T' (j (q w))) ∧
      ∀ z, z ∉ range (glueL T T' ∘ j) → glueDiffeo r (CollarDiffeo.refl T') z = z := by
  refine ⟨fun w => (glueDiffeo_glueL r _ _).trans (congrArg _ (hr w)), fun z hz => ?_⟩
  rcases glue_cases T T' z with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (glueDiffeo_glueL r _ w).trans
      (congrArg _ (hro w fun ⟨v, hv⟩ => hz ⟨v, congrArg _ hv⟩))
  · exact glueDiffeo_glueR r _ w

/-- A piece followed by the inclusion of a second piece preserves orientation inside. -/
theorem preservesAt_glueR_comp (T : BordismB M N) {T' : BordismB N P}
    {j : S.carrier → T'.carrier} (hj : IsInteriorPiece S T' j)
    (hjo : ∀ w, (𝓡∂ 2).IsInteriorPoint w → S.orientation.PreservesAt T'.orientation j w)
    (w : S.carrier) (hw : (𝓡∂ 2).IsInteriorPoint w) :
    S.orientation.PreservesAt (BordismB.glue T T').orientation (glueR T T' ∘ j) w := by
  refine Manifold.Orientation.PreservesAt.comp (preservesAt_glueInr T T' (j w) ?_) (hjo w hw)
    (((isInteriorPiece_glueR T T').isLocalDiffeomorphAt _ (hj.isInteriorPoint hw)).mdifferentiableAt
      (by simp)) ((hj.isLocalDiffeomorphAt w hw).mdifferentiableAt (by simp))
  rw [Manifold.mem_image_halfLine_zero_iff]
  rintro ⟨y, hy⟩
  exact ((isInteriorPoint_iff_notMem T' _).1 (hj.isInteriorPoint hw)).1 y hy

/-- A piece followed by the inclusion of a first piece preserves orientation inside. -/
theorem preservesAt_glueL_comp {T : BordismB M N} (T' : BordismB N P)
    {j : S.carrier → T.carrier} (hj : IsInteriorPiece S T j)
    (hjo : ∀ w, (𝓡∂ 2).IsInteriorPoint w → S.orientation.PreservesAt T.orientation j w)
    (w : S.carrier) (hw : (𝓡∂ 2).IsInteriorPoint w) :
    S.orientation.PreservesAt (BordismB.glue T T').orientation (glueL T T' ∘ j) w := by
  refine Manifold.Orientation.PreservesAt.comp (preservesAt_glueInl T T' (j w) ?_) (hjo w hw)
    (((isInteriorPiece_glueL T T').isLocalDiffeomorphAt _ (hj.isInteriorPoint hw)).mdifferentiableAt
      (by simp)) ((hj.isLocalDiffeomorphAt w hw).mdifferentiableAt (by simp))
  rw [Manifold.mem_image_halfLine_zero_iff]
  rintro ⟨y, hy⟩
  exact ((isInteriorPoint_iff_notMem T _).1 (hj.isInteriorPoint hw)).2 y hy

end Supports

end BordismPresentation.Generation
