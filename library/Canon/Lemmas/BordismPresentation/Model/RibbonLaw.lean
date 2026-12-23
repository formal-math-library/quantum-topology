/-
The Ribbon relation holds for the circle in the oriented bordism bicategory.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bordism.AnnulusCylinder
import Canon.Lemmas.BordismPresentation.Model.RibbonAnnulus
import Canon.Lemmas.BordismPresentation.Model.RibbonBent

/-!
# The Ribbon relation of the circle

A pair of pants followed by a cap is a bent cylinder, on which the positive Dehn twists of the
two ends are isotopic.  So the twist on the first leg and the twist on the second leg give the
same 2-cell.

## Main results

* `BordismPresentation.Model.Ribbon.ofDiffeo_twist_left_eq_right`: the equality for every
  surface from two circles to the empty manifold which is an annulus.
* `BordismPresentation.Model.Ribbon.ribbonLaw_circle`: the relation for standard models.
-/

open CategoryTheory Bicategory BordismB Oriented Oriented.CobBicat
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Model.Ribbon

open TwoBordism (Class)

/-- The space of the bent cylinder is the annulus. -/
def homeomorphBentCircle : bentCircle.carrier ≃ₜ Circle × unitInterval :=
  homeomorphCylinderCircle

/-- On an annulus with two incoming circles a positive Dehn twist glued to the first end and the
same twist glued to the second end have the same class. -/
theorem ofDiffeo_twist_left_eq_right
    {g : BordismB (circle.sum circle) (ClosedOrientedManifold.empty 1)}
    (hg : g.carrier ≃ₜ Circle × unitInterval) {θ : Class (cylinder circle) (cylinder circle)}
    (hθ : θ.IsDehnTwist) :
    Class.hglue (Class.sum θ (Class.id (cylinder circle))) (Class.id g) =
      Class.hglue (Class.sum (Class.id (cylinder circle)) θ) (Class.id g) := by
  obtain ⟨D, hD, hbent⟩ := exists_twist_bentCircle
  obtain ⟨ψ, hψ, hin, hout⟩ := equiv_of_homeomorph_annulus g bentCircle hg homeomorphBentCircle
  let Φ : CollarDiffeo g bentCircle := ⟨ψ, hψ, hin, hout⟩
  let C := (cylinder circle).sum (cylinder circle)
  let G := glueDiffeo (CollarDiffeo.refl C) Φ
  have hmove : ∀ a : CollarDiffeo C C, Class.hglue (Class.ofDiffeo a) (Class.id g) =
      Class.vcomp (Class.vcomp (Class.ofDiffeo G)
        (Class.ofDiffeo (glueDiffeo a (CollarDiffeo.refl bentCircle)))) (Class.ofDiffeo G.symm) :=
    fun a => by
    rw [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
    refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => G.toDiffeomorph.injective ?_)
    refine Eq.trans ?_ (G.apply_symm_apply _).symm
    rcases glue_cases C g x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      simp [G, CollarDiffeo.trans_apply, glueDiffeo_glueL, glueDiffeo_glueR]
  rw [hθ.unique hD, ← Class.ofDiffeo_refl (cylinder circle), Class.sum_ofDiffeo,
    Class.sum_ofDiffeo, hmove, hmove, hbent]

/-- **The Ribbon relation of the circle**: after a pair of pants and a cap with standard models,
the twist on the first circle and the twist on the second circle are equal. -/
theorem ribbonLaw_circle
    {m : CobBicat.sum (CobBicat.of circle) (CobBicat.of circle) ⟶ CobBicat.of circle}
    {ι : BordismB.carrier m → ℂ} (hm : IsStandardPants m ι)
    {e : CobBicat.of circle ⟶ CobBicat.of (ClosedOrientedManifold.empty 1)}
    {κ : BordismB.carrier e → ℂ} (he : IsStandardDisc (BordismB.reverse e) κ)
    {θ : 𝟙 (CobBicat.of circle) ⟶ 𝟙 (CobBicat.of circle)} (hθ : θ.IsDehnTwist) :
    tensorMap₂ (BordismBicat 1).monoidal.tensor θ (𝟙 (𝟙 (CobBicat.of circle))) ▷ (m ≫ e) =
      tensorMap₂ (BordismBicat 1).monoidal.tensor (𝟙 (𝟙 (CobBicat.of circle))) θ ▷ (m ≫ e) := by
  obtain ⟨hg⟩ := nonempty_homeomorph_glue_cap_annulus hm he
  exact ofDiffeo_twist_left_eq_right hg hθ

end BordismPresentation.Model.Ribbon
