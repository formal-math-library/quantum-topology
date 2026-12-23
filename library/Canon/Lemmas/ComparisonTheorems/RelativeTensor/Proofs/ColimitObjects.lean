import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Lemmas.DerivedGeometry.SmoothDescent.EquivalentPointsDescent
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Presentable.ColimitApex
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison

/-!
# The colimits of a diagram

The objects that are colimits of a diagram do not change when the diagram is replaced by an
equivalent one or restricted along a cofinal map, and cocones move along natural equivalences of
their diagrams.

## Main definitions

* `ComparisonTheorems.RelativeTensor.HasColimitAt d x`: the object `x` is a colimit of the diagram `d`.

## Main results

* `ComparisonTheorems.RelativeTensor.hasColimitAt_congr`
* `ComparisonTheorems.RelativeTensor.hasColimitAt_comp_iff`
* `ComparisonTheorems.RelativeTensor.exists_cocone_of_areNaturallyEquivalent`

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.invertibleArrows FurtherNotions.GluedExcision

namespace ComparisonTheorems.RelativeTensor

variable {K L E : SSet.{u}}

/-- The object `x` is *a colimit* of the diagram `d`: some colimit cocone under `d` ends at `x`. -/
def HasColimitAt (d : K ⟶ E) (x : E _⦋0⦌) : Prop :=
  ∃ h : K ⊗ Δ[1] ⟶ E, ι₀ ≫ h = d ∧ IsColimitCocone h x

variable [Quasicategory E] {x : E _⦋0⦌}

/-- Naturally equivalent diagrams have the same colimits. -/
theorem hasColimitAt_congr {d d' : K ⟶ E} (h : AreNaturallyEquivalent d d') :
    HasColimitAt d x ↔ HasColimitAt d' x :=
  ⟨fun ⟨_, h₀, hc⟩ => hc.exists_of_areNaturallyEquivalent_of_apex (h₀ ▸ h),
    fun ⟨_, h₀, hc⟩ => hc.exists_of_areNaturallyEquivalent_of_apex (h₀ ▸ h.symm)⟩

/-- A diagram and its restriction along a cofinal map have the same colimits. -/
theorem hasColimitAt_comp_iff {g : K ⟶ L} (hg : InfinityCat.IsCofinal g) (d : L ⟶ E) :
    HasColimitAt (g ≫ d) x ↔ HasColimitAt d x := by
  have hg' := (Export.isCofinal_iff_o g).1 hg
  refine ⟨fun ⟨h, h₀, hh⟩ => ?_, fun ⟨h, h₀, hh⟩ => ⟨g ▷ Δ[1] ≫ h, by rw [ι₀_comp_assoc, h₀],
    (KanExtensions.isColimitCocone_precomp_iff hg' hh.1).2 hh⟩⟩
  obtain ⟨b, y, b₀, hb⟩ := (KanExtensions.exists_isColimitCocone_iff hg' d).2 ⟨h, x, h₀, hh⟩
  have hb' := (KanExtensions.isColimitCocone_precomp_iff hg' hb.1).2 hb
  have e : ι₀ ≫ g ▷ Δ[1] ≫ b = ι₀ ≫ h := by rw [ι₀_comp_assoc, b₀, h₀]
  obtain ⟨v, hv⟩ := exists_isFollowedBy hh e hb'.1
  have hinv := (isColimitCocone_iff_isInvertibleEdge hh e hb'.1 hv).1 hb'
  obtain ⟨b', hb₀, hb'⟩ := hb.exists_apex v ((isInvertibleEdge_iff_edge v).1 hinv)
  exact ⟨b', hb₀.trans b₀, hb'⟩

/-- A cocone moves along a natural equivalence of its diagram to a naturally equivalent cocone with
the same vertex. -/
theorem exists_cocone_of_areNaturallyEquivalent {h : K ⊗ Δ[1] ⟶ E} (hx : ι₁ ≫ h = SSet.const x)
    {d : K ⟶ E} (hd : AreNaturallyEquivalent (ι₀ ≫ h) d) :
    ∃ h' : K ⊗ Δ[1] ⟶ E, ι₀ ≫ h' = d ∧ ι₁ ≫ h' = SSet.const x ∧ AreNaturallyEquivalent h h' := by
  obtain ⟨H, hH₀, rfl, hH⟩ := hd
  obtain ⟨I, I₀, I₁, hI⟩ := areNaturallyEquivalent_refl (SSet.const x : (Δ[0] : SSet.{u}) ⟶ E)
  let z := SSet.yonedaEquiv (ofCylinder I hI)
  have hz₀ : (SSet.const z : K ⟶ _) ≫ ev E 0 = SSet.const x := by
    rw [const_comp, ← SSet.yonedaEquiv_comp, ofCylinder_ev_zero, I₀, SSet.yonedaEquiv_const]
  have hz₁ : (SSet.const z : K ⟶ _) ≫ ev E 1 = SSet.const x := by
    rw [const_comp, ← SSet.yonedaEquiv_comp, ofCylinder_ev_one, I₁, SSet.yonedaEquiv_const]
  obtain ⟨l, hl₀, hl₁, hl⟩ := exists_cylinder_lift_ends (trivialFibrations_ev (C := E) 0) h
    (ofCylinder H hH) z ((ofCylinder_ev_zero H hH).trans hH₀) (hz₀.trans hx.symm)
  exact ⟨l ≫ ev E 1, by rw [← Category.assoc, hl₀, ofCylinder_ev_one],
    by rw [← Category.assoc, hl₁, hz₁], cylinder l, (cylinder_ev l 0).trans hl, cylinder_ev l 1,
    isInvertibleTransformation_cylinder l⟩

end ComparisonTheorems.RelativeTensor
