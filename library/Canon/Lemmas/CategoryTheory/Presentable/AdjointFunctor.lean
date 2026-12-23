/-
The adjoint functor theorem for locally presentable categories.
-/
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# The adjoint functor theorem for locally presentable categories

A functor out of a locally presentable category which preserves small colimits has a right
adjoint.

## Main results

* `CategoryTheory.Functor.exists_weakly_terminal_of_isLocallyPresentable`: for a functor `F`
  out of a locally presentable category which preserves small colimits and an object `d` of
  its target, there is a map `F.obj R ⟶ d` through which every map `F.obj X ⟶ d` factors.
* `CategoryTheory.Functor.isLeftAdjoint_of_isLocallyPresentable`: such a functor is a left
  adjoint.
-/

universe w u u'

namespace CategoryTheory

open Limits Opposite

namespace Functor

variable {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C] {D : Type u'}
  [Category.{w} D] (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F]

/-- For a functor `F` out of a locally presentable category which preserves small colimits and
an object `d` of its target, there are an object `R` and a map `ε : F.obj R ⟶ d` such that every
map `F.obj X ⟶ d` is the image under `F` of a map `X ⟶ R`, followed by `ε`: the object `R` is
the colimit of all objects `x` of a small generating family that are equipped with a map
`F.obj x ⟶ d`. -/
theorem exists_weakly_terminal_of_isLocallyPresentable (d : D) :
    ∃ (R : C) (ε : F.obj R ⟶ d), ∀ (X : C) (h : F.obj X ⟶ d), ∃ g : X ⟶ R, F.map g ≫ ε = h := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  let E := CostructuredArrow (P.ι ⋙ F) d
  have hE : EssentiallySmall.{w} E := inferInstance
  have : HasColimitsOfShape E C := HasColimitsOfShape.of_essentiallySmall.{w, w} C E
  have : PreservesColimitsOfShape E F :=
    preservesColimitsOfShape_of_equiv (equivSmallModel.{w} E).symm F
  let G : E ⥤ C := CostructuredArrow.proj (P.ι ⋙ F) d ⋙ P.ι
  let c : Cocone (G ⋙ F) :=
    { pt := d
      ι := { app := fun e => e.hom
             naturality := fun e e' f =>
               (CostructuredArrow.w f).trans (Category.comp_id _).symm } }
  refine ⟨colimit G, (isColimitOfPreserves F (colimit.isColimit G)).desc c, fun X h => ?_⟩
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  let obj (j : J) : E :=
    CostructuredArrow.mk (Y := (⟨p.diag.obj j, p.prop_diag_obj j⟩ : P.FullSubcategory))
      (F.map (p.ι.app j) ≫ h)
  have hw {j j' : J} (f : j ⟶ j') : p.diag.map f ≫ p.ι.app j' = p.ι.app j := by
    simp
  let t : Cocone p.diag :=
    { pt := colimit G
      ι := { app := fun j => colimit.ι G (obj j)
             naturality := fun j j' f => by
               let φ : obj j ⟶ obj j' :=
                 CostructuredArrow.homMk (ObjectProperty.homMk (p.diag.map f)) (by
                   dsimp [obj]
                   rw [← F.map_comp_assoc, hw f])
               exact (colimit.w G φ).trans (Category.comp_id _).symm } }
  refine ⟨p.isColimit.desc t, (isColimitOfPreserves F p.isColimit).hom_ext fun j => ?_⟩
  have h₁ : p.ι.app j ≫ p.isColimit.desc t = colimit.ι G (obj j) := p.isColimit.fac t j
  have h₂ : F.map (colimit.ι G (obj j)) ≫
      (isColimitOfPreserves F (colimit.isColimit G)).desc c = F.map (p.ι.app j) ≫ h :=
    (isColimitOfPreserves F (colimit.isColimit G)).fac c (obj j)
  simp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app, ← Functor.map_comp_assoc, h₁]
  exact h₂

/-- **The adjoint functor theorem for locally presentable categories**: a functor out of a
locally presentable category which preserves small colimits is a left adjoint. -/
theorem isLeftAdjoint_of_isLocallyPresentable : F.IsLeftAdjoint := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  have : HasLimitsOfSize.{w, w} Cᵒᵖ := hasLimits_op_of_hasColimits
  have : PreservesLimitsOfSize.{w, w} F.op := preservesLimitsOfSize_op F
  have : F.op.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition F.op fun A => by
      obtain ⟨R, ε, hR⟩ := F.exists_weakly_terminal_of_isLocallyPresentable A.unop
      refine ⟨PUnit, fun _ => op R, fun _ => ε.op, fun X h => ?_⟩
      obtain ⟨g, hg⟩ := hR X.unop h.unop
      exact ⟨PUnit.unit, g.op, Quiver.Hom.unop_inj (by simpa using hg)⟩
  exact ⟨F.op.leftAdjoint.unop, ⟨(Adjunction.ofIsRightAdjoint F.op).unop⟩⟩

end Functor

end CategoryTheory
