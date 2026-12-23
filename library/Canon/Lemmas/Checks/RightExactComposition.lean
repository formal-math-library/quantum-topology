import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Composition of right exact linear functors

Douglas, Schommer-Pries and Snyder (Example 2.2.5, p.39) take the right exact linear endofunctors of
a linear category as a linear monoidal category, so their composition has to be right exact linear
in each of the two functors. This is proved here for the right exact linear functors between
linear categories with finite colimits, where colimits are formed object by object.
-/

noncomputable section

namespace Checks.RightExact

open CategoryTheory Limits TensorCat

universe w v u

variable (k : Type w) [Field k] {M N L : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [Category.{v} N] [Preadditive N] [Linear k N] [Category.{v} L] [Preadditive L] [Linear k L]

/-- A finite colimit of right exact linear functors is right exact linear. -/
instance [HasFiniteColimits N] (J : Type) [SmallCategory J] [FinCategory J] :
    (rightExactLinear k M N).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro G ⟨h⟩
    have hd (j : J) : IsRightExactLinear k (h.diag.obj j) := h.prop_diag_obj j
    have hev (X : M) := isColimitOfPreserves ((evaluation M N).obj X) h.isColimit
    refine ⟨⟨fun {X Y f g} => (hev X).hom_ext fun j => ?_⟩,
      ⟨fun {X Y} f a => (hev X).hom_ext fun j => ?_⟩, ⟨fun K _ _ => ?_⟩⟩
    · have := (hd j).1
      have e (f : X ⟶ Y) : (h.ι.app j).app X ≫ G.map f = (h.diag.obj j).map f ≫ (h.ι.app j).app Y :=
        ((h.ι.app j).naturality f).symm
      show (h.ι.app j).app X ≫ G.map (f + g) = (h.ι.app j).app X ≫ (G.map f + G.map g)
      rw [Preadditive.comp_add, e, e, e, Functor.map_add, Preadditive.add_comp]
    · have := (hd j).2.1
      have e (f : X ⟶ Y) : (h.ι.app j).app X ≫ G.map f = (h.diag.obj j).map f ≫ (h.ι.app j).app Y :=
        ((h.ι.app j).naturality f).symm
      show (h.ι.app j).app X ≫ G.map (a • f) = (h.ι.app j).app X ≫ (a • G.map f)
      rw [Linear.comp_smul, e, e, Functor.map_smul, Linear.smul_comp]
    · have (j : J) : PreservesFiniteColimits (h.diag.obj j) := (hd j).2.2
      have : PreservesColimitsOfShape K h.diag.flip := ⟨fun {F} => ⟨fun {c} hc =>
        ⟨evaluationJointlyReflectsColimits _ fun j => isColimitOfPreserves (h.diag.obj j) hc⟩⟩⟩
      let e : h.diag.flip ⋙ colim ≅ G := NatIso.ofComponents fun X =>
        (colimit.isColimit (h.diag.flip.obj X)).coconePointUniqueUpToIso (hev X)
      exact preservesColimitsOfShape_of_natIso e

variable (M N L)

/-- The composition of right exact linear functors, as a functor of two variables. -/
def comp : (rightExactLinear k M N).FullSubcategory ⥤ (rightExactLinear k N L).FullSubcategory ⥤
    (rightExactLinear k M L).FullSubcategory where
  obj F := (rightExactLinear k M L).lift
    ((rightExactLinear k N L).ι ⋙ (Functor.whiskeringLeft M N L).obj F.obj)
    fun G => F.property.comp G.property
  map θ :=
    { app := fun G => ⟨Functor.whiskerRight θ.hom G.obj⟩
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
        (f.hom.naturality (θ.hom.app X)).symm)) }

/-- **Example 2.2.5.** The composition of right exact linear functors is right exact linear in each
of them. -/
theorem isRightExactBilinear_comp [HasFiniteColimits N] [HasFiniteColimits L] :
    IsRightExactBilinear k (comp k M N L) := by
  refine ⟨fun F => ⟨⟨?_⟩, ⟨?_⟩, ⟨fun J _ _ => ?_⟩⟩, fun G => ⟨⟨?_⟩, ⟨?_⟩, ⟨fun J _ _ => ?_⟩⟩⟩
  · intro G G' f g
    rfl
  · intro G G' f a
    rfl
  · have : PreservesColimitsOfShape J (((comp k M N L).obj F) ⋙ (rightExactLinear k M L).ι) :=
      inferInstanceAs (PreservesColimitsOfShape J ((rightExactLinear k N L).ι ⋙
        (Functor.whiskeringLeft M N L).obj F.obj))
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (rightExactLinear k M L).ι
  · intro F F' f g
    have := G.property.1
    exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => G.obj.map_add))
  · intro F F' f a
    have := G.property.2.1
    exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => G.obj.map_smul _ _))
  · have := G.property.2.2
    have : PreservesColimitsOfShape J (((comp k M N L).flip.obj G) ⋙ (rightExactLinear k M L).ι) :=
      inferInstanceAs (PreservesColimitsOfShape J ((rightExactLinear k M N).ι ⋙
        (Functor.whiskeringRight M N L).obj G.obj))
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (rightExactLinear k M L).ι

end Checks.RightExact
