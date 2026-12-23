import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Families of varieties

The morphisms of schemes that are flat, proper, of finite presentation, geometrically reduced and
geometrically connected are stable under composition and base change.  So products of varieties over
a base are varieties.

## Main definitions and results

* `ComplementaryLemmas.Spectral.varietyMorphisms`: these morphisms.
* `ComplementaryLemmas.Spectral.varietyMorphisms_product`: products of varieties are varieties.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.Spectral

/-- Composites of geometrically reduced morphisms are geometrically reduced. -/
theorem geometricallyReduced_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyReduced f] [Flat f] [GeometricallyReduced g] [LocallyOfFiniteType g] :
    GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have : IsReduced (pullback g x) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g x f).inv

/-- The morphisms of schemes that make their source a variety over their target: those that are
flat, proper, of finite presentation, geometrically reduced and geometrically connected. -/
def varietyMorphisms : MorphismProperty Scheme.{u} := fun _ _ f ↦
  Flat f ∧ IsProper f ∧ LocallyOfFinitePresentation f ∧ GeometricallyReduced f ∧
    GeometricallyConnected f

instance : varietyMorphisms.{u}.IsMultiplicative where
  id_mem X := ⟨inferInstance, inferInstance, inferInstance,
    ⟨fun _ _ _ _ _ snd h ↦
      have := h.isIso_snd_of_isIso
      isReduced_of_isOpenImmersion snd⟩,
    ⟨fun _ _ _ _ _ snd h ↦
      have := h.isIso_snd_of_isIso
      snd.homeomorph.symm.surjective.connectedSpace snd.homeomorph.symm.continuous⟩⟩
  comp_mem f g := fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ↦
    ⟨inferInstance, inferInstance, inferInstance, geometricallyReduced_comp f g, .comp f g⟩

instance : varietyMorphisms.{u}.IsStableUnderBaseChange where
  of_isPullback h := fun ⟨_, _, _, _, _⟩ ↦ ⟨MorphismProperty.of_isPullback h ‹_›,
    MorphismProperty.of_isPullback h ‹_›, MorphismProperty.of_isPullback h ‹_›,
    MorphismProperty.of_isPullback h ‹_›, MorphismProperty.of_isPullback h ‹_›⟩

instance (S : Scheme.{u}) :
    (varietyMorphisms.{u}.overObj (X := S)).IsClosedUnderFiniteProducts := by
  have : (varietyMorphisms.{u}.overObj (X := S)).IsClosedUnderBinaryProducts := .mk' <| by
    rintro _ ⟨F, hF⟩
    have h := Over.isPullback_of_binaryFan_isLimit _
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair F) _).symm (limit.isLimit F))
    rw [MorphismProperty.overObj_iff, ← Over.w (limit.π F ⟨.left⟩)]
    exact varietyMorphisms.comp_mem _ _ (varietyMorphisms.of_isPullback h.flip (hF ⟨.right⟩))
      (hF ⟨.left⟩)
  exact .mk'

/-- **Products of varieties are varieties.** -/
theorem varietyMorphisms_product {S : Scheme.{u}} {ι : Type*} [Finite ι] {X : ι → Over S}
    (hX : ∀ i, varietyMorphisms (X i).hom) : varietyMorphisms (∏ᶜ X).hom :=
  (varietyMorphisms.overObj (X := S)).prop_product hX

/-- Over a field the varieties are the proper and geometrically integral schemes, among others. -/
theorem varietyMorphisms_of_field {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] [GeometricallyIntegral f] : varietyMorphisms f :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun _ _ _ Z _ _ h ↦
    have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral _ _ _ h
    inferInstance⟩⟩

end ComplementaryLemmas.Spectral
