import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveSpectrum

namespace GammaSpaceCGWH

open CategoryTheory Limits

/-- A terminal object of `CGWHTop` is a one-point space. -/
theorem unique_of_isTerminal {Z : CGWHTop.{0, 0}} (hZ : IsTerminal Z) :
    Nonempty (Unique Z.obj.toTop) := by
  let P : CGWHTop.{0, 0} :=
    ⟨CompactlyGenerated.of.{0} PUnit.{1}, by constructor; intros; exact isClosed_discrete _⟩
  let c : Z.obj.toTop → (P ⟶ Z) := fun z =>
    ObjectProperty.homMk (ConcreteCategory.ofHom (C := CompactlyGenerated.{0, 0})
      (ContinuousMap.const PUnit.{1} z))
  let z₀ : Z.obj.toTop := ConcreteCategory.hom (hZ.from P).hom PUnit.unit
  refine ⟨⟨⟨z₀⟩, fun z => ?_⟩⟩
  exact congrArg (fun g : P ⟶ Z => ConcreteCategory.hom g.hom PUnit.unit)
    (hZ.hom_ext (c z) (hZ.from P))

/-- The forgetful functor from reduced functors `F → CGWHTop` to F-spaces: `(X(A), its topology)`
at every finite based set `A`, maps unchanged. -/
noncomputable def toGammaSpace : CGWHTop.GammaSpace.{0} ⥤ GammaSpace.{0} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj
      (ObjectProperty.ι _ ⋙ CompactlyGenerated.compactlyGeneratedToTop.{0, 0})) fun X =>
    unique_of_isTerminal X.property.some

/-- At every finite based set the F-space of a CGWH F-space `X`
has the space `X(A)` itself. -/
theorem toGammaSpace_obj_obj (X : CGWHTop.GammaSpace.{0}) (A : FinBasedSet) :
    (toGammaSpace.obj X).obj.obj A = (X.obj.obj A).obj.toTop := rfl

/-- The forgetful functor is full and faithful: maps of CGWH F-spaces are exactly the maps of their
underlying F-spaces. -/
theorem toGammaSpace_full_faithful : toGammaSpace.Full ∧ toGammaSpace.Faithful := by
  have h1 : (ObjectProperty.ι _ : CGWHTop.{0, 0} ⥤ CompactlyGenerated.{0, 0}).FullyFaithful :=
    ObjectProperty.fullyFaithfulι _
  have hG :=
    (h1.comp CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.{0, 0}).whiskeringRight
      FinBasedSet
  have hF : (ObjectProperty.ι _ ⋙
      (Functor.whiskeringRight FinBasedSet CGWHTop.{0, 0} TopCat.{0}).obj
        ((ObjectProperty.ι _ : CGWHTop.{0, 0} ⥤ CompactlyGenerated.{0, 0}) ⋙
          CompactlyGenerated.compactlyGeneratedToTop.{0, 0}) :
        CGWHTop.GammaSpace.{0} ⥤ FinBasedSet ⥤ TopCat.{0}).FullyFaithful :=
    (ObjectProperty.fullyFaithfulι _).comp hG
  have hT : toGammaSpace.FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := ObjectProperty.ι _) hF
  exact ⟨hT.full, hT.faithful⟩

end GammaSpaceCGWH
