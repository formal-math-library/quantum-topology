import Canon.AlgebraicTopology.HomotopyLimit.Basic
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

universe w u v u₂ v₂

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

noncomputable def classifyingSpace (C : Type u) [Category.{v} C] : TopCat.{max u v} :=
  SSet.toTop.obj (nerve C)

variable {M : Type u₂} [Category.{v₂} M] {C : Type w} [SmallCategory C]

namespace Functor

noncomputable def barConstruction [HasCoproducts.{w} M] (F : C ⥤ M) : SimplicialObject M :=
  SimplicialObject.twoSidedBar (V := Discrete PUnit.{1}) ((Functor.const _).obj (𝟭 M))
    ((Functor.const Cᵒᵖ).obj ⟨⟨⟩⟩) F

noncomputable def cobarConstruction [HasProducts.{w} M] (E : Cᵒᵖ ⥤ M) : CosimplicialObject M :=
  E.cosimplicialReplacementCobar

end Functor

end CategoryTheory

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {𝒟 : Type w} [SmallCategory 𝒟]

noncomputable def Spectrum.hocolim [HasCoproducts.{w} (Spectrum.{u, v} A)]
    [HasColimitsOfSize.{0, 0} (Spectrum.{u, v} A)] (T : SpectrumTensoring.{u, v} A)
    (D : 𝒟 ⥤ Spectrum.{u, v} A) : Spectrum.{u, v} A :=
  Spectrum.geometricRealization T D.barConstruction

end CoordinateFree
