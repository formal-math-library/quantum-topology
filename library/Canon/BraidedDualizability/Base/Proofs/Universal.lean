import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Existence
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension
import Canon.PrTensor.RelativeProduct

/-!
# Universal properties in the two parts of the library

The library `Canon.PrTensor` and the one under `Canon.Other` both describe the Deligne–Kelly
product and its balanced form by universal properties. They differ in packaging, and for the
product also in asking for an equivalence of functor categories or only of their groupoids; as
the test categories have biproducts, the two requirements agree.

## Main results

* `BraidedDualizability.isDeligneKellyProduct_iff`: Deligne–Kelly products agree.
* `BraidedDualizability.isRelativeDeligneKellyProduct_iff`: balanced products agree.
* `BraidedDualizability.exists_relativeDeligneKellyProduct`: balanced products exist.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- The two notions of cocontinuous linear functor agree. -/
theorem isCocontinuousLinear_iff {F : M ⥤ N} :
    PrTensor.IsCocontinuousLinear k F ↔ Canon.IsCocontinuousLinear k F :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The two notions of cocontinuous bilinear functor agree. -/
theorem isCocontinuousBilinear_iff {T : M ⥤ N ⥤ P} :
    PrTensor.IsCocontinuousBilinear k T ↔ Canon.IsCocontinuousBilinear k T :=
  ⟨fun h => ⟨fun X => isCocontinuousLinear_iff.1 (h.1 X),
      fun Y => isCocontinuousLinear_iff.1 (h.2 Y)⟩,
    fun h => ⟨fun X => isCocontinuousLinear_iff.2 (h.1 X),
      fun Y => isCocontinuousLinear_iff.2 (h.2 Y)⟩⟩

variable (k M N) in
/-- The categories of cocontinuous linear functors of the two parts of the library are equivalent, by the
identity on functors. -/
def cocontinuousLinearEquivalence :
    (PrTensor.cocontinuousLinear k M N).FullSubcategory ≌
      Canon.CocontinuousLinearFunctor k M N where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _) fun G =>
    isCocontinuousLinear_iff.1 G.property
  inverse := ObjectProperty.lift _ (ObjectProperty.ι _) fun G =>
    isCocontinuousLinear_iff.2 G.property
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable (k M N P) in
/-- The categories of cocontinuous bilinear functors of the two parts of the library are equivalent, by the
identity on functors. -/
def cocontinuousBilinearEquivalence :
    (PrTensor.cocontinuousBilinear k M N P).FullSubcategory ≌
      Canon.CocontinuousBilinearFunctor k M N P where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _) fun G =>
    isCocontinuousBilinear_iff.1 G.property
  inverse := ObjectProperty.lift _ (ObjectProperty.ι _) fun G =>
    isCocontinuousBilinear_iff.2 G.property
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The universal property of a Deligne–Kelly product of the other part of the library extends from
isomorphisms to all natural transformations. -/
theorem isEquivalence_postcomp {T : M ⥤ N ⥤ P} (h : Canon.IsDeligneKellyProduct k T)
    (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] : (h.isCocontinuousBilinear.postcomp k L).IsEquivalence where
  faithful := ⟨fun {G G'} α β e => ObjectProperty.hom_ext _
    (h.natTrans_ext G.property G'.property fun X Y =>
      congr_app (congr_app (congrArg InducedCategory.Hom.hom e) X) Y)⟩
  full := ⟨fun {G G'} θ => by
    obtain ⟨η, hη⟩ := h.exists_natTrans G.property G'.property θ.hom
    exact ⟨ObjectProperty.homMk η,
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext (hη X))))⟩⟩
  essSurj := ⟨fun F => by
    obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_functor F.obj F.property
    exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

/-- The two notions of Deligne–Kelly product agree. -/
theorem isDeligneKellyProduct_iff {T : M ⥤ N ⥤ P} :
    PrTensor.IsDeligneKellyProduct k T ↔ Canon.IsDeligneKellyProduct k T := by
  constructor
  · intro h
    refine ⟨h.isLocallyPresentable, isCocontinuousBilinear_iff.1 h.isCocontinuousBilinear,
      fun L _ _ _ _ => ?_⟩
    have := h.isEquivalence L
    have : ((cocontinuousLinearEquivalence k P L).functor ⋙
        (isCocontinuousBilinear_iff.1 h.isCocontinuousBilinear).postcomp k L).IsEquivalence :=
      inferInstanceAs (PrTensor.postcompBilinear k L T h.isCocontinuousBilinear ⋙
        (cocontinuousBilinearEquivalence k M N L).functor).IsEquivalence
    have := Functor.isEquivalence_of_comp_left (cocontinuousLinearEquivalence k P L).functor
      ((isCocontinuousBilinear_iff.1 h.isCocontinuousBilinear).postcomp k L)
    exact inferInstanceAs ((isCocontinuousBilinear_iff.1 h.isCocontinuousBilinear).postcomp k
      L).asEquivalence.core.functor.IsEquivalence
  · intro h
    refine ⟨h.isLocallyPresentable, isCocontinuousBilinear_iff.2 h.isCocontinuousBilinear,
      fun L _ _ _ _ => ?_⟩
    have := isEquivalence_postcomp h L
    exact inferInstanceAs ((cocontinuousLinearEquivalence k P L).functor ⋙
      h.isCocontinuousBilinear.postcomp k L ⋙
        (cocontinuousBilinearEquivalence k M N L).inverse).IsEquivalence

section Balanced

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [MonoidalRightAction A M]
  [MonoidalLeftAction A N]

variable (k A M N P) in
/-- The categories of cocontinuous balanced functors of the two parts of the library are equivalent, by the
translation that keeps functors and balancings. -/
def cocontinuousBalancedEquivalence :
    (PrTensor.cocontinuousBalanced k A M N P).FullSubcategory ≌
      Canon.CocontinuousBalancedFunctor k A M N P where
  functor := ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (TensorCat.BalancedFunctor.otherEquivalence k A M N P).functor)
    fun F => isCocontinuousBilinear_iff.1 F.property
  inverse := ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (TensorCat.BalancedFunctor.otherEquivalence k A M N P).inverse)
    fun F => isCocontinuousBilinear_iff.2 F.property
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

/-- The two notions of balanced Deligne–Kelly product agree. -/
theorem isRelativeDeligneKellyProduct_iff (B : TensorCat.BalancedFunctor k A M N P) :
    PrTensor.IsRelativeDeligneKellyProduct k B ↔ B.toOther.IsBalancedDeligneKellyProduct := by
  constructor
  · intro h
    refine ⟨h.isLocallyPresentable, isCocontinuousBilinear_iff.1 h.isCocontinuousBilinear,
      fun L _ _ _ _ => ?_⟩
    have := h.isEquivalence L
    have : ((cocontinuousLinearEquivalence k P L).functor ⋙
        Canon.BalancedFunctor.cocontinuousPostcomp (B := B.toOther)
          (isCocontinuousBilinear_iff.1 h.isCocontinuousBilinear) L).IsEquivalence :=
      inferInstanceAs (PrTensor.postcompBalanced k L B h.isCocontinuousBilinear ⋙
        (cocontinuousBalancedEquivalence k M N L A).functor).IsEquivalence
    exact Functor.isEquivalence_of_comp_left (cocontinuousLinearEquivalence k P L).functor _
  · intro h
    refine ⟨h.isLocallyPresentable, isCocontinuousBilinear_iff.2 h.isCocontinuousBilinear,
      fun L _ _ _ _ => ?_⟩
    have := h.isEquivalence L
    exact inferInstanceAs ((cocontinuousLinearEquivalence k P L).functor ⋙
      Canon.BalancedFunctor.cocontinuousPostcomp h.isCocontinuousBilinear L ⋙
        (cocontinuousBalancedEquivalence k M N L A).inverse).IsEquivalence

/-- A balanced product of the other part of the library, seen in this one. -/
theorem isRelativeDeligneKellyProduct_ofOther {B : Canon.BalancedFunctor k A M N P}
    (h : B.IsBalancedDeligneKellyProduct) :
    PrTensor.IsRelativeDeligneKellyProduct k (TensorCat.BalancedFunctor.ofOther B) :=
  (isRelativeDeligneKellyProduct_iff _).2 h

/-- Locally presentable module categories with cocontinuous actions over a locally presentable
monoidal category with cocontinuous tensor product have a relative Deligne–Kelly product. -/
theorem exists_relativeDeligneKellyProduct [IsLocallyPresentable.{u} A]
    [∀ a : A, PreservesColimitsOfSize.{u, u} (tensorLeft a)]
    [∀ a : A, PreservesColimitsOfSize.{u, u} (tensorRight a)]
    [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
    [∀ a : A, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M a)]
    [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft A m)]
    [∀ a : A, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N a)]
    [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight A n)] :
    Nonempty (PrTensor.RelativeDeligneKellyProduct k A M N) := by
  obtain ⟨Q, _, _, _, _, T, hT, -⟩ := Canon.exists_isBalancedDeligneKellyProduct k A M N
  exact ⟨⟨Q, TensorCat.BalancedFunctor.ofOther T, isRelativeDeligneKellyProduct_ofOther hT⟩⟩

end Balanced

end BraidedDualizability
