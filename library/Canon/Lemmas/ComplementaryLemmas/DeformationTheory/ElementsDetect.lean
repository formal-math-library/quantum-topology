import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroModuleProjection
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.VanishingValues
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible
import Canon.Lemmas.FurtherNotions.AffineLine.Convergence

/-!
# The elements detect equivalences of animated algebras

An animated algebra is a functor from polynomial algebras to spaces that preserves products, so its
value at `n` variables is a power of its value at one variable, the space of its elements.  Hence a
map of animated algebras is an equivalence if it is one on the spaces of elements, over every ring.
The elements are the points of the affine line, so it suffices that the affine line takes the map to
an equivalence.

## Main results

* `ComplementaryLemmas.DeformationTheory.isInvertibleEdge_of_animatedValue`: the elements detect
  equivalences.
* `ComplementaryLemmas.DeformationTheory.isInvertibleEdge_of_isLocalAlong_affineLine`: the affine line
  detects equivalences.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityFoundations DerivedGeometry animatedAlgebras FurtherNotions
open FurtherTheory.AnimatedEquivalence (animatedValue)

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k]

/-- A map of product-preserving presheaves that is bijective at one variable is bijective at all
polynomial algebras. -/
theorem bijective_app_of_bijective_mapFun
    {F G : (AlgebraPresheaf.IsProductPreserving k).FullSubcategory} (α : F ⟶ G)
    (h : Function.Bijective (AlgebraPresheaf.mapFun α)) (R : PolynomialAlgebraCat k) :
    Function.Bijective (α.hom.app (op R)) := by
  refine ⟨AlgebraPresheaf.injective_app_of_injective_mapFun α h.1 R, fun y => ?_⟩
  obtain ⟨n⟩ := R
  choose z hz using fun i => h.2 (AlgebraPresheaf.coords G n y i)
  refine ⟨AlgebraPresheaf.combine F z,
    (AlgebraPresheaf.coords_bijective G n).1 (funext fun i => ?_)⟩
  exact (NatTrans.naturality_apply α.hom _ _).symm.trans
    ((congrArg (AlgebraPresheaf.mapFun α) (congrFun (AlgebraPresheaf.coords_combine F z) i)).trans
      (hz i))

/-- An edge of animated algebras that is invertible at one variable is invertible at all polynomial
algebras. -/
theorem isInvertibleEdge_animatedValue (e : (animatedAlgebras k) _⦋1⦌)
    (h : infinityCategoryOfSpaces.{u}.IsInvertibleEdge ((animatedValue k ⟨1⟩).app _ e))
    (R : PolynomialAlgebraCat k) :
    infinityCategoryOfSpaces.{u}.IsInvertibleEdge ((animatedValue k R).app _ e) := by
  rw [← simplexValues_valueStep] at h ⊢
  obtain ⟨m, hm, hm'⟩ := exists_kanHom (simplexValues e) (valueStep R)
  have hK : ∀ K : SSet.{u}, Function.Bijective ((homotopyClassesFunctor K).map m) := fun K => by
    let hP := isProductInvariant_homotopyClassesFunctor K
    have hb := bijective_app_of_bijective_mapFun ((modelChain hP e).map (homOfLE
      (Fin.zero_le (1 : Fin 2)))) (by
        let ε := (nerve.edgeMk (AsSmall.up.map (valueStep (⟨1⟩ : PolynomialAlgebraCat k)))).map
          (simplexValues e)
        have hε : InfinityCat.IsInvertibleEdge (ε.map (invariantMap hP.constant)) :=
          ((isInvertibleEdge_iff_edge ε).2 h).map _
        have := (isInvertibleEdge_iff_isIso_homEquiv _).1 hε
        exact (isIso_iff_bijective _).1 this) R
    rw [← hm _ hP.constant]
    exact hb
  have hM : InfinityCat.IsHomotopyEquivalence m.hom :=
    have := (kanObj (simplexValues e) ((0 : Fin 2), op R)).property
    have := (kanObj (simplexValues e) ((1 : Fin 2), op R)).property
    isHomotopyEquivalence_of_bijective_classMap hK
  refine isInvertibleEdge_of_isHomotopyEquivalence_edgeMap _ ?_
  have key : ∀ {X X' Y Y' : SSet.{u}} (_ : X = X') (_ : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'},
      f ≍ g → InfinityCat.IsHomotopyEquivalence f → InfinityCat.IsHomotopyEquivalence g := by
    rintro X _ Y _ rfl rfl f g h
    exact eq_of_heq h ▸ id
  let ε := (nerve.edgeMk (AsSmall.up.map (valueStep R))).map (simplexValues e)
  exact key (congrArg (fun v : infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      ((show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
        from v).obj ⟨⟨0⟩⟩).obj) ε.src_eq.symm)
    (congrArg (fun v : infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      ((show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
        from v).obj ⟨⟨0⟩⟩).obj) ε.tgt_eq.symm) hm' hM

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- **The elements detect equivalences.** An edge of animated algebras is invertible if its value at
one variable is. -/
theorem isInvertibleEdge_of_animatedValue (e : (animatedAlgebras k) _⦋1⦌)
    (h : infinityCategoryOfSpaces.{u}.IsInvertibleEdge ((animatedValue k ⟨1⟩).app _ e)) :
    (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e := by
  refine isInvertibleEdge_restrict (isInvertibleEdge_of_components (SSet.Edge.mk' _) fun v => ?_)
  obtain ⟨a, rfl⟩ : ∃ a : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ,
      ComposableArrows.mk₀ a = v := ⟨(v : ComposableArrows _ 0).obj 0, ComposableArrows.ext₀ rfl⟩
  exact isInvertibleEdge_animatedValue e h (AsSmall.down.obj a).unop

/-- If the affine line is local along the end of an edge of animated algebras, the value of the edge
at one variable is invertible. -/
theorem isInvertibleEdge_of_isLocalAlong_affineLine (t : Δ[1] ⟶ animatedAlgebras k)
    (h : IsLocalAlong (Over.homMk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ t) ⟶ Over.mk t)
        (affineLine k).obj) :
    infinityCategoryOfSpaces.{u}.IsInvertibleEdge
      ((animatedValue k ⟨1⟩).app _ (SSet.yonedaEquiv t)) := by
  obtain ⟨P, Y, f, hσ⟩ : ∃ (P Y : Spaces.{u}) (f : P ⟶ Y),
      (animatedValue k ⟨1⟩).app _ (SSet.yonedaEquiv t) =
        (CoherentNerve.ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  have sq := affineLine.isPullback k
  have hq := leftFibrations_pointedSpacesProjection.{u}
  have ht : SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve Spaces.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = t ≫ animatedValue k ⟨1⟩ :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans
      (hσ.symm.trans (SSet.yonedaEquiv_comp _ _).symm))
  obtain ⟨a, b, ha, hb, w⟩ := exists_square f ht (Category.assoc _ _ _).symm
  have hp := hq.kanComplex_mapOver (t ≫ animatedValue k ⟨1⟩)
  have hp' := hq.kanComplex_mapOver
    ((SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ t) ≫ animatedValue k ⟨1⟩)
  rw [isLocalAlong_iff_isEquivalence_precomp] at h
  have h' := h.iso_comp_iso (mapOverIsoOfIsPullback sq t).symm
    (mapOverIsoOfIsPullback sq (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ t))
  have e : (mapOverIsoOfIsPullback sq t).symm.hom ≫ mapOver.precomp
      (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) rfl (affineLine k).proj ≫
        (mapOverIsoOfIsPullback sq (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ t)).hom =
      mapOver.precomp (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1))
        (Category.assoc _ _ _).symm pointedSpacesProjection :=
    (Iso.inv_comp_eq (mapOverIsoOfIsPullback sq t)).2 (mapOverIsoOfIsPullback_precomp sq _ rfl)
  have h'' := (isEquivalence_iff_isWeakEquivalence _).1 (e ▸ h')
  have hf := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).1 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      (HigherCat.IsWeakEquivalence.of_comp_right hb (w ▸ ha.comp h''))))
  have : KanComplex P.obj := P.property
  have : KanComplex Y.obj := Y.property
  rw [hσ]
  exact isInvertibleEdge_ofNerve f (isHomotopyEquivalence_of_isWeakEquivalence hf)

end ComplementaryLemmas.DeformationTheory

end
