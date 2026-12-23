import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Left Kan extension from ordinary algebras commutes with products

Maps to a prestack from the product of the left Kan extensions of two prestacks in groupoids are
maps from their pairs of points over the same ordinary algebras, so maps from the extension of the
product.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.toPrestackProd`: the map from the extension of a product.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_pairs`: maps from the product of the extensions.
* `DerivedGeometry.ClassicalPrestack.isLocalAlong_toPrestackProd`: the same for the map above.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.mappingFibration
  InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The map from the extension of a product to the product of the extensions. -/
def toPrestackProd (X Y : ClassicalPrestack k) :
    (X.prod Y).toPrestack ⟶ Prestack.prod X.toPrestack Y.toPrestack :=
  Prestack.prod.lift (toPrestackMap (fiberProductFst X.toFinal Y.toFinal))
    (toPrestackMap (fiberProductSnd X.toFinal Y.toFinal))

variable [Algebra ℚ k] {X Y : ClassicalPrestack k}

/-- **Left Kan extension commutes with products**: maps out of the product of the extensions of two
prestacks in groupoids are maps out of their pairs of points over the same algebras. -/
theorem isLocalAlong_pairs (hflat : ∀ y, Module.Flat k (Y.p.obj y))
    {T : Over (animatedAlgebras k : SSet.{u + 1})} {r₁ : T.left ⟶ X.points}
    {r₂ : T.left ⟶ Y.points} (sq : IsPullback r₂ r₁ Y.pointsProjection X.pointsProjection)
    {Z Z' W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hZ : leftFibrations Z.hom) (hZ' : leftFibrations Z'.hom) (hW : leftFibrations W.hom)
    (η : X.animatedPoints ⟶ Z)
    (hη : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations V.hom → IsLocalAlong η V)
    (η' : Y.animatedPoints ⟶ Z')
    (hη' : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations V.hom → IsLocalAlong η' V)
    (κ : T ⟶ Over.mk (pullback.snd Z.hom Z'.hom ≫ Z'.hom))
    (hκ₁ : κ.left ≫ pullback.fst Z.hom Z'.hom = r₁ ≫ η.left)
    (hκ₂ : κ.left ≫ pullback.snd Z.hom Z'.hom = r₂ ≫ η'.left) : IsLocalAlong κ W := by
  have := animatedAlgebras.quasicategory k
  -- the pairs of a point and a point of an extension
  obtain ⟨φ, hφ₂, hφ₁⟩ := (IsPullback.of_hasPullback Y.animatedPoints.hom Z.hom).exists_lift
    r₂ (r₁ ≫ η.left) ((((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) sq.w)).trans (Category.assoc _ _ _)).trans
      ((congrArg (r₁ ≫ ·) (Over.w η).symm).trans (Category.assoc _ _ _).symm))
  have h₁ := Y.isLocalOver_pairs_extension sq.flip hZ η hη φ hφ₂ hφ₁ hW
  let σ : pullback Y.animatedPoints.hom Z.hom ⟶ pullback Z.hom Y.animatedPoints.hom :=
    (pullbackSymmetry _ _).hom
  have h₂ : IsLocalOver W σ (pullback.snd Z.hom Y.animatedPoints.hom ≫ Y.animatedPoints.hom) :=
    .of_isIso hW σ _
  -- restriction along the second extension is an equivalence at ordinary algebras
  have hfib : ∀ d : X.animatedPoints.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map (mappingFibration Z' W).hom
        (SSet.const (X := Δ[0]) (X.animatedPoints.hom.app _ d))
        (mappingFibration Y.animatedPoints W).hom (SSet.const (X.animatedPoints.hom.app _ d))
        (precomp η' W).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w (precomp η' W)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := fun d => by
    obtain ⟨A, hA⟩ : ∃ A : CommAlgCat.{u} k, X.animatedPoints.hom.app _ d =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A) :=
      ⟨nerveEquiv (X.pointsProjection.app _ d), congrArg
        ((animatedAlgebras.ofAlgebraFunctor k).app _) (Equiv.symm_apply_apply _ _).symm⟩
    rw [hA]
    let M := mappingFibration (Over.mk (sliceEnd
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)))) W
    have hM : leftFibrations M.hom := leftFibrations_hom hW
    refine isWeakEquivalence_fibre_precomp_of_slice η' hZ' _ ?_
      (Y.isWeakEquivalence_precomp_constTriple_animatedPoints A
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hflat hW)
    have := hM.kanComplex_mapOver Y.animatedPoints.hom
    have := hM.kanComplex_mapOver Z'.hom
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
      ((SSet.isLocalAlong_iff_isEquivalence_precomp η' M).1 (hη' M hM))
  have h₃ : IsLocalOver W (pairsEnd η' Z) (pullback.snd Z.hom Z'.hom ≫ Z'.hom) := by
    have := hW.kanComplex_mapOver (Over.mk (pullback.snd Z.hom Y.animatedPoints.hom ≫
      Y.animatedPoints.hom)).hom
    have := hW.kanComplex_mapOver (Over.mk (pullback.snd Z.hom Z'.hom ≫ Z'.hom)).hom
    refine (IsLocalOver.iff_of_eq (pairsEnd_hom η' Z)).2
      ((SSet.isLocalAlong_iff_isEquivalence_precomp _ W).2 ?_)
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).2
      (isWeakEquivalence_precomp_product η' η hZ hW hη hfib)
  have hσ : σ ≫ pullback.snd Z.hom Y.animatedPoints.hom ≫ Y.animatedPoints.hom =
      pullback.snd Y.animatedPoints.hom Z.hom ≫ Z.hom :=
    (pullbackSymmetry_hom_comp_snd_assoc _ _ _).trans pullback.condition
  rw [← pairsEnd_hom η' Z] at h₂
  have h₂₃ := h₂.comp h₃
  have hw : (σ ≫ pairsEnd η' Z) ≫ pullback.snd Z.hom Z'.hom ≫ Z'.hom =
      pullback.snd Y.animatedPoints.hom Z.hom ≫ Z.hom := by
    rw [Category.assoc, pairsEnd_hom, hσ]
  rw [← hw] at h₁
  have h := h₁.comp h₂₃
  have hκ : φ ≫ σ ≫ pairsEnd η' Z = κ.left := by
    refine pullback.hom_ext ?_ ?_
    · rw [hκ₁, ← hφ₁]
      simp only [pairsEnd, Category.assoc, pullback.lift_fst, σ, pullbackSymmetry_hom_comp_fst]
    · rw [hκ₂, ← hφ₂]
      simp only [pairsEnd, Category.assoc, pullback.lift_snd, σ,
        pullbackSymmetry_hom_comp_snd_assoc]
      exact (Category.assoc _ _ _).symm
  have hκw : (φ ≫ σ ≫ pairsEnd η' Z) ≫ pullback.snd Z.hom Z'.hom ≫ Z'.hom = T.hom := by
    rw [hκ]; exact Over.w κ
  rw [show κ = Over.homMk (φ ≫ σ ≫ pairsEnd η' Z) hκw from Over.OverMorphism.ext hκ.symm]
  exact (IsLocalOver.iff_of_eq hκw).1 h

/-- **The extension of a product** is the product of the extensions, as far as maps to prestacks are
concerned. -/
theorem isLocalAlong_toPrestackProd (hflat : ∀ y, Module.Flat k (Y.p.obj y))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom) :
    IsLocalAlong (toPrestackProd X Y).hom W := by
  have sq := LanglandsTheory.isPullback_pointsMap_prod X Y
  refine IsLocalAlong.of_comp_left ((X.prod Y).isLocalAlong_toPrestackUnit hW) ?_
  refine isLocalAlong_pairs (T := (X.prod Y).animatedPoints) hflat sq.flip X.toPrestack.property
    Y.toPrestack.property hW X.toPrestackUnit (fun V hV => X.isLocalAlong_toPrestackUnit hV)
    Y.toPrestackUnit (fun V hV => Y.isLocalAlong_toPrestackUnit hV) _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (congrArg CommaMorphism.left (toPrestackUnit_naturality _)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (congrArg CommaMorphism.left (toPrestackUnit_naturality _)))

end DerivedGeometry.ClassicalPrestack

end
