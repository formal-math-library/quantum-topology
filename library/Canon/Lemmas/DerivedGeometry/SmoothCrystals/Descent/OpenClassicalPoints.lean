import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.PointTuples
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.LiftedPoints

/-!
# Classical points of functions on an affine open

Let `W` be an affine open of a scheme `X` smooth and separated over a field `k`, with functions
`R`.  The classical points of `R` over algebras of finite type, with maps up to nilpotents, are
equivalent to the classical points of the de Rham prestack of `X` that land in `W`, and the chosen
lift of such a point is infinitesimally close to the point of `R` itself.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.openPoint hW`: the map from the spectrum of `R` to `X`;
* `DerivedGeometry.SmoothCrystals.toLandsIn hW`, with `isEquivalence_toLandsIn`;
* `DerivedGeometry.SmoothCrystals.infinitesimallyClose_lift_toLandsIn`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open DerivedGeometry.ReductionPoint (landsIn lift reductionInclusion)

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  (hW : IsAffineOpen W)

/-- The spectrum of the functions on an affine open, mapped to the scheme. -/
def openPoint : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, W))) ⟶ X :=
  Over.homMk hW.fromSpec (by
    refine (IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hW
      (le_top.trans_eq X.hom.preimage_top.symm)).symm.trans ?_
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl)

instance : Mono (openPoint hW) :=
  haveI : Mono (openPoint hW).left := inferInstanceAs (Mono hW.fromSpec)
  Over.mono_of_mono_left (openPoint hW)

/-- The points through the functions on an affine open land in it. -/
theorem landsIn_toReductionPoint
    (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory) :
    landsIn W ((ClassicalPoint.toReductionPoint (openPoint hW)).obj z) := by
  change ((algSpec _).map (ClassicalPoint.reduced z.obj).op ≫ openPoint hW).left ⁻¹ᵁ W = ⊤
  rw [Over.comp_left, Scheme.Hom.comp_preimage]
  exact congrArg _ hW.fromSpec_preimage_self

/-- The classical points of the functions on an affine open, as classical points landing in it. -/
def toLandsIn :
    (finiteTypePoints k Γ(X.left, W)).FullSubcategory ⥤ (landsIn W).FullSubcategory :=
  ObjectProperty.lift _ (ClassicalPoint.toReductionPoint (openPoint hW))
    (landsIn_toReductionPoint hW)

/-- The points through the functions on an affine open are those of the spectrum, mapped to the
scheme. -/
theorem toReductionPoint_openPoint_obj
    (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory) :
    (ClassicalPoint.toReductionPoint (openPoint hW)).obj z =
      (ReductionPoint.map (openPoint hW)).obj ((ClassicalPoint.toReductionPoint
        (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, W)))))).obj z) :=
  congrArg (Sigma.mk _) (congrArg (· ≫ openPoint hW) (Category.comp_id _)).symm

theorem faithful_toLandsIn : (toLandsIn hW).Faithful :=
  ⟨fun {_ _} _ _ h => InducedCategory.hom_ext
    (ClassicalPoint.hom_ext (congrArg (fun f => f.hom.val.hom.hom) h))⟩

theorem full_toLandsIn : (toLandsIn hW).Full :=
  ⟨fun {z w} f => by
    have h : (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map
        f.hom.val.hom).op ≫ (algSpec _).map (ClassicalPoint.reduced z.obj).op ≫ openPoint hW =
          (algSpec _).map (ClassicalPoint.reduced w.obj).op ≫ openPoint hW := f.hom.property
    have h' := congrArg Quiver.Hom.unop
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
        (((algSpec _).map_comp _ _).trans
          ((cancel_mono (openPoint hW)).1 ((Category.assoc _ _ _).trans h))))
    refine ⟨ObjectProperty.homMk ⟨f.hom.val.hom.hom, fun r => mem_nilradical.1 ?_⟩,
      InducedCategory.hom_ext (Subtype.ext rfl)⟩
    exact Ideal.Quotient.eq.1 (congrArg (fun e => e.hom r) h')⟩

variable [Smooth X.hom]

theorem essSurj_toLandsIn : (toLandsIn hW).EssSurj := by
  have := smooth_functions (k := k) hW
  let F := ClassicalPoint.toReductionPoint (k := k) (R := Γ(X.left, W))
    (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, W)))))
  have : F.IsEquivalence := ClassicalPoint.isEquivalence_toReductionPoint _
  refine ⟨fun x => ?_⟩
  have hr : Set.range x.obj.2.left ⊆ Set.range hW.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [hW.range_fromSpec]
    exact (show x.obj.2.left ⁻¹ᵁ W = ⊤ from x.property).ge (Set.mem_univ p)
  let y : ReductionPoint ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k Γ(X.left, W)))) :=
    ⟨x.obj.1, Over.homMk (IsOpenImmersion.lift hW.fromSpec x.obj.2.left hr)
      ((congrArg (IsOpenImmersion.lift hW.fromSpec x.obj.2.left hr ≫ ·)
          (Over.w (openPoint hW)).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.hom) (IsOpenImmersion.lift_fac _ _ hr)).trans (Over.w x.obj.2))))⟩
  have hy : (ReductionPoint.map (openPoint hW)).obj y = x.obj :=
    congrArg (Sigma.mk _) (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr))
  exact ⟨F.objPreimage y, ⟨(landsIn W).isoMk (eqToIso (toReductionPoint_openPoint_obj hW _) ≪≫
    (ReductionPoint.map (openPoint hW)).mapIso (F.objObjPreimageIso y) ≪≫ eqToIso hy)⟩⟩

/-- **The classical points landing in an affine open are those of its functions.** -/
theorem isEquivalence_toLandsIn : (toLandsIn hW).IsEquivalence where
  faithful := faithful_toLandsIn hW
  full := full_toLandsIn hW
  essSurj := essSurj_toLandsIn hW

/-- The chosen lift of the point of a point of the functions is infinitesimally close to that
point. -/
theorem infinitesimallyClose_lift_toLandsIn [IsSeparated X.hom]
    (z : (finiteTypePoints k Γ(X.left, W)).FullSubcategory) :
    InfinitesimallyClose (lift ((toLandsIn hW).obj z).obj).left
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom z.obj.pt).op ≫ openPoint hW).left := by
  refine ReductionPoint.infinitesimallyClose_of_reductionInclusion ?_
  refine (ReductionPoint.reductionInclusion_lift _).trans ?_
  exact (congrArg (· ≫ openPoint hW) ((algSpec (CommRingCat.of k)).map_comp
    (((CommAlgCat.toReduction k).app z.obj.alg).op) (CommAlgCat.ofHom z.obj.pt).op)).trans
      (Category.assoc _ _ _)

end DerivedGeometry.SmoothCrystals

end
