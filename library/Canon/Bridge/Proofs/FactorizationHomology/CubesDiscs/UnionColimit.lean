import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.FoldSlice
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.UnderlyingFibre
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Colimits over the cubes over a manifold on the slice

The cocone of a map on families of pieces over the cubes over a framed manifold is a colimit in the
fat slice exactly when it is one on the unions of cubes in the slice over the manifold, that is on
the folded active families of single cubes.

## Main results

* `FactorizationHomology.CubeCollage.quasicategory_unionPart`
* `FactorizationHomology.CubeCollage.isColimitCocone_cubesCocone_iff`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace FactorizationHomology.CubeCollage

variable {n : ℕ}

/-- The underlying infinity-category of families of pieces is a quasicategory. -/
theorem quasicategory_underlying_proj (n : ℕ) :
    SSet.Quasicategory (underlying (FrOp.proj.{w} n) : SSet.{w}) := by
  have : InnerFibration (FrOp.proj.{w} n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{w}) (FrOp.proj.{w} n)
  exact quasicategory_fibre _ _

/-- The unions of cubes in the underlying infinity-category form a quasicategory. -/
theorem quasicategory_unionPart (n : ℕ) :
    SSet.Quasicategory (unionPart.{w} n : SSet.{w}) := by
  let A := EmbClass.rect n
  have : ∀ X Y : EmbClass.Obj.{w} A, SSet.KanComplex (SimplicialCategory.sHom X Y) := fun X Y =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  have hmem : ∀ {d : SimplexCategoryᵒᵖ} (S : (SimplicialNerve (EmbClass.Obj.{w} A)).obj d),
      (EmbClass.nerveMap.{w} A).app d S ∈ (CubeUnions.{w} n).obj d :=
    fun S => (range_nerveMap_rect _).le ⟨S, rfl⟩
  let g : SimplicialNerve (EmbClass.Obj.{w} A) ⟶ (unionPart.{w} n : SSet.{w}) :=
    { app := fun d => ↾fun S => ⟨⟨(EmbClass.nerveMap.{w} A).app d S, (hmem S).1⟩, hmem S⟩
      naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun S => Subtype.ext (Subtype.ext
        (NatTrans.naturality_apply (EmbClass.nerveMap.{w} A) f S)) }
  have : ∀ d, IsIso (g.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun S S' h => EmbClass.nerveMap_app_injective A d (congrArg (fun z => z.1.1) h),
      fun z => by
        obtain ⟨S, hS⟩ := (range_nerveMap_rect.{w} (n := n) d).ge z.2
        exact ⟨S, Subtype.ext (Subtype.ext hS)⟩⟩
  have : IsIso g := NatIso.isIso_of_isIso_app g
  have : SSet.Quasicategory (SimplicialNerve (EmbClass.Obj.{w} A)) :=
    CategoryTheory.SimplicialNerve.quasicategory
  exact quasicategory_of_iso (asIso g)

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}} (hq : InfinityCat.IsSymmetricMonoidal q)
  (F : FrOp.{w} n ⟶ V) (hF : F ≫ q = FrOp.proj n) (G : FramedManifold n)

include hq in
/-- A map on families of pieces makes a colimit cocone on the cubes over a framed manifold exactly
when it makes one on the folded families of single cubes over it. -/
theorem isColimitCocone_cubesCocone_iff :
    (∃ (h : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶ (underlying q : SSet.{w}))
        (x : (underlying q : SSet.{w}) _⦋0⦌),
        h ≫ (underlying q).ι =
            IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
          x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x) ↔
      SSet.IsColimitCylinder
        ((unionSlice (Sum.inr G) ≫ (unionsOver (Sum.inr G)).ι) ▷ Δ[1] ≫
          altSliceOver.slimCocone (IsChiralHomology.pieceVertex (Sum.inr G)) ≫
            underlyingMap F hF)
        ((underlyingMap F hF).app _ (IsChiralHomology.pieceVertex (Sum.inr G))) := by
  have := Rectification.quasicategory_underlying hq
  have := quasicategory_underlying_proj.{w} n
  have := quasicategory_unionPart.{w} n
  let x₀ := IsChiralHomology.pieceVertex.{w} (Sum.inr G : Piece n)
  let U := underlyingMap F hF
  let D := unionPart.{w} n
  let k : (D.preimage (altSliceOver.forget (yonedaEquiv.symm x₀)) : SSet.{w}) ⊗ Δ[1] ⟶
      (underlying q : SSet.{w}) :=
    (D.preimage (altSliceOver.forget (yonedaEquiv.symm x₀))).ι ▷ Δ[1] ≫
      altSliceOver.cocone x₀ ≫ U
  -- the cocone is determined
  have step : (∃ (h : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶
        (underlying q : SSet.{w})) (x : (underlying q : SSet.{w}) _⦋0⦌),
        h ≫ (underlying q).ι =
            IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
          x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x) ↔
      SSet.IsColimitCylinder k (U.app _ x₀) := by
    have hk : (IsChiralHomology.cubesCocone G ≫ U) ≫ (underlying q).ι =
        IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F := by
      rw [Category.assoc, underlyingMap_ι]
    rw [← isColimitCocone_iff_isColimitCylinder]
    refine ⟨?_, fun hc => ⟨_, _, hk, rfl, hc⟩⟩
    rintro ⟨h, x, hh, hx, hc⟩
    obtain rfl : h = IsChiralHomology.cubesCocone G ≫ U :=
      (cancel_mono (underlying q).ι).1 (hh.trans hk.symm)
    obtain rfl : x = U.app _ x₀ := Subtype.ext hx
    exact hc
  have hk₁ : SSet.ι₁ ≫ k = SSet.const (U.app _ x₀) := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp, SSet.comp_const]
  have hk₀ : SSet.ι₀ ≫ k = D.fromPreimage (altSliceOver.forget _) ≫ D.ι ≫ U := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone,
      reassoc_of% Subcomplex.fromPreimage_ι]
  refine step.trans ((altSliceOver.isColimitCylinder_preimage_iff x₀ D hk₁ (D.ι ≫ U) hk₀).symm.trans
    ?_)
  have hs : altSliceOver.ofSlimOn x₀ D ▷ Δ[1] ≫ k =
      (unionsOver.{w} (Sum.inr G : Piece n)).ι ▷ Δ[1] ≫ altSliceOver.slimCocone x₀ ≫ U := by
    show altSliceOver.ofSlimOn x₀ D ▷ Δ[1] ≫ _ ▷ Δ[1] ≫ _ = _
    rw [← comp_whiskerRight_assoc, altSliceOver.ofSlimOn, altSliceOver.mapOn_ι,
      comp_whiskerRight_assoc, reassoc_of% altSliceOver.ofSlim_cocone]
  rw [hs, comp_whiskerRight_assoc]
  exact (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff
    (unionSlice.{w} (Sum.inr G : Piece n))).symm

end FactorizationHomology.CubeCollage
