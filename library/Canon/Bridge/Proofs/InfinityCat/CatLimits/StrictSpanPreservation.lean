import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Simplicial functors that preserve strict pushouts preserve colimits of spans

If a simplicial functor carries a strict pushout, along which the maps into every object form a
pullback with a Kan fibration, to another such, then the map of coherent nerves preserves the
colimit of every span equivalent to the span of that pushout.

## Main results

* `InfinityCat.HasPreservedColimit.of_transformation`: preserved colimits move along invertible
  transformations.
* `CoherentNerve.hasPreservedColimit_span`: the theorem.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat InfinityCat.altSlice
open SSet.modelCategoryQuillen

namespace InfinityCat

/-- Restriction along a map commutes with postcomposition. -/
theorem altSlice.precompOf_postcomp {K K' C D : SSet.{u}} (F : C ⟶ D) (f : K' ⟶ K) {p : K ⟶ C}
    {q : K' ⟶ C} (h : f ≫ p = q) {p' : K ⟶ D} (hp : p ≫ F = p') {q' : K' ⟶ D} (hq : q ≫ F = q') :
    precompOf f h ≫ postcomp F hq =
      postcomp F hp ≫ precompOf f (by rw [← hp, reassoc_of% h, hq]) := by
  subst h hp hq
  ext n s
  exact altSlice.obj_ext (Category.assoc _ _ _) rfl

/-- The image of an invertible transformation is invertible. -/
theorem IsInvertibleTransformation.comp_map {K C D : SSet.{u}} {W : K ⊗ Δ[1] ⟶ C}
    (hW : IsInvertibleTransformation W) (F : C ⟶ D) : IsInvertibleTransformation (W ≫ F) :=
  fun k => isInvertibleEdge_of_edge_eq (by
    show F.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ W)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    rfl) ((hW k).map F)

/-- A preserved colimit of the source of an invertible transformation gives one of its target. -/
theorem HasPreservedColimit.of_transformation {K C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {F : C ⟶ D} {W : K ⊗ Δ[1] ⟶ C} (hW : IsInvertibleTransformation W)
    {σ : K ⟶ C} (hσ : ι₁ ≫ W = σ) (h : HasPreservedColimit F (ι₀ ≫ W)) :
    HasPreservedColimit F σ := by
  subst hσ
  obtain ⟨c₀, h₀, h₀'⟩ := h
  have hT := trivialFibrations_precompOf_zero W hW
  obtain ⟨V, hV⟩ := (exists_isStronglyInitial_iff_of_trivialFibration hT).2 ⟨c₀, h₀⟩
  have hq₀ : (ι₀ ≫ W) ≫ F = ι₀ ≫ W ≫ F := Category.assoc _ _ _
  have hq₁ : (ι₁ ≫ W) ≫ F = ι₁ ≫ W ≫ F := Category.assoc _ _ _
  have hV' : IsStronglyInitial ((postcomp F (rfl : W ≫ F = _)).app _ V) := by
    refine (isStronglyInitial_app_iff_of_trivialFibration
      (trivialFibrations_precompOf_zero (W ≫ F) (hW.comp_map F)) _).1 ?_
    rw [← NatTrans.comp_app_apply, ← precompOf_postcomp F ι₀ rfl rfl hq₀, NatTrans.comp_app_apply]
    have := altSlice.quasicategory (ι₀ ≫ W ≫ F)
    exact h₀.app_of_app ((isStronglyInitial_postcomp_congr hq₀ c₀).1 h₀')
      ((isStronglyInitial_app_iff_of_trivialFibration hT V).2 hV)
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_precompOf_one W)
    V).2 hV, (isStronglyInitial_postcomp_congr hq₁ _).2 ?_⟩
  rw [← NatTrans.comp_app_apply, precompOf_postcomp F ι₁ rfl rfl hq₁, NatTrans.comp_app_apply]
  exact (isStronglyInitial_app_iff_of_trivialFibration
    (trivialFibrations_precompOf_one (W ≫ F)) _).2 hV'

end InfinityCat

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C C' : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} C']
  [SimplicialCategory C'] (G : EnrichedFunctor SSet.{v} C C')

/-- A simplicial functor carries the square of a commutative square to that of its image. -/
theorem strictSquare_mapOfEnriched (S : Fin 2 × Fin 2 ⥤ C) :
    strictSquare S ≫ mapOfEnriched G = strictSquare (S ⋙ underlying G) := by
  ext d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched G) d)
    ((squareVertices x).monotone.functor ⋙ S)

variable [∀ X Y : C, KanComplex (sHom X Y)] [Quasicategory (SimplicialNerve C)]
  [∀ X Y : C', KanComplex (sHom X Y)] [Quasicategory (SimplicialNerve C')]
  {a b c d : C} {i : a ⟶ b} {f : a ⟶ c} {p : b ⟶ d} {q : c ⟶ d}

/-- A simplicial functor carrying a strict pushout along which the mapping objects fibre to
another one preserves the colimit of every span equivalent to that of the pushout on both arms. -/
theorem hasPreservedColimit_span_of_invertsEdge (w : i ≫ p = f ≫ q)
    (h : ∀ T : C, IsPullback (eHomWhiskerRight SSet p T) (eHomWhiskerRight SSet q T)
      (eHomWhiskerRight SSet i T) (eHomWhiskerRight SSet f T))
    (hfib : ∀ T : C, Fibration (eHomWhiskerRight SSet i T))
    (h' : ∀ T : C', IsPullback (eHomWhiskerRight SSet ((underlying G).map p) T)
      (eHomWhiskerRight SSet ((underlying G).map q) T)
      (eHomWhiskerRight SSet ((underlying G).map i) T)
      (eHomWhiskerRight SSet ((underlying G).map f) T))
    (hfib' : ∀ T : C', Fibration (eHomWhiskerRight SSet ((underlying G).map i) T)) {e : C}
    {r : b ⟶ e} (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r)) {e' : C} {r' : c ⟶ e'}
    (hr' : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r'))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap (f ≫ r')) :
    HasPreservedColimit (mapOfEnriched G) σ := by
  obtain ⟨W, hW, h₁, hH, h₀⟩ := exists_spanTransformation_of_invertsEdge w hr hr' σ hl hf
  refine HasPreservedColimit.of_transformation hW h₁ ?_
  have hs := isColimitCocone_strictSquare (squareOf w)
    (fun T => by
      rw [squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
      exact h T)
    (fun T => by
      rw [squareOf_first]
      exact hfib T)
  have hs' := isColimitCocone_strictSquare (squareOf w ⋙ underlying G)
    (fun T => by
      simp only [Functor.comp_map]
      rw [squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
      exact h' T)
    (fun T => by
      simp only [Functor.comp_map]
      rw [squareOf_first]
      exact hfib' T)
  obtain ⟨hx, -⟩ := id hs
  have := isIso_restrictTo (p := ι₀ ≫ W) hH.isoPushout.hom (rfl : _ ≫ ι₀ ≫ W = _)
  have := isIso_restrictTo (p := (ι₀ ≫ W) ≫ mapOfEnriched G) hH.isoPushout.hom
    (rfl : _ ≫ (ι₀ ≫ W) ≫ mapOfEnriched G = _)
  refine HasPreservedColimit.of_restrictTo (i := hH.isoPushout.hom) (fun _ _ _ _ => inferInstance)
    (fun _ _ _ _ => inferInstance) ?_
  rw [h₀]
  refine ⟨coconeVertexOf (spanCollapse ≫ strictSquare (squareOf w)) _ rfl hx,
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ rfl hx).1 hs, ?_⟩
  rw [postcomp_app_coconeVertexOf, ← isColimitCocone_iff_isStronglyInitial_coconeVertexOf,
    Category.assoc]
  have e := strictSquare_mapOfEnriched G (squareOf w)
  rw [← NatTrans.comp_app_apply, e]
  exact hs'

/-- **A simplicial functor carrying a strict pushout along which the mapping objects fibre to
another one preserves the colimit of every span equivalent to that of the pushout.** -/
theorem hasPreservedColimit_span (w : i ≫ p = f ≫ q)
    (h : ∀ T : C, IsPullback (eHomWhiskerRight SSet p T) (eHomWhiskerRight SSet q T)
      (eHomWhiskerRight SSet i T) (eHomWhiskerRight SSet f T))
    (hfib : ∀ T : C, Fibration (eHomWhiskerRight SSet i T))
    (h' : ∀ T : C', IsPullback (eHomWhiskerRight SSet ((underlying G).map p) T)
      (eHomWhiskerRight SSet ((underlying G).map q) T)
      (eHomWhiskerRight SSet ((underlying G).map i) T)
      (eHomWhiskerRight SSet ((underlying G).map f) T))
    (hfib' : ∀ T : C', Fibration (eHomWhiskerRight SSet ((underlying G).map i) T)) {e : C}
    {r : b ⟶ e} (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap f) :
    HasPreservedColimit (mapOfEnriched G) σ :=
  hasPreservedColimit_span_of_invertsEdge G w h hfib h' hfib' hr (invertsEdge_id c) σ hl
    (hf.trans (congrArg edgeMap (Category.comp_id f).symm))

end CoherentNerve
