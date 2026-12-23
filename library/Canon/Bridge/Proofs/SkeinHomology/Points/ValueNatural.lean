/-
The values of points at families of planes along maps of surfaces inside larger open subsets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ReadingNatural
import Canon.Bridge.Proofs.SkeinHomology.Points.Value
import Canon.Lemmas.FundamentalGroup.LocalFunctorMap
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.MotionInclusion

/-!
# Points along inclusions

For surfaces inside open subsets of a surface and a map between them over it, the points and
coupons at families of planes correspond along the inclusion of the open subsets, functorially in
paths of families.

## Main definitions

* `RibbonGraphB.pointsValueInclusion`: the comparison.

## Main statements

* `RibbonGraphB.pointsValueInclusion_app`: on colours it is an equality.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w v u vM uS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {r : ℕ} {U U' : Opens M} (hU : U ≤ U')

/-- Points at equal families in a larger open subset. -/
theorem pointsAt_comp_inclusion {g g' : TamePlanes (orientedSurface.{uS} M) r}
    (hg : PlanesWithin U g) (hg' : PlanesWithin U' g') (e : g' = g) :
    pointsAt k θ hθ (C := C) hg ⋙ SkeinCat.inclusion k θ hU = pointsAt k θ hθ hg' := by
  subst e
  exact SkeinCat.pointsOf_comp_inclusion k θ hθ hU _ _

private theorem arrow_mk_map_congr {E E' : Type*} [Category E] [Category E'] (Φ : E ⥤ E')
    {a b c d : E} {f : a ⟶ b} {g : c ⟶ d} (h : Arrow.mk f = Arrow.mk g) :
    Arrow.mk (Φ.map f) = Arrow.mk (Φ.map g) :=
  congrArg Φ.mapArrow.obj h

private theorem arrow_mk_conj {B E : Type*} [Category B] [Category E] {F F₀ G₀ G : B ⥤ E}
    {e' : F ≅ G} (p : F = F₀) {e : F₀ ≅ G₀} (q : G₀ = G)
    (he : e' = eqToIso p ≪≫ e ≪≫ eqToIso q) (X : B) :
    Arrow.mk (e'.hom.app X) = Arrow.mk (e.hom.app X) := by
  subst p q he
  simp

private theorem whiskerRight_eq_conj {B E E' : Type*} [Category B] [Category E] [Category E']
    {G₁ G₂ : B ⥤ E} {Φ : E ⥤ E'} {H₁ H₂ : B ⥤ E'} (η : G₁ ⟶ G₂) (η' : H₁ ⟶ H₂)
    (p : G₁ ⋙ Φ = H₁) (q : G₂ ⋙ Φ = H₂)
    (h : ∀ X, Arrow.mk (Φ.map (η.app X)) = Arrow.mk (η'.app X)) :
    Functor.whiskerRight η Φ = eqToHom p ≫ η' ≫ eqToHom q.symm := by
  subst p q
  ext X
  simpa using Arrow.mk_injective _ _ (h X)

/-- The components of the motion near a family are those of the motion along segments. -/
theorem arrow_mk_nearbyMotion_app {a g h : TamePlanes (orientedSurface.{uS} M) r}
    (haU : PlanesWithin U a) (hgU : PlanesWithin U g) (hhU : PlanesWithin U h)
    (hg : g ∈ nearbyFamilies a) (hh : h ∈ nearbyFamilies a) (X : Fin r → C) :
    Arrow.mk ((nearbyMotion k θ hθ haU hgU hhU hg hh).hom.app X) =
      Arrow.mk ((SkeinCat.chartMotion k θ hθ (pairwiseDisjoint_planeFamily a) haU
        convex_rightFrames ne_zero_of_mem_rightFrames (fun i => (hg i).2)
        fun i => (hh i).2).hom.app X) := by
  have h₀ : nearbyMotion k θ hθ (C := C) haU hgU hhU hg hh =
      eqToIso (chartPoints_frameIn k θ hθ haU hgU hg).symm ≪≫
        SkeinCat.chartMotion k θ hθ (pairwiseDisjoint_planeFamily a) haU
          convex_rightFrames ne_zero_of_mem_rightFrames (fun i => (hg i).2)
          (fun i => (hh i).2) ≪≫ eqToIso (chartPoints_frameIn k θ hθ haU hhU hh) := rfl
  have h₁ := arrow_mk_conj (chartPoints_frameIn k θ hθ haU hgU hg).symm
    (chartPoints_frameIn k θ hθ haU hhU hh) h₀ X
  exact h₁

/-- The motions near a family in a larger open subset. -/
theorem nearbyMap_comp_inclusion {a g h a' g' h' : TamePlanes (orientedSurface.{uS} M) r}
    (haU : PlanesWithin U a) (hgU : PlanesWithin U g) (hhU : PlanesWithin U h)
    (haU' : PlanesWithin U' a') (hgU' : PlanesWithin U' g') (hhU' : PlanesWithin U' h')
    (ea : a' = a) (eg : g' = g) (eh : h' = h) (hg : g ∈ nearbyFamilies a)
    (hh : h ∈ nearbyFamilies a) :
    Functor.whiskerRight (nearbyMap k θ hθ (C := C) haU hgU hhU) (SkeinCat.inclusion k θ hU) =
      eqToHom (pointsAt_comp_inclusion k θ hθ hU hgU hgU' eg) ≫
        nearbyMap k θ hθ haU' hgU' hhU' ≫
          eqToHom (pointsAt_comp_inclusion k θ hθ hU hhU hhU' eh).symm := by
  subst ea eg eh
  rw [nearbyMap_of_mem k θ hθ haU hgU hhU hg hh,
    nearbyMap_of_mem k θ hθ haU' hgU' hhU' hg hh]
  refine whiskerRight_eq_conj _ _ (pointsAt_comp_inclusion k θ hθ hU hgU hgU' rfl)
    (pointsAt_comp_inclusion k θ hθ hU hhU hhU' rfl) fun X => ?_
  exact (arrow_mk_map_congr (SkeinCat.inclusion k θ hU)
      (arrow_mk_nearbyMotion_app k θ hθ haU hgU hhU hg hh X)).trans
    ((SkeinCat.map_chartMotion_inclusion k θ hθ hU (pairwiseDisjoint_planeFamily _) haU
        convex_rightFrames ne_zero_of_mem_rightFrames _ _ X).trans
      (arrow_mk_nearbyMotion_app k θ hθ haU' hgU' hhU' hg hh X).symm)

variable {S S' : Surface.{max uS vM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)
  {ι' : S' ⟶ orientedSurface.{uS} M}
  (hι' : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι' x) ∈ U') {a : S ⟶ S'} (ha : a ≫ ι' = ι)

include ha in
/-- The points at a family and at its image. -/
theorem pointsValue_obj_comp_inclusion (e : TamePlanes S r) :
    (pointsValue k θ hθ (C := C) hι r).obj ⟨e⟩ ⋙ SkeinCat.inclusion k θ hU =
      (pointsValue k θ hθ hι' r).obj ⟨e.postcomp a⟩ :=
  pointsAt_comp_inclusion k θ hθ hU _ _ (postcomp_postcomp _ _ _ ha e)

include ha in
/-- The actions of a path on the points at families and at their images. -/
theorem pointsValue_map_comp_inclusion {e e' : TamePlanes S r} (γ : Path e e') :
    Functor.whiskerRight ((pointsLocal k θ hθ (C := C) hι).toFunctor.map (X := ⟨e⟩) (Y := ⟨e'⟩)
        (Path.Homotopic.Quotient.mk γ)) (SkeinCat.inclusion k θ hU) =
      eqToHom (pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e) ≫
        (pointsLocal k θ hθ hι').toFunctor.map (X := ⟨e.postcomp a⟩) (Y := ⟨e'.postcomp a⟩)
          (Path.Homotopic.Quotient.mk (γ.map (TamePlanes.continuous_postcomp a))) ≫
        eqToHom (pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e').symm :=
  (pointsLocal k θ hθ hι).map_toFunctor_map (pointsLocal k θ hθ hι')
    (f := ⟨fun g => g.postcomp a, TamePlanes.continuous_postcomp a⟩)
    (Φ := (Functor.whiskeringRight (Fin r → C) _ _).obj (SkeinCat.inclusion k θ hU))
    (fun e => pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e)
    (m₁ := fun c => c.postcomp a)
    (fun c x hx => by
      show (x.postcomp a).postcomp ι' ∈ nearbyFamilies ((c.postcomp a).postcomp ι')
      rw [postcomp_postcomp _ _ _ ha x, postcomp_postcomp _ _ _ ha c]
      exact hx)
    (fun c x hx y hy => nearbyMap_comp_inclusion k θ hθ hU
      (planesWithin_postcomp hι c) (planesWithin_postcomp hι x)
      (planesWithin_postcomp hι y) (planesWithin_postcomp hι' (c.postcomp a))
      (planesWithin_postcomp hι' (x.postcomp a)) (planesWithin_postcomp hι' (y.postcomp a))
      (postcomp_postcomp _ _ _ ha c) (postcomp_postcomp _ _ _ ha x)
      (postcomp_postcomp _ _ _ ha y) hx hy) γ

include ha in
/-- The points at families and at their images correspond by equalities, naturally in paths. -/
theorem exists_pointsValueInclusion (r : ℕ) :
    ∃ μ : (pointsValue k θ hθ (C := C) hι).postcomp (SkeinCat.inclusion k θ hU) r ≅
        (pointsValue k θ hθ hι').pullback (DiscSystem.smoothPostMap a) r,
      ∀ (e : TamePlanes S r) (X : Fin r → C), (μ.hom.app ⟨e⟩).app X =
        eqToHom (Functor.congr_obj (pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e) X) :=
  ⟨FundamentalGroupoid.isoOfMap (pointsValue k θ hθ hι r) (pointsValue k θ hθ hι' r)
      ((DiscSystem.smoothPostMap a).toMap r)
      ((Functor.whiskeringRight _ _ _).obj (SkeinCat.inclusion k θ hU))
      (fun e => pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e)
      (fun γ => pointsValue_map_comp_inclusion k θ hθ hU hι hι' ha γ),
    fun e X => (congr_app (FundamentalGroupoid.isoOfMap_app _ _ _ _ _ _ e) X).trans
      (eqToHom_app (pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e) X)⟩

/-- **The comparison of points along an inclusion.** -/
def pointsValueInclusion (r : ℕ) :
    (pointsValue k θ hθ (C := C) hι).postcomp (SkeinCat.inclusion k θ hU) r ≅
      (pointsValue k θ hθ hι').pullback (DiscSystem.smoothPostMap a) r :=
  (exists_pointsValueInclusion k θ hθ hU hι hι' ha r).choose

/-- On colours it is an equality. -/
theorem pointsValueInclusion_app (e : TamePlanes S r) (X : Fin r → C) :
    ((pointsValueInclusion k θ hθ hU hι hι' ha r).hom.app ⟨e⟩).app X =
      eqToHom (Functor.congr_obj (pointsValue_obj_comp_inclusion k θ hθ hU hι hι' ha e) X) :=
  (exists_pointsValueInclusion k θ hθ hU hι hι' ha r).choose_spec e X

end RibbonGraphB

end
