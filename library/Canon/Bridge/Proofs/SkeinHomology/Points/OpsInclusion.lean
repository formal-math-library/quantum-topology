/-
Operations on points at families of planes along inclusions of open subsets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.EqualityComparisons
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigInclusion
import Canon.Bridge.Proofs.SkeinHomology.Points.OpsPlanes
import Canon.Bridge.Proofs.SkeinHomology.Points.ValueNatural

/-!
# Operations along inclusions

Operations on the points at families of planes whose components are the isomorphisms in copies of
the plane, placed inside the planes, commute with the comparisons of points along inclusions.

## Main statements

* `RibbonGraphB.relabelAt_comp_pointsValueInclusion`, `fuseAt_comp_pointsValueInclusion`,
  `unitAt_comp_pointsValueInclusion`: the three squares.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

private theorem arrow_mk_map_congr {D D' : Type*} [Category D] [Category D'] (I : D ⥤ D')
    {P Q P' Q' : D} {f : P ⟶ Q} {g : P' ⟶ Q'} (h : Arrow.mk f = Arrow.mk g) :
    Arrow.mk (I.map f) = Arrow.mk (I.map g) :=
  congrArg I.mapArrow.obj h

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U U' : Opens M} (hU : U ≤ U') {S S' : Surface.{max uS zM} false}
  {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)
  {ι' : S' ⟶ orientedSurface.{uS} M}
  (hι' : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι' x) ∈ U') {a : S ⟶ S'} (ha : a ≫ ι' = ι)
  {r : ℕ}

include ha in
/-- Components inside planes go to components inside the image planes. -/
theorem arrow_mk_map_of_inPlanes {g : TamePlanes S r} {P Q : SkeinCat k θ U (C := C)} {u : P ⟶ Q}
    {P' Q' : SkeinCat k θ U' (C := C)} {u' : P' ⟶ Q'}
    {A B : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : A ⟶ B)
    (hu : Arrow.mk u = Arrow.mk ((SkeinCat.inPlanes k θ
      (pairwiseDisjoint_planeFamily (g.postcomp ι)) (planesWithin_postcomp hι g)).map f))
    (hu' : Arrow.mk u' = Arrow.mk ((SkeinCat.inPlanes k θ
      (pairwiseDisjoint_planeFamily ((g.postcomp a).postcomp ι'))
      (planesWithin_postcomp hι' (g.postcomp a))).map f)) :
    Arrow.mk ((SkeinCat.inclusion k θ hU).map u) = Arrow.mk u' :=
  (arrow_mk_map_congr (SkeinCat.inclusion k θ hU) hu).trans
    ((arrow_mk_map_inPlanes k θ hU (planesWithin_postcomp hι g)
      (planesWithin_postcomp hι' (g.postcomp a)) (postcomp_postcomp _ _ _ ha g) f).trans hu'.symm)

variable (O : Ops (pointsValue k θ hθ hι)) (O' : Ops (pointsValue k θ hθ hι'))

/-- **Renumbering commutes with inclusions.** -/
theorem relabelAt_comp_pointsValueInclusion
    (hR : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : TamePlanes S r) (X : Fin r → C),
      Arrow.mk (O.relabelAt τ e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (e.postcomp ι)) (planesWithin_postcomp hι e)).map
          ((relabelPlanes k θ hθ τ).hom.app (X ∘ τ))))
    (hR' : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : TamePlanes S' r) (X : Fin r → C),
      Arrow.mk (O'.relabelAt τ e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (e.postcomp ι')) (planesWithin_postcomp hι' e)).map
          ((relabelPlanes k θ hθ τ).hom.app (X ∘ τ))))
    (τ : Equiv.Perm (Fin r)) (e : TamePlanes S r) (X : Fin r → C) :
    ((O.postcomp (SkeinCat.inclusion k θ hU)).relabelAt τ e X).hom ≫
        ((pointsValueInclusion k θ hθ hU hι hι' ha r).hom.app ⟨e⟩).app X =
      ((pointsValueInclusion k θ hθ hU hι hι' ha r).hom.app ⟨_⟩).app (X ∘ τ) ≫
        ((O'.pullback (smoothPostMap a)).relabelAt τ e X).hom :=
  relabel_comm_of_arrow_mk_eq O O' (fun r => pointsValueInclusion k θ hθ hU hι hι' ha r)
    (fun _ e X => ⟨_, pointsValueInclusion_app k θ hθ hU hι hι' ha e X⟩) τ e X
    (arrow_mk_map_of_inPlanes k θ hU hι hι' ha _ (hR τ e X) (hR' τ (e.postcomp a) X))

/-- **Fusing commutes with inclusions.** -/
theorem fuseAt_comp_pointsValueInclusion
    (hF : ∀ {r : ℕ} (e : TamePlanes S (r + 1)) (X : Fin (r + 2) → C),
      Arrow.mk (O.fuseAt e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (e.postcomp ι)) (planesWithin_postcomp hι e)).map
          ((fusePlanes k θ hθ r).hom.app X)))
    (hF' : ∀ {r : ℕ} (e : TamePlanes S' (r + 1)) (X : Fin (r + 2) → C),
      Arrow.mk (O'.fuseAt e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (e.postcomp ι')) (planesWithin_postcomp hι' e)).map
          ((fusePlanes k θ hθ r).hom.app X)))
    (e : TamePlanes S (r + 1)) (X : Fin (r + 2) → C) :
    ((O.postcomp (SkeinCat.inclusion k θ hU)).fuseAt e X).hom ≫
        ((pointsValueInclusion k θ hθ hU hι hι' ha (r + 1)).hom.app ⟨e⟩).app
          ((Canon.DiscTuple.merge C r).obj X) =
      ((pointsValueInclusion k θ hθ hU hι hι' ha (r + 2)).hom.app ⟨_⟩).app X ≫
        ((O'.pullback (smoothPostMap a)).fuseAt e X).hom :=
  fuse_comm_of_arrow_mk_eq O O' (fun r => pointsValueInclusion k θ hθ hU hι hι' ha r)
    (fun _ e X => ⟨_, pointsValueInclusion_app k θ hθ hU hι hι' ha e X⟩) e X
    (arrow_mk_map_of_inPlanes k θ hU hι hι' ha _ (hF e X) (hF' (e.postcomp a) X))

/-- **Forgetting commutes with inclusions.** -/
theorem unitAt_comp_pointsValueInclusion
    (hN : ∀ {r : ℕ} (e : TamePlanes S (r + 1)) (X : Fin r → C),
      Arrow.mk (O.unitAt e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (e.postcomp ι)) (planesWithin_postcomp hι e)).map
          ((unitPlanes k θ hθ r).hom.app X)))
    (hN' : ∀ {r : ℕ} (e : TamePlanes S' (r + 1)) (X : Fin r → C),
      Arrow.mk (O'.unitAt e X).hom = Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (e.postcomp ι')) (planesWithin_postcomp hι' e)).map
          ((unitPlanes k θ hθ r).hom.app X)))
    (e : TamePlanes S (r + 1)) (X : Fin r → C) :
    ((O.postcomp (SkeinCat.inclusion k θ hU)).unitAt e X).hom ≫
        ((pointsValueInclusion k θ hθ hU hι hι' ha (r + 1)).hom.app ⟨e⟩).app
          (Fin.cons (𝟙_ C) X) =
      ((pointsValueInclusion k θ hθ hU hι hι' ha r).hom.app ⟨_⟩).app X ≫
        ((O'.pullback (smoothPostMap a)).unitAt e X).hom :=
  unit_comm_of_arrow_mk_eq O O' (fun r => pointsValueInclusion k θ hθ hU hι hι' ha r)
    (fun _ e X => ⟨_, pointsValueInclusion_app k θ hθ hU hι hι' ha e X⟩) e X
    (arrow_mk_map_of_inPlanes k θ hU hι hι' ha _ (hN e X) (hN' (e.postcomp a) X))

end RibbonGraphB

end
