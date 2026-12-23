import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.FreeResolution
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.IteratedShapes
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Colimits from free objects and sifted colimits

Let `F ⊣ G` with `G` conservative and preserving small sifted colimits, which exist in `D`, and
let `C` have small colimits.  The same holds of the quasicategories of functors out of a small
`K`, so a diagram `p : K ⟶ D` is a sifted colimit of diagrams `F ∘ q`.  These have colimits, whose
sifted colimit is a colimit of the diagram on the product of the shapes and hence of `p`.

See more: Lurie, *Higher algebra*, Corollary 3.2.3.3.

## Main results

* `InfinityCat.Adjunction.hasColimitsOfShape_of_siftedColimits`: small colimits in `D`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.DiscreteDiagram (sset)

namespace InfinityCat

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] Adjunction.quasicategory_obj

/-- Composition on the outside commutes with evaluation. -/
theorem ihom_map_comp_evalAt {K X Y : SSet.{u}} (g : X ⟶ Y) (a : K _⦋0⦌) :
    (ihom K).map g ≫ SSet.evalAt Y a = SSet.evalAt X a ≫ g := by
  rw [comp_evalAt, ← Category.id_comp (SSet.evalAt X a), comp_evalAt, Category.assoc,
    ← Category.id_comp ((ihom K).map g), MonoidalClosed.uncurry_natural_right]

/-- Composition on the outside with a conservative map is conservative. -/
theorem isConservative_ihom_map (hG : IsConservative G.hom) (K : SSet.{u}) :
    IsConservative ((ihom K).map G.hom) := fun x y e he => by
  refine (isInvertibleEdge_iff_edge e).2 (isInvertibleEdge_of_components e fun k =>
    (isInvertibleEdge_iff_edge _).1 (hG (e.map (SSet.evalAt D.obj k)) ?_))
  refine isInvertibleEdge_of_edge_eq ?_ (he.map (SSet.evalAt C.obj k))
  exact congrArg (fun φ : (ihom K).obj D.obj ⟶ C.obj => φ.app _ e.edge) (ihom_map_comp_evalAt G.hom k)

/-- Composition on the outside keeps the preservation of colimits of a given shape. -/
theorem preservesColimitsOfShape_ihom_map {J : SSet.{u}} (hJ : HasColimitsOfShape J D.obj)
    (hG : PreservesColimitsOfShape J G.hom) (K : SSet.{u}) :
    PreservesColimitsOfShape J ((ihom K).map G.hom) := fun h x hh => by
  refine isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh.choose) fun k => ?_
  have e := ihom_map_comp_evalAt (K := K) G.hom k
  have e' : (SSet.evalAt C.obj k).app _ (((ihom K).map G.hom).app _ x) =
      G.hom.app _ ((SSet.evalAt D.obj k).app _ x) :=
    congrArg (fun φ : (ihom K).obj D.obj ⟶ C.obj => φ.app _ x) e
  rw [Category.assoc, e, ← Category.assoc, e']
  exact hG _ _ (hh.evalAt (fun k => hJ _) k)

namespace Adjunction

/-- **Small colimits from free objects and sifted colimits.** -/
theorem hasColimitsOfShape_of_siftedColimits (adj : InfinityCat.Adjunction F G)
    (hG : IsConservative G.hom) (hD : HasSmallFillers.{w} D.obj)
    (hC : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K C.obj)
    (hsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K → HasColimitsOfShape K D.obj)
    (hGsift : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → IsSifted K →
      PreservesColimitsOfShape K G.hom) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K D.obj := fun p => by
  have hpair : ∀ n, Small.{w} ((sset (ULift.{u} Bool)).obj n) := fun n => by
    change Small.{w} (ULift.{u} Bool)
    infer_instance
  obtain ⟨J, hJ, Φ, hJsift, hΦ, hfree⟩ := (adj.funQCat K).exists_siftedColimit_free
    (isConservative_ihom_map hG K) (hD.functors hK)
    (hasColimitsOfShape_functors (hC _ hpair))
    (fun L hL hLs => hasColimitsOfShape_functors (hsift L hL hLs))
    (fun L hL hLs => preservesColimitsOfShape_ihom_map (hsift L hL hLs) (hGsift L hL hLs) K)
    (diagramVertex p)
  have hcol := hΦ.evalAt fun k => by
    obtain ⟨c, y, hc₀, hc⟩ := hsift J hJ hJsift (ι₀ ≫ Φ ≫ SSet.evalAt D.obj k)
    exact ⟨c, y, hc₀, hc⟩
  -- the colimits of the columns
  let H : K ⊗ J ⟶ D.obj := MonoidalClosed.uncurry (ι₀ ≫ Φ)
  obtain ⟨Γ, a, hΓ₀, hΓ₁, hΓ⟩ := exists_colimitFamily H fun v => by
    obtain ⟨q, hq⟩ := hfree v
    obtain ⟨h, y, hh₀, hh⟩ := hC K hK (homOfVertex q)
    refine ⟨h ≫ F.hom, F.hom.app _ y, ?_, adj.isColimitCocone_comp hh⟩
    rw [← Category.assoc, hh₀]
    exact (homOfVertex_map F.hom q).symm.trans
      ((congrArg homOfVertex hq).symm.trans (homOfVertex_app_eq (ι₀ ≫ Φ) v))
  -- their sifted colimit, as one of diagrams on the product
  let k : K ⊗ Δ[1] ⟶ (ihom J).obj D.obj := MonoidalClosed.curry
    (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ Γ)
  have hk₁ : ι₁ ≫ k = SSet.const (diagramVertex a) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_const_homOfVertex, homOfVertex_diagramVertex_eq, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    ext d ⟨l, t⟩
    exact congrArg (fun φ : K ⊗ J ⟶ D.obj => φ.app d (t, l)) hΓ₁
  have hk : ∀ v : J _⦋0⦌, IsColimitCocone (k ≫ SSet.evalAt D.obj v)
      ((SSet.evalAt D.obj v).app _ (diagramVertex a)) := fun v => by
    have e : k ≫ SSet.evalAt D.obj v = lift (𝟙 K) (SSet.const v) ▷ Δ[1] ≫ Γ := by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc]
      congr 1
    have e' : (SSet.evalAt D.obj v).app _ (diagramVertex a) = a.app _ v :=
      evalAt_mapVertex a v
    rw [e, e']
    exact hΓ v
  obtain ⟨h₁, z, h₁₀, hz⟩ := hsift J hJ hJsift a
  obtain ⟨h₂, z₂, h₂₀, hz₂⟩ := (exists_isColimitCocone_tensor_iff k hk₁ hk).1
    ⟨h₁, z, h₁₀.trans (homOfVertex_diagramVertex_eq a).symm, hz⟩
  -- back to `K`
  have hswap : SSet.IsCofinal (β_ K J).hom := isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _)
  obtain ⟨h₃, z₃, h₃₀, hz₃⟩ := (KanExtensions.exists_isColimitCocone_iff hswap _).1
    ⟨h₂, z₂, h₂₀, hz₂⟩
  obtain ⟨h₄, z₄, h₄₀, hz₄⟩ := (exists_isColimitCocone_tensor_iff Φ hΦ.choose hcol).2
    ⟨h₃, z₃, h₃₀.trans (by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext d ⟨x, y⟩
      exact congrArg (fun φ : K ⊗ J ⟶ D.obj => φ.app d (x, y)) hΓ₀), hz₃⟩
  exact ⟨h₄, z₄, h₄₀.trans (homOfVertex_diagramVertex_eq p), hz₄⟩

end Adjunction

end InfinityCat
