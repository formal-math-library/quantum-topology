import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpenColimit
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpenSlice
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpensSections

/-!
# Topological chiral homology of a map on families of pieces

The sections over discs and open subsets of a symmetric monoidal map on families of pieces are the
topological chiral homology of its algebra, once the cocone over the cubes of every framed manifold
is a colimit.

## Main results

* `Canon.DiscsAndOpens.isColimitCocone_openCocone_of_sliceCocone`
* `Canon.DiscsAndOpens.isChiralHomologyExtension_sectionOfFrOpLift`
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite InfinityCat InfinityCat.Rectification
open FactorizationHomology (FrFam FrOp Piece CubeCollage)

noncomputable section

namespace InfinityCat.Rectification

variable {X : SSet.{0}} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

open Canon Canon.RelativeExtension in
/-- Colimit cocones of sections of equal lifts. -/
theorem isColimitCylinder_sectionOfLift_congr {b b' : X ⟶ nerve SegalGamma}
    {g g' : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve)
    (hg' : g' ≫ elementsBase q = SSet.uliftFunctor.map b' ≫ segalNerve) (eb : b = b') (eg : g = g')
    {P : (SSet.uliftFunctor.{u, 0}.obj X) _⦋0⦌ → Prop}
    {x x' : (SSet.uliftFunctor.{u, 0}.obj X) _⦋0⦌} (ex : x = x') {c : SegalGamma}
    (h : vertexObj (upMap.{u} b) x ⟶ c) (h' : vertexObj (upMap.{u} b') x' ⟶ c) (eh : HEq h h') :
    SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} b) (P := P) (PartialSection.ofSection (sectionOfLift b g hg)) x h)
        (vertexValue (upMap.{u} b) (PartialSection.ofSection (sectionOfLift b g hg)) x h) ↔
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u} b') (P := P) (PartialSection.ofSection (sectionOfLift b' g' hg'))
          x' h')
        (vertexValue (upMap.{u} b') (PartialSection.ofSection (sectionOfLift b' g' hg'))
          x' h') := by
  subst eb eg ex
  obtain rfl := eq_of_heq eh
  exact Iff.rfl

end InfinityCat.Rectification
namespace Canon.DiscsAndOpens

open RelativeExtension

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  {S : SymmetricMonoidalQuasicategory.{u + 1}}
  {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}

/-- A colimit cocone on the slice over an open subset gives one at that open subset. -/
theorem isColimitCocone_openCocone_of_sliceCocone {A : DiscAlgebra n S}
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    (U : TopologicalSpace.Opens M.carrier)
    (h : SSet.IsColimitCylinder
      (sliceCocone (upMap.{u + 1} (toGamma M).toNerve) (P := IsDiscVertex M)
        (PartialSection.ofSection H) (openPoint M U) (c := SegalGamma.mk 1) (𝟙 _))
      (vertexValue (upMap.{u + 1} (toGamma M).toNerve)
        (PartialSection.ofSection H) (openPoint M U) (c := SegalGamma.mk 1) (𝟙 _))) :
    SSet.IsColimitCocone_o (A.openCocone H hr U) := by
  have : SSet.Quasicategory (S.diagram.obj (SegalGamma.mk 1)) := S.isQuasicategory _
  have : Mono (discsInSlice.{u + 1} M U) :=
    SSet.rightAnodyne_le_monomorphisms _ (rightAnodyne_discsInSlice M U)
  have hv : vertexValue (upMap.{u + 1} (toGamma M).toNerve)
      (PartialSection.ofSection H) (openPoint M U) (c := SegalGamma.mk 1) (𝟙 _) =
        openValue H U := by
    refine (PartialSection.ofSection_val H _).trans ?_
    exact (congrArg (fun f ↦ (S.diagram.map f).app (op ⦋0⦌) (H.app (openVertex M U)))
      (lastHom_mk _ _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) _) _)
  have h' : SSet.IsColimitCylinder (discsCylinder H U) (openValue H U) :=
    (congrArg₂ SSet.IsColimitCylinder (discsInSlice_sliceCocone M U H) hv).mp
      ((SSet.IsColimitCylinder.precomp_iff_rightAnodyne
        (ι₁_comp_sliceCocone (P := IsDiscVertex M) (PartialSection.ofSection H)
          (openPoint.{u + 1} M U) (c := SegalGamma.mk 1) (𝟙 _))
        (discsInSlice.{u + 1} M U) (rightAnodyne_discsInSlice.{u + 1} M U)).2 h)
  have h₀ : SSet.ι₀ ≫ discsCylinder H U = A.discsDiagram (M.restrictOpen U) := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    exact DiscAlgebra.pushedValue_coneSimplex_zero hr p.down _ fun _ ↦ rfl
  let L : SSet.Homotopy (A.discsDiagram (M.restrictOpen U)) (SSet.const (openValue H U)) :=
    { h := discsCylinder H U
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := h₀
      h₁ := ι₁_discsCylinder H U }
  have e : SSet.coconeSpace_o.ofHomotopy L = A.openCocone H hr U :=
    SSet.CoconeSimplex.ext rfl rfl
  exact e ▸ (SSet.isColimitCylinder_iff L).1 h'

end Canon.DiscsAndOpens

namespace FactorizationHomology.FrOp

variable (n : ℕ)

/-- Families of pieces of the lowest universe over pointed finite sets. -/
abbrev baseMap : FrOp.{0} n ⟶ nerve Canon.SegalGamma :=
  CubeCollage.ofFrOp n ≫ (CubeCollage.toGamma n).toNerve

/-- Families of pieces of the lowest universe in the universe `u`. -/
abbrev upMapUniv : SSet.uliftFunctor.{u, 0}.obj (FrOp.{0} n) ⟶ FrOp.{u} n :=
  SSet.uliftFunctor.map (CubeCollage.ofFrOp n) ≫ CubeCollage.upToFrOp.{u} n

/-- Families of pieces in another universe keep the map to pointed sets. -/
theorem upMapUniv_proj :
    upMapUniv.{u} n ≫ FrOp.proj n = SSet.uliftFunctor.map (baseMap n) ≫ segalNerve.{u} :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) CubeCollage.upToFrOp_proj).trans (Category.assoc _ _ _).symm)

/-- Forgetting the sides of the collage, seen in another universe. -/
theorem uliftMap_toFrOp_upMapUniv :
    SSet.uliftFunctor.{u, 0}.map (CubeCollage.toFrOp n) ≫ upMapUniv.{u} n =
      CubeCollage.upToFrOp n :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun S ↦
    congrArg (fun T ↦ EnrichedFunctor.comp SSet T CubeCollage.liftFunctor)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (CubeCollage.ofFrOp_toFrOp (n := n)) d)
        ((CubeCollage.toFrOp n).app d S.down))

variable {n} {N r : ℕ} (M : Canon.FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
  (L : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- Discs and open subsets as families, seen in another universe. -/
theorem uliftMap_toFrOp_discsAndOpens :
    SSet.uliftFunctor.{u, 0}.map (Canon.DiscsAndOpens.toFrOp M L hL) ≫ upMapUniv.{u} n =
      Canon.DiscsAndOpens.upToFrOp M L hL :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun S ↦
    congrArg (fun T ↦ EnrichedFunctor.comp SSet T CubeCollage.liftFunctor)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (CubeCollage.ofFrOp_toFrOp (n := n)) d)
        ((Canon.DiscsAndOpens.toFrOp M L hL).app d S.down))

end FactorizationHomology.FrOp

namespace Canon.DiscsAndOpens

open RelativeExtension
open FactorizationHomology.FrOp (baseMap upMapUniv upMapUniv_proj)

variable {n N r : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
  (L : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)
  {V : SSet.{u + 1}} {q : V ⟶ InfinityCat.NFin.{u + 1}} (hq : IsSymmetricMonoidal q)
  {F : FrOp.{u + 1} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
  {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F)

/-- A lift with colimit cocones on the cubes over every framed manifold gives topological chiral
homology. -/
theorem isChiralHomologyExtension_sectionOfFrOpLift
    (hcubes : ∀ G : FactorizationHomology.FramedManifold n,
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (CubeCollage.toGamma n).toNerve)
          (P := fun v ↦ CubeCollage.IsCubesVertex v.down)
          (PartialSection.ofSection (sectionOfLift (CubeCollage.toGamma n).toNerve
            (CubeCollage.upToFrOp n ≫ Fl) (lift_comp_base hF hl CubeCollage.upToFrOp_proj)))
          ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr G))⟩ (c := SegalGamma.mk 1) (𝟙 _))
        (vertexValue (upMap.{u + 1} (CubeCollage.toGamma n).toNerve)
          (PartialSection.ofSection (sectionOfLift (CubeCollage.toGamma n).toNerve
            (CubeCollage.upToFrOp n ≫ Fl) (lift_comp_base hF hl CubeCollage.upToFrOp_proj)))
          ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr G))⟩ (c := SegalGamma.mk 1) (𝟙 _))) :
    (LittleDiscs.algebraOfLift hq hF hl).IsChiralHomologyExtension M
      (sectionOfFrOpLift M L hL hF hl) := by
  refine DiscAlgebra.IsChiralHomologyExtension.of_openCocone
    (sectionOfFrOpLift_inclDiscs M L hL hq hF hl)
    (isEquivalenceEdge_sectionOfFrOpLift_ofOpens M L hL hq hF hl) fun U ↦ ?_
  refine isColimitCocone_openCocone_of_sliceCocone _ U ?_
  let Θ := sectionOfLift (baseMap n) (upMapUniv.{u + 1} n ≫ Fl)
    (lift_comp_base hF hl (upMapUniv_proj n))
  refine (InfinityCat.Rectification.isColimitCylinder_sectionOfLift_congr
    (g := SSet.uliftFunctor.map (toFrOp M L hL) ≫ upMapUniv.{u + 1} n ≫ Fl)
    (lift_comp_base hF hl (X := nerve M) (j := SSet.uliftFunctor.map (toFrOp M L hL) ≫ upMapUniv n)
      (b := toFrOp M L hL ≫ baseMap n) (by
        rw [Category.assoc, upMapUniv_proj, Functor.map_comp, Category.assoc]))
    (lift_comp_base hF hl (upToFrOp_proj M L hL))
    (toFrOp_ofFrOp_toGamma L hL)
    (by rw [← Category.assoc, FactorizationHomology.FrOp.uliftMap_toFrOp_discsAndOpens])
    rfl _ _ HEq.rfl).1 ((isColimitCylinder_cubes_iff_discs
    (S := InfinityCat.Rectification.symmetricMonoidal hq) (b := baseMap n) M L hL Θ U
    (c := SegalGamma.mk 1) (𝟙 _) (𝟙 _) HEq.rfl).1 ?_)
  exact (InfinityCat.Rectification.isColimitCylinder_sectionOfLift_congr
    (g := SSet.uliftFunctor.map (CubeCollage.toFrOp n) ≫ upMapUniv.{u + 1} n ≫ Fl)
    (lift_comp_base hF hl (j := SSet.uliftFunctor.map (CubeCollage.toFrOp n) ≫ upMapUniv n)
      (b := CubeCollage.toFrOp n ≫ baseMap n) (by
        rw [Category.assoc, upMapUniv_proj, Functor.map_comp, Category.assoc]))
    (lift_comp_base hF hl CubeCollage.upToFrOp_proj)
    FactorizationHomology.CubeCollage.ofFrOp_toFrOp_toGamma
    (by rw [← Category.assoc, FactorizationHomology.FrOp.uliftMap_toFrOp_upMapUniv])
    rfl _ _ HEq.rfl).2 (hcubes _)

end Canon.DiscsAndOpens
