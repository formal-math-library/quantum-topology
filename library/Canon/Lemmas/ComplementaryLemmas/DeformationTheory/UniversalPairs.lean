import Canon.Lemmas.DerivedGeometry.AnimatedModule.Limits
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.InfinityCat.Stable.Sign.Families

/-!
# Universal maps into restrictions of animated modules

An animated module is a functor to spaces on pairs of a polynomial algebra and a free module.  Let
`g` be a small diagram of such pairs.  Restriction along `g` preserves small limits, and every map
from a diagram of spaces to the restriction of an animated module factors through one of bounded
size.  So every diagram of spaces has a universal map to the restriction of an animated module.

## Main results

* `ComplementaryLemmas.DeformationTheory.preservesSmallLimits_restriction`
* `ComplementaryLemmas.DeformationTheory.exists_isStronglyInitial_underObjects_restriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.DiscreteDiagram CoherentNerve.Subdiagram
  FoundationalLemmas.SigmaInfinity DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {J : SSet.{u + 1}}

/-- The restriction of animated modules along a diagram of pairs of a polynomial algebra and a free
module. -/
abbrev restriction (g : J ⟶ opIndex (PolynomialModuleCat k)) :
    animatedModules k ⟶ (ihom J).obj SSet.infinityCategoryOfSpaces.{u} :=
  animatedModules.ι k ≫ (pre g).app SSet.infinityCategoryOfSpaces.{u}

/-- Restriction preserves small limits. -/
theorem preservesSmallLimits_restriction (g : J ⟶ opIndex (PolynomialModuleCat k)) :
    InfinityCat.PreservesSmallLimits.{u} (restriction g) :=
  preservesSmallLimits_of_isFinalCone fun L hL p => by
    obtain ⟨c, y, c₁, c₀, hc, hv⟩ := exists_isFinalCone_animatedModules hL p
    refine ⟨c, y, c₁, c₀, hc, isFinalCone_of_evalAt fun j => ?_⟩
    have e : restriction g ≫ SSet.evalAt _ j = animatedModules.ι k ≫ SSet.evalAt _ (g.app _ j) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.pre_app_comp_evalAt _ _ _))
    have h := hv (g.app _ j)
    rw [Category.assoc, ← e] at h
    exact cast (congrArg₂ IsFinalCone (Category.assoc _ _ _).symm
      (congrArg (fun φ => φ.app _ y) e).symm) h

/-- **Every small diagram of spaces has a universal map to the restriction of an animated
module.** -/
theorem exists_isStronglyInitial_underObjects_restriction (hJ : ∀ n, Small.{u} (J.obj n))
    (g : J ⟶ opIndex (PolynomialModuleCat k))
    (U : ((ihom J).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    ∃ v : (underObjects (restriction g) U) _⦋0⦌, IsStronglyInitial v := by
  have hC := hasSmallFillers_spaces.{u}.functors hJ
  have hD : HasSmallFillers.{u} (animatedModules k) :=
    (hasSmallFillers_spaces.functors (small_opIndex _)).fullSubcomplex _
  let P (t : ULift.{u} (PolynomialModuleCat k × PolynomialModuleCat k)) :
      ProductShape (PolynomialModuleCat k) :=
    ⟨_, _, _, PolynomialModuleCat.inl t.down.1 t.down.2, PolynomialModuleCat.inr t.down.1 t.down.2⟩
  let pt (_ : PUnit.{u + 1}) : PolynomialModuleCat k := ⟨⟨0⟩, 0⟩
  obtain ⟨V, hV, hbound⟩ := exists_bounded_transformations g P pt hJ (SSet.homOfVertex U)
  let M : Set ((animatedModules k) _⦋0⦌) := {t | ∀ a, objAt (SSet.homOfVertex t.1) a ∈ V}
  have : Small.{u} M := by
    have := small_diagrams (small_opIndex (PolynomialModuleCat k)) V
    refine small_of_injective (β := {p : opIndex (PolynomialModuleCat k) ⟶
      SimplicialNerve InfinityCat.Kan.{u} // ∀ a, objAt p a ∈ V})
      (f := fun t => ⟨SSet.homOfVertex t.1.1, t.2⟩) fun t t' h => ?_
    refine Subtype.ext (Subtype.ext ?_)
    rw [← SSet.diagramVertex_homOfVertex_eq t.1.1, ← SSet.diagramVertex_homOfVertex_eq t'.1.1]
    exact congrArg SSet.diagramVertex (congrArg Subtype.val h)
  obtain ⟨S, hS, hrep⟩ := exists_small_underObjects_representatives hC (restriction g) U M
  have := underObjects.quasicategory (restriction g) U
  refine exists_isStronglyInitial_of_weaklyInitial hC hD hasSmallLimits_animatedModules
    (preservesSmallLimits_restriction g) S fun x => ?_
  obtain ⟨d, e, rfl⟩ := underObjects.exists_ofEdge_eq x
  have hv : ∀ {K : SSet.{u + 1}} (w : ((ihom K).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌),
      MapEdge.mapVertex (SSet.homOfVertex w) = w := fun w =>
    (Functor.functorHom_ext fun _ _ => rfl).trans (SSet.diagramVertex_homOfVertex_eq w)
  have hR : ∀ (w : (animatedModules k) _⦋0⦌) (q : opIndex (PolynomialModuleCat k) ⟶
      SSet.infinityCategoryOfSpaces.{u}), SSet.homOfVertex w.1 = q →
        MapEdge.mapVertex (g ≫ q) = (restriction g).app _ w := fun w q hq => by
    rw [← hq, ← SSet.homOfVertex_pre_app_vertex, hv]
    rfl
  let e' : Edge (MapEdge.mapVertex (SSet.homOfVertex U))
      (MapEdge.mapVertex (g ≫ SSet.homOfVertex d.1)) :=
    e.ofEq (hv U).symm (hR d _ rfl).symm
  obtain ⟨h, h₀, h₁, hh⟩ := MapEdge.exists_cls_eq (Truncated.HomotopyCategory.homMk e'.toTruncated)
  have hd := (vertex_mem_fullSubcomplex_iff d.1).1 d.2
  obtain ⟨p', H', Q, R, hV', hP', hpt', H₀, H₁, Q₀, Q₁, R₀, R₁, R₀', R₁'⟩ :=
    hbound (SSet.homOfVertex d.1) h h₀ h₁ (fun _ => hd.2 _ _) fun _ => hd.1
  have hp' : SSet.homOfVertex (SSet.diagramVertex p') = p' := SSet.homOfVertex_diagramVertex_eq p'
  let t : (animatedModules k) _⦋0⦌ := ⟨SSet.diagramVertex p', (vertex_mem_fullSubcomplex_iff _).2
    ((congrArg (IsProductPreservingModule k) hp').mpr
      ⟨hpt' PUnit.unit, fun A B => hP' ⟨(A, B)⟩⟩)⟩
  have ht : t ∈ M := fun a => (congrArg (fun q => objAt q a ∈ V) hp').mpr (hV' a)
  obtain ⟨a, ha⟩ := exists_map_ι_eq (x := t) (y := d) ((MapEdge.mapEdge Q Q₀ Q₁).ofEq
    ((congrArg MapEdge.mapVertex hp'.symm).trans (hv _)) (hv _))
  let e₀ : Edge U ((restriction g).app _ t) :=
    (MapEdge.mapEdge H' H₀ H₁).ofEq (hv U) (hR t p' hp')
  obtain ⟨y, hy, ⟨b⟩⟩ := hrep t ht e₀
  have hcls := MapEdge.cls_square R H' (g ▷ Δ[1] ≫ Q) (fst J Δ[1] ≫ SSet.homOfVertex U) h H₀ H₁
    (by rw [ι₀_comp_assoc, Q₀]) (by rw [ι₁_comp_assoc, Q₁]) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    h₀ h₁ R₀ R₁' R₀' R₁
  rw [MapEdge.cls_fst, Category.id_comp, hh] at hcls
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hcls
  obtain ⟨c⟩ := underObjects.nonempty_edge_ofEdge e₀ e a
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s.ofEq rfl ((edge_mapEdge_pre g Q Q₀ Q₁).symm.trans
      (congrArg (fun z : Edge _ _ => ((pre g).app _).app _ z.edge) ha).symm) rfl⟩)
  exact ⟨y, hy, nonempty_edge_trans b c⟩

end ComplementaryLemmas.DeformationTheory

end
