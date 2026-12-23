import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.ClassesOver
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.FurtherNotions.PointCompact.Point
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# Filtered colimits and left fibrations

If a left fibration is classified by a functor to spaces that commutes with filtered colimits, then
every object over a filtered colimit receives an edge from an object over a stage.

## Main results

* `ComplementaryLemmas.exists_edge_over_coconeLeg`
-/

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityFoundations LeftClass

namespace ComplementaryLemmas

/-- Vertices of a left fibration are joined over an edge that carries the class of the first to the
class of the second. -/
theorem exists_edge_of_cls_comp_eq {T C : SSet.{u}} [Quasicategory C] {π : T ⟶ C} {o : T _⦋0⦌}
    (hπ : leftFibrations π) (ho : IsStronglyInitial o) {t t' : T _⦋0⦌} {z z' : C _⦋0⦌}
    (ht : π.app _ t = z) (ht' : π.app _ t' = z') (f : Edge z z')
    (h : cls ho ht ≫ edgeClass f = cls ho ht') : ∃ e : Edge t t', π.app _ e.edge = f.edge := by
  have := hπ.innerFibration
  obtain ⟨s, hs, e, he⟩ := exists_edge_from hπ ht f
  obtain ⟨e', he'⟩ := exists_edge_of_cls_eq hπ ho hs ht' ((cls_comp hπ ho ht hs e f he).trans h)
  exact exists_edge_comp_over π e e' (Edge.CompStruct.compId f) he he'

variable {B E K : SSet.{w + 1}} {p : E ⟶ B} {F : B ⟶ kanComplexNerve.{w}} {q : K ⟶ B}
  {c : (coconeSpace q) _⦋0⦌}

/-- **Objects over filtered colimits come from a stage** in a left fibration that is classified by a
functor commuting with filtered colimits. -/
theorem exists_edge_over_coconeLeg (hF : IsClassifiedBySpaces p F)
    (hF' : InfinityCat.PreservesFilteredColimits.{w} F) (hK : ∀ n, Small.{w} (K.obj n))
    (hK' : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) (hc : SSet.IsColimitCocone c)
    {v : E _⦋0⦌} (hv : p.app _ v = coconeApex c) :
    ∃ (k : K _⦋0⦌) (w : E _⦋0⦌) (e : Edge w v), p.app _ e.edge = (coconeLeg c k).edge := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨hp, χ, hχ, g, hg, hgχ, -⟩ := hF
  have := hp.innerFibration
  have hπ : leftFibrations pointedSpacesProjection.{w} := altSlice.leftFibrations_forget _
  have ho := SatakeTheory.ClassifiedFibration.isStronglyInitial_id kanComplexNerve.point.{w}
  have sq := IsPullback.of_hasPullback F pointedSpacesProjection.{w}
  have hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (pointedSpacesProjection.{w}.app _
      (altSliceUnder.id kanComplexNerve.point.{w})) := ho.1.symm ▸ FurtherNotions.isCardinalCompact_point
  let c' := (coconeSpaceMap F q).app _ c
  have hleg (k : K _⦋0⦌) : (coconeLeg c' k).edge = F.app _ (coconeLeg c k).edge := by
    rw [coconeLeg_edge_eq_component, coconeLeg_edge_eq_component, coconeCylinder_coconeSpaceMap]
    rfl
  -- the point of the value at the apex comes from a stage
  have hy : pointedSpacesProjection.app _ ((pullback.snd F pointedSpacesProjection.{w}).app _
      (χ.app _ v)) = coconeApex c' := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) (χ.app _ v)).symm.trans ?_
    refine Eq.trans (congrArg (F.app _) ?_) (coconeApex_coconeSpaceMap F q c).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hχ (op ⦋0⦌)) v).trans hv
  obtain ⟨k₀⟩ := hK'.nonempty_vertex le_rfl
  obtain ⟨k, α, hα⟩ := hx.exists_coconeLeg_factor hK'
    ((mapsToColimit_iff F c).1 (hF' K hK q c hK' hc)) k₀ (cls ho.2 hy)
  obtain ⟨t, ht, rfl⟩ := exists_cls_eq hπ ho.2 α
  obtain ⟨e, he⟩ := exists_edge_of_cls_comp_eq hπ ho.2 ht hy (coconeLeg c' k) hα
  -- the edge to it, over the leg
  obtain ⟨a, ha, ha'⟩ := exists_app_of_isPullback sq (coconeLeg c k).edge e.edge
    ((hleg k).symm.trans he.symm)
  have hv' : (pullback.fst F pointedSpacesProjection.{w}).app _ (χ.app _ v) = coconeApex c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hχ (op ⦋0⦌)) v).trans hv
  have ha₀ : (classifiedFibration F).δ 0 a = χ.app _ v := by
    refine app_ext_of_isPullback sq ?_ ?_
    · exact (δ_naturality_apply _ 0 a).trans ((congrArg (B.δ 0) ha).trans
        ((coconeLeg c k).tgt_eq.trans hv'.symm))
    · exact (δ_naturality_apply _ 0 a).trans ((congrArg _ ha').trans e.tgt_eq)
  let ε : Edge (g.app _ ((classifiedFibration F).δ 1 a)) (g.app _ (χ.app _ v)) :=
    (Edge.mk a rfl ha₀).map g
  have hε : p.app _ ε.edge = (coconeLeg c k).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌)) a).trans ha
  obtain ⟨-, h, h₀, h₁, hq, -⟩ := CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration hp) hgχ
  obtain ⟨e', he'⟩ := exists_edge_comp_over p ε (MapEdge.component h h₀ h₁ v)
    (Edge.CompStruct.compId (coconeLeg c k)) hε (by
      refine (yonedaEquiv_comp _ p).symm.trans ?_
      rw [Category.assoc, hq, lift_fst_assoc, Category.assoc, hg, hχ, const_comp, hv]
      exact yonedaEquiv_const_one _)
  exact ⟨k, _, e', he'⟩

end ComplementaryLemmas
