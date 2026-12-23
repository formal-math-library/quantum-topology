/-
Edges of pinned spaces along weak equivalences and inclusions of path components.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom
import Canon.FusionFieldTheory.Proofs.Adjoints.PinnedInclusion

/-!
# Edges between marks along weak equivalences and inclusions

Along a levelwise weak equivalence of bisimplicial Segal spaces the edges between two marks form
equivalent categories. Along an inclusion of path components an edge between two images is an
image as soon as its point lies in the inclusion.

* `FusionFieldTheory.isEquivalence_homFunctor_of_isWeakEquivalence`
* `FusionFieldTheory.exists_homFunctor_obj_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace FusionFieldTheory

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}
  (hr' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Along a levelwise weak equivalence the edges between two marks form equivalent categories. -/
theorem isEquivalence_homFunctor_of_isWeakEquivalence
    (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))
    (a b : MarkedBicat (isMarked_pinned hr' hc')) :
    ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).IsEquivalence := by
  let hW := isPinned_pinned hr' hc'
  let hW' := isPinned_pinned hr hc
  have hm : ∀ f g : MarkedArr (isMarked_pinned hr' hc') a b, marksOf f.edge = marksOf g.edge :=
    fun f g => (marksOf_edge hr' hc' f).trans (marksOf_edge hr' hc' g).symm
  refine
    { full := ⟨fun {f g} k =>
        exists_pinnedCell_lift hr hr' hψ hW hW' rfl rfl (hm f g) k⟩
      faithful := ⟨fun {f g} _ _ e => pinnedCell_ext hr hr' hψ hW hW' rfl rfl e⟩
      essSurj := ⟨fun e => ?_⟩ }
  · obtain ⟨ω, hω, hπ⟩ := exists_pinnedPoint_lift hr hr' hψ e.edge ![a.mark, b.mark] fun v => by
      rw [marksOf_edge hr hc e]
      fin_cases v <;> rfl
    let f : a ⟶ b := ⟨ω, (marksOf_levelMap _ ω _).trans (congrFun hω 0),
      (marksOf_levelMap _ ω _).trans (congrFun hω 1)⟩
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hW'.segal 1)
      (p := ⟨mapPoint (pinnedMap ψ) ω⟩) (q := e.point) hπ
    exact ⟨f, ⟨isoOfCell i⟩⟩

/-- Along an inclusion of path components an edge between two images whose point lies in the
inclusion is an image. -/
theorem exists_homFunctor_obj_eq (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
    {a b : MarkedBicat (isMarked_pinned hr' hc')}
    (e : (pinnedMarkMap ψ hr' hc' hr hc).obj a ⟶ (pinnedMarkMap ψ hr' hc' hr hc).obj b)
    (he : mapPoint (pinnedι Y) e.edge ∈
      Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    ∃ f : a ⟶ b, ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).obj f = e := by
  have h : ∀ {W : SSet.{u}} (g : ((pinned Y).obj (op ⦋1⦌)).obj (op ⦋0⦌) ⟶ W),
      SSet.yonedaEquiv.symm e.edge ≫ g = SSet.const (g.app (op ⦋0⦌) e.edge) := fun g => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨x, hx⟩ := he
  obtain ⟨r, hr₁⟩ := IsComponentInclusion.exists_lift_hoPullback (hψ (op ⦋1⦌) (op ⦋0⦌))
    (isComponentInclusion_vertexPower_map (op ⦋1⦌)
      (isComponentInclusion_pointsSpaceMap hψ (op ⦋0⦌)))
    (isComponentInclusion_vertexPower_map (op ⦋1⦌) (hψ (op ⦋0⦌) (op ⦋0⦌)))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (vertexLeg_naturality ψ))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (markLeg_naturality ψ))
    (SSet.yonedaEquiv.symm e.edge)
    (fun q => ⟨x, hx.trans ((const_app_vertex _ q).symm.trans
      (congrArg (fun t => t.app (op ⦋0⦌) q)
        (h (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)))).symm)⟩)
    (fun q => ⟨![a.mark, b.mark], by
      refine Eq.trans ?_ ((const_app_vertex _ q).symm.trans (congrArg (fun t => t.app (op ⦋0⦌) q)
        (h (((marksLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)))).symm)
      refine Eq.trans ?_ (marksOf_edge hr hc e).symm
      funext v
      fin_cases v <;> rfl⟩)
  let ω : levelPoint (pinned Y') 1 := SSet.yonedaEquiv r
  have hω : mapPoint (pinnedMap ψ) ω = e.edge := (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hr₁).trans (Equiv.apply_symm_apply _ _))
  have hm : marksOf ω = ![a.mark, b.mark] := funext fun v =>
    (hψ (op ⦋0⦌) (op ⦋0⦌)).injective _ (((marksOf_mapPoint ω v).symm.trans
      ((congrArg (fun t => marksOf t v) hω).trans (congrFun (marksOf_edge hr hc e) v))).trans
        (by fin_cases v <;> rfl))
  exact ⟨⟨ω, (marksOf_levelMap _ ω _).trans (congrFun hm 0),
    (marksOf_levelMap _ ω _).trans (congrFun hm 1)⟩, MarkedArr.ext' hω⟩

end FusionFieldTheory
