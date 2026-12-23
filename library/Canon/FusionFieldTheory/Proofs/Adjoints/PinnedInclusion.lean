/-
Pinned spaces along inclusions of path components.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product

/-!
# Homotopy bicategories along inclusions of path components

A map of bisimplicial spaces that is levelwise an inclusion of path components and contains the
arrows between its points in the second direction gives a map of pinned spaces with the same
properties. So its pseudofunctor of homotopy bicategories is full and faithful on 2-cells.

* `FusionFieldTheory.isComponentInclusion_pinnedMap`, `containsArrows_pinnedMap`
* `FusionFieldTheory.full_faithful_homFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace FusionFieldTheory

/-- Powers of component inclusions are component inclusions. -/
theorem isComponentInclusion_vertexPower_map (a : SimplexCategoryᵒᵖ) {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) : IsComponentInclusion ((vertexPower.obj a).map i) where
  injective l _ _ h := funext fun v => hi.injective l (congrFun h v)
  mem_range := by
    rintro m s w ⟨r, hr⟩
    choose t ht using fun v => hi.mem_range (s v) w ⟨r v, congrFun hr v⟩
    exact ⟨t, funext ht⟩

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}
  (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))

include hψ in
/-- The map of the points of a component inclusion is one, as the spaces of points are
discrete. -/
theorem isComponentInclusion_pointsSpaceMap (b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((pointsSpaceMap (ψ.app (op ⦋0⦌))).app b) where
  injective _ _ _ h := (hψ (op ⦋0⦌) (op ⦋0⦌)).injective _ h
  mem_range _ _ h := h

include hψ in
/-- The map of pinned spaces is levelwise a component inclusion. -/
theorem isComponentInclusion_pinnedMap (a b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion (((pinnedMap ψ).app a).app b) :=
  (hψ a b).hoPullback_map
    (isComponentInclusion_vertexPower_map a (isComponentInclusion_pointsSpaceMap hψ b))
    (isComponentInclusion_vertexPower_map a (hψ (op ⦋0⦌) b))
    (congrArg (fun k => (k.app a).app b) (vertexLeg_naturality ψ))
    (congrArg (fun k => (k.app a).app b) (markLeg_naturality ψ))

include hψ in
/-- The image of the pinned spaces contains the arrows between its points. -/
theorem containsArrows_pinnedMap (harr : ∀ a, ContainsArrows (ψ.app a)) (a : SimplexCategoryᵒᵖ) :
    ContainsArrows ((pinnedMap ψ).app a) := by
  rintro e ⟨s, hs⟩ ⟨t, ht⟩
  have h : ∀ {W : SSet.{u}} (k : ((pinned Y).obj a).obj (op ⦋1⦌) ⟶ W),
      SSet.yonedaEquiv.symm e ≫ k = SSet.const (k.app (op ⦋0⦌) e) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have fst_end : ∀ (δ : ⦋0⦌ ⟶ ⦋1⦌) (r : (((pinned Y').obj a).obj (op ⦋0⦌)) _⦋0⦌),
      (((pinnedMap ψ).app a).app (op ⦋0⦌)).app (op ⦋0⦌) r =
        (((pinned Y).obj a).map δ.op).app (op ⦋0⦌) e →
      ((Y.obj a).map δ.op).app (op ⦋0⦌) ((((pinnedι Y).app a).app (op ⦋1⦌)).app (op ⦋0⦌) e) ∈
        Set.range (((ψ.app a).app (op ⦋0⦌)).app (op ⦋0⦌)) := fun δ r hr =>
    ⟨(((pinnedι Y').app a).app (op ⦋0⦌)).app (op ⦋0⦌) r,
      (congrArg (fun k => ((k.app a).app (op ⦋0⦌)).app (op ⦋0⦌) r)
        (pinnedMap_comp_pinnedι ψ)).symm.trans
      ((congrArg ((((pinnedι Y).app a).app (op ⦋0⦌)).app (op ⦋0⦌)) hr).trans
        (congrArg (fun k => k.app (op ⦋0⦌) e) (((pinnedι Y).app a).naturality δ.op)))⟩
  obtain ⟨x, hx⟩ := harr a _ (fst_end _ s hs) (fst_end _ t ht)
  obtain ⟨r, hr⟩ := IsComponentInclusion.exists_lift_hoPullback (hψ a (op ⦋1⦌))
    (isComponentInclusion_vertexPower_map a (isComponentInclusion_pointsSpaceMap hψ (op ⦋1⦌)))
    (isComponentInclusion_vertexPower_map a (hψ (op ⦋0⦌) (op ⦋1⦌)))
    (congrArg (fun k => (k.app a).app (op ⦋1⦌)) (vertexLeg_naturality ψ))
    (congrArg (fun k => (k.app a).app (op ⦋1⦌)) (markLeg_naturality ψ))
    (SSet.yonedaEquiv.symm e)
    (fun q => ⟨x, hx.trans ((const_app_vertex _ q).symm.trans
      (congrArg (fun k => k.app (op ⦋0⦌) q) (h (((pinnedι Y).app a).app (op ⦋1⦌)))).symm)⟩)
    (fun q => ⟨(((marksLeg Y').app a).app (op ⦋0⦌)).app (op ⦋0⦌) s, by
      refine Eq.trans ?_ ((const_app_vertex _ q).symm.trans
        (congrArg (fun k => k.app (op ⦋0⦌) q) (h (((marksLeg Y).app a).app (op ⦋1⦌)))).symm)
      refine ((congrArg (fun k => k.app (op ⦋0⦌) s) (hoPullback.map_snd _ _ _
        (congrArg (fun k => (k.app a).app (op ⦋0⦌)) (vertexLeg_naturality ψ))
        (congrArg (fun k => (k.app a).app (op ⦋0⦌)) (markLeg_naturality ψ)))).symm.trans
        (congrArg ((((marksLeg Y).app a).app (op ⦋0⦌)).app (op ⦋0⦌)) hs)).trans ?_
      exact congrArg (fun k => k.app (op ⦋0⦌) e)
        (((marksLeg Y).app a).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)⟩)
  exact ⟨SSet.yonedaEquiv r, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hr).trans (Equiv.apply_symm_apply _ _))⟩

include hψ in
/-- **The pseudofunctor of an inclusion of components that contains the arrows between its
points is full and faithful on 2-cells.** -/
theorem full_faithful_homFunctor (harr : ∀ a, ContainsArrows (ψ.app a))
    (hr' : ∀ a, IsSegalSpace (Y'.obj a))
    (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
    (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (a b : MarkedBicat (isMarked_pinned hr' hc')) :
    ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).Full ∧
      ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).Faithful := by
  have hK : ∀ n : ℕ, SSet.KanComplex (((pinned Y).obj (op ⦋1⦌)) _⦋n⦌) :=
    fun n => (isSegalSpace_pinned_row hr _).kanComplex_obj _
  let hW' := isPinned_pinned hr' hc'
  let hW := isPinned_pinned hr hc
  let p := (pinnedMap ψ).app (op ⦋1⦌)
  let L : HoPoint (hW'.segal 1) ⥤ HoPoint (hW.segal 1) := HoPoint.map p
  have hp := isComponentInclusion_pinnedMap hψ (op ⦋1⦌)
  have key : ∀ f g : MarkedArr (isMarked_pinned hr' hc') a b,
      Function.Bijective
        (L.map : ((⟨f.edge⟩ : HoPoint (hW'.segal 1)) ⟶ ⟨g.edge⟩) → _) := fun f g => by
    refine ⟨fun u v e => HoPoint.arrow_injective (hoArrow_map_injective hp hK ?_), fun h => ?_⟩
    · exact ((HoPoint.arrow_map (hZ' := hW.segal 1) p u).symm.trans
        (congrArg (fun t => HoPoint.arrow t) e)).trans
          (HoPoint.arrow_map (hZ' := hW.segal 1) p v)
    · obtain ⟨v, hv, hv', hvh⟩ := exists_hoArrow_lift hp (containsArrows_pinnedMap hψ harr _)
        (HoPoint.arrow h) (x := f.edge) (y := g.edge) rfl rfl
      obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hW'.segal 1) v
        (p := ⟨f.edge⟩) (q := ⟨g.edge⟩) hv hv'
      exact ⟨u, HoPoint.arrow_injective ((HoPoint.arrow_map _ _).trans
        ((congrArg (HoArrow.map p) hu).trans hvh))⟩
  exact ⟨⟨fun {f g} h => (key f g).2 h⟩, ⟨fun {f g} _ _ e => (key f g).1 e⟩⟩

end FusionFieldTheory
