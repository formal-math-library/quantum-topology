import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Underlying
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ModuleColimitCones
import Canon.Lemmas.InfinityCat.LeftModuleColimit
import Canon.Lemmas.InfinityCat.SectionColimitOverBase

/-!
# Colimits of linear functors into a presentably left-tensored infinity-category

Into a presentably left-tensored infinity-category the linear functors and the colimit-preserving
linear functors have colimits of every small shape, computed on the objects of the underlying
infinity-category (Lurie, *Higher algebra*, Corollary 4.2.3.5).  So a cocone of such functors
whose values at those objects are colimit cocones is a colimit cocone.

## Main results

* `InfinityCat.exists_isColimitCocone_linearFunctorsOn`: existence, for a property that passes to
  colimits.
* `InfinityCat.exists_isColimitCocone_cocontinuousLinearFunctors`: the cocontinuous case.
* `InfinityCat.isColimitCocone_linearFunctorsOn_of_evalAt`,
  `InfinityCat.isColimitCocone_cocontinuousLinearFunctors_of_evalAt`: pointwise detection.
* `InfinityCat.preservesColimitsOfShape_cocontinuousLinearFunctorsUnderlying`: restriction to the
  underlying infinity-categories preserves these colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}
  {P : (M ⟶ N) → Prop}

/-- Values of functors that lie in a smaller and in a larger set of functors. -/
theorem lift_homOfLE_uncurry {T : SSet.{u}} {K K' : ((ihom M).obj N).Subcomplex} (hK : K ≤ K')
    (a : T ⟶ M) (h : T ⟶ K) : lift a (h ≫ Subcomplex.homOfLE hK) ≫ MonoidalClosed.uncurry K'.ι =
      lift a h ≫ MonoidalClosed.uncurry K.ι :=
  rfl

section

variable (hM : IsLeftTensored p r) (hN : IsPresentablyLeftTensored.{w} p r')
  (hL : ∀ n, Small.{w} (L.obj n))

include hM hN hL

open relativeCones in
/-- Linear functors into a presentably left-tensored infinity-category have small colimits,
computed on the underlying infinity-categories. -/
theorem exists_isColimitCocone_linearFunctors
    (d : L ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}))
      (x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
          ((linearFunctorsUnderlying p r r' fun _ => True).app _ x) := by
  have hlt := hN.1
  have := hlt.innerFibration
  have := hlt.quasicategory_base
  let π : N ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r' ≫ p
  have : InnerFibration π := hlt.isCoCartesianFibration.1
  have : InnerFibration (r' ≫ p) := hlt.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r' : SSet.{u}) := inferInstance
  let P' : Set (((ihom M).obj N) _⦋0⦌) :=
    {x | IsLinearFunctor p r r' ((homVertexEquiv M N).symm x)}
  have hle : linearFunctorsOn p r r' (fun _ => True) ≤ fullSections r' r P' := inf_le_left
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_fullSections_over
    (p := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) (u := r)
    (E := {e | IsCoCartesianEdge (r ≫ p) e}) (P := P')
    hlt.isIsofibration hlt.isDeltaMonoidal.isCoCartesianFibration hlt.isCoCartesianFibration
    hlt.isCoCartesianEdge_map (IsUnderlyingColimit p)
    (fun z hz => hlt.isInitialOver_toDiagrams z fun z' e he =>
      hN.isUnderlyingColimit_of_isTransportEdge hL z z' e he hz)
    (hN.isUnderlyingColimit_of_isTransportEdge hL) (hN.exists_isUnderlyingColimit hL)
    (fun e he => hM.isCoCartesianEdge_map e he)
    (fun v hv => ⟨fun h e he => h.2 e he, fun h => ⟨by
      rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 hv,
        Equiv.symm_apply_apply], h⟩⟩)
    (d ≫ Subcomplex.homOfLE hle)
  have hge : fullSections r' r P' ≤ linearFunctorsOn p r r' (fun _ => True) :=
    le_inf le_rfl fun _ _ _ => fun _ => trivial
  let iso : (fullSections r' r P' : SSet.{u}) ≅ linearFunctorsOn p r r' (fun _ => True) :=
    { hom := Subcomplex.homOfLE hge, inv := Subcomplex.homOfLE hle }
  refine ⟨h ≫ iso.hom, iso.hom.app _ x, ?_, hh.comp_iso iso, ?_⟩
  · rw [← cancel_mono iso.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      hd]
  refine isColimitCocone_of_evalAt ?_ fun m => ?_
  · exact ι₁_comp_comp_eq_const _ (ι₁_comp_comp_eq_const iso.hom hh.1)
  · obtain ⟨F, hF, -⟩ := hlt.segal 0
    obtain ⟨z, hz, hzc, hza⟩ := hk m.1
    have hF' := hlt.isEquivalence_of_isAssociatedFunctor_zero hF
    let G := linearFunctorsUnderlying p r r' fun _ => True
    have hval : ((h ≫ iso.hom) ≫ G) ≫ SSet.evalAt _ m ≫ (tensoredUnderlying p r').ι =
        coneAt z := by
      rw [hzc, Category.assoc, ← Category.assoc G, restrictToFibre_evalAt, comp_lift_assoc,
        comp_const, Category.comp_id, MonoidalClosed.uncurry_natural_left,
        lift_whiskerLeft_assoc, Category.id_comp]
      exact lift_homOfLE_uncurry hge _ h
    refine (hF'.isColimitCocone_comp_iff ?_).1 (hz 0 F hF _ _
      ((Category.assoc _ _ _).trans hval) ?_)
    · exact ι₁_comp_comp_eq_const _ (ι₁_comp_comp_eq_const G (ι₁_comp_comp_eq_const iso.hom hh.1))
    · refine (congrArg (fun φ : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) ⟶ N =>
        φ.app _ (iso.hom.app _ x)) (restrictToFibre_evalAt
          (hZ := uncurry_linearFunctorsOn_comp (p := p)) m)).trans ?_
      rw [hza]
      refine Eq.trans ?_ (congrArg (fun φ : M ⟶ N => φ.app _ m.1)
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry
          (linearFunctorsOn p r r' (fun _ => True)).ι (iso.hom.app _ x))).symm
      exact congrArg ((MonoidalClosed.uncurry (linearFunctorsOn p r r' (fun _ => True)).ι).app _)
        (Prod.ext (const_app_vertex m.1 (iso.hom.app _ x))
          (const_app_vertex (iso.hom.app _ x) m.1).symm)

/-- Linear functors with a property that colimits of underlying functors keep have small colimits,
computed on the underlying infinity-categories. -/
theorem exists_isColimitCocone_linearFunctorsOn
    (hP : ∀ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}))
      (x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌),
      IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
          ((linearFunctorsUnderlying p r r' fun _ => True).app _ x) →
        (∀ l : L _⦋0⦌, P ((homVertexEquiv M N).symm ((ι₀ ≫ h).app _ l).1)) →
          P ((homVertexEquiv M N).symm x.1))
    (d : L ⟶ (linearFunctorsOn p r r' P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' P : SSet.{u}))
      (x : (linearFunctorsOn p r r' P : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' P)
          ((linearFunctorsUnderlying p r r' P).app _ x) := by
  have hle : linearFunctorsOn p r r' P ≤ linearFunctorsOn p r r' (fun _ => True) :=
    le_inf inf_le_left fun _ _ _ => fun _ => trivial
  obtain ⟨h, x, hd, hh, hu⟩ :=
    exists_isColimitCocone_linearFunctors hM hN hL (d ≫ Subcomplex.homOfLE hle)
  have hx : x.1 ∈ {y | P ((homVertexEquiv M N).symm y)} := hP h x hu fun l =>
    (congrArg (fun φ : L ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) =>
      P ((homVertexEquiv M N).symm (φ.app _ l).1)) hd).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
  obtain ⟨h', x', hd', hcc, hxx, hh'⟩ := exists_isColimitCocone_of_le
    (C' := linearFunctorsOn p r r' P) (C := linearFunctorsOn p r r' (fun _ => True))
    (Q := {y | P ((homVertexEquiv M N).symm y)})
    (le_antisymm (le_inf hle inf_le_right)
      fun _ _ hy => ⟨hy.1.1, hy.2⟩) d
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Subcomplex.ι _) hd)) hh hx
  refine ⟨h', x', hd', hh', ?_⟩
  have e : linearFunctorsUnderlying p r r' P =
      Subcomplex.homOfLE hle ≫ linearFunctorsUnderlying p r r' fun _ => True := by
    apply MonoidalClosed.uncurry_injective
    rfl
  obtain rfl : h' ≫ Subcomplex.homOfLE hle = h := (cancel_mono (Subcomplex.ι _)).1 hcc
  obtain rfl : (Subcomplex.homOfLE hle).app _ x' = x := Subtype.ext hxx
  rw [e, ← Category.assoc]
  exact hu

/-- A colimit, computed on the underlying infinity-categories, of linear functors whose
underlying functors preserve small colimits has the same property. -/
theorem preservesSmallColimits_underlying_of_isColimitCocone
    {h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u})}
    {x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌}
    (hu : IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
      ((linearFunctorsUnderlying p r r' fun _ => True).app _ x))
    (hl : ∀ l : L _⦋0⦌,
      ∃ H : IsLinearFunctor p r r' ((homVertexEquiv M N).symm ((ι₀ ≫ h).app _ l).1),
        SSet.PreservesSmallColimits.{w} H.underlying) :
    ∃ H : IsLinearFunctor p r r' ((homVertexEquiv M N).symm x.1),
      SSet.PreservesSmallColimits.{w} H.underlying := by
  obtain ⟨hqN, hpres⟩ := hN.2.1
  have : InnerFibration (r ≫ p) := hM.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  refine ⟨(linearFunctorsOn_vertex x).1, ?_⟩
  rw [← homOfVertex_linearFunctorsUnderlying]
  refine preservesSmallColimits_of_isColimitCocone (fun T hT => hpres.hasColimitsOfShape hT)
    hL hu fun l => ?_
  obtain ⟨H, hH⟩ := hl l
  rw [← Category.assoc, NatTrans.comp_app_apply, homOfVertex_linearFunctorsUnderlying _ H]
  exact hH

/-- **Colimit-preserving linear functors into a presentably left-tensored infinity-category have
small colimits**, computed on the underlying infinity-categories. -/
theorem exists_isColimitCocone_cocontinuousLinearFunctors
    (d : L ⟶ (cocontinuousLinearFunctors.{w} p r r' : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (cocontinuousLinearFunctors.{w} p r r' : SSet.{u}))
      (x : (cocontinuousLinearFunctors.{w} p r r' : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ cocontinuousLinearFunctorsUnderlying.{w} p r r')
          ((cocontinuousLinearFunctorsUnderlying.{w} p r r').app _ x) :=
  exists_isColimitCocone_linearFunctorsOn (P := fun F =>
      ∃ h : IsLinearFunctor p r r' F, SSet.PreservesSmallColimits.{w} h.underlying) hM hN hL
    (fun _ _ hu hl => preservesSmallColimits_underlying_of_isColimitCocone hM hN hL hu hl) d

/-- Restriction of colimit-preserving linear functors to the underlying infinity-categories
preserves small colimits of the shape. -/
theorem preservesColimitsOfShape_cocontinuousLinearFunctorsUnderlying :
    PreservesColimitsOfShape L (cocontinuousLinearFunctorsUnderlying.{w} p r r') := by
  obtain ⟨hqN, -⟩ := hN.2.1
  exact preservesColimitsOfShape_of_exists _
    (exists_isColimitCocone_cocontinuousLinearFunctors hM hN hL)

/-- A cocone of linear functors with a property that colimits of underlying functors keep is a
colimit cocone when its values at the objects of the underlying infinity-category are. -/
theorem isColimitCocone_linearFunctorsOn_of_evalAt
    (hP : ∀ (h : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}))
      (x : (linearFunctorsOn p r r' (fun _ => True) : SSet.{u}) _⦋0⦌),
      IsColimitCocone (h ≫ linearFunctorsUnderlying p r r' fun _ => True)
          ((linearFunctorsUnderlying p r r' fun _ => True).app _ x) →
        (∀ l : L _⦋0⦌, P ((homVertexEquiv M N).symm ((ι₀ ≫ h).app _ l).1)) →
          P ((homVertexEquiv M N).symm x.1))
    {c : L ⊗ Δ[1] ⟶ (linearFunctorsOn p r r' P : SSet.{u})}
    {y : (linearFunctorsOn p r r' P : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      IsColimitCocone (c ≫ linearFunctorsUnderlying p r r' P ≫
          SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m)
        ((linearFunctorsUnderlying p r r' P ≫
          SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m).app _ y)) :
    IsColimitCocone c y := by
  obtain ⟨hqN, -⟩ := hN.2.1
  have := hN.1.innerFibration
  obtain ⟨h, x, hd, hh, hhu⟩ :=
    exists_isColimitCocone_linearFunctorsOn hM hN hL hP (ι₀ ≫ c)
  refine hh.of_comp_of_reflects
    (fun e he => isInvertibleEdge_of_map_linearFunctorsUnderlying hN.1
      hM.isCoCartesianFibration e he) hhu hd.symm hy ?_
  refine isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hy) fun m => ?_
  rw [Category.assoc]
  exact hc m

/-- **A cocone of colimit-preserving linear functors whose values at the objects of the
underlying infinity-category are colimit cocones is a colimit cocone.** -/
theorem isColimitCocone_cocontinuousLinearFunctors_of_evalAt
    {c : L ⊗ Δ[1] ⟶ (cocontinuousLinearFunctors.{w} p r r' : SSet.{u})}
    {y : (cocontinuousLinearFunctors.{w} p r r' : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      IsColimitCocone (c ≫ cocontinuousLinearFunctorsUnderlying.{w} p r r' ≫
          SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m)
        ((cocontinuousLinearFunctorsUnderlying.{w} p r r' ≫
          SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m).app _ y)) :
    IsColimitCocone c y :=
  isColimitCocone_linearFunctorsOn_of_evalAt (P := fun F =>
      ∃ h : IsLinearFunctor p r r' F, SSet.PreservesSmallColimits.{w} h.underlying) hM hN hL
    (fun _ _ hu hl => preservesSmallColimits_underlying_of_isColimitCocone hM hN hL hu hl) hy hc

end

end InfinityCat
