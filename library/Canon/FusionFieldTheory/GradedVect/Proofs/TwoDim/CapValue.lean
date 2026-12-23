/-
The cap of a theory of the plane is determined by its point in the fibre over the theory of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveRegular
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner
import Canon.FusionFieldTheory.Proofs.Components.StrictHom

/-!
# Caps of theories of the plane in one fibre

The faces of the boundary of a cap on top lie over one level of the last time and the other faces
have no points. So the boundary lies in the union of these two parts, and theories see this union
as the products of coloured curves. Hence two theories of the plane which agree on both parts and
share a component of the fibre over their theory of curves have caps in one component of the fibre
over their common boundary. This applies to the pullback of an oriented theory which reads cuts.

## Main results

* `FusionFieldTheory.TwoDim.π₀_mk_strictVertex_planeCap_eq`: **equal caps.**
* `FusionFieldTheory.TwoDim.π₀_mk_strictVertex_positiveCap_eq`: for oriented theories.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism CobordismLow
open CobordismLow.Local (Sub part part_mono model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices OnTop forgetLast appendLast
  appendLastAdjunction)
open CobordismLow.DimensionTwo.DualPart (cornerBoundaryMap)
open CobordismGeneral.Values (planeCap planeCapBoundary planeCapBoundary_ι)
open FusionFieldTheory.RotationSphere (fieldsFibre restrictFields forgetColourTheory regularFields
  regularFields_ι fieldProduct)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

open Extension (Signs frameAt levelInclusion orientedSlice)

/-- The bordisms over one level and those without points. -/
abbrev planeUnion : Sub planeRegular.toDiagram :=
  Sub.union emptyPlane (Sub.range planeInclusion)

/-- The bordisms over one level among those of the union. -/
abbrev toPlaneUnion : forgetLast ⋙ appendLast ⋙ planeRegular.toDiagram ⟶ planeUnion.toDiagram :=
  Sub.lift planeInclusion planeUnion fun z ↦ Or.inr ⟨z, rfl⟩

/-- Values on the union are equal when they agree on both parts. -/
theorem eq_of_precomp_planeUnion {Z : Local.Diagram 2}
    {x y : (mapSpace planeUnion.toDiagram Z) _⦋0⦌}
    (hl : (mapSpace.precomp toPlaneUnion Z).app (op ⦋0⦌) x =
      (mapSpace.precomp toPlaneUnion Z).app (op ⦋0⦌) y)
    (he : (mapSpace.precomp (Sub.homOfLE (show emptyPlane ≤ planeUnion from
        fun _ _ _ h ↦ Or.inl h)) Z).app (op ⦋0⦌) x =
      (mapSpace.precomp (Sub.homOfLE (show emptyPlane ≤ planeUnion from
        fun _ _ _ h ↦ Or.inl h)) Z).app (op ⦋0⦌) y) :
    x = y := by
  have := mono_planeInclusion
  exact Limits.Types.ext_of_isPullback
    ((Canon.mapSpace.isPullback_precomp (isPushout_union planeInclusion emptyPlane) Z).map
      ((evaluation _ _).obj (op ⦋0⦌))) he hl

/-- A face of the boundary of the cap on top lies over one level. -/
theorem mem_range_planeCapBoundary (s : directionSimplices _⦋0⦌) {d : Local.Index 2}
    {L : SimplexCategoryᵒᵖ} (z : ((part Local.cornerBoundary).toDiagram.obj d).obj L)
    (hz : OnTop (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) :
    (Sub.range planeInclusion).Mem (((planeCapBoundary s).app d).app L z) := by
  let ε := appendLastAdjunction.counit.app d
  obtain ⟨⟨ρ, hρ⟩⟩ := (Extension.isSplitMono_counit d).exists_splitMono
  have hU : appendLastAdjunction.unit.app (forgetLast.obj d) ≫ forgetLast.map ε = 𝟙 _ :=
    appendLastAdjunction.right_triangle_components d
  have hg : forgetLast.map (ρ ≫ ε) = 𝟙 _ := by
    have h : forgetLast.map ε ≫ forgetLast.map ρ = 𝟙 _ := by
      rw [← forgetLast.map_comp, hρ, forgetLast.map_id]
    refine (forgetLast.map_comp _ _).trans (Eq.trans (congrArg (· ≫ forgetLast.map ε) ?_) hU)
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ forgetLast.map ρ) hU.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg
        (appendLastAdjunction.unit.app (forgetLast.obj d) ≫ ·) h).trans (Category.comp_id _))))
  have e : z.1 ≫ ρ ≫ ε = z.1 := by
    refine CobordismLow.Slices.index_hom_ext ?_ fun i x ↦ ?_
    · exact (congrArg (z.1.1 ≫ ·) (congrArg Prod.fst hg :)).trans (Category.comp_id _)
    · match i, x with
      | 0, x =>
        exact (Local.vertexMap_comp z.1 (ρ ≫ ε) 0 x).trans
          (congrArg (fun f ↦ Local.vertexMap z.1 0 ((f.2.unop 0).toOrderHom x)) hg)
      | 1, x => exact Fin.ext ((hz.comp (ρ ≫ ε) x).trans (hz x).symm)
  let w := ((part Local.cornerBoundary).toDiagram.map ρ).app L z
  generalize planeCapBoundary s = P
  refine ⟨(P.app _).app L w, ?_⟩
  have hw : ((part Local.cornerBoundary).toDiagram.map ε).app L w = z :=
    Subtype.ext ((Category.assoc _ _ _).trans e)
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (P.naturality ε) L) w
  exact hn.symm.trans (congrArg ((P.app d).app L) hw)

/-- The boundary of the cap in the union. -/
def planeCapUnion (s : directionSimplices _⦋0⦌) :
    (part Local.cornerBoundary).toDiagram ⟶ planeUnion.toDiagram :=
  Sub.lift (planeCapBoundary s) planeUnion fun {d _} z ↦
    if h : OnTop (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d) then
      Or.inr (mem_range_planeCapBoundary s z h)
    else Or.inl (mem_emptyPlane_planeCapBoundary s z h)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Theories see the union as the products of coloured curves. -/
theorem isWeakEquivalence_precomp_planeUnion (hC : IsSymmetricMonoidalComplete C) :
    HigherCat.IsWeakEquivalence (mapSpace.precomp
      (Functor.whiskerLeft forgetLast planeLevel ≫ toPlaneUnion) (model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  rw [Canon.mapSpace.precomp_comp]
  exact ((Bridge.isWeakEquivalence_iff _).1 (isLocal_planeUnion.isWeakEquivalence hT)).comp
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_planeLevel_app (forgetLast.obj d)))
      (Local.isInjectivelyFibrant_model hT)))

/-- Equal vertices give equal points of the fibre. -/
theorem strictVertex_congr {Y R : SSet.{0}} (f : Y ⟶ R) {r₀ : R _⦋0⦌} {y y' : Y _⦋0⦌}
    (e : y = y') (hy : f.app (op ⦋0⦌) y = r₀) (hy' : f.app (op ⦋0⦌) y' = r₀) :
    strictVertex f y hy = strictVertex f y' hy' := by
  subst e
  rfl

/-- A map of fibres keeps components of strict vertices. -/
theorem π₀_mk_strictVertex_map {Y R Y' R' : SSet.{0}} {f : Y ⟶ R} {f' : Y' ⟶ R'} (a : Y ⟶ Y')
    (c : R ⟶ R') (w : f ≫ c = a ≫ f') {r₀ : R _⦋0⦌} {r₁ : R' _⦋0⦌}
    (hr : c.app (op ⦋0⦌) r₀ = r₁) {y y' : Y _⦋0⦌} {hy : f.app (op ⦋0⦌) y = r₀}
    {hy' : f.app (op ⦋0⦌) y' = r₀} (h : SSet.π₀.mk (strictVertex f y' hy') =
      SSet.π₀.mk (strictVertex f y hy))
    (ha : f'.app (op ⦋0⦌) (a.app (op ⦋0⦌) y) = r₁)
    (ha' : f'.app (op ⦋0⦌) (a.app (op ⦋0⦌) y') = r₁) :
    SSet.π₀.mk (strictVertex f' (a.app (op ⦋0⦌) y') ha') =
      SSet.π₀.mk (strictVertex f' (a.app (op ⦋0⦌) y) ha) := by
  have w' : (SSet.const r₀ : Δ[0] ⟶ R) ≫ c = 𝟙 _ ≫ SSet.const r₁ := by
    rw [Category.id_comp, SSet.const_comp, hr]
  have h' := congrArg (SSet.mapπ₀ (hoPullback.map a (𝟙 _) c w w')) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, map_strictVertex a c w w' y' hy' ha',
    map_strictVertex a c w w' y hy ha] at h'

/-- A weak equivalence of the bases reflects components of strict vertices. -/
theorem π₀_mk_strictVertex_eq_of_isWeakEquivalence {Y U R : SSet.{0}} [SSet.KanComplex Y]
    [SSet.KanComplex U] [SSet.KanComplex R] {q : Y ⟶ U} {f : Y ⟶ R} (k : U ⟶ R)
    (hk : HigherCat.IsWeakEquivalence k) (w : q ≫ k = f) {y y' : Y _⦋0⦌}
    (hq : q.app (op ⦋0⦌) y' = q.app (op ⦋0⦌) y) {r₀ : R _⦋0⦌} (hy : f.app (op ⦋0⦌) y = r₀)
    (hy' : f.app (op ⦋0⦌) y' = r₀)
    (h : SSet.π₀.mk (strictVertex f y' hy') = SSet.π₀.mk (strictVertex f y hy)) :
    SSet.π₀.mk (strictVertex q y' hq) = SSet.π₀.mk (strictVertex q y rfl) := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have w₁ : q ≫ k = 𝟙 Y ≫ f := by rw [Category.id_comp, w]
  have w₂ : (SSet.const (q.app (op ⦋0⦌) y) : Δ[0] ⟶ U) ≫ k = 𝟙 _ ≫ SSet.const r₀ := by
    rw [Category.id_comp, SSet.const_comp, ← NatTrans.comp_app_apply, w, hy]
  refine (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hk w₁ w₂).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, map_strictVertex (𝟙 Y) k w₁ w₂ y' hq hy',
    map_strictVertex (𝟙 Y) k w₁ w₂ y rfl hy]
  exact h

variable {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}

/-- **Equal caps.** Two theories of the plane over one theory of curves on the nose, equal on the
bordisms over one level and on those without points and in one component of the fibre, have caps
with one boundary and in one component of the fibre over it. -/
theorem π₀_mk_strictVertex_planeCap_eq (hC : IsSymmetricMonoidalComplete C)
    (t t' : (mapSpace (fieldBord (frameType 2 2)) (model C)) _⦋0⦌)
    (hl : (mapSpace.precomp (planeInclusion ≫ planeRegular.ι) (model C)).app (op ⦋0⦌) t' =
      (mapSpace.precomp (planeInclusion ≫ planeRegular.ι) (model C)).app (op ⦋0⦌) t)
    (he : (mapSpace.precomp (emptyPlane.ι ≫ planeRegular.ι) (model C)).app (op ⦋0⦌) t' =
      (mapSpace.precomp (emptyPlane.ι ≫ planeRegular.ι) (model C)).app (op ⦋0⦌) t)
    (ht : (restrictFields C).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) t) =
      (forgetColourTheory C).app (op ⦋0⦌) u)
    (ht' : (restrictFields C).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) t') =
      (forgetColourTheory C).app (op ⦋0⦌) u)
    (h : SSet.π₀.mk (strictVertex (restrictFields C) _ ht' : (fieldsFibre C u) _⦋0⦌) =
      SSet.π₀.mk (strictVertex (restrictFields C) _ ht))
    (s : directionSimplices _⦋0⦌)
    {B : (mapSpace (part Local.cornerBoundary).toDiagram (model C)) _⦋0⦌}
    (hc : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) t) = B) :
    ∃ hc' : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
        ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) t') = B,
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc') =
        SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc) := by
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X (model C)) :=
    Canon.mapSpace.kanComplex hZ
  let q := mapSpace.precomp (planeUnion.ι ≫ planeRegular.ι) (model C)
  have hq : q.app (op ⦋0⦌) t' = q.app (op ⦋0⦌) t := by
    refine eq_of_precomp_planeUnion ?_ ?_
    · rw [precomp_precomp_app, precomp_precomp_app]
      exact hl
    · rw [precomp_precomp_app, precomp_precomp_app]
      exact he
  have hB : ∀ x, (mapSpace.precomp (planeCapUnion s) (model C)).app (op ⦋0⦌) (q.app _ x) =
      (cornerBoundaryMap (model C)).app (op ⦋0⦌)
        ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) x) := fun x ↦ by
    rw [precomp_precomp_app, precomp_precomp_app, ← planeCapBoundary_ι]
    rfl
  have hc' : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) t') = B := by
    rw [← hB, hq, hB, hc]
  refine ⟨hc', ?_⟩
  let e := Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)
  let e₁ := Bridge.coherentNatIso (CobordismLow.Slices.colouredFields Directions)
    (Functor.uncurry.obj C)
  let r₀ := e₁.hom.app (op ⦋0⦌) ((forgetColourTheory C).app (op ⦋0⦌) u)
  have hnat : restrictFields C ≫ e₁.hom =
      e.hom ≫ mapSpace.precomp fieldProduct (model C) :=
    Bridge.precomp_coherentNatIso fieldProduct (Functor.uncurry.obj C)
  have hback : ∀ x, e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x) = x := fun x ↦
    congrArg (fun f ↦ f.app (op ⦋0⦌) x) e.inv_hom_id
  have hr : ∀ x, (restrictFields C).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x) =
      (forgetColourTheory C).app (op ⦋0⦌) u →
        (mapSpace.precomp fieldProduct (model C)).app (op ⦋0⦌) x = r₀ := fun x hx ↦
    (congrArg ((mapSpace.precomp fieldProduct (model C)).app (op ⦋0⦌)) (hback x).symm).trans
      ((congrArg (fun f ↦ f.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x)) hnat).symm.trans
        (congrArg (e₁.hom.app (op ⦋0⦌)) hx))
  have h₁ := π₀_mk_strictVertex_map e.hom e₁.hom hnat (r₁ := r₀) rfl h
    ((congrArg _ (hback t)).trans (hr t ht)) ((congrArg _ (hback t')).trans (hr t' ht'))
  rw [strictVertex_congr _ (hback t') _ (hr t' ht'),
    strictVertex_congr _ (hback t) _ (hr t ht)] at h₁
  have hk : (Functor.whiskerLeft forgetLast planeLevel ≫ toPlaneUnion) ≫
      planeUnion.ι ≫ planeRegular.ι = fieldProduct := by
    rw [← regularFields_ι, ← planeLevel_planeInclusion, Category.assoc]
    rfl
  have h₂ := π₀_mk_strictVertex_eq_of_isWeakEquivalence _
    (isWeakEquivalence_precomp_planeUnion hC)
    (show q ≫ _ = mapSpace.precomp fieldProduct (model C) by
      rw [← Canon.mapSpace.precomp_comp, hk]) hq (hr t ht) (hr t' ht') h₁
  refine π₀_mk_strictVertex_map (mapSpace.precomp (planeCap s) (model C))
    (mapSpace.precomp (planeCapUnion s) (model C)) ?_ ((hB t).trans hc) h₂ hc hc'
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, ← planeCapBoundary_ι]
  rfl

/-- **The cap of an oriented theory which reads cuts** is that of any theory of the plane over the
same theory without critical points whose point of the fibre is in the component of its vertex. -/
theorem π₀_mk_strictVertex_positiveCap_eq (hC : IsSymmetricMonoidalComplete C)
    {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
    (hg : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {t : fieldBord (frameType 2 2) ⟶ model C} (htg : planeRegular.ι ≫ t = g)
    (ht : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory C).app (op ⦋0⦌) u)
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌}
    (hW : (mapSpace.precomp levelInclusion (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice) (model C)).app
        (op ⦋0⦌) ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u))
    (hWe : (mapSpace.precomp orientedEmpty.ι (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model C)).app (op ⦋0⦌)
        (mapSpace.ofHom π))
    {v' : (fieldsFibre C u) _⦋0⦌}
    (hv' : (fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v' =
      (positiveVertices C).app (op ⦋0⦌) W)
    (h : SSet.π₀.mk v' = SSet.π₀.mk (strictVertex (restrictFields C) _ ht))
    (s : directionSimplices _⦋0⦌)
    {B : (mapSpace (part Local.cornerBoundary).toDiagram (model C)) _⦋0⦌}
    (hc : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) = B) :
    ∃ hc' : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
        ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌)
          ((mapSpace.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) (model C)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W))) = B,
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc') =
        SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc) := by
  have hinv : (Bridge.coherentNatIso (fieldBord (frameType 2 2))
        (Functor.uncurry.obj C)).inv.app (op ⦋0⦌)
      ((mapSpace.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W)) =
      (coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W := by
    rw [precomp_coherentNatIso_app]
    let x := (coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2))
      (Functor.uncurry.obj C)).app (op ⦋0⦌) W
    exact congrArg (fun f ↦ f.app (op ⦋0⦌) x)
      (Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).hom_inv_id
  have hv : v' = strictVertex (restrictFields C) _ (restrictFields_frameAt_eq hW) := by
    have := mono_fibreInclusion (restrictFields C) (forgetColourTheory C) u
    exact (mono_iff_injective ((fibreInclusion (restrictFields C) (forgetColourTheory C) u).app
      (op ⦋0⦌))).1 inferInstance (hv'.trans (positiveVertices_eq_strictVertex hW))
  refine π₀_mk_strictVertex_planeCap_eq hC (mapSpace.ofHom t) _ ?_ ?_ ht
    ((congrArg _ hinv).trans (restrictFields_frameAt_eq hW)) ?_ s hc
  · rw [precomp_precomp_app, Category.assoc, ← precomp_precomp_app planeInclusion,
      precomp_planeInclusion_frameAt hW, mapSpace.precomp_ofHom, Category.assoc, htg, hg,
      ← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  · rw [precomp_precomp_app, Category.assoc, ← precomp_precomp_app emptyPlane.ι,
      precomp_emptyPlane_frameAt hWe, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
      Category.assoc, htg, he]
  · exact ((congrArg _ (strictVertex_congr _ hinv _ (restrictFields_frameAt_eq hW))).trans
      (congrArg _ hv.symm)).trans h

end FusionFieldTheory.TwoDim
