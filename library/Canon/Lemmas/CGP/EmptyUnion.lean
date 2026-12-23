/-
The disjoint union of a decorated cobordism without points and a decorated cobordism.
-/
import Canon.CGP.CobordismGluing
import Canon.CGP.Cylinder
import Canon.Lemmas.AlgebraicTopology.RelativeExtend
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.IdentityCylinder
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.VoidGluing

/-!
# The disjoint union with a decorated cobordism without points

A ribbon graph in the second of two bordisms is a ribbon graph in their disjoint union, when the
ends of the first bordism carry no marked points.  When the first bordism has no points at all,
every decorated cobordism on the second gives a decorated cobordism on the disjoint union, and
this is a disjoint union of the two decorated cobordisms: disjoint unions with a decorated
cobordism without points exist.

## Main definitions

* `CGP.CobordismGraph.sumInr`: a ribbon graph of the second of two bordisms, in their disjoint
  union.
* `CGP.DecoratedCobordism.emptySum`: the disjoint union of a bordism without points and a
  decorated cobordism.

## Main results

* `CGP.DecoratedCobordism.isDisjointUnion_emptySum`,
  `CGP.DecoratedCobordism.exists_isDisjointUnion_of_isEmpty`: a decorated cobordism without
  points and any decorated cobordism have a disjoint union.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_refl`: every decorated surface has an
  identity cylinder; `CGP.DecoratedCobordism.IsMappingCylinder.isEmpty`: over a surface without
  points it has no points.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace AlgebraicTopology

universe u v w

/-- The pull-back along an embedding onto an open and closed subset of the extension by zero of
a relative class along this embedding is the class. -/
theorem relativeCohomology.map_extend_self {R : Type w} [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Type v} [AddCommGroup A] [Module R A]
    {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (hf : Topology.IsEmbedding f)
    (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S) (hfST : Set.MapsTo f S T)
    (c : relativeCohomology R X A S n) :
    relativeCohomology.map R A n f hfST (relativeCohomology.extend R A n f hf hcl hST c) = c := by
  have hcl' : IsClopen (Set.range (ContinuousMap.id X)) := by
    rw [ContinuousMap.coe_id, Set.range_id]
    exact isClopen_univ
  exact (relativeCohomology.map_extend_of_eq_comp n (ContinuousMap.id X) f f
    (ContinuousMap.comp_id f).symm Topology.IsEmbedding.id hcl' (fun _ hx => hx) hf.injective
    hfST hf hcl hST c).trans (relativeCohomology.extend_of_eq_id n _ rfl _ _ _ c)

end AlgebraicTopology

namespace CGP

variable {r : ℕ}

/-- A product with a collar over a marked point of a surface is a product with the collar of a
disjoint union over the same marked point, seen in the disjoint union of the surfaces. -/
theorem IsProductEnd.sumInr {F F' : ClosedOrientedManifold 2} {X X' : Type*}
    (c₁ : EuclideanHalfSpace 1 × F.carrier → X) {c : EuclideanHalfSpace 1 × F'.carrier → X'}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X'} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F'}
    (h : IsProductEnd c N φ top a p) :
    IsProductEnd (Manifold.sumCollar c₁ c) N (Sum.inr ∘ φ) top a
      (p.inr : MarkedPoint r (F.sum F')) := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h
  refine ⟨hc, hs, Sum.inr ∘ g, k, U, δ, hU, haU, hδ, hk, hk', hlim, congrArg Sum.inr hg, ?_,
    fun q hq u hu => ⟨(hφ q hq u hu).1, congrArg Sum.inr (hφ q hq u hu).2⟩⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      ((Sum.inr : F'.carrier → F.carrier ⊕ F'.carrier) ∘ g) a.1 =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := Manifold.mfderiv_inr_comp g a.1
  exact (congrArg (fun L => L a.2.1) h1).trans hdg

namespace CobordismGraph

variable [NeZero r] {E E' S S' : DecoratedSurface r}

/-- A ribbon graph in the second of two bordisms, as a ribbon graph in their disjoint union,
when the ends of the first bordism carry no marked points: the same drawing, with the embedding
followed by the inclusion of the second bordism. -/
def sumInr (hE : E.marks = ∅) (hE' : E'.marks = ∅) (W₁ : BordismB E.surface E'.surface)
    {W₂ : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W₂) :
    CobordismGraph (S := E.sum S) (S' := E'.sum S') (W₁.sum W₂) where
  bottom := T.bottom
  top := T.top
  diagram := T.diagram
  nhd := T.nhd
  chart h := Sum.inr ∘ T.chart h
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart h := ContMDiff.inr.comp_contMDiffOn (T.contMDiffOn_chart h)
  injOn_chart h := Sum.inr_injective.comp_injOn (T.injOn_chart h)
  preservesAt_chart h p hp :=
    (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ p).2 (T.preservesAt_chart h p hp)
  bottom_end a ha := by
    obtain ⟨p, hp, h, hprod⟩ := T.bottom_end a ha
    exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, h, hprod.sumInr W₁.inCollar⟩
  marks_bottom p hp := by
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hE] at hq
      exact (Set.notMem_empty q hq).elim
    · obtain ⟨a, ha, h, hprod⟩ := T.marks_bottom q hq
      exact ⟨a, ha, h, hprod.sumInr W₁.inCollar⟩
  top_end a ha := by
    obtain ⟨p, hp, h, hprod⟩ := T.top_end a ha
    exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, h, hprod.sumInr W₁.outCollar⟩
  marks_top p hp := by
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hE'] at hq
      exact (Set.notMem_empty q hq).elim
    · obtain ⟨a, ha, h, hprod⟩ := T.marks_top q hq
      exact ⟨a, ha, h, hprod.sumInr W₁.outCollar⟩


omit [NeZero r] in
/-- The positions of the marked points of a disjoint union of two decorated surfaces, the first
without marked points, are those of the second. -/
theorem _root_.CGP.DecoratedSurface.pt_image_sum_marks {F F' : DecoratedSurface r}
    (hF : F.marks = ∅) :
    MarkedPoint.pt '' (F.sum F').marks = Sum.inr '' (MarkedPoint.pt '' F'.marks) := by
  ext x
  rcases x with a | a
  · constructor
    · intro h
      obtain ⟨q, hq, -⟩ := (F.inl_mem_pt_sumMarks F' a).1 h
      rw [hF] at hq
      exact (Set.notMem_empty q hq).elim
    · rintro ⟨w, -, hw⟩
      exact (Sum.inr_ne_inl hw).elim
  · constructor
    · intro h
      exact ⟨a, (F.inr_mem_pt_sumMarks F' a).1 h, rfl⟩
    · rintro ⟨w, hw, hwa⟩
      rw [← Sum.inr_injective hwa]
      exact (F.inr_mem_pt_sumMarks F' w).2 hw

variable (hE : E.marks = ∅) (hE' : E'.marks = ∅) (W₁ : BordismB E.surface E'.surface)
  {W₂ : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W₂)

/-- The points of a ribbon graph of the second of two bordisms, in their disjoint union. -/
theorem support_sumInr : (T.sumInr hE hE' W₁).support = Sum.inr '' T.support := by
  ext x
  constructor
  · rintro ((hx | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
    · obtain ⟨h, w, hw, rfl⟩ := mem_iUnion.1 hx
      exact ⟨T.chart h w, Or.inl (Or.inl (mem_iUnion.2 ⟨h, w, hw, rfl⟩)), rfl⟩
    · obtain ⟨a, ha, rfl⟩ := (Set.ext_iff.1 (DecoratedSurface.pt_image_sum_marks hE) b).1 hb
      exact ⟨W₂.inEnd a, Or.inl (Or.inr ⟨a, ha, rfl⟩), rfl⟩
    · obtain ⟨a, ha, rfl⟩ := (Set.ext_iff.1 (DecoratedSurface.pt_image_sum_marks hE') b).1 hb
      exact ⟨W₂.outEnd a, Or.inr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨y, (hy | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩, rfl⟩
    · obtain ⟨h, w, hw, rfl⟩ := mem_iUnion.1 hy
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨h, w, hw, rfl⟩))
    · exact Or.inl (Or.inr ⟨Sum.inr a,
        (Set.ext_iff.1 (DecoratedSurface.pt_image_sum_marks hE) _).2 ⟨a, ha, rfl⟩, rfl⟩)
    · exact Or.inr ⟨Sum.inr a,
        (Set.ext_iff.1 (DecoratedSurface.pt_image_sum_marks hE') _).2 ⟨a, ha, rfl⟩, rfl⟩

/-- The inclusion of the complement of a ribbon graph of the second of two bordisms into the
complement of the graph in their disjoint union. -/
def sumInrCompl : C(↥(T.support)ᶜ, ↥((T.sumInr hE hE' W₁).support)ᶜ) where
  toFun y := ⟨Sum.inr y.1, fun h => y.2 (by
    rw [support_sumInr] at h
    obtain ⟨w, hw, hwy⟩ := h
    exact Sum.inr_injective hwy ▸ hw)⟩
  continuous_toFun := (continuous_inr.comp continuous_subtype_val).subtype_mk _

theorem isEmbedding_sumInrCompl : Topology.IsEmbedding (T.sumInrCompl hE hE' W₁) :=
  Topology.IsEmbedding.of_comp (T.sumInrCompl hE hE' W₁).continuous continuous_subtype_val
    (Topology.IsEmbedding.inr.comp Topology.IsEmbedding.subtypeVal)

theorem range_sumInrCompl : range (T.sumInrCompl hE hE' W₁) = Subtype.val ⁻¹'
    range (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) := by
  ext ⟨z, hz⟩
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.1, congrArg Subtype.val hw⟩
  · rintro ⟨a, ha⟩
    have ha' : (Sum.inr a : (W₁.sum W₂).carrier) = z := ha
    subst ha'
    refine ⟨⟨a, fun h => hz ?_⟩, rfl⟩
    rw [support_sumInr]
    exact ⟨a, h, rfl⟩

theorem isClopen_range_sumInrCompl : IsClopen (range (T.sumInrCompl hE hE' W₁)) := by
  rw [range_sumInrCompl]
  have h1 : IsClosed (range (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)) :=
    isClosed_range_inr
  have h2 : IsOpen (range (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)) := isOpen_range_inr
  exact ⟨h1.preimage continuous_subtype_val, h2.preimage continuous_subtype_val⟩

/-- The inclusion of the complement of the graph carries the base points of the ends of the
second bordism to base points of the ends of the disjoint union. -/
theorem mapsTo_sumInrCompl :
    MapsTo (T.sumInrCompl hE hE' W₁) T.basePoints (T.sumInr hE hE' W₁).basePoints :=
  fun _ hy => DecoratedCobordism.inr_mem_basePoints_sum hy

/-- A point of the complement of the graph which is a base point of the ends of the disjoint
union is a base point of the ends of the second bordism. -/
theorem sumInrCompl_preimage_subset :
    T.sumInrCompl hE hE' W₁ ⁻¹' (T.sumInr hE hE' W₁).basePoints ⊆ T.basePoints := by
  rintro y (⟨b, hb, hby⟩ | ⟨b, hb, hby⟩)
  · rcases b with e | s
    · exact (Sum.inl_ne_inr hby).elim
    · exact Or.inl ⟨s, (E.inr_mem_range_sumBase S s).1 hb, Sum.inr_injective hby⟩
  · rcases b with e | s
    · exact (Sum.inl_ne_inr hby).elim
    · exact Or.inr ⟨s, (E'.inr_mem_range_sumBase S' s).1 hb, Sum.inr_injective hby⟩

/-- The differential of the inclusion of the second summand of a disjoint union is the
identity. -/
theorem _root_.Manifold.mfderiv_sumInr_apply {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] (y : B) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : B → A ⊕ B) y v = v := by
  have h := Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1)) (M := A)
    (id : B → B) y
  rw [mfderiv_id] at h
  exact congrArg (fun L => L v) h

/-- The figure of a ribbon graph of the second of two bordisms, in their disjoint union, is the
image of its figure under the inclusion of the second bordism. -/
theorem figure_sumInr : (T.sumInr hE hE' W₁).figure =
    T.figure.map (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) := by
  by_cases h : T.nhd.Nonempty
  · have e1 : (T.sumInr hE hE' W₁).figure =
        ManifoldFigure.ofChart (X := (W₁.sum W₂).carrier) (Sum.inr ∘ T.chart h)
          ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
      iSup_pos (f := fun h' => ManifoldFigure.ofChart ((T.sumInr hE hE' W₁).chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    have e2 : T.figure = ManifoldFigure.ofChart (T.chart h)
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
      iSup_pos (f := fun h' => ManifoldFigure.ofChart (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    rw [e1, e2]
    have key : ∀ (w : ℝ × ℝ × ℝ) (v₁ v₂ : ℝ × ℝ × ℝ) (c : WeightModuleB r),
        (⟨Sum.inr (T.chart h w),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)
            (T.chart h w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w v₁),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)
            (T.chart h w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w v₂), c⟩ :
            Σ x : (W₁.sum W₂).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
              TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
        ⟨Sum.inr (T.chart h w),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
            ((Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) ∘ T.chart h) w v₁,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
            ((Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) ∘ T.chart h) w v₂, c⟩ := by
      intro w v₁ v₂ c
      have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
          ((Sum.inr : W₂.carrier → W₁.carrier ⊕ W₂.carrier) ∘ T.chart h) w =
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w :=
        Manifold.mfderiv_inr_comp (T.chart h) w
      refine MarkDiscs.figurePoint_ext rfl ?_ ?_ _
      · exact (Manifold.mfderiv_sumInr_apply (A := W₁.carrier) _ _).trans
          (congrArg (fun L => L v₁) h1).symm
      · exact (Manifold.mfderiv_sumInr_apply (A := W₁.carrier) _ _).trans
          (congrArg (fun L => L v₂) h1).symm
    refine Prod.ext ?_ ?_
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, key w.1 w.2.1 w.2.2.1 w.2.2.2⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, (key w.1 w.2.1 w.2.2.1 w.2.2.2).symm⟩
    · exact (image_image
        (fun w : (unitSquare → W₂.carrier) × CategoryTheory.Arrow (WeightModuleB r) =>
          (((Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) ∘ w.1, w.2) :
            (unitSquare → (W₁.sum W₂).carrier) × CategoryTheory.Arrow (WeightModuleB r)))
        (fun w : (unitSquare → ℝ × ℝ × ℝ) × CategoryTheory.Arrow (WeightModuleB r) =>
          (T.chart h ∘ w.1, w.2))
        T.diagram.figure.2).symm
  · have e1 : (T.sumInr hE hE' W₁).figure = ⊥ :=
      iSup_neg (f := fun h' => ManifoldFigure.ofChart ((T.sumInr hE hE' W₁).chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    have e2 : T.figure = ⊥ :=
      iSup_neg (f := fun h' => ManifoldFigure.ofChart (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    rw [e1, e2]
    exact Prod.ext (image_empty _).symm (image_empty _).symm

end CobordismGraph

namespace DecoratedCobordism

variable [NeZero r] {E E' S S' : DecoratedSurface r}

section EmptySum

variable (W₁ : BordismB E.surface E'.surface) [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier] (M : DecoratedCobordism S S')

/-- The class of the disjoint union of a bordism whose ends have no points and a decorated
cobordism `M`: the extension by zero of the class of `M`. -/
def emptySumClass : relativeCohomology ℤ
    ↥((M.graph.sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty W₁).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M.graph.sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty W₁).basePoints 1 :=
  relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (M.graph.sumInrCompl E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty W₁)
    (M.graph.isEmbedding_sumInrCompl _ _ W₁) (M.graph.isClopen_range_sumInrCompl _ _ W₁)
    (M.graph.sumInrCompl_preimage_subset _ _ W₁) M.cohomologyClass

/-- If the class of a decorated cobordism `M` pulls back to the class of a decorated surface
along a map `e`, then the class of the disjoint union of a bordism whose ends have no points and
`M` pulls back to the class of the disjoint union of a decorated surface without points and the
surface, along a map which is `e` on the second surface. -/
theorem isPullbackOn_emptySumClass {F₁ F₂ : DecoratedSurface r} [IsEmpty F₁.surface.carrier]
    (e : F₂.surface.carrier → M.toBordismB.carrier)
    (e' : (F₁.sum F₂).surface.carrier → (W₁.sum M.toBordismB).carrier)
    (he' : ∀ s, e' (Sum.inr s) = Sum.inr (e s))
    (h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      F₂.cohomologyClass M.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e'
      (F₁.sum F₂).cohomologyClass (emptySumClass W₁ M) := by
  obtain ⟨ι₂, hι₂, hval₂, hmap₂⟩ := h
  have hsurj : Function.Surjective (F₁.sumInr F₂) := by
    rintro ⟨a | s, hz⟩
    · exact (IsEmpty.false a).elim
    · exact ⟨⟨s, fun h => hz ((F₁.inr_mem_pt_sumMarks F₂ s).2 h)⟩, rfl⟩
  let hom := (F₁.isEmbedding_sumInr F₂).toHomeomorphOfSurjective hsurj
  let κ : C(↥(MarkedPoint.pt '' F₁.sumMarks F₂)ᶜ, ↥(MarkedPoint.pt '' F₂.marks)ᶜ) :=
    ⟨hom.symm, hom.symm.continuous⟩
  have hκ1 : ∀ z, F₁.sumInr F₂ (κ z) = z := hom.apply_symm_apply
  have hκ2 : ∀ w, κ (F₁.sumInr F₂ w) = w := hom.symm_apply_apply
  have hκb : MapsTo κ (Subtype.val ⁻¹' range (F₁.sumBase F₂))
      (Subtype.val ⁻¹' range F₂.base) := by
    intro z hz
    have hz' : (Sum.inr (κ z).1 : (F₁.surface.sum F₂.surface).carrier) ∈
        range (F₁.sumBase F₂) := by
      have h1 : ((F₁.sumInr F₂ (κ z) : ↥(MarkedPoint.pt '' F₁.sumMarks F₂)ᶜ) :
          (F₁.surface.sum F₂.surface).carrier) ∈ range (F₁.sumBase F₂) := by
        rw [hκ1]
        exact hz
      exact h1
    exact (F₁.inr_mem_range_sumBase F₂ _).1 hz'
  have hι := M.graph.mapsTo_sumInrCompl E.marks_eq_empty_of_isEmpty
    E'.marks_eq_empty_of_isEmpty W₁
  have h23 : MapsTo (ι₂.comp κ) (Subtype.val ⁻¹' range (F₁.sumBase F₂)) M.graph.basePoints :=
    fun z hz => hι₂ (hκb hz)
  have h123 : MapsTo ((M.graph.sumInrCompl E.marks_eq_empty_of_isEmpty
      E'.marks_eq_empty_of_isEmpty W₁).comp (ι₂.comp κ))
      (Subtype.val ⁻¹' range (F₁.sumBase F₂))
      (M.graph.sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty W₁).basePoints :=
    fun z hz => hι (h23 hz)
  refine ⟨(M.graph.sumInrCompl E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty
    W₁).comp (ι₂.comp κ), h123, fun z => ?_, ?_⟩
  · change Sum.inr (ι₂ (κ z) : M.toBordismB.carrier) = e' z.1
    rw [hval₂, ← he']
    exact congrArg e' (congrArg Subtype.val (hκ1 z))
  · have hA : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hι
        (emptySumClass W₁ M) = M.cohomologyClass :=
      relativeCohomology.map_extend_self 1 _ _ _ _ hι _
    have h1 := (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _
      (ι₂.comp κ) hι h23 (emptySumClass W₁ M) h123).symm
    have h2 := (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ κ
      hι₂ hκb M.cohomologyClass h23).symm
    have h3 : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ hκb
        F₂.cohomologyClass = F₁.sumClass F₂ := by
      rw [DecoratedSurface.sumClass, F₁.cohomologyClass_eq_zero_of_isEmpty, map_zero, zero_add]
      exact relativeCohomology.map_eq_extend_of_comp_eq_id 1 (F₁.sumInr F₂) κ
        (ContinuousMap.ext hκ2) _ _ _ hom.symm.injective hκb _
    exact h1.trans ((congrArg _ hA).trans (h2.trans ((congrArg _ hmap₂).trans h3)))

variable [IsEmpty W₁.carrier]

/-- The **disjoint union of a bordism without points and a decorated cobordism** `M`, with the
weight `n`: the disjoint union of the two bordisms, with the graph and the class of `M`. -/
def emptySum (n : ℤ) : DecoratedCobordism (E.sum S) (E'.sum S') where
  toBordismB := W₁.sum M.toBordismB
  graph := M.graph.sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty W₁
  cohomologyClass := emptySumClass W₁ M
  restrict_in := isPullbackOn_emptySumClass W₁ M M.toBordismB.inEnd
    (W₁.sum M.toBordismB).inEnd (fun _ => rfl) M.restrict_in
  restrict_out := isPullbackOn_emptySumClass W₁ M M.toBordismB.outEnd
    (W₁.sum M.toBordismB).outEnd (fun _ => rfl) M.restrict_out
  compatible ρ := by
    obtain ⟨h, p, u, v, y, γ, hdisc, hnhd, hγ, hdeg⟩ := M.compatible ρ
    refine ⟨h, p, u, v, M.graph.sumInrCompl E.marks_eq_empty_of_isEmpty
      E'.marks_eq_empty_of_isEmpty W₁ y, γ.map (M.graph.sumInrCompl _ _ W₁).continuous,
      hdisc, hnhd, fun t => congrArg Sum.inr (hγ t), ?_⟩
    rw [emptySumClass, relativeCohomology.evalLoop_extend]
    exact hdeg
  weight := n
  admissible x hx := by
    rcases x with x | y
    · exact isEmptyElim x
    · have hcomp : connectedComponent (Sum.inr y : W₁.carrier ⊕ M.toBordismB.carrier) =
          Sum.inr '' connectedComponent y := connectedComponent_sumInr y
      have hy : Disjoint (connectedComponent y) (range M.toBordismB.inEnd) := by
        rw [Set.disjoint_left] at hx ⊢
        rintro z hz ⟨s, rfl⟩
        exact hx (a := Sum.inr (M.toBordismB.inEnd s)) (hcomp ▸ ⟨_, hz, rfl⟩) ⟨Sum.inr s, rfl⟩
      rcases M.admissible y hy with ⟨w, γ, hw, hval⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
      · refine Or.inl ⟨M.graph.sumInrCompl E.marks_eq_empty_of_isEmpty
          E'.marks_eq_empty_of_isEmpty W₁ w, γ.map (M.graph.sumInrCompl _ _ W₁).continuous,
          hcomp ▸ ⟨_, hw, rfl⟩, fun n => ?_⟩
        rw [emptySumClass, relativeCohomology.evalLoop_extend]
        exact hval n
      · exact Or.inr ⟨h, ρ, s, hs, hcomp ▸ ⟨_, hmem, rfl⟩, hproj⟩

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
/-- The weight of the disjoint union of a bordism without points and a decorated cobordism. -/
@[simp]
theorem weight_emptySum [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (n : ℤ) :
    (emptySum W₁ M n).weight = n :=
  rfl

end EmptySum

section Exists

variable (M₁ : DecoratedCobordism E E') [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier] [IsEmpty M₁.toBordismB.carrier] (M₂ : DecoratedCobordism S S')

/-- The disjoint union of the bordism of a decorated cobordism without points `M₁` and a
decorated cobordism `M₂`, with the sum of the weights, is a disjoint union of `M₁` and `M₂`. -/
theorem isDisjointUnion_emptySum :
    M₁.IsDisjointUnion M₂ (emptySum M₁.toBordismB M₂ (M₁.weight + M₂.weight)) := by
  have hfig := M₂.graph.figure_sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty
    M₁.toBordismB
  refine ⟨Diffeomorph.refl _ _ _, isBordismEquiv_refl _, ?_, ?_, ?_, ?_, rfl⟩
  · refine (congrArg Prod.fst hfig).trans ?_
    ext z
    constructor
    · intro hz
      exact Or.inr hz
    · rintro (⟨w, -, -⟩ | hz)
      · exact (IsEmpty.false w.1).elim
      · exact hz
  · refine (congrArg Prod.snd hfig).trans ?_
    ext z
    constructor
    · intro hz
      exact Or.inr hz
    · rintro (⟨w, -, -⟩ | hz)
      · exact (IsEmpty.false (w.1 ⟨(0, 0), by simp [unitSquare]⟩)).elim
      · exact hz
  · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
      fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
      (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  · exact ⟨M₂.graph.sumInrCompl E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty
      M₁.toBordismB, M₂.graph.mapsTo_sumInrCompl _ _ M₁.toBordismB, fun _ => rfl,
      relativeCohomology.map_extend_self 1 _ _ _ _ _ _⟩

end Exists

/-- A mapping cylinder over a decorated surface without points has no points. -/
theorem IsMappingCylinder.isEmpty {f : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.surface.carrier}
    {M : DecoratedCobordism E E'} (h : M.IsMappingCylinder f) [IsEmpty E'.surface.carrier] :
    IsEmpty M.toBordismB.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact Function.isEmpty fun x => (ψ x).2

/-- Every decorated surface has an identity cylinder, a mapping cylinder of the identity. -/
theorem exists_isMappingCylinder_refl (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  exists_isMappingCylinder _ (MarkDiscs.preserves_refl S) (fun i => ⟨i, rfl⟩)
    (MarkDiscs.map_refl_image_marks S) S.isPullbackOn_refl

/-- **Disjoint unions with a decorated cobordism without points exist**: a decorated cobordism
`M₁` whose manifold has no points and any decorated cobordism `M₂` have a disjoint union. -/
theorem exists_isDisjointUnion_of_isEmpty (M₁ : DecoratedCobordism E E')
    [IsEmpty M₁.toBordismB.carrier] (M₂ : DecoratedCobordism S S') :
    ∃ X : DecoratedCobordism (E.sum S) (E'.sum S'), M₁.IsDisjointUnion M₂ X := by
  have : IsEmpty E.surface.carrier := Function.isEmpty M₁.toBordismB.inEnd
  have : IsEmpty E'.surface.carrier := Function.isEmpty M₁.toBordismB.outEnd
  exact ⟨_, isDisjointUnion_emptySum M₁ M₂⟩

end DecoratedCobordism

end CGP
