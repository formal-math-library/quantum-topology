/-
Disjoint unions with the decorated cobordisms without points.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Disjoint unions with decorated cobordisms without points

A ribbon graph coloured by a category is a ribbon graph in the disjoint union with a bordism whose
ends have no points, so every decorated cobordism has a disjoint union with the one without
points.

## Main definitions

* `DGGPR.CobordismGraph.sumInr`: a ribbon graph of the second of two bordisms in their union.
* `DGGPR.DecoratedCobordism.emptySum`: the disjoint union with the cobordism without points.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E E' S S' : DecoratedSurface C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A product with a collar stays one in a disjoint union of collars. -/
theorem IsProductEnd.sumInr {F F' : ClosedOrientedManifold 2} {X X' : Type*}
    (c₁ : EuclideanHalfSpace 1 × F.carrier → X) {c : EuclideanHalfSpace 1 × F'.carrier → X'}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X'} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F'}
    (h : IsProductEnd c N φ top a p) :
    IsProductEnd (Manifold.sumCollar c₁ c) N (Sum.inr ∘ φ) top a
      (p.inr : MarkedPoint C (F.sum F')) := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h
  refine ⟨hc, hs, Sum.inr ∘ g, k, U, δ, hU, haU, hδ, hk, hk', hlim, congrArg Sum.inr hg, ?_,
    fun q hq u hu => ⟨(hφ q hq u hu).1, congrArg Sum.inr (hφ q hq u hu).2⟩⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      ((Sum.inr : F'.carrier → F.carrier ⊕ F'.carrier) ∘ g) a.1 =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := Manifold.mfderiv_inr_comp g a.1
  exact (congrArg (fun L => L a.2.1) h1).trans hdg

namespace BordismFigure

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under a composite is the image of the image. -/
theorem map_map_eq {X Y Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (f : X → Y) (g : Y → Z)
    (T : BordismFigure C X) (hf : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f)
    (hg : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g) :
    (T.map f).map g = T.map (g ∘ f) := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' ((fun z => _) '' T.1) = (fun z => _) '' T.1
    rw [Set.image_image]
    refine Set.image_congr fun z _ => ?_
    rw [mfderiv_comp z.1 (hg _) (hf _)]
    rfl
  · change (fun w => _) '' ((fun w => _) '' T.2) = (fun w => _) '' T.2
    rw [Set.image_image]
    rfl

end BordismFigure

namespace CobordismGraph

variable (hE : E.marks = ∅) (hE' : E'.marks = ∅) (W₁ : BordismB E.surface E'.surface)
  {W₂ : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W₂)

/-- A ribbon graph in the second of two bordisms as one in their disjoint union. -/
def sumInr : CobordismGraph (S := E.sum S) (S' := E'.sum S') (W₁.sum W₂) where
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

/-- The figure of the graph in the disjoint union is the image of the figure. -/
theorem figure_sumInr : (T.sumInr hE hE' W₁).figure =
    T.figure.map (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) := by
  by_cases h : T.nhd.Nonempty
  · have e1 : (T.sumInr hE hE' W₁).figure =
        Figure.image (𝓡∂ (2 + 1)) (Sum.inr ∘ T.chart h : ℝ × ℝ × ℝ → (W₁.sum W₂).carrier)
          ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
      iSup_pos (f := fun h' => Figure.image (𝓡∂ (2 + 1)) ((T.sumInr hE hE' W₁).chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    have e2 : T.figure = Figure.image (𝓡∂ (2 + 1)) (T.chart h)
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
      iSup_pos (f := fun h' => Figure.image (𝓡∂ (2 + 1)) (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    rw [e1, e2]
    have hd : ∀ (w : ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
          ((Sum.inr : W₂.carrier → W₁.carrier ⊕ W₂.carrier) ∘ T.chart h) w v =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w v :=
      fun w v => congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v)
        (Manifold.mfderiv_inr_comp (T.chart h) w)
    have hi : ∀ (y : W₂.carrier) (v : EuclideanSpace ℝ (Fin (2 + 1))),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → W₁.carrier ⊕ W₂.carrier) y v =
          v := by
      intro y v
      have h' := Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
        (M := W₁.carrier) (id : W₂.carrier → W₂.carrier) y
      rw [mfderiv_id] at h'
      exact congrArg (fun L => L v) h'
    have key : ∀ (w v₁ v₂ : ℝ × ℝ × ℝ) (c : C),
        (⟨Sum.inr (T.chart h w),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)
            (T.chart h w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w v₁),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)
            (T.chart h w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w v₂), c⟩ :
            Σ x : (W₁.sum W₂).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
              TangentSpace (𝓡∂ (2 + 1)) x × C) =
        ⟨Sum.inr (T.chart h w),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
            ((Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) ∘ T.chart h) w v₁,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
            ((Sum.inr : W₂.carrier → (W₁.sum W₂).carrier) ∘ T.chart h) w v₂, c⟩ :=
      fun w v₁ v₂ c => Sigma.ext rfl (heq_of_eq (Prod.ext ((hi _ _).trans (hd w v₁).symm)
        (Prod.ext ((hi _ _).trans (hd w v₂).symm) rfl)))
    refine Prod.ext ?_ ?_
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, key w.1 w.2.1 w.2.2.1 w.2.2.2⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, (key w.1 w.2.1 w.2.2.1 w.2.2.2).symm⟩
    · ext w
      constructor
      · rintro ⟨w₀, hw₀, hw2, ρ, hρ, hρ'⟩
        exact ⟨(T.chart h ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, hw2, ρ, fun _ => rfl, hρ'⟩,
          Prod.ext (funext fun q => (hρ q).symm) rfl⟩
      · rintro ⟨⟨w', a⟩, ⟨w₀, hw₀, hw2, ρ, hρ, hρ'⟩, rfl⟩
        exact ⟨w₀, hw₀, hw2, ρ, fun q => congrArg Sum.inr (hρ q), hρ'⟩
  · have e1 : (T.sumInr hE hE' W₁).figure = ⊥ :=
      iSup_neg (f := fun h' => Figure.image (𝓡∂ (2 + 1)) ((T.sumInr hE hE' W₁).chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    have e2 : T.figure = ⊥ :=
      iSup_neg (f := fun h' => Figure.image (𝓡∂ (2 + 1)) (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    rw [e1, e2]
    exact Prod.ext (image_empty _).symm (image_empty _).symm

end CobordismGraph

namespace DecoratedCobordism

/-- A decorated cobordism is diffeomorphic to itself. -/
theorem isDiffeomorphic_refl (M : DecoratedCobordism S S') : M.IsDiffeomorphic M := by
  refine ⟨Diffeomorph.refl _ _ _, ⟨fun x => M.toBordismB.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, rfl⟩
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' M.graph.figure.1 = M.graph.figure.1
    convert Set.image_id M.graph.figure.1 using 2
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  · exact Set.image_id M.graph.figure.2

variable [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

/-- A decorated cobordism beside the one without points, of weight `n + M.weight`. -/
def emptySum (n : ℤ) (M : DecoratedCobordism S S') :
    DecoratedCobordism (E.sum S) (E'.sum S') where
  toBordismB := (ofIsEmpty E E' n).toBordismB.sum M.toBordismB
  graph := M.graph.sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty _
  weight := n + M.weight

/-- `emptySum n M` is a disjoint union of the cobordism without points and any cobordism
diffeomorphic to `M`. -/
theorem isDisjointUnion_emptySum (n : ℤ) {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') :
    (ofIsEmpty E E' n).IsDisjointUnion M' (emptySum n M) := by
  obtain ⟨θ, hθ, hfig, hw⟩ := h
  obtain ⟨hp, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := hθ.symm
  have hr : M'.graph.figure.map
      ((Sum.inr : M.toBordismB.carrier →
          ((ofIsEmpty E E' n).toBordismB.sum M.toBordismB).carrier) ∘ θ.symm) =
      M.graph.figure.map (Sum.inr : M.toBordismB.carrier →
          ((ofIsEmpty E E' n).toBordismB.sum M.toBordismB).carrier) := by
    rw [← hfig, BordismFigure.map_map_eq θ _ _ (θ.mdifferentiable (by simp))
      ((((ContMDiff.inr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Sum.inr : M.toBordismB.carrier →
        (ofIsEmpty E E' n).toBordismB.carrier ⊕ M.toBordismB.carrier))).comp
          θ.symm.contMDiff).mdifferentiable (by simp))]
    exact congrArg (fun f => M.graph.figure.map f)
      (funext fun x => congrArg Sum.inr (θ.symm_apply_apply x))
  have hX : (emptySum (E := E) (E' := E') n M).graph.figure = M.graph.figure.map (Sum.inr :
      M.toBordismB.carrier → ((ofIsEmpty E E' n).toBordismB.sum M.toBordismB).carrier) :=
    CobordismGraph.figure_sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty _ _
  have hvoid : (ofIsEmpty E E' n).graph.figure = (∅, ∅) :=
    CobordismGraph.figure_void E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty _
  refine ⟨Diffeomorph.sumCongr (Diffeomorph.refl _ _ _) θ.symm,
    ⟨Manifold.Orientation.Preserves.sumMap (fun x => isEmptyElim x) hp, ⟨ε, hε, ?_⟩,
      ⟨δ, hδ, ?_⟩⟩, ?_, ?_, congrArg (n + ·) hw⟩
  · rintro ⟨t, x | x⟩ hpt
    · exact isEmptyElim x
    · exact congrArg Sum.inr (hin (t, x) hpt)
  · rintro ⟨t, x | x⟩ hpt
    · exact isEmptyElim x
    · exact congrArg Sum.inr (hout (t, x) hpt)
  · rw [hX, ← hr, hvoid]
    exact ((congrArg (· ∪ _) (image_empty _)).trans (empty_union _)).symm
  · rw [hX, ← hr, hvoid]
    exact ((congrArg (· ∪ _) (image_empty _)).trans (empty_union _)).symm

end DecoratedCobordism

end DGGPR

end
