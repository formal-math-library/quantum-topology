/-
Gluings and values on a disjoint union with decorated cobordisms without points.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.ValueDisjointUnion
import Canon.Lemmas.CGP.VectorNonzero
import Canon.Bordism.Monoidal

/-!
# A gluing beside decorated cobordisms without points

If `X` is a gluing of `M` and `N` along a surface `S` without first real cohomology, then the
disjoint unions of the three with decorated cobordisms without points are glued along `∅ ⊔ S`,
and `Z` keeps its values.  So a nonzero value on a gluing along `S` gives a nonzero vector of
`V(∅ ⊔ S)`.

## Main results

* `CGP.DecoratedCobordism.IsGluing.emptySum`: the gluing.
* `CGP.StateSpace.exists_isDisjointUnion_isGluing_isValue_of_isEmpty`: the value of the gluing.
* `CGP.StateSpace.exists_isDisjointUnion_mk_ne_zero_of_isEmpty`: the nonzero vector.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {A B C S S' S'' : DecoratedSurface r} [IsEmpty A.surface.carrier]
  [IsEmpty B.surface.carrier] [IsEmpty C.surface.carrier]

omit [NeZero r] in
/-- The first real cohomology of a disjoint union with a surface without points is zero when that
of the other surface is. -/
theorem subsingleton_singularCohomology_sum (F G : DecoratedSurface r) [IsEmpty F.surface.carrier]
    [Subsingleton (singularCohomologyB ℝ G.surface.carrier ℝ 1)] :
    Subsingleton (singularCohomologyB ℝ (F.sum G).surface.carrier ℝ 1) := by
  have := subsingleton_singularCohomology_surface F
  exact (bijective_prod_map_sumInl_map_sumInr F.surface G.surface).1.subsingleton

/-- The inverse of the inclusion of the complement of a graph into the complement in a disjoint
union with a bordism without points. -/
theorem exists_leftInverse_sumInrCompl (W : BordismB A.surface B.surface) [IsEmpty W.carrier]
    (M : DecoratedCobordism S S') :
    ∃ κ : C(↥((M.graph.sumInr A.marks_eq_empty_of_isEmpty B.marks_eq_empty_of_isEmpty W).support)ᶜ,
        ↥(M.graph.support)ᶜ),
      (∀ z, M.graph.sumInrCompl A.marks_eq_empty_of_isEmpty B.marks_eq_empty_of_isEmpty W (κ z) =
        z) ∧
      (∀ y, κ (M.graph.sumInrCompl A.marks_eq_empty_of_isEmpty B.marks_eq_empty_of_isEmpty W y) =
        y) ∧
      MapsTo κ
        (M.graph.sumInr A.marks_eq_empty_of_isEmpty B.marks_eq_empty_of_isEmpty W).basePoints
        M.graph.basePoints := by
  have hsurj : Function.Surjective
      (M.graph.sumInrCompl A.marks_eq_empty_of_isEmpty B.marks_eq_empty_of_isEmpty W) := by
    intro z
    have hz : z ∈ range (M.graph.sumInrCompl A.marks_eq_empty_of_isEmpty
        B.marks_eq_empty_of_isEmpty W) := by
      rw [CobordismGraph.range_sumInrCompl]
      obtain ⟨a | s, hz⟩ := z
      · exact (IsEmpty.false a).elim
      · exact ⟨s, rfl⟩
    exact hz
  let e := (M.graph.isEmbedding_sumInrCompl A.marks_eq_empty_of_isEmpty
    B.marks_eq_empty_of_isEmpty W).toHomeomorphOfSurjective hsurj
  refine ⟨⟨e.symm, e.symm.continuous⟩, e.apply_symm_apply, e.symm_apply_apply, fun z hz => ?_⟩
  refine M.graph.sumInrCompl_preimage_subset A.marks_eq_empty_of_isEmpty
    B.marks_eq_empty_of_isEmpty W ?_
  exact (congrArg (fun w => w ∈ _) (e.apply_symm_apply z)).mpr hz

set_option maxHeartbeats 800000 in
/-- **A gluing beside decorated cobordisms without points.**  Along a surface without first real
cohomology, a gluing of `M` and `N` gives a gluing of their disjoint unions with bordisms without
points. -/
theorem IsGluing.emptySum [Subsingleton (singularCohomologyB ℝ S'.surface.carrier ℝ 1)]
    {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M.IsGluing N X) {W₁ : BordismB A.surface B.surface}
    {W₂ : BordismB B.surface C.surface} {W₃ : BordismB A.surface C.surface} [IsEmpty W₁.carrier]
    [IsEmpty W₂.carrier] [IsEmpty W₃.carrier] {i₁ : W₁.carrier → W₃.carrier}
    {i₂ : W₂.carrier → W₃.carrier} (hW : BordismB.IsGluing W₁ W₂ W₃ i₁ i₂) (m n : ℤ) :
    (DecoratedCobordism.emptySum W₁ M m).IsGluing (DecoratedCobordism.emptySum W₂ N n)
      (DecoratedCobordism.emptySum W₃ X (m + n)) := by
  obtain ⟨j₁, j₂, hj, hsupp, hfig₁, hfig₂,
    ⟨c, ⟨ι₁, hι₁, hv₁, hc₁⟩, ⟨ι₂, hι₂, hv₂, hc₂⟩, ⟨ι₀, hι₀, hv₀, hc₀⟩⟩, -⟩ := h
  have hA := A.marks_eq_empty_of_isEmpty
  have hB := B.marks_eq_empty_of_isEmpty
  have hC := C.marks_eq_empty_of_isEmpty
  have hsub := subsingleton_singularCohomology_sum B S'
  obtain ⟨β, hβ, -⟩ := (B.sum S').isLagrangian
  have hs₁ := M.graph.support_sumInr hA hB W₁
  have hs₂ := N.graph.support_sumInr hB hC W₂
  have hs₃ := X.graph.support_sumInr hA hC W₃
  -- the image of a piece in the disjoint union
  have e₁ : ManifoldFigure.map (X := (W₁.sum M.toBordismB).carrier)
      (Y := (W₃.sum X.toBordismB).carrier) (Sum.map i₁ j₁) (M.graph.sumInr hA hB W₁).figure =
      M.graph.figure.map
        ((Sum.inr : X.toBordismB.carrier → (W₃.sum X.toBordismB).carrier) ∘ j₁) := by
    rw [CobordismGraph.figure_sumInr]
    refine ManifoldFigure.map_map (Y := (W₁.sum M.toBordismB).carrier)
      (Sum.inr : M.toBordismB.carrier → (W₁.sum M.toBordismB).carrier)
      (Sum.map i₁ j₁) _
      (fun z _ => (ContMDiff.inr.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _))
      fun z hz => ?_
    refine ((hW.sum hj).isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)
    have hz' := (M.graph.fst_mem_of_mem_figure hz).2.2
    rintro ⟨⟨t, a | b⟩, ht, he⟩
    · exact isEmptyElim a
    · exact hz' ⟨(t, b), ht, Sum.inr_injective he⟩
  have e₂ : ManifoldFigure.map (X := (W₂.sum N.toBordismB).carrier)
      (Y := (W₃.sum X.toBordismB).carrier) (Sum.map i₂ j₂) (N.graph.sumInr hB hC W₂).figure =
      N.graph.figure.map
        ((Sum.inr : X.toBordismB.carrier → (W₃.sum X.toBordismB).carrier) ∘ j₂) := by
    rw [CobordismGraph.figure_sumInr]
    refine ManifoldFigure.map_map (Y := (W₂.sum N.toBordismB).carrier)
      (Sum.inr : N.toBordismB.carrier → (W₂.sum N.toBordismB).carrier)
      (Sum.map i₂ j₂) _
      (fun z _ => (ContMDiff.inr.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _))
      fun z hz => ?_
    refine ((hW.sum hj).isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
    have hz' := (N.graph.fst_mem_of_mem_figure hz).2.1
    rintro ⟨⟨t, a | b⟩, ht, he⟩
    · exact isEmptyElim a
    · exact hz' ⟨(t, b), ht, Sum.inr_injective he⟩
  have f₁ : M.graph.figure.map
        ((Sum.inr : X.toBordismB.carrier → (W₃.sum X.toBordismB).carrier) ∘ j₁) =
      (M.graph.figure.map j₁).map
        (Sum.inr : X.toBordismB.carrier → (W₃.sum X.toBordismB).carrier) :=
    (ManifoldFigure.map_map j₁ Sum.inr _
      (fun z hz => (hj.isLocalDiffeomorphAt_left _
        (M.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp))
      fun z _ => ContMDiff.inr.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).symm
  have f₂ : N.graph.figure.map
        ((Sum.inr : X.toBordismB.carrier → (W₃.sum X.toBordismB).carrier) ∘ j₂) =
      (N.graph.figure.map j₂).map
        (Sum.inr : X.toBordismB.carrier → (W₃.sum X.toBordismB).carrier) :=
    (ManifoldFigure.map_map j₂ Sum.inr _
      (fun z hz => (hj.isLocalDiffeomorphAt_right _
        (N.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp))
      fun z _ => ContMDiff.inr.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).symm
  have hseam : ∀ z : X.toBordismB.carrier,
      (Sum.inr z : (W₃.sum X.toBordismB).carrier) ∈
        range (Sum.map i₁ j₁ ∘ (W₁.sum M.toBordismB).outEnd) ↔
      z ∈ range (j₁ ∘ M.toBordismB.outEnd) := by
    intro z
    constructor
    · rintro ⟨a | b, he⟩
      · exact isEmptyElim a
      · exact ⟨b, Sum.inr_injective he⟩
    · rintro ⟨b, rfl⟩
      exact ⟨Sum.inr b, rfl⟩
  -- the classes
  obtain ⟨κ₁, hκ₁, hκ₁', hκ₁b⟩ := exists_leftInverse_sumInrCompl W₁ M
  obtain ⟨κ₂, hκ₂, hκ₂', hκ₂b⟩ := exists_leftInverse_sumInrCompl W₂ N
  obtain ⟨κ₃, hκ₃, hκ₃', hκ₃b⟩ := exists_leftInverse_sumInrCompl W₃ X
  let J := X.graph.sumInrCompl hA hC W₃
  let T : Set ↥(X.graph.support)ᶜ :=
    X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base)
  let T' : Set ↥((X.graph.sumInr hA hC W₃).support)ᶜ :=
    (X.graph.sumInr hA hC W₃).basePoints ∪
      Subtype.val ⁻¹' ((Sum.map i₁ j₁ ∘ (W₁.sum M.toBordismB).outEnd) '' range (B.sum S').base)
  have hκT : MapsTo κ₃ T' T := by
    intro z hz
    obtain ⟨w, rfl⟩ : ∃ w, J w = z := ⟨κ₃ z, hκ₃ z⟩
    rw [show κ₃ (J w) = w from hκ₃' w]
    rcases hz with hz | ⟨a | b, hb, he⟩
    · exact Or.inl (X.graph.sumInrCompl_preimage_subset hA hC W₃ hz)
    · exact isEmptyElim a
    · exact Or.inr ⟨b, (B.inr_mem_range_sumBase S' b).1 hb, Sum.inr_injective he⟩
  have hJT : MapsTo J T T' := by
    rintro w (hw | ⟨b, hb, he⟩)
    · exact Or.inl (X.graph.mapsTo_sumInrCompl hA hC W₃ hw)
    · exact Or.inr ⟨Sum.inr b, (B.inr_mem_range_sumBase S' b).2 hb, congrArg Sum.inr he⟩
  let c' := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃ hκT c
  have hclass : ∀ {F F' G G' : DecoratedSurface r} [IsEmpty F.surface.carrier]
      [IsEmpty F'.surface.carrier] (W : BordismB F.surface F'.surface) [IsEmpty W.carrier]
      (L : DecoratedCobordism G G')
      (κ : C(↥((L.graph.sumInr F.marks_eq_empty_of_isEmpty F'.marks_eq_empty_of_isEmpty
        W).support)ᶜ, ↥(L.graph.support)ᶜ))
      (_ : ∀ z, L.graph.sumInrCompl F.marks_eq_empty_of_isEmpty F'.marks_eq_empty_of_isEmpty W
        (κ z) = z)
      (_ : ∀ y, κ (L.graph.sumInrCompl F.marks_eq_empty_of_isEmpty F'.marks_eq_empty_of_isEmpty
        W y) = y)
      (hb : MapsTo κ (L.graph.sumInr F.marks_eq_empty_of_isEmpty F'.marks_eq_empty_of_isEmpty
        W).basePoints L.graph.basePoints),
      emptySumClass W L =
        relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ hb L.cohomologyClass :=
    fun W _ L κ h1 h2 hb => (relativeCohomology.map_eq_extend_of_comp_eq_id 1 _ κ
      (ContinuousMap.ext h2) _ _ _ (Function.LeftInverse.injective h1) hb _).symm
  refine ⟨Sum.map i₁ j₁, Sum.map i₂ j₂, hW.sum hj, ?_, ?_, ?_,
    ⟨c', ⟨(J.comp ι₁).comp κ₁, (hJT.comp hι₁).comp hκ₁b, fun z => ?_, ?_⟩,
      ⟨(J.comp ι₂).comp κ₂, (hJT.comp hι₂).comp hκ₂b, fun z => ?_, ?_⟩,
      ⟨(J.comp ι₀).comp κ₃, (hJT.comp hι₀).comp hκ₃b, fun z => ?_, ?_⟩⟩, β, hβ, ?_⟩
  · show (X.graph.sumInr hA hC W₃).support =
      Sum.map i₁ j₁ '' (M.graph.sumInr hA hB W₁).support ∪
        Sum.map i₂ j₂ '' (N.graph.sumInr hB hC W₂).support
    rw [hs₁, hs₂, hs₃, hsupp, image_union, image_image, image_image, image_image, image_image]
    rfl
  · show {z ∈ (X.graph.sumInr hA hC W₃).figure.1 |
        z.1 ∉ range (Sum.map i₁ j₁ ∘ (W₁.sum M.toBordismB).outEnd)} =
      (ManifoldFigure.map (X := (W₁.sum M.toBordismB).carrier)
        (Y := (W₃.sum X.toBordismB).carrier) (Sum.map i₁ j₁) (M.graph.sumInr hA hB W₁).figure).1 ∪
        (ManifoldFigure.map (X := (W₂.sum N.toBordismB).carrier)
        (Y := (W₃.sum X.toBordismB).carrier) (Sum.map i₂ j₂) (N.graph.sumInr hB hC W₂).figure).1
    rw [e₁, e₂, f₁, f₂, CobordismGraph.figure_sumInr]
    refine Eq.trans ?_ ((congrArg (image _) hfig₁).trans (image_union _ _ _))
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, fun h => hz ((hseam _).2 h)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun h => hz ((hseam _).1 h)⟩
  · show (X.graph.sumInr hA hC W₃).figure.2 =
      (ManifoldFigure.map (X := (W₁.sum M.toBordismB).carrier)
        (Y := (W₃.sum X.toBordismB).carrier) (Sum.map i₁ j₁) (M.graph.sumInr hA hB W₁).figure).2 ∪
        (ManifoldFigure.map (X := (W₂.sum N.toBordismB).carrier)
        (Y := (W₃.sum X.toBordismB).carrier) (Sum.map i₂ j₂) (N.graph.sumInr hB hC W₂).figure).2
    rw [e₁, e₂, f₁, f₂, CobordismGraph.figure_sumInr]
    exact (congrArg (image _) hfig₂).trans (image_union _ _ _)
  · show Sum.inr (ι₁ (κ₁ z) : X.toBordismB.carrier) = Sum.map i₁ j₁ z.1
    rw [hv₁]
    exact congrArg (Sum.map i₁ j₁) (congrArg Subtype.val (hκ₁ z))
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ((J.comp ι₁).comp κ₁) _
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃ hκT c) = _
    refine Eq.trans ?_ (hclass W₁ M κ₁ hκ₁ hκ₁' hκ₁b).symm
    refine (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃
      ((J.comp ι₁).comp κ₁) hκT ((hJT.comp hι₁).comp hκ₁b) c
      (hκT.comp ((hJT.comp hι₁).comp hκ₁b))).trans ?_
    rw [← hc₁,
      relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁ κ₁ hι₁ hκ₁b c
        (hι₁.comp hκ₁b)]
    exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      _ _ (ContinuousMap.ext fun z => hκ₃' _)) c
  · show Sum.inr (ι₂ (κ₂ z) : X.toBordismB.carrier) = Sum.map i₂ j₂ z.1
    rw [hv₂]
    exact congrArg (Sum.map i₂ j₂) (congrArg Subtype.val (hκ₂ z))
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ((J.comp ι₂).comp κ₂) _
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃ hκT c) = _
    refine Eq.trans ?_ (hclass W₂ N κ₂ hκ₂ hκ₂' hκ₂b).symm
    refine (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃
      ((J.comp ι₂).comp κ₂) hκT ((hJT.comp hι₂).comp hκ₂b) c
      (hκT.comp ((hJT.comp hι₂).comp hκ₂b))).trans ?_
    rw [← hc₂,
      relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ κ₂ hι₂ hκ₂b c
        (hι₂.comp hκ₂b)]
    exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      _ _ (ContinuousMap.ext fun z => hκ₃' _)) c
  · show Sum.inr (ι₀ (κ₃ z) : X.toBordismB.carrier) = z.1
    rw [hv₀]
    exact congrArg Subtype.val (hκ₃ z)
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ((J.comp ι₀).comp κ₃) _
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃ hκT c) = _
    refine Eq.trans ?_ (hclass W₃ X κ₃ hκ₃ hκ₃' hκ₃b).symm
    refine (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ₃
      ((J.comp ι₀).comp κ₃) hκT ((hJT.comp hι₀).comp hκ₃b) c
      (hκT.comp ((hJT.comp hι₀).comp hκ₃b))).trans ?_
    rw [← hc₀,
      relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₀ κ₃ hι₀ hκ₃b c
        (hι₀.comp hκ₃b)]
    exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      _ _ (ContinuousMap.ext fun z => hκ₃' _)) c
  · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

end DecoratedCobordism

/-- **A value beside the empty surface.**  If a gluing of `W` and `N` along a surface `S`
without first real cohomology has the value `v` of `Z`, then so has a gluing along `∅ ⊔ S` of
the disjoint union of a decorated cobordism without points of weight `0` and `W`, with the
disjoint union of the one without points of weight `0` and `N`. -/
theorem StateSpace.exists_isDisjointUnion_isGluing_isValue_of_isEmpty {r : ℕ} [NeZero r]
    (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {A B : DecoratedSurface r} [IsEmpty A.surface.carrier]
    [IsEmpty B.surface.carrier] {E S E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)]
    {W : DecoratedCobordism E S} {N : DecoratedCobordism S E'} {X : DecoratedCobordism E E'}
    (hX : W.IsGluing N X) {v : ℂ} (hv : X.IsValue v) {I : DecoratedCobordism A B}
    [IsEmpty I.toBordismB.carrier] (hI : I.weight = 0) :
    ∃ (Y : DecoratedCobordism (A.sum E) (B.sum S))
      (N' : DecoratedCobordism (B.sum S) (B.sum E'))
      (Z : DecoratedCobordism (A.sum E) (B.sum E')),
      I.IsDisjointUnion W Y ∧ (DecoratedCobordism.ofIsEmpty B B 0).IsDisjointUnion N N' ∧
        Y.IsGluing N' Z ∧ Z.IsValue v := by
  have hXw : X.weight = W.weight + N.weight := by
    obtain ⟨-, -, -, -, -, -, -, β, -, hw⟩ := hX
    rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
  let I₂ := DecoratedCobordism.ofIsEmpty B B 0
  let I₃ := DecoratedCobordism.ofIsEmpty A B 0
  have hg : BordismB.IsGluing I.toBordismB I₂.toBordismB I₃.toBordismB (fun x => isEmptyElim x)
      (fun x => isEmptyElim x) :=
    BordismB.IsGluing.mk continuous_of_discreteTopology continuous_of_discreteTopology
      (fun x => isEmptyElim x) (fun x => isEmptyElim x) (Subsingleton.elim _ _)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  have h₁ := DecoratedCobordism.isDisjointUnion_emptySum I W
  have h₃ := DecoratedCobordism.isDisjointUnion_emptySum I₃ X
  have h₂ := DecoratedCobordism.isDisjointUnion_emptySum I₂ N
  have hglue := hX.emptySum hg (I.weight + W.weight) (I₂.weight + N.weight)
  have hw : I.weight + W.weight + (I₂.weight + N.weight) = I₃.weight + X.weight := by
    simp [I₂, I₃, hI, hXw]
  rw [hw] at hglue
  have hval := DecoratedCobordism.IsValue.disjointUnion h₃
    ((DecoratedCobordism.isValue_ofIsEmpty_iff hr h4 A B 0 _).2 rfl) hv
  exact ⟨_, _, _, h₁, h₂, hglue, by simpa using hval⟩

/-- **A nonzero vector beside the empty surface.**  If a gluing of `W` and `N` along a surface
`S` without first real cohomology has a nonzero value of `Z`, then the vector of `V(∅ ⊔ S)` of
the disjoint union of a decorated cobordism without points of weight `0` and `W` is not zero. -/
theorem StateSpace.exists_isDisjointUnion_mk_ne_zero_of_isEmpty {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (h4 : ¬ 4 ∣ r) {A B : DecoratedSurface r} [IsEmpty A.surface.carrier]
    [IsEmpty B.surface.carrier] {E S E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)]
    {W : DecoratedCobordism E S} {N : DecoratedCobordism S E'} {X : DecoratedCobordism E E'}
    (hX : W.IsGluing N X) {v : ℂ} (hv : X.IsValue v)
    (hv0 : v ≠ 0) {I : DecoratedCobordism A B} [IsEmpty I.toBordismB.carrier] (hI : I.weight = 0) :
    ∃ Y : DecoratedCobordism (A.sum E) (B.sum S),
      I.IsDisjointUnion W Y ∧ StateSpace.of Y ≠ 0 := by
  obtain ⟨Y, N', Z, h₁, -, hglue, hval⟩ :=
    StateSpace.exists_isDisjointUnion_isGluing_isValue_of_isEmpty hr h4 hX hv hI
  exact ⟨Y, h₁, StateSpace.mk_ne_zero_of_isGluing hglue hval hv0⟩

end CGP
