/-
Mapping cylinders of disjoint unions of diffeomorphisms of decorated surfaces.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Lemmas.Manifold.Sum

/-!
# Mapping cylinders and identity cylinders of disjoint unions of decorated surfaces

The disjoint union of two bordisms identified with the cylinders over `N` and `N'` is identified
with the cylinder over `N ⊔ N'`, through the distributivity
`[0, 1] × N ⊔ [0, 1] × N' ≃ [0, 1] × (N ⊔ N')`.  For decorated surfaces `S` and `T` the vertical
ribbons over the marked points of `S ⊔ T` are those over the marked points of `S` and of `T`,
and the class of `S ⊔ T` restricts to the classes of `S` and `T`.  So a mapping cylinder of the
disjoint union `f ⊔ g` of two diffeomorphisms is a disjoint union of the mapping cylinders of
`f` and `g`, and an identity cylinder of `S ⊔ T` is a disjoint union of the identity cylinders
of `S` and `T`.

## Main results

* `AlgebraicTopology.relativeCohomology.map_extend_of_forall_notMem`: the pull-back of an
  extension by zero along a map into the rest of the space is zero.
* `CGP.IsCylinderMap.exists_sum`: the disjoint union of two cylinders is identified with every
  cylinder over the disjoint union.
* `CGP.verticalFigure_sum`: the vertical ribbons over a disjoint union.
* `CGP.DecoratedSurface.map_sumInl_cohomologyClass`,
  `CGP.DecoratedSurface.map_sumInr_cohomologyClass`: the class of a disjoint union restricts to
  the classes of the two surfaces.
* `CGP.DecoratedCobordism.IsMappingCylinder.image_pt_marks`: a diffeomorphism which has a
  mapping cylinder carries the marked points onto the marked points.
* `CGP.DecoratedCobordism.IsMappingCylinder.isDisjointUnion`: a mapping cylinder of `f ⊔ g` is
  a disjoint union of every mapping cylinder of `f` and every mapping cylinder of `g`.
* `CGP.DecoratedCobordism.IsMappingCylinder.isDisjointUnion_refl`: an identity cylinder of
  `S ⊔ T` is a disjoint union of every identity cylinder of `S` and every identity cylinder of
  `T`.
* `CGP.DecoratedCobordism.IsMappingCylinder.exists_isDisjointUnion_refl`: two identity cylinders
  have a disjoint union, which is an identity cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace AlgebraicTopology

universe u v w

/-- The pull-back, along a map whose image does not meet the image of an embedding onto an open
and closed subset, of the extension by zero of a relative class along this embedding is zero. -/
theorem relativeCohomology.map_extend_of_forall_notMem {R : Type w} [CommRing R] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Type v} [AddCommGroup A]
    [Module R A] {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ) (f : C(X, Y)) (g : C(Z, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S)
    (hgUT : Set.MapsTo g U T) (hg : ∀ z, g z ∉ Set.range f) (c : relativeCohomology R X A S n) :
    relativeCohomology.map R A n g hgUT (relativeCohomology.extend R A n f hf hcl hST c) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.extend_mk (R := R), relativeCohomology.map_mk R A]
  have h0 : relativeCocycleMap R A n g hgUT (relativeCocycleExtend R A n f hf hcl hST φ) = 0 := by
    refine Subtype.ext (funext fun σ => ?_)
    change singularCochainExtend R A n f (φ : singularCochain X A n)
      ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk n)) σ) = 0
    refine singularCochainExtend_apply_of_not_exists (R := R) n f _ _ ?_
    rintro ⟨τ, hτ⟩
    have h1 := toMap_toSSet_map f τ (stdSimplex.vertex (S := ℝ) 0)
    rw [hτ, toMap_toSSet_map] at h1
    exact hg _ ⟨_, h1.symm⟩
  rw [h0]
  rfl

end AlgebraicTopology

namespace CGP

variable {r : ℕ}

/-- The disjoint union of two bordisms identified with the cylinders over `N` and `N'`, with
their incoming ends read through `f` and `f'`, is identified with every bordism identified with
the cylinder over `N ⊔ N'` with its incoming end read through `f ⊔ f'`: there is a
diffeomorphism which preserves the orientation and the collars near the boundary and which, read
in the cylinders, is the inclusion of `[0, 1] × N` and of `[0, 1] × N'` into
`[0, 1] × (N ⊔ N')`. -/
theorem IsCylinderMap.exists_sum {m : ℕ} {M N M' N' : ClosedOrientedManifold m}
    {W : BordismB M N} {W' : BordismB M' N'} {V : BordismB (M.sum M') (N.sum N')}
    {f : M.carrier → N.carrier} {f' : M'.carrier → N'.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    {ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N'.carrier)}
    {χ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × (N.sum N').carrier)}
    (h : IsCylinderMap W f ψ) (h' : IsCylinderMap W' f' ψ')
    (hV : IsCylinderMap V (Sum.map f f') χ) :
    ∃ Ψ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier,
      IsBordismEquiv (W.sum W') V Ψ ∧
      (∀ x : W.carrier, χ (Ψ (Sum.inl x)) = ((ψ x).1, Sum.inl (ψ x).2)) ∧
      ∀ x : W'.carrier, χ (Ψ (Sum.inr x)) = ((ψ' x).1, Sum.inr (ψ' x).2) := by
  let d := (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) N.carrier N'.carrier (Icc (0 : ℝ) 1)
    ∞).symm
  let Ψ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier :=
    ((Diffeomorph.sumCongrModel ψ ψ').trans d).trans χ.symm
  have hl : ∀ x : W.carrier, Ψ (Sum.inl x) = χ.symm ((ψ x).1, Sum.inl (ψ x).2) := fun x => rfl
  have hr : ∀ x : W'.carrier, Ψ (Sum.inr x) = χ.symm ((ψ' x).1, Sum.inr (ψ' x).2) := fun x => rfl
  obtain ⟨ho, ε, hε, hin, hout⟩ := h
  obtain ⟨ho', ε', hε', hin', hout'⟩ := h'
  obtain ⟨hoV, εV, hεV, hinV, houtV⟩ := hV
  refine ⟨Ψ, ⟨?_, ⟨min ε (min ε' εV), lt_min hε (lt_min hε' hεV), ?_⟩,
    ⟨min ε (min ε' εV), lt_min hε (lt_min hε' hεV), ?_⟩⟩,
    fun x => (congrArg χ (hl x)).trans (χ.apply_symm_apply _),
    fun x => (congrArg χ (hr x)).trans (χ.apply_symm_apply _)⟩
  · have hχ := (Manifold.Orientation.preserves_prod_sum_iff (Manifold.Orientation.icc 0 1)
      N.orientation N'.orientation V.orientation χ.symm).1 hoV.diffeomorph_symm
    refine (Manifold.Orientation.preserves_sum_iff W.orientation W'.orientation V.orientation
      Ψ).2 ⟨fun x => ?_, fun x => ?_⟩
    · have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
          (χ.symm ∘ Prod.map id Sum.inl) (ψ x) :=
        (Manifold.mdifferentiableAt_comp_prodMap_id_inl χ.symm (ψ x).1 (ψ x).2).2
          (χ.symm.mdifferentiable (by simp) _)
      have key := Manifold.Orientation.PreservesAt.comp (hχ.1 (ψ x)) (ho x) hd
        (ψ.mdifferentiable (by simp) _)
      exact key
    · have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
          (χ.symm ∘ Prod.map id Sum.inr) (ψ' x) :=
        (Manifold.mdifferentiableAt_comp_prodMap_id_inr χ.symm (ψ' x).1 (ψ' x).2).2
          (χ.symm.mdifferentiable (by simp) _)
      have key := Manifold.Orientation.PreservesAt.comp (hχ.2 (ψ' x)) (ho' x) hd
        (ψ'.mdifferentiable (by simp) _)
      exact key
  · rintro ⟨u, y | y⟩ hp
    · have h1 := hin (u, y) (hp.trans_le (min_le_left _ _))
      have h2 := hinV (u, Sum.inl y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inl (W.inCollar (u, y))) = V.inCollar (u, Sum.inl y)
      rw [hl]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inl h1.2).trans h2.2.symm)
    · have h1 := hin' (u, y) (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := hinV (u, Sum.inr y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inr (W'.inCollar (u, y))) = V.inCollar (u, Sum.inr y)
      rw [hr]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inr h1.2).trans h2.2.symm)
  · rintro ⟨u, y | y⟩ hp
    · have h1 := hout (u, y) (hp.trans_le (min_le_left _ _))
      have h2 := houtV (u, Sum.inl y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inl (W.outCollar (u, y))) = V.outCollar (u, Sum.inl y)
      rw [hl]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inl h1.2).trans h2.2.symm)
    · have h1 := hout' (u, y) (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := houtV (u, Sum.inr y) (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change Ψ (Sum.inr (W'.outCollar (u, y))) = V.outCollar (u, Sum.inr y)
      rw [hr]
      refine χ.injective ((χ.apply_symm_apply _).trans ?_)
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) ((congrArg Sum.inr h1.2).trans h2.2.symm)

/-- The vertical ribbons over the marked points of a disjoint union of two decorated surfaces
are those over the marked points of the first and those over the marked points of the second. -/
theorem verticalFigure_sum (S T : DecoratedSurface r) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → (S.sum T).surface.carrier → X) :
    (verticalFigure (S.sum T) j).1 =
      (verticalFigure S (fun t x => j t (Sum.inl x))).1 ∪
        (verticalFigure T (fun t x => j t (Sum.inr x))).1 := by
  have hl : ∀ (q : MarkedPoint r S.surface) (t : ℝ),
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x : S.surface.carrier => j t (Sum.inl x)) q.pt =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (Sum.inl q.pt) :=
    fun q t => Manifold.mfderiv_comp_inl (j t) q.pt
  have hr : ∀ (q : MarkedPoint r T.surface) (t : ℝ),
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x : T.surface.carrier => j t (Sum.inr x)) q.pt =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) (Sum.inr q.pt) :=
    fun q t => Manifold.mfderiv_comp_inr (j t) q.pt
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp
    · refine Or.inl ⟨q, hq, t, ht, a, ha, b, hb, c, ?_⟩
      refine MarkDiscs.figurePoint_ext rfl rfl ?_ _
      rw [hl]
      rfl
    · refine Or.inr ⟨q, hq, t, ht, a, ha, b, hb, c, ?_⟩
      refine MarkDiscs.figurePoint_ext rfl rfl ?_ _
      rw [hr]
      rfl
  · rintro (⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩ | ⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩)
    · refine ⟨q.inl, Or.inl ⟨q, hq, rfl⟩, t, ht, a, ha, b, hb, c, ?_⟩
      refine MarkDiscs.figurePoint_ext rfl rfl ?_ _
      rw [hl]
      rfl
    · refine ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, t, ht, a, ha, b, hb, c, ?_⟩
      refine MarkDiscs.figurePoint_ext rfl rfl ?_ _
      rw [hr]
      rfl

namespace DecoratedSurface

variable (S T : DecoratedSurface r)

/-- The inclusion of the first of two decorated surfaces into their disjoint union carries base
points to base points. -/
theorem mapsTo_sumInl :
    MapsTo (S.sumInl T) (Subtype.val ⁻¹' range S.base)
      (Subtype.val ⁻¹' range (S.sum T).base) :=
  fun z hz => (S.inl_mem_range_sumBase T z.1).2 hz

/-- The inclusion of the second of two decorated surfaces into their disjoint union carries base
points to base points. -/
theorem mapsTo_sumInr :
    MapsTo (S.sumInr T) (Subtype.val ⁻¹' range T.base)
      (Subtype.val ⁻¹' range (S.sum T).base) :=
  fun z hz => (S.inr_mem_range_sumBase T z.1).2 hz

/-- The class of a disjoint union of two decorated surfaces restricts to the class of the
first. -/
theorem map_sumInl_cohomologyClass :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInl T)
      (S.mapsTo_sumInl T) (S.sum T).cohomologyClass = S.cohomologyClass := by
  have h1 := relativeCohomology.map_extend_self 1 (S.sumInl T) (S.isEmbedding_sumInl T)
    (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T) (S.mapsTo_sumInl T)
    S.cohomologyClass
  have h2 := relativeCohomology.map_extend_of_forall_notMem 1 (S.sumInr T) (S.sumInl T)
    (S.isEmbedding_sumInr T) (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T)
    (S.mapsTo_sumInl T) (fun z ⟨w, hw⟩ => Sum.inr_ne_inl (congrArg Subtype.val hw))
    T.cohomologyClass
  exact (map_add (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInl T)
    (S.mapsTo_sumInl T)) _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (add_zero _))

/-- The class of a disjoint union of two decorated surfaces restricts to the class of the
second. -/
theorem map_sumInr_cohomologyClass :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInr T)
      (S.mapsTo_sumInr T) (S.sum T).cohomologyClass = T.cohomologyClass := by
  have h1 := relativeCohomology.map_extend_self 1 (S.sumInr T) (S.isEmbedding_sumInr T)
    (S.isClopen_range_sumInr T) (S.sumInr_preimage_subset T) (S.mapsTo_sumInr T)
    T.cohomologyClass
  have h2 := relativeCohomology.map_extend_of_forall_notMem 1 (S.sumInl T) (S.sumInr T)
    (S.isEmbedding_sumInl T) (S.isClopen_range_sumInl T) (S.sumInl_preimage_subset T)
    (S.mapsTo_sumInr T) (fun z ⟨w, hw⟩ => Sum.inl_ne_inr (congrArg Subtype.val hw))
    S.cohomologyClass
  exact (map_add (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInr T)
    (S.mapsTo_sumInr T)) _ _).trans ((congrArg₂ (· + ·) h2 h1).trans (zero_add _))

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r] {S S' T T' : DecoratedSurface r}

/-- A diffeomorphism which has a mapping cylinder carries the marked points of the first surface
onto the marked points of the second. -/
theorem IsMappingCylinder.image_pt_marks
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    f '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S'.marks := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨ψ, hψ, hfig, -⟩ := h
    exact apply_pt_mem_of_isCylinderMap hψ hfig hp
  · by_contra hy'
    have hx : f.symm y ∉ MarkedPoint.pt '' S.marks :=
      fun hx => hy' ⟨_, hx, f.apply_symm_apply y⟩
    obtain ⟨ι, -, hι, -⟩ := h.isPullbackOn
    have h1 : f (f.symm y) ∉ MarkedPoint.pt '' S'.marks := by
      rw [← hι ⟨f.symm y, hx⟩]
      exact (ι ⟨f.symm y, hx⟩).2
    rw [f.apply_symm_apply] at h1
    exact h1 hy

/-- **The mapping cylinder of a disjoint union.**  A mapping cylinder of the disjoint union
`f ⊔ g` of two diffeomorphisms of decorated surfaces is a disjoint union of every mapping
cylinder of `f` and every mapping cylinder of `g`: read in the three cylinders, the
diffeomorphism is the inclusion of `[0, 1] × S'` and of `[0, 1] × T'` into
`[0, 1] × (S' ⊔ T')`; it carries the vertical ribbons to the vertical ribbons, and the class of
the cylinder over `S' ⊔ T'` restricts to the classes of the two cylinders. -/
theorem IsMappingCylinder.isDisjointUnion
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism T T'}
    {X : DecoratedCobordism (S.sum T) (S'.sum T')}
    (h₁ : M₁.IsMappingCylinder f) (h₂ : M₂.IsMappingCylinder g)
    (hX : X.IsMappingCylinder (ClosedOrientedManifold.sumCongr f g)) :
    M₁.IsDisjointUnion M₂ X := by
  have hm₁ := h₁.image_pt_marks
  have hm₂ := h₂.image_pt_marks
  have hmX : Sum.map f g '' (MarkedPoint.pt '' (S.sum T).marks) =
      MarkedPoint.pt '' (S'.sum T').marks := hX.image_pt_marks
  obtain ⟨ψ₁, hψ₁, hfig₁, ⟨ι₁, hι₁, hιv₁, hιc₁⟩, hw₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, hfig₂, ⟨ι₂, hι₂, hιv₂, hιc₂⟩, hw₂⟩ := h₂
  obtain ⟨χ, hχ, hfigX, ⟨ιX, hιX, hιvX, hιcX⟩, hwX⟩ := hX
  have hψ₁' : IsCylinderMap M₁.toBordismB f ψ₁ := hψ₁
  have hψ₂' : IsCylinderMap M₂.toBordismB g ψ₂ := hψ₂
  have hχ' : IsCylinderMap X.toBordismB (Sum.map f g) χ := hχ
  obtain ⟨Ψ, hΨ, hl, hr⟩ := IsCylinderMap.exists_sum (V := X.toBordismB) hψ₁' hψ₂' hχ'
  have hl' : ∀ x : M₁.toBordismB.carrier, Ψ (Sum.inl x) = χ.symm ((ψ₁ x).1, Sum.inl (ψ₁ x).2) :=
    fun x => χ.injective ((hl x).trans (χ.apply_symm_apply _).symm)
  have hr' : ∀ x : M₂.toBordismB.carrier, Ψ (Sum.inr x) = χ.symm ((ψ₂ x).1, Sum.inr (ψ₂ x).2) :=
    fun x => χ.injective ((hr x).trans (χ.apply_symm_apply _).symm)
  have hfigl : M₁.graph.figure.map (Ψ ∘ Sum.inl) = verticalFigure S'
      (fun t x => χ.symm (projIcc (0 : ℝ) 1 zero_le_one t, Sum.inl x)) := by
    rw [hfig₁, verticalFigure_map]
    · refine congrArg (verticalFigure S') (funext fun t => funext fun x => ?_)
      refine (hl' _).trans ?_
      rw [Diffeomorph.apply_symm_apply]
    · intro p _ t _
      exact (Manifold.mdifferentiableAt_comp_inl Ψ _).2 (Ψ.mdifferentiable (by simp) _)
    · intro p _ t ht
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, p.pt)) t :=
        contMDiffAt_id.prodMk contMDiffAt_const
      have h2 := ContMDiffAt.comp t (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp t ψ₁.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
    · intro p _ t ht
      have h1 : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun x : S'.surface.carrier => (t, x)) p.pt :=
        contMDiffAt_const.prodMk contMDiffAt_id
      have h2 := ContMDiffAt.comp p.pt (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp p.pt ψ₁.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
  have hfigr : M₂.graph.figure.map (Ψ ∘ Sum.inr) = verticalFigure T'
      (fun t x => χ.symm (projIcc (0 : ℝ) 1 zero_le_one t, Sum.inr x)) := by
    rw [hfig₂, verticalFigure_map]
    · refine congrArg (verticalFigure T') (funext fun t => funext fun x => ?_)
      refine (hr' _).trans ?_
      rw [Diffeomorph.apply_symm_apply]
    · intro p _ t _
      exact (Manifold.mdifferentiableAt_comp_inr Ψ _).2 (Ψ.mdifferentiable (by simp) _)
    · intro p _ t ht
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, p.pt)) t :=
        contMDiffAt_id.prodMk contMDiffAt_const
      have h2 := ContMDiffAt.comp t (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp t ψ₂.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
    · intro p _ t ht
      have h1 : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun x : T'.surface.carrier => (t, x)) p.pt :=
        contMDiffAt_const.prodMk contMDiffAt_id
      have h2 := ContMDiffAt.comp p.pt (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp p.pt ψ₂.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
  have hsupp₁ : ∀ x : M₁.toBordismB.carrier,
      x ∈ M₁.graph.support ↔ (ψ₁ x).2 ∈ MarkedPoint.pt '' S'.marks :=
    mem_support_iff_of_isCylinderMap hψ₁' hfig₁ hm₁
  have hsupp₂ : ∀ x : M₂.toBordismB.carrier,
      x ∈ M₂.graph.support ↔ (ψ₂ x).2 ∈ MarkedPoint.pt '' T'.marks :=
    mem_support_iff_of_isCylinderMap hψ₂' hfig₂ hm₂
  have hsuppX : ∀ x : X.toBordismB.carrier,
      x ∈ X.graph.support ↔ (χ x).2 ∈ MarkedPoint.pt '' (S'.sum T').marks :=
    mem_support_iff_of_isCylinderMap hχ' hfigX hmX
  refine ⟨Ψ, hΨ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfigX, hfigl, hfigr]
    exact verticalFigure_sum S' T' _
  · rw [hfigX, hfigl, hfigr]
    exact (union_self _).symm
  · have hn : ∀ x : ↥(M₁.graph.support)ᶜ, Ψ (Sum.inl x.1) ∉ X.graph.support := by
      intro x hx
      exact x.2 ((hsupp₁ _).2 ((S'.inl_mem_pt_sumMarks T' _).1
        (Set.mem_of_eq_of_mem (congrArg Prod.snd (hl x.1)).symm ((hsuppX _).1 hx))))
    let ι₀ : C(↥(M₁.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
      ⟨fun x => ⟨Ψ (Sum.inl x.1), hn x⟩,
        ((Ψ.continuous.comp continuous_inl).comp continuous_subtype_val).subtype_mk _⟩
    have hι₀ : MapsTo ι₀ M₁.graph.basePoints X.graph.basePoints := by
      rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
      · refine Or.inl ⟨Sum.inl y, (S.inl_mem_range_sumBase T y).2 hy, χ.injective ?_⟩
        have h1 : ψ₁ x.1 = (⟨0, left_mem_Icc.2 zero_le_one⟩, f y) :=
          (congrArg ψ₁ hyx.symm).trans (hψ₁'.apply_inEnd_eq y)
        have h2 : χ (Ψ (Sum.inl x.1)) =
            (⟨0, left_mem_Icc.2 zero_le_one⟩, Sum.inl (f y)) :=
          (hl x.1).trans (Prod.ext (show (ψ₁ x.1).1 = _ from congrArg Prod.fst h1)
            (show Sum.inl (ψ₁ x.1).2 = Sum.inl (f y) from
              congrArg Sum.inl (congrArg Prod.snd h1)))
        exact (hχ'.apply_inEnd_eq _).trans h2.symm
      · refine Or.inr ⟨Sum.inl y, (S'.inl_mem_range_sumBase T' y).2 hy, χ.injective ?_⟩
        have h1 : ψ₁ x.1 = (⟨1, right_mem_Icc.2 zero_le_one⟩, y) :=
          (congrArg ψ₁ hyx.symm).trans (hψ₁'.apply_outEnd_eq y)
        have h2 : χ (Ψ (Sum.inl x.1)) = (⟨1, right_mem_Icc.2 zero_le_one⟩, Sum.inl y) :=
          (hl x.1).trans (Prod.ext (show (ψ₁ x.1).1 = _ from congrArg Prod.fst h1)
            (show Sum.inl (ψ₁ x.1).2 = Sum.inl y from
              congrArg Sum.inl (congrArg Prod.snd h1)))
        exact (hχ'.apply_outEnd_eq _).trans h2.symm
    refine ⟨ι₀, hι₀, fun x => rfl, ?_⟩
    have hcomp : MapsTo (ιX.comp ι₀) M₁.graph.basePoints
        (Subtype.val ⁻¹' range (S'.sum T').base) := hιX.comp hι₀
    have hcomp' : MapsTo ((S'.sumInl T').comp ι₁) M₁.graph.basePoints
        (Subtype.val ⁻¹' range (S'.sum T').base) := (S'.mapsTo_sumInl T').comp hι₁
    have heq : ιX.comp ι₀ = (S'.sumInl T').comp ι₁ := ContinuousMap.ext fun x => Subtype.ext <|
      (hιvX _).trans ((congrArg Prod.snd (hl x.1)).trans (congrArg Sum.inl (hιv₁ x).symm))
    rw [← hιcX, ← hιc₁, relativeCohomology.map_map ℤ _ 1 ιX ι₀ hιX hι₀ _ hcomp,
      relativeCohomology.map_congr ℤ _ 1 hcomp hcomp' heq]
    exact (relativeCohomology.map_map ℤ _ 1 (S'.sumInl T') ι₁ (S'.mapsTo_sumInl T') hι₁ _
      hcomp').symm.trans (congrArg _ (S'.map_sumInl_cohomologyClass T'))
  · have hn : ∀ x : ↥(M₂.graph.support)ᶜ, Ψ (Sum.inr x.1) ∉ X.graph.support := by
      intro x hx
      exact x.2 ((hsupp₂ _).2 ((S'.inr_mem_pt_sumMarks T' _).1
        (Set.mem_of_eq_of_mem (congrArg Prod.snd (hr x.1)).symm ((hsuppX _).1 hx))))
    let ι₀ : C(↥(M₂.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
      ⟨fun x => ⟨Ψ (Sum.inr x.1), hn x⟩,
        ((Ψ.continuous.comp continuous_inr).comp continuous_subtype_val).subtype_mk _⟩
    have hι₀ : MapsTo ι₀ M₂.graph.basePoints X.graph.basePoints := by
      rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
      · refine Or.inl ⟨Sum.inr y, (S.inr_mem_range_sumBase T y).2 hy, χ.injective ?_⟩
        have h1 : ψ₂ x.1 = (⟨0, left_mem_Icc.2 zero_le_one⟩, g y) :=
          (congrArg ψ₂ hyx.symm).trans (hψ₂'.apply_inEnd_eq y)
        have h2 : χ (Ψ (Sum.inr x.1)) =
            (⟨0, left_mem_Icc.2 zero_le_one⟩, Sum.inr (g y)) :=
          (hr x.1).trans (Prod.ext (show (ψ₂ x.1).1 = _ from congrArg Prod.fst h1)
            (show Sum.inr (ψ₂ x.1).2 = Sum.inr (g y) from
              congrArg Sum.inr (congrArg Prod.snd h1)))
        exact (hχ'.apply_inEnd_eq _).trans h2.symm
      · refine Or.inr ⟨Sum.inr y, (S'.inr_mem_range_sumBase T' y).2 hy, χ.injective ?_⟩
        have h1 : ψ₂ x.1 = (⟨1, right_mem_Icc.2 zero_le_one⟩, y) :=
          (congrArg ψ₂ hyx.symm).trans (hψ₂'.apply_outEnd_eq y)
        have h2 : χ (Ψ (Sum.inr x.1)) = (⟨1, right_mem_Icc.2 zero_le_one⟩, Sum.inr y) :=
          (hr x.1).trans (Prod.ext (show (ψ₂ x.1).1 = _ from congrArg Prod.fst h1)
            (show Sum.inr (ψ₂ x.1).2 = Sum.inr y from
              congrArg Sum.inr (congrArg Prod.snd h1)))
        exact (hχ'.apply_outEnd_eq _).trans h2.symm
    refine ⟨ι₀, hι₀, fun x => rfl, ?_⟩
    have hcomp : MapsTo (ιX.comp ι₀) M₂.graph.basePoints
        (Subtype.val ⁻¹' range (S'.sum T').base) := hιX.comp hι₀
    have hcomp' : MapsTo ((S'.sumInr T').comp ι₂) M₂.graph.basePoints
        (Subtype.val ⁻¹' range (S'.sum T').base) := (S'.mapsTo_sumInr T').comp hι₂
    have heq : ιX.comp ι₀ = (S'.sumInr T').comp ι₂ := ContinuousMap.ext fun x => Subtype.ext <|
      (hιvX _).trans ((congrArg Prod.snd (hr x.1)).trans (congrArg Sum.inr (hιv₂ x).symm))
    rw [← hιcX, ← hιc₂, relativeCohomology.map_map ℤ _ 1 ιX ι₀ hιX hι₀ _ hcomp,
      relativeCohomology.map_congr ℤ _ 1 hcomp hcomp' heq]
    exact (relativeCohomology.map_map ℤ _ 1 (S'.sumInr T') ι₂ (S'.mapsTo_sumInr T') hι₂ _
      hcomp').symm.trans (congrArg _ (S'.map_sumInr_cohomologyClass T'))
  · rw [hwX, hw₁, hw₂, add_zero]

/-- **The identity cylinder of a disjoint union.**  An identity cylinder of `S ⊔ T` is a
disjoint union of every identity cylinder of `S` and every identity cylinder of `T`. -/
theorem IsMappingCylinder.isDisjointUnion_refl {M₁ : DecoratedCobordism S S}
    {M₂ : DecoratedCobordism T T} {X : DecoratedCobordism (S.sum T) (S.sum T)}
    (h₁ : M₁.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (h₂ : M₂.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞))
    (hX : X.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞)) :
    M₁.IsDisjointUnion M₂ X := by
  have e : Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞ =
      ClosedOrientedManifold.sumCongr (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) :=
    Diffeomorph.ext fun x => by rcases x with x | x <;> rfl
  rw [e] at hX
  exact h₁.isDisjointUnion h₂ hX

/-- Two identity cylinders have a disjoint union, which is an identity cylinder of the disjoint
union of the two decorated surfaces. -/
theorem IsMappingCylinder.exists_isDisjointUnion_refl {M₁ : DecoratedCobordism S S}
    {M₂ : DecoratedCobordism T T}
    (h₁ : M₁.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (h₂ : M₂.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)) :
    ∃ X : DecoratedCobordism (S.sum T) (S.sum T),
      X.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
        M₁.IsDisjointUnion M₂ X := by
  obtain ⟨X, hX⟩ := exists_isMappingCylinder_refl (S.sum T)
  exact ⟨X, hX, h₁.isDisjointUnion_refl h₂ hX⟩

end DecoratedCobordism

end CGP
