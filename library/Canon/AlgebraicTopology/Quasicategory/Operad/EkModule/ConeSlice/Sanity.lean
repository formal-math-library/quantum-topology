import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice

namespace SSet.LeftConeMapSanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.LeftConeMap

/-- The top simplex of `Δ¹`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev ι₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The vertex of `Δ⁰`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev pt₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The 2-simplex of `Δ⁰ ⋆ Δ¹` joining the cone point to the edge of `Δ¹` (the Kan extension unit
at `([0], [1])`).

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev coneTri : (leftCone (Δ[1] : SSet.{0})) _⦋2⦌ :=
  ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
    ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
      (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[1] : SSet.{0})))).app
    (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋1⦌)) (pt₀, ι₀₁)

/-- `Δ⁰ ⋆ Δ¹ → Δ²` carries the cone triangle to the top simplex of `Δ²`: the map is onto the
non-degenerate 2-simplex, as `Δ⁰ ⋆ Δ¹ ≅ Δ²` asks.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftConeToStdSimplex_coneTri :
    (leftConeToStdSimplex 1).app _ coneTri = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
  change stdSimplex.objEquiv.symm ((coneDesc 1).app _
    (((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor AugmentedSimplexCategoryᵒᵖ AugmentedSimplexCategoryᵒᵖ Type).obj
        (trivAugmentationPresheaf Δ[0], trivAugmentationPresheaf (Δ[1] : SSet.{0})))).app
      (op (WithInitial.of ⦋0⦌), op (WithInitial.of ⦋1⦌)) (pt₀, ι₀₁)) : _) = _
  rw [coneDesc_unit]
  change stdSimplex.objEquiv.symm (((augToYo 0).app _ pt₀ ⊗ₘ (augToYo 1).app _ ι₀₁ :
    WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌ ⟶ WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌)) = _
  rw [augToYo_app, augToYo_app]
  have h0 : stdSimplex.objEquiv pt₀ = 𝟙 ⦋0⦌ := Equiv.apply_symm_apply _ _
  have h1 : stdSimplex.objEquiv ι₀₁ = 𝟙 ⦋1⦌ := Equiv.apply_symm_apply _ _
  rw [h0, h1]
  exact congrArg stdSimplex.objEquiv.symm
    (AugmentedSimplexCategory.tensor_id (WithInitial.of ⦋0⦌) (WithInitial.of ⦋1⦌))

/-- The cone point of `Δ⁰ ⋆ Δ¹` goes to the vertex `0` of `Δ²`, not to `2`: the cone point comes
first (the right cone `Δ¹ ⋆ Δ⁰` would put it last).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem conePoint_vertex :
    stdSimplex.obj₀Equiv ((leftConeToStdSimplex 1).app _
      (yonedaEquiv (leftConePoint.app (Δ[1] : SSet.{0})))) = 0 ∧
    stdSimplex.obj₀Equiv ((leftConeToStdSimplex 1).app _
      (yonedaEquiv (leftConePoint.app (Δ[1] : SSet.{0})))) ≠ 2 := by
  have h : (leftConeToStdSimplex 1).app _ (yonedaEquiv (leftConePoint.app (Δ[1] : SSet.{0}))) =
      stdSimplex.objEquiv.symm (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) := by
    change yonedaEquiv (leftConePoint.app (Δ[1] : SSet.{0}) ≫ leftConeToStdSimplex 1) = _
    erw [leftConePoint_comp_leftConeToStdSimplex]
    exact yonedaEquiv_map _
  rw [h]
  exact ⟨by decide, by decide⟩

/-- The base `Δ¹` of `Δ⁰ ⋆ Δ¹` goes to the face `{1, 2}` of `Δ²`: its vertices `0, 1` go to
`1, 2`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem base_vertices :
    (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom 0 = 1 ∧
    (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).toOrderHom 1 = 2 ∧
    (leftConeIncl.app (Δ[1] : SSet.{0}) ≫ leftConeToStdSimplex 1) =
      SSet.stdSimplex.{0}.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) :=
  ⟨by decide, by decide, leftConeIncl_comp_leftConeToStdSimplex 1⟩

/-- The face of the cone triangle opposite the cone point (the base edge of `Δ¹`) goes to the face
`{1, 2}` of `Δ²`; the face opposite `2` (the cone edge to `0` of `Δ¹`) goes to `{0, 1}`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftConeToStdSimplex_coneTri_faces :
    stdSimplex.objEquiv ((leftConeToStdSimplex 1).app _ ((leftCone (Δ[1] : SSet.{0})).δ 0 coneTri))
      = SimplexCategory.δ 0 ∧
    stdSimplex.objEquiv ((leftConeToStdSimplex 1).app _ ((leftCone (Δ[1] : SSet.{0})).δ 2 coneTri))
      = SimplexCategory.δ 2 := by
  rw [δ_naturality_apply, δ_naturality_apply, leftConeToStdSimplex_coneTri]
  exact ⟨by decide, by decide⟩

/-- The inverse of `Δ⁰ ⋆ Δ¹ ≅ Δ²` sends the top simplex of `Δ²` to the cone triangle.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftConeIso_inv_top :
    (leftConeIso 1).inv.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) : (Δ[0 + 1 + 1] : SSet.{0}) _⦋2⦌) =
      coneTri := by
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (leftConeIso 1).hom_inv_id (op ⦋2⦌)) coneTri
  refine Eq.trans ?_ h1
  change _ = (leftConeIso 1).inv.app _ ((leftConeToStdSimplex 1).app _ coneTri)
  rw [leftConeToStdSimplex_coneTri]

/-- The vertex `id_x` of `X_{x/}` (the constant map) is the degenerate edge at `x`: at `X = Δ²`,
`x = 0`, the edge `0 → 0`, not an edge to another vertex.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem simplexEquiv_symm_const :
    stdSimplex.objEquiv ((underSlice.simplexEquiv (stdSimplex.obj₀Equiv.symm 0 :
      (Δ[2] : SSet.{0}) _⦋0⦌) 0).symm ⟨const _, comp_const _ _⟩).1 =
        SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 := by
  change stdSimplex.objEquiv (yonedaEquiv ((leftConeIso 0).inv ≫ const _)) = _
  rw [comp_const]
  decide

/-- `augToYo 2` sends the edge `0 → 2` of `Δ²` to its map `[1] → [2]`, the face `δ₁` (values
`0, 2`), not the identity-like `δ₂` (values `0, 1`).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem augToYo_edge :
    WithInitial.down ((augToYo 2).app (op (WithInitial.of ⦋1⦌))
      (stdSimplex.objEquiv.symm (SimplexCategory.δ 1) : (Δ[2] : SSet.{0}) _⦋1⦌)) =
        SimplexCategory.δ 1 ∧
    (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ≠ SimplexCategory.δ 2 := by
  refine ⟨?_, by decide⟩
  rw [augToYo_app, Equiv.apply_symm_apply]
  rfl

/-- `coneDesc 2` sends the top cone simplex of `Δ⁰₊ ⋆ Δ²₊` to the identity of `[0] ⊕ [2] = [3]`;
the base `[2]` sits in `[3]` by `inr`, which sends `0` to `1`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem coneDesc_top_two :
    (coneDesc 2).app _ (coneTop 2) = 𝟙 (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋2⦌) ∧
    (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋2⦌).toOrderHom 0 = 1 :=
  ⟨coneDesc_coneTop 2, by decide⟩

/-- The vertex `0` of `Δ²`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev v₀ : (Δ[2] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The edge `0 → 2` of `Δ²`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev e₀₂ : (Δ[2] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.δ 1)

/-- The edge `0 → 2` of `Δ²` starts at `0`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem e₀₂_source : (Δ[2] : SSet.{0}).δ 1 e₀₂ = v₀ := by
  apply stdSimplex.obj₀Equiv.injective
  decide

/-- The edge `0 → 2` is a vertex of `Δ²_{0/}` lying over `2`, not over `0` (the vertex `id₀`).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem ofEdge_e₀₂ :
    stdSimplex.obj₀Equiv ((underSlice.proj v₀).app _ (underSlice.ofEdge v₀ e₀₂ e₀₂_source)) =
      2 := by
  rw [underSlice.proj_ofEdge]
  decide

/-- The top simplex of `Δ²`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev top₂ : (Δ[2] : SSet.{0}) _⦋0 + 1 + 1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)

/-- The top simplex of `Δ²` has vertex `0` as its first vertex.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem top₂_first :
    (Δ[2] : SSet.{0}).map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌).op top₂ = v₀ := by
  apply stdSimplex.obj₀Equiv.injective
  decide

/-- The top simplex of `Δ²` is an edge of `Δ²_{0/}` lying over the edge `1 → 2`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem ofSimplex_top₂ :
    stdSimplex.objEquiv ((underSlice.proj v₀).app _ (underSlice.ofSimplex v₀ 1 top₂ top₂_first)) =
      SimplexCategory.δ 0 := by
  rw [underSlice.proj_ofSimplex]
  decide

/-- `X = (N(Δ)ᵒᵖ × Δ¹) ×_{RM⊗} (RM⊗ ×_{Assoc⊗} Assoc⊗)` at `E = Assoc⊗`, `e = 𝟙`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev Xe : SSet.{0} :=
  pullback rmSqMap.{0} (pullback.fst EkModule.rmToAss (𝟙 assNerve.{0}))

/-- The section `N(Δ)ᵒᵖ × Δ¹ → X`, `s ↦ (s, (m s, r (m s)))`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev sec : deltaOpNerve.{0} ⊗ Δ[1] ⟶ Xe :=
  pullback.lift (𝟙 _)
    (pullback.lift rmSqMap (rmSqMap ≫ EkModule.rmToAss) (Category.comp_id _).symm)
    (by rw [Category.id_comp, pullback.lift_fst])

/-- The edge `([0], 0) → ([2], 1)` of `N(Δ)ᵒᵖ × Δ¹`: the map `[2] → [0]` of `Δ` read in `Δᵒᵖ`,
and `0 → 1`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev baseEdge : (deltaOpNerve.{0} ⊗ Δ[1]) _⦋1⦌ :=
  (ULift.up (ComposableArrows.mk₁ (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op),
    stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- The vertex `[2]` of `N(Δ)ᵒᵖ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev τ₂ : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋2⦌))

/-- The source of `baseEdge` is `([0], 0)`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem baseEdge_source : (deltaOpNerve.{0} ⊗ Δ[1]).δ 1 baseEdge = lmSqInitialVertex := by
  refine Prod.ext (congrArg ULift.up (ComposableArrows.ext₀ rfl)) ?_
  apply stdSimplex.obj₀Equiv.injective
  decide

/-- The target of `baseEdge` is `([2], 1)`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem baseEdge_target : (deltaOpNerve.{0} ⊗ Δ[1]).δ 0 baseEdge =
    (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 1))).app _ τ₂ := by
  refine Prod.ext (congrArg ULift.up (ComposableArrows.ext₀ rfl)) ?_
  apply stdSimplex.obj₀Equiv.injective
  decide

/-- The vertex `x` of `X` over `([0], 0)`: the section at `([0], 0)`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev x₀ : {x : Xe _⦋0⦌ //
    (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss (𝟙 assNerve.{0}))).app _ x =
      lmSqInitialVertex} :=
  ⟨sec.app _ lmSqInitialVertex, by
    change (sec ≫ pullback.fst _ _).app _ lmSqInitialVertex = _
    rw [pullback.lift_fst]
    rfl⟩

/-- The edge of `X` over `baseEdge`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev s₁ : Xe _⦋1⦌ := sec.app _ baseEdge

/-- The edge `s₁` starts at `x`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem s₁_source : Xe.δ 1 s₁ = x₀.1 := by
  rw [← δ_naturality_apply, baseEdge_source]

/-- The vertex of `LM² = X_{x/}` given by the edge `s₁`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev vLM : (lmSqTied (𝟙 assNerve.{0}) x₀) _⦋0⦌ :=
  underSlice.ofEdge x₀.1 s₁ s₁_source

/-- The vertex `vLM` of `LM²` lies over `([2], 1)`, at the end `{1}`; it is not the vertex `id_x`
over `([0], 0)`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem vLM_over : (lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀).app _ vLM =
    (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 1))).app _ τ₂ := by
  change (pullback.fst _ _ : Xe ⟶ _).app _ ((underSlice.proj x₀.1).app _ vLM) = _
  rw [underSlice.proj_ofEdge, ← δ_naturality_apply]
  change (sec ≫ pullback.fst _ _).app _ _ = _
  rw [pullback.lift_fst]
  exact baseEdge_target

/-- `lmSqTied.toE_end_one` at the vertex `vLM` over `([2], 1)`: its image in `E = Assoc⊗` is
`σ(Cut(rev [2]))`, the object `⟨2⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toE_end_one_vLM :
    (𝟙 assNerve.{0} : assNerve.{0} ⟶ assNerve.{0}).app _
        ((lmSqTied.toE (𝟙 assNerve.{0}) x₀).app _ vLM) =
      (deltaOpRev ≫ cutNerve ≫ assReverse).app _ τ₂ :=
  lmSqTied.toE_end_one _ x₀ vLM τ₂ vLM_over

/-- The image of `vLM` in `E = Assoc⊗` is the object `⟨2⟩` (not `⟨1⟩`, the image of `id_x`).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toE_vLM_obj :
    ((lmSqTied.toE (𝟙 assNerve.{0}) x₀).app _ vLM).down.obj 0 = (show Assoc from (2 : ℕ)) := by
  have h := toE_end_one_vLM
  change (lmSqTied.toE (𝟙 assNerve.{0}) x₀).app _ vLM = _ at h
  rw [h]
  rfl

/-- `lmSqTied.endOne_square` at the vertex `vLM`, as maps out of `Δ⁰`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem endOne_square_vLM :
    (const τ₂ ≫ deltaOpRev) ≫ cutNerve =
      ((const vLM : Δ[0] ⟶ lmSqTied (𝟙 assNerve.{0}) x₀) ≫ lmSqTied.toE _ x₀) ≫
        𝟙 assNerve.{0} ≫ assReverse :=
  lmSqTied.endOne_square _ x₀ (const τ₂) (const vLM) (by
    rw [const_comp, const_comp, vLM_over])

/-- The point `(τ₂, vLM)` of `LM² ×_{Δ¹} {1}`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev wLM : Δ[0] ⟶ pullback (lift (𝟙 deltaOpNerve.{0})
    (const (stdSimplex.obj₀Equiv.symm 1)))
      (lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀) :=
  pullback.lift (const τ₂) (const vLM) (by rw [const_comp, const_comp, vLM_over])

/-- `lmSqEndOneToAssocSq` at the point `(τ₂, vLM)` of `LM² ×_{Δ¹} {1}`: it goes to the point of
`Assoc²` (formed with `σ`) over `rev [2] = [2]` whose point of `E` is the image of `vLM`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqEndOneToAssocSq_wLM :
    wLM ≫ lmSqEndOneToAssocSq (𝟙 assNerve.{0}) x₀ ≫ pullback.fst _ _ = const τ₂ ≫ deltaOpRev ∧
    wLM ≫ lmSqEndOneToAssocSq (𝟙 assNerve.{0}) x₀ ≫ pullback.snd _ _ =
      const ((lmSqTied.toE (𝟙 assNerve.{0}) x₀).app _ vLM) := by
  refine ⟨?_, ?_⟩
  · rw [lmSqEndOneToAssocSq_fst, pullback.lift_fst_assoc]
  · rw [lmSqEndOneToAssocSq_snd, pullback.lift_snd_assoc, const_comp]

/-- The 2-simplex `([0], 0) → ([1], 1) → ([2], 1)` of `N(Δ)ᵒᵖ × Δ¹`: the maps `[1] → [0]`,
`[2] → [1]` of `Δ` read in `Δᵒᵖ`, and `0 → 1 → 1`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev baseTri : (deltaOpNerve.{0} ⊗ Δ[1]) _⦋0 + 1 + 1⦌ :=
  (ULift.up (ComposableArrows.mk₂ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    (SimplexCategory.σ (n := 1) 0).op), stdSimplex.objEquiv.symm (SimplexCategory.σ 1))

/-- The first vertex of `baseTri` is `([0], 0)`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem baseTri_first : (deltaOpNerve.{0} ⊗ Δ[1]).map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌).op
    baseTri = lmSqInitialVertex := by
  refine Prod.ext (congrArg ULift.up (ComposableArrows.ext₀ rfl)) ?_
  apply stdSimplex.obj₀Equiv.injective
  decide

/-- The edge of `LM² = X_{x/}` given by the 2-simplex of `X` over `baseTri`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev eLM : (lmSqTied (𝟙 assNerve.{0}) x₀) _⦋1⦌ :=
  underSlice.ofSimplex x₀.1 1 (sec.app _ baseTri) (by
    erw [← NatTrans.naturality_apply sec]
    exact congrArg (sec.app _) baseTri_first)

/-- The edge `eLM` of `LM²` lies over the end `{1}`: its image in `N(Δ)ᵒᵖ × Δ¹` is the edge
`([1], 1) → ([2], 1)`, constant at `1` in `Δ¹` (not the edge `0 → 1`).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem eLM_over : (lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀).app _ eLM =
    (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 1))).app _
      ((lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀).app _ eLM).1 := by
  refine Prod.ext rfl ?_
  change ((underSlice.proj x₀.1 ≫ pullback.fst _ _ ≫ snd _ _).app _ eLM) = _
  change (pullback.fst _ _ ≫ snd _ _ : Xe ⟶ _).app _ ((underSlice.proj x₀.1).app _ eLM) = _
  rw [underSlice.proj_ofSimplex]
  erw [← NatTrans.naturality_apply sec]
  change ((sec ≫ pullback.fst _ _) ≫ snd _ _).app _
    ((deltaOpNerve.{0} ⊗ Δ[1]).map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).op baseTri) = _
  rw [pullback.lift_fst, Category.id_comp]
  apply stdSimplex.objEquiv.injective
  change stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌).op
      (stdSimplex.objEquiv.symm (SimplexCategory.σ 1))) =
    stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
      (stdSimplex.obj₀Equiv.symm 1))
  decide

/-- `lmSqTied.toE_end_one` at the edge `eLM` over `{1}`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toE_end_one_eLM :
    (𝟙 assNerve.{0} : assNerve.{0} ⟶ assNerve.{0}).app _
        ((lmSqTied.toE (𝟙 assNerve.{0}) x₀).app _ eLM) =
      (deltaOpRev ≫ cutNerve ≫ assReverse).app _
        ((lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀).app _ eLM).1 :=
  lmSqTied.toE_end_one _ x₀ eLM _ eLM_over

/-- The multiplication `⟨2⟩ → ⟨1⟩` of `Assoc⊗` does not lie over an inert map of `Fin∗`: the
coCartesian lemma does not apply to it.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_inert_mul :
    ¬ FinPointed.inert (Ass.toFinPointed.map (Ass.ofOrdering (m := 2) [0, 1] (by decide))) := by
  intro h'
  change ∀ j, ∃! i, (Ass.ofOrdering (m := 2) [0, 1] (by decide)).toFinPointed.hom.toFun i =
    some j at h'
  revert h'
  simp only [ExistsUnique]
  decide

/-- The projection `⟨2⟩ → ⟨1⟩` of `Assoc⊗` keeping the point `1` is inert, so its edge of
`N(Assoc⊗)` is `assProj`-coCartesian, here at universe `1`.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_proj_one :
    IsCocartesianEdge assProj.{1}
      (ULift.up (ComposableArrows.mk₁ (Ass.ofOrdering (m := 2) [0] (by decide) :
        (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (1 : ℕ))))) := by
  refine AssCocartesian.isCocartesianEdge_assEdge _ ?_
  change ∀ j, ∃! i, (Ass.ofOrdering (m := 2) [0] (by decide)).toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- The trivial family `C⊗ = Assoc⊗ × Δ⁰ → Assoc⊗ × Δ⁰` (the identity), at `E₁⊗ = Assoc⊗`.

See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev qTriv : assNerve.{0} ⊗ Δ[0] ⟶ assNerve.{0} ⊗ Δ[0] := 𝟙 _

/-- The vertex `(s, (LM² → E₁⊗, s))` of `Fun_{E₁⊗}(LM², C⊗) ×_{Fun(LM², S)} S` for the trivial
family.

See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev vRMod :
    (familyFunctorSpace (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀) qTriv) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (MonoidalClosed.curry (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0]))
    (𝟙 Δ[0])
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]))

/-- For the trivial family `C⊗ = Assoc⊗ × Δ⁰` (`q = 𝟙`), the vertex `LM² → E₁⊗ = C⊗_s` lies in
`RMod²(C)`: it carries every inert morphism of `LM²` (image in `LM⊗` inert) to an inert morphism
of `C⊗_s`. The inert edges of `LM²` are read through `LM² → LM⊗` and their images in
`Assoc⊗` are shown coCartesian.
See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem vRMod_mem : vRMod ∈ (rmodSqTied (𝟙 assNerve.{0}) x₀ qTriv).obj (op ⦋0⦌) := by
  have memZero : ∀ {X : SSet.{0}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}, R x →
      x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
    intro X R x hx
    have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact hx
    exact hle _ (Subcomplex.mem_ofSimplex_obj x)
  refine memZero fun ε hε => ?_
  have hfst : (pullback.fst ((ihom (lmSq rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀)).map qTriv)
      (MonoidalClosed.curry
        (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0]))).app _
        vRMod =
      yonedaEquiv (MonoidalClosed.curry
        (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0])) := by
    change yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst]
  have hF : homOfVertex (yonedaEquiv (MonoidalClosed.curry
      (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0]))) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0]) := by
    simp only [homOfVertex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [hfst, hF]
  have heq : lmSqToLM (𝟙 assNerve.{0}) x₀ ≫ lmProj =
      lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ≫ assProj := by
    have h := lmSqTied.toE_comp (𝟙 assNerve.{0}) x₀
    rw [Category.comp_id] at h
    change _ = lmSqTied.toE (𝟙 assNerve.{0}) x₀ ≫ assProj
    rw [h]
    simp only [lmSqToLM, Category.assoc]
    rfl
  have hinert : FinPointed.inert
      (assProj.app _
        ((lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀).app _ ε)).down.hom := by
    have h1 := hε.1
    change FinPointed.inert ((lmSqToLM (𝟙 assNerve.{0}) x₀ ≫ lmProj).app _ ε).down.hom at h1
    rw [heq] at h1
    exact h1
  let s := (pullback.snd ((ihom (lmSq rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀)).map qTriv)
      (MonoidalClosed.curry
        (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0]))).app _
        vRMod
  let j : pullback (qTriv ≫ snd assNerve.{0} Δ[0]) (const (X := Δ[0]) s) ≅ assNerve.{0} :=
    { hom := pullback.fst _ _ ≫ fst _ _
      inv := pullback.lift (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _))
        (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
              lift_fst, Category.comp_id]
            simp only [Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        rw [pullback.lift_fst_assoc, lift_fst] }
  let f := (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0])).app _ ε
  let L : Δ[1] ⟶ pullback (qTriv ≫ snd assNerve.{0} Δ[0]) (const (X := Δ[0]) s) :=
    pullback.lift (yonedaEquiv.symm f) (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have himg : j.hom.app _ (yonedaEquiv L) =
      (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀).app _ ε := by
    change yonedaEquiv ((L ≫ pullback.fst _ _) ≫ fst _ _) = _
    rw [pullback.lift_fst, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change ((lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      (lmSq.toE rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) x₀ ⊗ₘ 𝟙 Δ[0])) ≫ fst _ _).app _ ε = _
    rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.id_comp]
  refine ⟨yonedaEquiv L, ?_, ?_⟩
  · change yonedaEquiv (L ≫ pullback.fst _ _) = f
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  · have hp : pullback.fst (qTriv ≫ snd assNerve.{0} Δ[0]) (const (X := Δ[0]) s) ≫ qTriv ≫
        fst assNerve.{0} Δ[0] ≫ 𝟙 assNerve.{0} ≫ assProj = j.hom ≫ assProj := by
      simp only [qTriv, j, Category.id_comp, Category.assoc]
    rw [hp]
    refine ⟨?_, isCocartesianEdge_iso_comp j assProj _ ?_⟩
    · change FinPointed.inert (assProj.app _ (j.hom.app _ (yonedaEquiv L))).down.hom
      rw [himg]
      exact hinert
    · rw [himg]
      exact AssCocartesian.isCocartesianEdge_assProj _ hinert

end SSet.LeftConeMapSanity
