import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace.Sanity

open CategoryTheory Limits Opposite Simplicial

namespace SegalSpaceDiscreteExample

/-- The discrete bisimplicial set of a simplicial set `K`: its `m`-th column is the constant
simplicial set at the set `K_m` of `m`-simplices of `K`. -/
def discrete (K : SSet.{0}) : SimplicialObject SSet.{0} :=
  K ⋙ Functor.const SimplexCategoryᵒᵖ

open SSet.modelCategoryQuillen in
/-- The discrete bisimplicial set of any simplicial set `K` is local for the Kan fibrations and
every family of weight maps: each map of weighted limits is a Kan fibration.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isWeightedLocal_discrete (K : SSet.{0})
    (S : MorphismProperty (SimplexCategoryᵒᵖ ⥤ Type)) :
    (discrete K).IsWeightedLocal J.rlp S := by
  intro A B i _
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hE : ∀ (W : SimplexCategoryᵒᵖ ⥤ Type) [HasWeightedLimit W (discrete K)]
      (p : SimplexCategory) (a b : (W.weightedLimObjObj (discrete K)).obj (op p)),
      (∀ (j : SimplexCategoryᵒᵖ) (x : W.obj j),
        (W.weightedLimObjObjπ (discrete K) x).app _ a =
          (W.weightedLimObjObjπ (discrete K) x).app _ b) → a = b := by
    intro W _ p a b h
    apply SSet.yonedaEquiv.symm.injective
    apply Functor.weightedLimObjObj.hom_ext
    intro j x
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  have hC : ∀ (W : SimplexCategoryᵒᵖ ⥤ Type) [HasWeightedLimit W (discrete K)]
      {p q : SimplexCategoryᵒᵖ} (α : p ⟶ q) (a : (W.weightedLimObjObj (discrete K)).obj p)
      (j : SimplexCategoryᵒᵖ) (x : W.obj j),
      (W.weightedLimObjObjπ (discrete K) x).app q ((W.weightedLimObjObj (discrete K)).map α a) =
        (W.weightedLimObjObjπ (discrete K) x).app p a := by
    intro W _ p q α a j x
    exact NatTrans.naturality_apply (W.weightedLimObjObjπ (discrete K) x) α a
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hne : (if k = 0 then 1 else 0 : Fin (n + 2)) ≠ k := by
    split_ifs with h0
    · subst h0
      exact Fin.zero_lt_one.ne'
    · exact Ne.symm h0
  have hv : SSet.stdSimplex.obj₀Equiv.symm k ∈ (Λ[n + 1, k]).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨_, hne, ?_⟩
    rintro ⟨a, ha⟩
    exact hne ha.symm
  let v : (Λ[n + 1, k] : SSet.{0}) _⦋0⦌ := ⟨_, hv⟩
  have hface : ∀ (j : Fin (n + 2)) (hj : j ≠ k), ∃ α : ⦋0⦌ ⟶ ⦋n⦌,
      (Λ[n + 1, k] : SSet.{0}).map α.op (SSet.horn.face k j hj) = v := by
    intro j hj
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj.symm
    refine ⟨SimplexCategory.const _ _ i', Subtype.ext (SSet.stdSimplex.ext _ _ fun a ↦ ?_)⟩
    fin_cases a
    exact hi'
  refine ⟨⟨⟨SSet.const (t.app _ v), ?_, ?_⟩⟩⟩
  · rw [SSet.comp_const]
    apply SSet.horn.hom_ext
    intro j hj
    apply hE
    intro j' x
    obtain ⟨α, hα⟩ := hface j hj
    rw [show (SSet.const (t.app _ v)).app _ (SSet.horn.face k j hj) =
        (B.weightedLimObjObj (discrete K)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          (t.app _ v) from rfl, hC, ← hα, NatTrans.naturality_apply, hC]
  · rw [SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    apply hE
    intro j' x
    have hsq := congrArg (fun φ ↦ φ.app _ v) sq.w
    have e1 : (A.weightedLimObjObj (discrete K)).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op
        (SSet.yonedaEquiv b) = b.app _ ((Λ[n + 1, k]).ι.app _ v) := by
      rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
      exact congrArg (b.app _) (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl)
    have hb : (A.weightedLimObjObjπ (discrete K) x).app _ (SSet.yonedaEquiv b) =
        (A.weightedLimObjObjπ (discrete K) x).app _ (b.app _ ((Λ[n + 1, k]).ι.app _ v)) := by
      rw [← hC A (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).op, e1]
    rw [hb]
    refine (hC A (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op
      ((Functor.weightedLimFlipObjMap i (discrete K)).app _ (t.app _ v)) j' x).trans ?_
    exact congrArg _ hsq

/-- The discrete bisimplicial set of any simplicial set is Reedy fibrant for the Kan fibrations:
every matching map `X_m ⟶ M_m X` is a Kan fibration.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isReedyFibrant_discrete (K : SSet.{0}) :
    (discrete K).IsReedyFibrantFor SSet.modelCategoryQuillen.J.rlp :=
  isWeightedLocal_discrete K _

/-- The discrete bisimplicial set of the standard `1`-simplex is Reedy fibrant for the Kan
fibrations.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isReedyFibrant_discrete_stdSimplex_one :
    (discrete (Δ[1] : SSet.{0})).IsReedyFibrantFor SSet.modelCategoryQuillen.J.rlp :=
  isReedyFibrant_discrete _

/-- The discrete bisimplicial set of the standard `1`-simplex is not constant in m: its two
face maps from column `1` to column `0` differ, as they send the edge `0 ⟶ 1` to
the vertices `1` and `0`. -/
theorem discrete_stdSimplex_one_δ_ne :
    (discrete (Δ[1] : SSet.{0})).δ (n := 0) 0 ≠ (discrete (Δ[1] : SSet.{0})).δ (n := 0) 1 := by
  intro h
  have := congrArg (fun φ ↦ SSet.stdSimplex.obj₀Equiv
    (φ.app (op ⦋0⦌) (SSet.stdSimplex.edge 1 0 1 (by decide)))) h
  change (1 : Fin 2) = 0 at this
  exact absurd this (by decide)

/-- The `m = 0` matching map `{Δ[0], X} ⟶ {∂Δ[0], X} = *` of the discrete bisimplicial set `X`
of the standard `1`-simplex is not an isomorphism: its source has the two vertices `0` and `1`
of `Δ[1]`. So Reedy fibrancy of this object is a lifting property of a non-invertible map. -/
theorem not_isIso_matchingMap_zero_discrete_stdSimplex_one :
    ¬ IsIso (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι
      (discrete (Δ[1] : SSet.{0}))) := by
  intro hiso
  let L := (Δ[0] : SSet.{0}).weightedLimObjObj (discrete (Δ[1] : SSet.{0}))
  let g : Fin 2 → ((Δ[0] : SSet.{0}) ⟶ L) := fun e ↦
    ((Δ[0] : SSet.{0}).isLimitWeightedLimCone _).lift
      (fun _ x ↦ SSet.const ((Δ[1] : SSet.{0}).map (SSet.stdSimplex.objEquiv x).op
        (SSet.stdSimplex.obj₀Equiv.symm e)))
      (fun _ _ x f ↦ by
        refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
        exact (ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_comp
          (SSet.stdSimplex.objEquiv x).op f) _).symm)
  have hT : g 0 ≫ Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι
      (discrete (Δ[1] : SSet.{0})) = g 1 ≫ Functor.weightedLimFlipObjMap
        (SSet.boundary.{0} 0).ι (discrete (Δ[1] : SSet.{0})) :=
    Functor.weightedLimObjObj.hom_ext fun x ↦
      (CategoryTheory.SimplicialObject.SegalSpaceSanity.isEmpty_boundaryZero _).elim x
  have h2 : g 0 ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      g 1 ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ _ (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    rw [(cancel_mono _).1 hT]
  have h3 := (Functor.isLimitWeightedLimCone_fac (Δ[0] : SSet.{0}) (discrete (Δ[1] : SSet.{0}))
    _ _ (SSet.stdSimplex.obj₀Equiv.symm 0)).symm.trans
      (h2.trans (Functor.isLimitWeightedLimCone_fac _ _ _ _ _))
  have h01 := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ (discrete (Δ[1] : SSet.{0})).obj (op ⦋0⦌) ↦
    SSet.stdSimplex.obj₀Equiv (φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))) h3
  change (0 : Fin 2) = 1 at h01
  exact absurd h01 (by decide)

/-- A near miss: the constant bisimplicial set at the standard `1`-simplex, the transpose of its
discrete bisimplicial set, is not Reedy fibrant for the Kan fibrations: its `m = 0` matching map
`Δ[1] ⟶ *` is not a Kan fibration, as `Δ[1]` is not a Kan complex.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem not_isReedyFibrant_const_stdSimplex_one :
    ¬ SimplicialObject.IsReedyFibrantFor SSet.modelCategoryQuillen.J.rlp
      ((Functor.const _).obj (Δ[1] : SSet.{0}) : SimplicialObject SSet.{0}) := by
  intro h
  obtain ⟨_, _, hi⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} 0)
  exact CategoryTheory.SimplicialObject.SegalSpaceSanity.not_kanComplex_stdSimplex_one
    (CategoryTheory.SimplicialObject.SegalSpaceSanity.kanComplex_of_rlp_boundaryZero _ hi)

end SegalSpaceDiscreteExample
