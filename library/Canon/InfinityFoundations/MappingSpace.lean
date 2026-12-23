import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.Export.Higher.SliceForget
import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.OverSlice

/-!
# Right and left mapping spaces and their comparison with the mapping space

For vertices `x` and `y` of a simplicial set `C` the right mapping space `Hom^R(x, y)` is the
fibre over `x` of the join slice `C_{/y} ⟶ C`, and the left mapping space `Hom^L(x, y)` is the
fibre over `y` of `C_{x/} ⟶ C`.  Collapsing a prism `Δ[n] × Δ[1]` onto a cone gives maps from
the join slices to the fat slices over `C`; on fibres these give maps to the mapping space
`Map(x, y)`, the fibre of the arrows of `C` over `(x, y)`.

## Main definitions

* `sliceUnderVertexForget`: the projection `C_{x/} ⟶ C`.
* `rightMappingSpace`, `leftMappingSpace`: `Hom^R(x, y)` and `Hom^L(x, y)`.
* `sliceOverToFat`, `sliceUnderToFat`: the maps `C_{/y} ⟶ C^{/y}` and `C_{x/} ⟶ C^{x/}`.
* `fatSliceOverFibreToMapSpace`, `fatSliceUnderFibreToMapSpace`: the identifications of the
  fibres of the fat slices with `Map(x, y)`.
* `rightToMapSpace`, `leftToMapSpace`: the comparison maps of mapping spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr inl' inr'
  tensorObjOf tensorHomOf inl_comp_tensorHom inr_comp_tensorHom)

namespace InfinityFoundations

variable {C : SSet.{u}}

/-- A map out of a simplex, restricted along a simplicial operator. -/
lemma stdSimplex_map_comp_symm {m n : SimplexCategory} (f : m ⟶ n) (σ : C.obj (op n)) :
    SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm (C.map f.op σ) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- The map of a vertex is the one that classifies it. -/
lemma yonedaEquiv_symm_vertex (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm x = (SSet.const x : Δ[0] ⟶ C) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change x = C.map _ x
  conv_lhs => rw [← Functor.map_id_apply C (op ⦋0⦌) x]
  exact congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map f.op x) (Subsingleton.elim _ _)

section Collapse

variable (n : SimplexCategory)

/-- The collapse of the prism `Δ[n] × Δ[1]` onto the cone `Δ[n] ⋆ Δ[0]`: the vertex `(i, 0)`
goes to `i`, the vertex `(i, 1)` to the cone point. -/
def collapseOver : (SSet.stdSimplex.{u}.obj n ⊗ Δ[0]) ⊗ Δ[1] ⟶
    SSet.stdSimplex.obj (tensorObjOf n ⦋0⦌) where
  app m := ↾fun z ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := if (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 0
        then (inl' n ⦋0⦌).toOrderHom ((SSet.stdSimplex.objEquiv z.1.1).toOrderHom i)
        else (inr' n ⦋0⦌).toOrderHom 0
      monotone' i j hij := by
        have ht := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        have hf := (SSet.stdSimplex.objEquiv z.1.1).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact (inl' n ⦋0⦌).toOrderHom.monotone hf
        · rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval, Fin.le_def]
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          omega
        · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
        · exact le_rfl })
  naturality _ _ _ := rfl

/-- The collapse of the prism `Δ[n] × Δ[1]` onto the cone `Δ[0] ⋆ Δ[n]`: the vertex `(i, 1)`
goes to `i`, the vertex `(i, 0)` to the cone point. -/
def collapseUnder : (Δ[0] ⊗ SSet.stdSimplex.{u}.obj n) ⊗ Δ[1] ⟶
    SSet.stdSimplex.obj (tensorObjOf ⦋0⦌ n) where
  app m := ↾fun z ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := if (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 0
        then (inl' ⦋0⦌ n).toOrderHom 0
        else (inr' ⦋0⦌ n).toOrderHom ((SSet.stdSimplex.objEquiv z.1.2).toOrderHom i)
      monotone' i j hij := by
        have ht := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        have hf := (SSet.stdSimplex.objEquiv z.1.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval, Fin.le_def]
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          omega
        · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
        · exact (inr' ⦋0⦌ n).toOrderHom.monotone hf })
  naturality _ _ _ := rfl

/-- At time `0` the collapse over is the inclusion of the base. -/
lemma ι₀_collapseOver : SSet.ι₀ ≫ collapseOver n =
    fst _ Δ[0] ≫ SSet.stdSimplex.map (inl' n ⦋0⦌) := by
  ext m z
  refine congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if (0 : Fin 2) = 0 then (inl' n ⦋0⦌).toOrderHom
      ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) else (inr' n ⦋0⦌).toOrderHom 0) = _
  exact if_pos rfl

/-- At time `1` the collapse over is the cone point. -/
lemma ι₁_collapseOver : SSet.ι₁ ≫ collapseOver n =
    snd _ Δ[0] ≫ SSet.stdSimplex.map (inr' n ⦋0⦌) := by
  ext m z
  refine congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if (1 : Fin 2) = 0 then (inl' n ⦋0⦌).toOrderHom
      ((SSet.stdSimplex.objEquiv z.1).toOrderHom i) else (inr' n ⦋0⦌).toOrderHom 0) =
    (inr' n ⦋0⦌).toOrderHom ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)
  rw [if_neg (show ¬(1 : Fin 2) = 0 by decide)]
  exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)

/-- At time `0` the collapse under is the cone point. -/
lemma ι₀_collapseUnder : SSet.ι₀ ≫ collapseUnder n =
    fst Δ[0] _ ≫ SSet.stdSimplex.map (inl' ⦋0⦌ n) := by
  ext m z
  refine congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if (0 : Fin 2) = 0 then (inl' ⦋0⦌ n).toOrderHom 0 else (inr' ⦋0⦌ n).toOrderHom
      ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)) =
    (inl' ⦋0⦌ n).toOrderHom ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)
  rw [if_pos rfl]
  exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)

/-- At time `1` the collapse under is the inclusion of the base. -/
lemma ι₁_collapseUnder : SSet.ι₁ ≫ collapseUnder n =
    snd Δ[0] _ ≫ SSet.stdSimplex.map (inr' ⦋0⦌ n) := by
  ext m z
  refine congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if (1 : Fin 2) = 0 then (inl' ⦋0⦌ n).toOrderHom 0 else (inr' ⦋0⦌ n).toOrderHom
      ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)) = _
  exact if_neg (by decide)

variable {n} {k : SimplexCategory} (θ : k ⟶ n)

/-- The collapse over commutes with simplicial operators. -/
lemma collapseOver_natural :
    (SSet.stdSimplex.map θ ▷ Δ[0]) ▷ Δ[1] ≫ collapseOver n =
      collapseOver k ≫ SSet.stdSimplex.map (tensorHomOf θ (𝟙 ⦋0⦌)) := by
  have h₁ : inl' k ⦋0⦌ ≫ tensorHomOf θ (𝟙 ⦋0⦌) = θ ≫ inl' n ⦋0⦌ :=
    inl_comp_tensorHom (x₁ := WithInitial.of k) (y₁ := WithInitial.of n) θ
      (𝟙 (WithInitial.of ⦋0⦌))
  have h₂ : inr' k ⦋0⦌ ≫ tensorHomOf θ (𝟙 ⦋0⦌) = 𝟙 _ ≫ inr' n ⦋0⦌ :=
    inr_comp_tensorHom (x₁ := WithInitial.of k) (y₁ := WithInitial.of n) θ
      (𝟙 (WithInitial.of ⦋0⦌))
  ext m z
  refine congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine Eq.trans ?_ (apply_ite (tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom _ _ _).symm
  exact ite_congr rfl
    (fun _ ↦ (congrArg (fun φ ↦ φ.toOrderHom
      ((SSet.stdSimplex.objEquiv z.1.1).toOrderHom i)) h₁).symm)
    (fun _ ↦ (congrArg (fun φ ↦ φ.toOrderHom 0) h₂).symm)

/-- The collapse under commutes with simplicial operators. -/
lemma collapseUnder_natural :
    (Δ[0] ◁ SSet.stdSimplex.map θ) ▷ Δ[1] ≫ collapseUnder n =
      collapseUnder k ≫ SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋0⦌) θ) := by
  have h₁ : inl' ⦋0⦌ k ≫ tensorHomOf (𝟙 ⦋0⦌) θ = 𝟙 _ ≫ inl' ⦋0⦌ n :=
    inl_comp_tensorHom (x₂ := WithInitial.of k) (y₂ := WithInitial.of n)
      (𝟙 (WithInitial.of ⦋0⦌)) θ
  have h₂ : inr' ⦋0⦌ k ≫ tensorHomOf (𝟙 ⦋0⦌) θ = θ ≫ inr' ⦋0⦌ n :=
    inr_comp_tensorHom (x₂ := WithInitial.of k) (y₂ := WithInitial.of n)
      (𝟙 (WithInitial.of ⦋0⦌)) θ
  ext m z
  refine congrArg SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine Eq.trans ?_ (apply_ite (tensorHomOf (𝟙 ⦋0⦌) θ).toOrderHom _ _ _).symm
  exact ite_congr rfl
    (fun _ ↦ (congrArg (fun φ ↦ φ.toOrderHom 0) h₁).symm)
    (fun _ ↦ (congrArg (fun φ ↦ φ.toOrderHom
      ((SSet.stdSimplex.objEquiv z.1.2).toOrderHom i)) h₂).symm)

end Collapse

/-- The projection `C_{x/} ⟶ C` from the slice under a vertex `x`: a simplex, given by a map
`Δ[0] ⋆ Δ[n] ⟶ C` sending the cone point to `x`, goes to its restriction to `Δ[n]`, which is
its component at the empty simplex of `Δ[0]`.

See more: lurie-htt p.259 ; lurie-htt p.61
Convention: defined for every simplicial set `C`. -/
noncomputable def sliceUnderVertexForget (x : C _⦋0⦌) : SSet.sliceUnderVertex x ⟶ C where
  app n := ↾fun η ↦
    (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)).map (λ_ (inclusion.obj n.unop)).inv.op
        (η.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit))
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun η ↦ ?_
    let C' := equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)
    let y : C'.obj (op (WithInitial.star ⊗ inclusion.obj n.unop)) :=
      η.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit)
    change C'.map (λ_ (inclusion.obj m.unop)).inv.op
        (C'.map (WithInitial.star ◁ inclusion.map θ.unop).op y) =
      C'.map (inclusion.map θ.unop).op (C'.map (λ_ (inclusion.obj n.unop)).inv.op y)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    rfl

/-- The vertex of `Δ[0]` at which cones are evaluated. -/
def conePoint : Δ[0] _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- The simplex `Δ[n] ⋆ Δ[0] ⟶ C` of an `n`-simplex of the slice over a vertex. -/
def coneOver {y : C _⦋0⦌} {n : SimplexCategoryᵒᵖ} (s : (SSet.sliceOverVertex y).obj n) :
    C.obj (op (tensorObjOf n.unop ⦋0⦌)) :=
  s.1.app (op (WithInitial.of ⦋0⦌)) conePoint

/-- The simplex `Δ[0] ⋆ Δ[n] ⟶ C` of an `n`-simplex of the slice under a vertex. -/
def coneUnder {x : C _⦋0⦌} {n : SimplexCategoryᵒᵖ} (s : (SSet.sliceUnderVertex x).obj n) :
    C.obj (op (tensorObjOf ⦋0⦌ n.unop)) :=
  s.1.app (op (WithInitial.of ⦋0⦌)) conePoint

/-- The value of the map of a vertex at the cone point. -/
lemma const_app_conePoint (x : C _⦋0⦌) :
    (SSet.const x : Δ[0] ⟶ C).app (op ⦋0⦌) conePoint = x := by
  change C.map _ x = x
  conv_rhs => rw [← Functor.map_id_apply C (op ⦋0⦌) x]
  exact congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map f.op x) (Subsingleton.elim _ _)

/-- The cone of a simplex over `y` has last vertex `y`. -/
lemma coneOver_vertex {y : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
    (s : (SSet.sliceOverVertex y).obj n) : C.map (inr' n.unop ⦋0⦌).op (coneOver s) = y :=
  (s.2 (op (WithInitial.of ⦋0⦌)) conePoint).trans (const_app_conePoint y)

/-- The cone of a simplex under `x` has first vertex `x`. -/
lemma coneUnder_vertex {x : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
    (s : (SSet.sliceUnderVertex x).obj n) : C.map (inl' ⦋0⦌ n.unop).op (coneUnder s) = x :=
  (s.2 (op (WithInitial.of ⦋0⦌)) conePoint).trans (const_app_conePoint x)

/-- The projection of a simplex over `y` is the base of its cone. -/
lemma coneOver_base {y : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
    (s : (SSet.sliceOverVertex y).obj n) :
    (Export.sliceOverVertexForget y).app n s = C.map (inl' n.unop ⦋0⦌).op (coneOver s) := by
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have hσ : (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj (Δ[0] : SSet.{u}))).map g conePoint =
      Types.terminalIso.inv PUnit.unit :=
    Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (congrArg (C'.map (ρ_ (inclusion.obj n.unop)).inv.op)
    ((congrArg _ hσ.symm).trans (NatTrans.naturality_apply s.1 g conePoint))).trans ?_
  change C'.map (ρ_ (inclusion.obj n.unop)).inv.op
      (C'.map (inclusion.obj n.unop ◁ g.unop).op (coneOver s)) = _
  exact (Functor.map_comp_apply C' _ _ _).symm

/-- The projection of a simplex under `x` is the base of its cone. -/
lemma coneUnder_base {x : C _⦋0⦌} {n : SimplexCategoryᵒᵖ}
    (s : (SSet.sliceUnderVertex x).obj n) :
    (sliceUnderVertexForget x).app n s = C.map (inr' ⦋0⦌ n.unop).op (coneUnder s) := by
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have hσ : (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj (Δ[0] : SSet.{u}))).map g conePoint =
      Types.terminalIso.inv PUnit.unit :=
    Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (congrArg (C'.map (λ_ (inclusion.obj n.unop)).inv.op)
    ((congrArg _ hσ.symm).trans (NatTrans.naturality_apply s.1 g conePoint))).trans ?_
  change C'.map (λ_ (inclusion.obj n.unop)).inv.op
      (C'.map (g.unop ▷ inclusion.obj n.unop).op (coneUnder s)) = _
  exact (Functor.map_comp_apply C' _ _ _).symm

/-- The canonical map `C_{/y} ⟶ C^{/y}` over `C` from the join slice to the fat slice: the
cone of a simplex is composed with the collapse of the prism that keeps the end `0` and sends
the end `1` to the cone point.

See more: lurie-htt p.259
Convention: defined for every simplicial set `C`, by dualising the source's map for slices under a diagram. -/
noncomputable def sliceOverToFat (y : C _⦋0⦌) :
    SSet.sliceOverVertex y ⟶ InfinityCat.altSliceOver (SSet.const y : Δ[0] ⟶ C) where
  app n := ↾fun s ↦ ⟨⟨collapseOver n.unop ≫ SSet.yonedaEquiv.symm (coneOver s),
      SSet.yonedaEquiv.symm ((Export.sliceOverVertexForget y).app n s)⟩, by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [← Category.assoc, ι₀_collapseOver, Category.assoc, stdSimplex_map_comp_symm,
        ← coneOver_base]
    · dsimp only
      rw [← Category.assoc, ι₁_collapseOver, Category.assoc, stdSimplex_map_comp_symm,
        coneOver_vertex, yonedaEquiv_symm_vertex]⟩
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change collapseOver m.unop ≫ SSet.yonedaEquiv.symm
          (C.map (tensorHomOf θ.unop (𝟙 ⦋0⦌)).op (coneOver s)) =
        (SSet.stdSimplex.map θ.unop ▷ Δ[0]) ▷ Δ[1] ≫ collapseOver n.unop ≫
          SSet.yonedaEquiv.symm (coneOver s)
      rw [← Category.assoc _ (collapseOver n.unop), collapseOver_natural, Category.assoc,
        stdSimplex_map_comp_symm]
    · change SSet.yonedaEquiv.symm
          ((Export.sliceOverVertexForget y).app m ((SSet.sliceOverVertex y).map θ s)) =
        SSet.stdSimplex.map θ.unop ≫
          SSet.yonedaEquiv.symm ((Export.sliceOverVertexForget y).app n s)
      rw [stdSimplex_map_comp_symm, NatTrans.naturality_apply]
      rfl

/-- The canonical map `C_{x/} ⟶ C^{x/}` over `C` from the join slice to the fat slice: the
cone of a simplex is composed with the collapse of the prism that keeps the end `1` and sends
the end `0` to the cone point.

See more: lurie-htt p.259
Convention: defined for every simplicial set `C`. -/
noncomputable def sliceUnderToFat (x : C _⦋0⦌) :
    SSet.sliceUnderVertex x ⟶ InfinityCat.altSlice (SSet.const x : Δ[0] ⟶ C) where
  app n := ↾fun s ↦ ⟨⟨collapseUnder n.unop ≫ SSet.yonedaEquiv.symm (coneUnder s),
      SSet.yonedaEquiv.symm ((sliceUnderVertexForget x).app n s)⟩, by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [← Category.assoc, ι₀_collapseUnder, Category.assoc, stdSimplex_map_comp_symm,
        coneUnder_vertex, yonedaEquiv_symm_vertex]
    · dsimp only
      rw [← Category.assoc, ι₁_collapseUnder, Category.assoc, stdSimplex_map_comp_symm,
        ← coneUnder_base]⟩
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change collapseUnder m.unop ≫ SSet.yonedaEquiv.symm
          (C.map (tensorHomOf (𝟙 ⦋0⦌) θ.unop).op (coneUnder s)) =
        (Δ[0] ◁ SSet.stdSimplex.map θ.unop) ▷ Δ[1] ≫ collapseUnder n.unop ≫
          SSet.yonedaEquiv.symm (coneUnder s)
      rw [← Category.assoc _ (collapseUnder n.unop), collapseUnder_natural, Category.assoc,
        stdSimplex_map_comp_symm]
    · change SSet.yonedaEquiv.symm
          ((sliceUnderVertexForget x).app m ((SSet.sliceUnderVertex x).map θ s)) =
        SSet.stdSimplex.map θ.unop ≫
          SSet.yonedaEquiv.symm ((sliceUnderVertexForget x).app n s)
      rw [stdSimplex_map_comp_symm, NatTrans.naturality_apply]
      rfl

/-- The map to the fat slice commutes with the projections to `C`. -/
lemma sliceOverToFat_forget (y : C _⦋0⦌) :
    sliceOverToFat y ≫ InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C) =
      Export.sliceOverVertexForget y := by
  ext n s
  exact Equiv.apply_symm_apply _ _

/-- The map to the fat slice commutes with the projections to `C`. -/
lemma sliceUnderToFat_forget (x : C _⦋0⦌) :
    sliceUnderToFat x ≫ InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C) =
      sliceUnderVertexForget x := by
  ext n s
  exact Equiv.apply_symm_apply _ _

/-- The prism `Δ[1] × Δ[n]` as the prism `(Δ[n] × Δ[0]) × Δ[1]` of the fat slice over. -/
def prismOver (n : SimplexCategory) :
    Δ[1] ⊗ SSet.stdSimplex.{u}.obj n ⟶ (SSet.stdSimplex.obj n ⊗ Δ[0]) ⊗ Δ[1] :=
  lift (lift (snd _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _)

/-- The prism `Δ[1] × Δ[n]` as the prism `(Δ[0] × Δ[n]) × Δ[1]` of the fat slice under. -/
def prismUnder (n : SimplexCategory) :
    Δ[1] ⊗ SSet.stdSimplex.{u}.obj n ⟶ (Δ[0] ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)

/-- A simplex of the fat slice over a vertex, read as a simplex of arrows of `C`. -/
noncomputable def fatSliceOverArrow (t : Δ[0] ⟶ C) :
    InfinityCat.altSliceOver t ⟶ (ihom Δ[1]).obj C where
  app n := ↾fun s ↦ SSet.yonedaEquiv (MonoidalClosed.curry (prismOver n.unop ≫ s.1.1))
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    change SSet.yonedaEquiv (MonoidalClosed.curry (prismOver m.unop ≫
        (SSet.stdSimplex.map θ.unop ▷ Δ[0]) ▷ Δ[1] ≫ s.1.1)) =
      ((ihom Δ[1]).obj C).map θ.unop.op
        (SSet.yonedaEquiv (MonoidalClosed.curry (prismOver n.unop ≫ s.1.1)))
    rw [SSet.yonedaEquiv_naturality, ← MonoidalClosed.curry_natural_left, ← Category.assoc,
      ← Category.assoc]
    congr 3

/-- A simplex of the fat slice under a vertex, read as a simplex of arrows of `C`. -/
noncomputable def fatSliceUnderArrow (t : Δ[0] ⟶ C) :
    InfinityCat.altSlice t ⟶ (ihom Δ[1]).obj C where
  app n := ↾fun s ↦ SSet.yonedaEquiv (MonoidalClosed.curry (prismUnder n.unop ≫ s.1.1))
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    change SSet.yonedaEquiv (MonoidalClosed.curry (prismUnder m.unop ≫
        (Δ[0] ◁ SSet.stdSimplex.map θ.unop) ▷ Δ[1] ≫ s.1.1)) =
      ((ihom Δ[1]).obj C).map θ.unop.op
        (SSet.yonedaEquiv (MonoidalClosed.curry (prismUnder n.unop ≫ s.1.1)))
    rw [SSet.yonedaEquiv_naturality, ← MonoidalClosed.curry_natural_left, ← Category.assoc,
      ← Category.assoc]
    congr 3

/-- An end of a curried map out of `Δ[1] × X`. -/
lemma curry_comp_end (v : Δ[1] _⦋0⦌) {X : SSet.{u}} (h : Δ[1] ⊗ X ⟶ C) :
    MonoidalClosed.curry h ≫ lift (SSet.const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C =
      lift (SSet.const v) (𝟙 X) ≫ h := by
  conv_rhs => rw [← MonoidalClosed.uncurry_curry h, MonoidalClosed.uncurry_eq]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- An end of the arrow read off from a simplex of the fat slice. -/
lemma fatSliceOverArrow_end (t : Δ[0] ⟶ C) (v : Δ[1] _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (s : (InfinityCat.altSliceOver t).obj n) :
    (fatSliceOverArrow t ≫ lift (SSet.const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C).app n s =
      SSet.yonedaEquiv ((lift (SSet.const v) (𝟙 _) ≫ prismOver n.unop) ≫ s.1.1) :=
  (SSet.yonedaEquiv_comp (MonoidalClosed.curry (prismOver n.unop ≫ s.1.1))
    (lift (SSet.const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)).symm.trans
      (congrArg SSet.yonedaEquiv ((curry_comp_end v _).trans (Category.assoc _ _ _).symm))

/-- An end of the arrow read off from a simplex of the fat slice. -/
lemma fatSliceUnderArrow_end (t : Δ[0] ⟶ C) (v : Δ[1] _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (s : (InfinityCat.altSlice t).obj n) :
    (fatSliceUnderArrow t ≫ lift (SSet.const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C).app n s =
      SSet.yonedaEquiv ((lift (SSet.const v) (𝟙 _) ≫ prismUnder n.unop) ≫ s.1.1) :=
  (SSet.yonedaEquiv_comp (MonoidalClosed.curry (prismUnder n.unop ≫ s.1.1))
    (lift (SSet.const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)).symm.trans
      (congrArg SSet.yonedaEquiv ((curry_comp_end v _).trans (Category.assoc _ _ _).symm))

/-- Over a vertex, the source of an arrow is the projection and the target is the vertex. -/
lemma fatSliceOverArrow_ends (y : C _⦋0⦌) :
    fatSliceOverArrow (SSet.const y) ≫
      lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C) =
      lift (InfinityCat.altSliceOver.forget (SSet.const y)) (SSet.const y) := by
  rw [comp_lift]
  congr 1
  · ext n s
    refine (fatSliceOverArrow_end _ _ n s).trans ?_
    have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ prismOver n.unop =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [prismOver]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [prismOver, SSet.comp_const]
    rw [e, Category.assoc, s.2.1, lift_fst_assoc, Category.id_comp]
    rfl
  · ext n s
    refine (fatSliceOverArrow_end _ _ n s).trans ?_
    have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ prismOver n.unop =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [prismOver]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [prismOver, SSet.comp_const]
    rw [e, Category.assoc, s.2.2, lift_snd_assoc, SSet.comp_const]
    rfl

/-- Under a vertex, the source of an arrow is the vertex and the target is the projection. -/
lemma fatSliceUnderArrow_ends (x : C _⦋0⦌) :
    fatSliceUnderArrow (SSet.const x) ≫
      lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C) =
      lift (SSet.const x) (InfinityCat.altSlice.forget (SSet.const x)) := by
  rw [comp_lift]
  congr 1
  · ext n s
    refine (fatSliceUnderArrow_end _ _ n s).trans ?_
    have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ prismUnder n.unop =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [prismUnder]
      · simp [prismUnder, SSet.comp_const]
    rw [e, Category.assoc, s.2.1, lift_fst_assoc, SSet.comp_const]
    rfl
  · ext n s
    refine (fatSliceUnderArrow_end _ _ n s).trans ?_
    have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ prismUnder n.unop =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [prismUnder]
      · simp [prismUnder, SSet.comp_const]
    rw [e, Category.assoc, s.2.2, lift_snd_assoc, Category.id_comp]
    rfl

/-- The right mapping space `Hom^R(x, y)`: the fibre over `x` of the slice `C_{/y} ⟶ C`.  Its
`n`-simplices are the `(n + 1)`-simplices whose last vertex is `y` and whose opposite face is
constant at `x`.

See more: lurie-htt p.45 ; lurie-htt p.260
Convention: defined for every simplicial set `C`, as the chosen fibre product; it is a space when `C` is an ∞-category. -/
noncomputable def rightMappingSpace (x y : C _⦋0⦌) : SSet.{u} :=
  pullback (Export.sliceOverVertexForget y) (SSet.const x : Δ[0] ⟶ C)

/-- The left mapping space `Hom^L(x, y)`: the fibre over `y` of the slice `C_{x/} ⟶ C`.  Its
`n`-simplices are the `(n + 1)`-simplices whose first vertex is `x` and whose opposite face is
constant at `y`.

See more: lurie-htt p.46 ; lurie-htt p.260
Convention: defined for every simplicial set `C`, as the chosen fibre product; it is a space when `C` is an ∞-category. -/
noncomputable def leftMappingSpace (x y : C _⦋0⦌) : SSet.{u} :=
  pullback (sliceUnderVertexForget x) (SSet.const y : Δ[0] ⟶ C)

/-- The fibre over `x` of the fat slice `C^{/y} ⟶ C`.

See more: lurie-htt p.260
Convention: defined for every simplicial set `C`, as the chosen fibre product. -/
noncomputable def fatSliceOverFibre (x y : C _⦋0⦌) : SSet.{u} :=
  pullback (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C)) (SSet.const x : Δ[0] ⟶ C)

/-- The fibre over `y` of the fat slice `C^{x/} ⟶ C`.

See more: lurie-htt p.260
Convention: defined for every simplicial set `C`, as the chosen fibre product. -/
noncomputable def fatSliceUnderFibre (x y : C _⦋0⦌) : SSet.{u} :=
  pullback (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C)) (SSet.const y : Δ[0] ⟶ C)

/-- The map to `Map(x, y)` from the fibre over `x` of the fat slice `C^{/y} ⟶ C`, reading a
simplex as a prism of arrows from `x` to `y`.

See more: lurie-htt p.46 ; lurie-htt p.260
Convention: defined for every simplicial set `C`; fibres are chosen fibre products. -/
noncomputable def fatSliceOverFibreToMapSpace (x y : C _⦋0⦌) :
    fatSliceOverFibre x y ⟶ SSet.mapSpace C x y :=
  pullback.lift (W := pullback (InfinityCat.altSliceOver.forget (SSet.const y : Δ[0] ⟶ C))
      (SSet.const x : Δ[0] ⟶ C)) (pullback.fst _ _ ≫ fatSliceOverArrow (SSet.const y)) (pullback.snd _ _) (by
    rw [Category.assoc, fatSliceOverArrow_ends, comp_lift, comp_lift, pullback.condition]
    simp [SSet.comp_const])

/-- The map to `Map(x, y)` from the fibre over `y` of the fat slice `C^{x/} ⟶ C`, reading a
simplex as a prism of arrows from `x` to `y`.

See more: lurie-htt p.46 ; lurie-htt p.260
Convention: defined for every simplicial set `C`; fibres are chosen fibre products. -/
noncomputable def fatSliceUnderFibreToMapSpace (x y : C _⦋0⦌) :
    fatSliceUnderFibre x y ⟶ SSet.mapSpace C x y :=
  pullback.lift (W := pullback (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
      (SSet.const y : Δ[0] ⟶ C)) (pullback.fst _ _ ≫ fatSliceUnderArrow (SSet.const x)) (pullback.snd _ _) (by
    rw [Category.assoc, fatSliceUnderArrow_ends, comp_lift, comp_lift, pullback.condition]
    simp [SSet.comp_const])

/-- The comparison map `Hom^R(x, y) ⟶ Map(x, y)`: the map on fibres over `x` induced by
`C_{/y} ⟶ C^{/y}`, followed by the reading of the fibre of the fat slice as `Map(x, y)`.

See more: lurie-htt p.260 ; lurie-htt p.46
Convention: defined for every simplicial set `C`. -/
noncomputable def rightToMapSpace (x y : C _⦋0⦌) :
    rightMappingSpace x y ⟶ SSet.mapSpace C x y :=
  pullback.map _ _ _ _ (sliceOverToFat y) (𝟙 _) (𝟙 C)
      ((Category.comp_id _).trans (sliceOverToFat_forget y).symm) (by simp) ≫
    fatSliceOverFibreToMapSpace x y

/-- The comparison map `Hom^L(x, y) ⟶ Map(x, y)`: the map on fibres over `y` induced by
`C_{x/} ⟶ C^{x/}`, followed by the reading of the fibre of the fat slice as `Map(x, y)`.

See more: lurie-htt p.260 ; lurie-htt p.46
Convention: defined for every simplicial set `C`. -/
noncomputable def leftToMapSpace (x y : C _⦋0⦌) :
    leftMappingSpace x y ⟶ SSet.mapSpace C x y :=
  pullback.map _ _ _ _ (sliceUnderToFat x) (𝟙 _) (𝟙 C)
      ((Category.comp_id _).trans (sliceUnderToFat_forget x).symm) (by simp) ≫
    fatSliceUnderFibreToMapSpace x y

end InfinityFoundations
